import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Odd Bernoulli Polynomials Are Morse, Hexagon 2612.06759v1.
Section 1. The main goal is a proposition, not assumed as an axiom. -/
noncomputable section
open Polynomial
namespace OddBernoulli

def B (m : ℕ) : ℂ[X] := (Polynomial.bernoulli m).map (algebraMap ℚ ℂ)

def Morse (P : ℂ[X]) : Prop :=
  (∀ z : ℂ, P.derivative.eval z = 0 → P.derivative.derivative.eval z ≠ 0) ∧
  Set.InjOn (fun z => P.eval z) {z | P.derivative.eval z = 0}

def MainGoal : Prop := ∀ m : ℕ, 3 ≤ m → Odd m → Morse (B m)

theorem deriv_B (n : ℕ) :
    (B (n+1)).derivative = (↑n + 1 : ℂ[X]) * B n := by
  simp [B, derivative_map, derivative_bernoulli_add_one]

theorem critical_iff (n : ℕ) (z : ℂ) :
    (B (n+1)).derivative.eval z = 0 ↔ (B n).eval z = 0 := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [deriv_B, hn]

theorem second_iff (n : ℕ) (z : ℂ) :
    (B (n+1)).derivative.derivative.eval z ≠ 0 ↔ (B n).derivative.eval z ≠ 0 := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [deriv_B, derivative_mul, hn]

theorem morse_iff (n : ℕ) :
    Morse (B (n+1)) ↔
    (∀ z : ℂ, (B n).eval z = 0 → (B n).derivative.eval z ≠ 0) ∧
    Set.InjOn (fun z => (B (n+1)).eval z) {z | (B n).eval z = 0} := by
  simp only [Morse, critical_iff, second_iff]

theorem reduce_main :
    MainGoal ↔ ∀ n : ℕ, 2 ≤ n → Even n →
      (∀ z : ℂ, (B n).eval z = 0 → (B n).derivative.eval z ≠ 0) ∧
      Set.InjOn (fun z => (B (n+1)).eval z) {z | (B n).eval z = 0} := by
  constructor
  · intro h n hn he
    apply (morse_iff n).mp
    exact h (n+1) (by omega) (by obtain ⟨k,hk⟩ := he; exact ⟨k, by omega⟩)
  · intro h m hm ho
    obtain ⟨k, rfl⟩ := ho
    exact (morse_iff (2*k)).mpr (h (2*k) (by omega) ⟨k, by omega⟩)

end OddBernoulli
