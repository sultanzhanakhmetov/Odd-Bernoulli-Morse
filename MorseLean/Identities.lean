import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Sections 1 and 2.1. Polynomial identities over ℚ, in the convention B₁ = -1/2. -/
noncomputable section
open Polynomial
namespace OddBernoulli

private theorem zero_of_deriv_eval (p : ℚ[X]) (hd : derivative p = 0)
    (he : p.eval 0 = 0) : p = 0 := by
  have h := eq_C_of_derivative_eq_zero hd
  rw [h, eval_C] at he
  rw [h, he, map_zero]

theorem reflection (n : ℕ) :
    (Polynomial.bernoulli n).comp (1-X) = (-1)^n * Polynomial.bernoulli n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply sub_eq_zero.mp
    apply zero_of_deriv_eval
    · rw [map_sub, derivative_comp_one_sub_X, derivative_bernoulli_add_one,
          mul_comp, ih, pow_succ]
      simp [derivative_mul, derivative_pow, derivative_bernoulli_add_one]
      ring
    · simp [eval_comp, bernoulli'_eq_bernoulli]

private def defect (n : ℕ) : ℚ[X] :=
  2^n * ((Polynomial.bernoulli n).comp (C (1/2) * X) +
    (Polynomial.bernoulli n).comp (C (1/2) * (X+1))) - 2 * Polynomial.bernoulli n

private theorem defect_deriv (n : ℕ) :
    derivative (defect (n+1)) = (↑n+1 : ℚ[X]) * defect n := by
  have h : (2 : ℚ[X]) * C (1/2) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  simp [-one_div, defect, derivative_comp, derivative_mul, derivative_pow, derivative_bernoulli_add_one,
    pow_succ]
  linear_combination (2:ℚ[X])^n * (↑n+1) *
      ((Polynomial.bernoulli n).comp (C (1/2) * X) +
       (Polynomial.bernoulli n).comp (C (1/2) * (X+1))) * h

private theorem defect_ends (n : ℕ) (hn : n ≠ 1) :
    (defect n).eval 1 = (defect n).eval 0 := by
  norm_num [defect, eval_comp, bernoulli_eq_bernoulli'_of_ne_one hn]
  ring

private theorem defect_zero (n : ℕ) : defect n = 0 := by
  induction n with
  | zero => simp [defect]; ring
  | succ n ih =>
    have hd : derivative (defect (n+1)) = 0 := by rw [defect_deriv, ih, mul_zero]
    let c := (defect (n+1)).coeff 0
    have hc : defect (n+1) = C c := eq_C_of_derivative_eq_zero hd
    let a := (↑(n+1) + 1 : ℚ[X]) * C c
    have ha : derivative (defect (n+1+1) - a * X) = 0 := by
      simp [a, derivative_mul, defect_deriv, hc]
    have he := eq_C_of_derivative_eq_zero ha
    have heq := congrArg (fun p : ℚ[X] => p.eval 1) he
    have heq' := congrArg (fun p : ℚ[X] => p.eval 0) he
    simp only [eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, mul_one] at heq heq'
    rw [defect_ends _ (by omega), ← heq'] at heq
    have hz : a.eval 1 = 0 := by exact sub_eq_self.mp heq
    have hn : (↑(n+1) + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    have cz : c = 0 := by simpa only [a, eval_mul, eval_add, eval_natCast, eval_one, eval_C,
      mul_eq_zero, hn, false_or] using hz
    rw [hc, cz, map_zero]

theorem duplication (n : ℕ) :
    2 * Polynomial.bernoulli n = 2^n *
      ((Polynomial.bernoulli n).comp (C (1/2) * X) +
       (Polynomial.bernoulli n).comp (C (1/2) * (X+1))) :=
  (sub_eq_zero.mp (defect_zero n)).symm

end OddBernoulli
