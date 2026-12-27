import MorseLean.Basic
import Mathlib.Tactic.LinearCombination

/-! The first admissible index. The expressions are derived from Mathlib's
Bernoulli polynomials, not passed as hypotheses. -/
noncomputable section
open Polynomial
namespace OddBernoulli

private theorem b2 : _root_.bernoulli 2 = 1 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]

private theorem b3 : _root_.bernoulli 3 = 0 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1),
      bernoulli'_odd_eq_zero (by exact ⟨1,rfl⟩) (by decide)]

theorem eval_one_B (z : ℂ) : (B 1).eval z = z - 1/2 := by
  norm_num [B, Polynomial.bernoulli, Finset.sum_range_succ, eval_map, eval₂_monomial,
    Nat.choose, bernoulli_one]
  ring

theorem eval_two_B (z : ℂ) : (B 2).eval z = z^2 - z + 1/6 := by
  norm_num [B, Polynomial.bernoulli, Finset.sum_range_succ, eval_map, eval₂_monomial,
    Nat.choose, bernoulli_one, b2]
  ring

theorem eval_three_B (z : ℂ) : (B 3).eval z = z^3 - 3/2*z^2 + z/2 := by
  norm_num [B, Polynomial.bernoulli, Finset.sum_range_succ, eval_map, eval₂_monomial,
    Nat.choose, bernoulli_one, b2, b3]
  ring

theorem cubic_value {z : ℂ} (hz : (B 2).eval z = 0) :
    (B 3).eval z = 1/12 - z/6 := by
  rw [eval_two_B] at hz
  rw [eval_three_B]
  linear_combination (z-1/2) * hz

theorem morse_three : Morse (B 3) := by
  apply (morse_iff 2).mpr
  constructor
  · intro z hz hd
    rw [eval_two_B] at hz
    rw [show 2 = 1+1 from rfl, deriv_B, eval_mul, eval_one_B] at hd
    simp only [eval_add, eval_one, eval_natCast] at hd
    apply one_ne_zero (α := ℂ)
    linear_combination (6*z-3) * hd - 12 * hz
  · intro z hz w hw he
    change (B 3).eval z = (B 3).eval w at he
    rw [cubic_value hz, cubic_value hw] at he
    linear_combination -6 * he

end OddBernoulli
