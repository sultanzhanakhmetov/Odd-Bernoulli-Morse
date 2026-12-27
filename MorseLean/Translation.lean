import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.Ring

/-! Equation (3) over any field of characteristic zero. -/
noncomputable section
open Polynomial
namespace OddBernoulli
variable {K : Type*} [Field K] [CharZero K]

def BK (K : Type*) [Field K] [CharZero K] (n : ℕ) : K[X] :=
  (Polynomial.bernoulli n).map (algebraMap ℚ K)

theorem translate (x : K) (m j : ℕ) (hj : j ≤ m) :
    ((BK K m).comp (C x + X)).coeff j =
    (m.choose j : K) * (BK K (m-j)).eval x := by
  induction j generalizing m with
  | zero => simp [coeff_zero_eq_eval_zero, eval_comp]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hder : derivative ((BK K (m+1)).comp (C x + X)) =
          C ((m : K)+1) * (BK K m).comp (C x + X) := by
        simp [BK, derivative_comp, derivative_map, derivative_bernoulli_add_one]
      have hchoose : ((m : K)+1) * (m.choose j : K) =
          ((m+1).choose (j+1) : K) * ((j : K)+1) := by
        exact_mod_cast Nat.succ_mul_choose_eq m j
      have hn : (j : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative, hder, coeff_C_mul, ih m (by omega),
          Nat.succ_sub_succ_eq_sub, ← mul_assoc, hchoose]
      ring

theorem translate_twice (x : K) (m j : ℕ) (hj : j ≤ m) :
    ((2 * BK K m).comp (C x + X)).coeff j =
    (m.choose j : K) * ((2 * BK K (m-j)).eval x) := by
  rw [show (2 : K[X]) = C 2 by rw [map_ofNat], mul_comp, C_comp, coeff_C_mul, translate x m j hj,
    eval_mul, eval_C]
  ring

end OddBernoulli
