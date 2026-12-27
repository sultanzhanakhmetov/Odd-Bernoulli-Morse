import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Section 2.2. Low binary digits and equation (4). -/
namespace OddBernoulli

theorem low_bits_choose (a w k : ℕ) (hw : 0 < w) (hk : k < 2^a) :
    (2^a*w-1).choose k % 2 = 1 := by
  induction a generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    simp [this]
  | succ a ih =>
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2^(a+1)*w-1) (k := k) (p := 2)
    change _ % 2 = _ % 2 at hl
    rw [hl, pow_succ, Nat.mul_right_comm (2^a) 2 w]
    have hp : 0 < 2^a*w := Nat.mul_pos (by exact Nat.pow_pos (by decide)) hw
    rw [show (2^a*w*2-1)%2 = 1 by omega,
        show (2^a*w*2-1)/2 = 2^a*w-1 by omega,
        show Nat.choose 1 (k%2) = 1 by
          rcases Nat.mod_two_eq_zero_or_one k with h|h <;> rw [h] <;> decide, one_mul]
    apply ih
    rw [pow_succ] at hk
    omega

theorem choose_v2_add (a w j : ℕ) (hw : Odd w) (hj : 1 ≤ j) (hle : j ≤ 2^a) :
    padicValNat 2 ((2^a*w).choose j) + padicValNat 2 j = a := by
  have hw' : 0 < w := by obtain ⟨t,ht⟩ := hw; omega
  have hN : 2^a ≤ 2^a*w := Nat.le_mul_of_pos_right _ hw'
  have hpos : 0 < 2^a*w := by omega
  have ho := low_bits_choose a w (j-1) hw' (by omega)
  have hn : ¬ 2 ∣ (2^a*w-1).choose (j-1) := by omega
  have he := Nat.succ_mul_choose_eq (2^a*w-1) (j-1)
  rw [show (2^a*w-1).succ = 2^a*w by omega, show (j-1).succ = j by omega] at he
  replace he := congrArg (padicValNat 2) he
  have hwo : ¬ 2 ∣ w := by obtain ⟨t,ht⟩ := hw; omega
  rw [padicValNat.mul hpos.ne' (by omega), padicValNat.eq_zero_of_not_dvd hn,
      Nat.add_zero, padicValNat.mul (Nat.choose_pos (hle.trans hN)).ne' (by omega),
      padicValNat.mul (by exact (Nat.pow_pos (by decide)).ne') hw'.ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hwo, Nat.add_zero] at he
  exact he.symm

theorem choose_v2 (a w j : ℕ) (hw : Odd w) (hj : 1 ≤ j) (hle : j ≤ 2^a) :
    padicValNat 2 ((2^a*w).choose j) = a - padicValNat 2 j := by
  have := choose_v2_add a w j hw hj hle
  omega

/-- Equation (5) in the paper. -/
theorem choose_succ_v2 (a w j : ℕ) (hw : Odd w) (hj : 2 ≤ j) (hle : j ≤ 2^a) :
    padicValNat 2 ((2^a*w+1).choose j) = a - padicValNat 2 (j*(j-1)) := by
  have hw' : 0 < w := by obtain ⟨t,ht⟩ := hw; omega
  have hN : 2^a ≤ 2^a*w := Nat.le_mul_of_pos_right _ hw'
  have hn : ¬ 2 ∣ 2^a*w+1 := by
    cases a with
    | zero => simp at hle; omega
    | succ a => rw [pow_succ, Nat.mul_right_comm (2^a) 2 w]; omega
  have he := Nat.succ_mul_choose_eq (2^a*w) (j-1)
  rw [show (j-1).succ = j by omega, Nat.succ_eq_add_one] at he
  replace he := congrArg (padicValNat 2) he
  rw [padicValNat.mul (by omega) (Nat.choose_pos (by omega)).ne',
      padicValNat.eq_zero_of_not_dvd hn, zero_add,
      padicValNat.mul (Nat.choose_pos (by omega)).ne' (by omega)] at he
  rw [padicValNat.mul (by omega) (by omega)]
  have hv := choose_v2_add a w (j-1) hw (by omega) (by omega)
  omega

end OddBernoulli
