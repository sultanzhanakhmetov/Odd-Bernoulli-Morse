import MorseLean.Simplicity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
open Polynomial IsLocalRing Finset
namespace OddBernoulli

theorem B_degree (n : ℕ) : (B n).natDegree = n := by
  rw [B,natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,Polynomial.bernoulli_def]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    apply le_trans (natDegree_monomial_le _); exact mem_range_succ_iff.mp hj
  · rw [finset_sum_coeff, sum_range_succ]
    rw [sum_eq_zero (fun j hj => by
      rw [coeff_monomial,if_neg (by have := mem_range.mp hj; omega)])]
    simp

theorem B_count (n : ℕ) : (B n).roots.card = n := by
  have h := natDegree_eq_card_roots (i := RingHom.id ℂ) (IsAlgClosed.splits_codomain (B n))
  simpa [B_degree] using h.symm

theorem B_nodup (n : ℕ) (hn : 2 ≤ n) (he : Even n) : (B n).roots.Nodup := by
  classical
  have h : B n ≠ 0 := by
    intro e
    have := B_degree n
    rw [e,natDegree_zero] at this
    omega
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  rw [count_roots]
  exact le_of_not_gt fun e => by
    obtain ⟨hx,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot h).mp e
    exact simple_even n hn he x hx hd

namespace Scale
variable {R : Type*} [CommRing R] [IsDomain R] (s : Scale R)
def recip (n : ℕ) : R[X] := (s.map C).F 1 X n

theorem recip_degree (n : ℕ) : (s.recip n).natDegree ≤ n := by
  unfold recip F
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  unfold term T
  have hd : (1+(X:R[X])).natDegree = 1 := by
    rw [add_comm,← C_1,natDegree_X_add_C]
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add natDegree_mul_le (natDegree_add_le _ _))
  simp only [map, ← C_eq_natCast, ← C_mul, natDegree_C,natDegree_X,
    one_pow,natDegree_one,natDegree_pow,hd]
  omega

omit [IsDomain R] in
theorem recip_eval (z : R) (n : ℕ) : (s.recip n).eval z = s.F 1 z n := by
  simp only [recip,F,term,T,map,eval_finset_sum,eval_mul,eval_C,eval_natCast,
    eval_pow,eval_X,eval_add,eval_one]

omit [IsDomain R] in
theorem recip_reduction [IsLocalRing R] (h : ¬ IsUnit (2:R))
    (a w : ℕ) (hw : Odd w) (ha : 0 < a) :
    (s.recip (2^a*w)).map (residue R) =
      ((1+X)^w+1 : (ResidueField R)[X])^(2^a) := by
  haveI : CharP (ResidueField R) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using red_two h)
  have hn : 1 ≤ 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide))
    (by obtain ⟨k,hk⟩ := hw; omega)
  have he : Even (2^a*w) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2^k*w, by rw [pow_succ',mul_assoc,two_mul]⟩
  obtain ⟨r,hr⟩ := (s.map C).mod_two_even 1 X _ hn he
  have h2 : (2:(ResidueField R)[X]) = 0 := by
    rw [← map_ofNat C 2, red_two h, map_zero]
  rw [recip,hr,T,Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_ofNat,h2,zero_mul,zero_mul,add_zero,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_one,one_pow,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_X,add_pow_char_pow,one_pow,← pow_mul,Nat.mul_comm,add_comm]
end Scale
end OddBernoulli
