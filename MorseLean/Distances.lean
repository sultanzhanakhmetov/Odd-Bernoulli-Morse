import MorseLean.Peaks
import MorseLean.Relative
noncomputable section
open Finset
namespace OddBernoulli
variable {A : ValuationSubring ℂ} {a w j : ℕ} {y u α β : ℂ}

theorem nat_le_one (A : ValuationSubring ℂ) (m : ℕ) : A.valuation (m:ℂ) ≤ 1 :=
  (A.valuation_le_one_iff _).mpr (by rw [← map_natCast A.subtype]; exact (m:A).property)

theorem two_pos' (A : ValuationSubring ℂ) : 0 < A.valuation 2 :=
  lt_of_le_of_ne zero_le' (Ne.symm ((map_ne_zero A.valuation).mpr (by norm_num)))

theorem split_index {j : ℕ} (hj : 0 < j) (hle : j ≤ 2^a) :
    ∃ k, Odd k ∧ j = 2^(padicValNat 2 j)*k ∧ padicValNat 2 j ≤ a := by
  obtain ⟨s,k,hk,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  rw [padicValNat.mul (by positivity) (odd_pos' hk).ne',padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by obtain ⟨i,hi⟩ := hk; omega : ¬ 2 ∣ k),Nat.add_zero]
  exact ⟨k,hk,rfl,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ (odd_pos' hk)).trans hle)⟩

theorem h_coeff (hA : ¬ IsUnit (2:A)) (hw : Odd w)
    (hy : A.valuation y ^ (2^a) = A.valuation 2) (hj : 1 ≤ j) (hle : j ≤ 2^a) :
    A.valuation ((Nat.choose (2^a*w) j : ℂ)*P (2^a*w-j) y) =
      A.valuation 2 ^ (a-padicValNat 2 j) * A.valuation y ^ (2^padicValNat 2 j) := by
  have hN := Nat.le_mul_of_pos_right (2^a) (odd_pos' hw)
  rw [map_mul,cast_val hA (Nat.choose_pos (hle.trans hN)),choose_v2 a w j hw hj hle]
  obtain ⟨k,hk,he,hs⟩ := split_index hj hle
  generalize padicValNat 2 j = s at *
  congr 1
  rcases hs.eq_or_lt with h|h
  · subst s
    have hj' : j = 2^a := le_antisymm hle (he ▸ Nat.le_mul_of_pos_right _ (odd_pos' hk))
    rw [hj',hy]
    have hd : 2^(a+1) ∣ 2^a*w-2^a := by
      obtain ⟨l,rfl⟩ := hw
      exact ⟨l,by rw [pow_succ,Nat.mul_add,mul_one,Nat.add_sub_cancel,mul_assoc]⟩
    exact (P_multiple hA hy ((pow_dvd_pow 2 (Nat.le_succ a)).trans hd)).2 hd
  · let t := 2^(a-s)*w
    have eq : 2^a*w = 2^s*t := by unfold t; rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]
    have hkt : k ≤ t := by
      have hh := hle.trans hN
      rw [eq,he] at hh
      exact Nat.le_of_mul_le_mul_left hh (by positivity)
    have ho : Odd (t-k) := by
      have ht : Even t := by
        have he' : 2 ∣ t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a-s ≠ 0)) _
        exact even_iff_two_dvd.mpr he'
      rw [Nat.odd_sub hkt,Nat.odd_iff,Nat.even_iff] 
      rw [Nat.even_iff] at ht
      rw [Nat.odd_iff] at hk
      omega
    rw [eq,he,← Nat.mul_sub]
    exact (lemma4 hA hy s _ ho).1 h

theorem h_tail (hA : ¬ IsUnit (2:A)) (hw : Odd w)
    (hy : A.valuation y ^ (2^a) = A.valuation 2) (hj : 0 < j) :
    A.valuation ((Nat.choose (2^a*w) j : ℂ)*P (2^a*w-j) y) ≤ A.valuation 2 := by
  rw [map_mul]
  by_cases hd : 2^a ∣ j
  · have h := (P_multiple hA hy (Nat.dvd_sub (dvd_mul_right _ w) hd)).1
    simpa using mul_le_mul' (nat_le_one A ((2^a*w).choose j)) h
  have he : 2 ∣ (2^a*w).choose j := by
    by_contra hn
    have ho : Odd ((2^a*w).choose j) := Nat.odd_iff.mpr (by omega)
    apply hd
    apply (ho.coprime_two_left.pow_left a).dvd_of_dvd_mul_left
    have e := Nat.succ_mul_choose_eq (2^a*w-1) (j-1)
    have hp : 0 < 2^a*w := Nat.mul_pos (by positivity) (odd_pos' hw)
    rw [show (2^a*w-1).succ = 2^a*w by omega,show (j-1).succ = j by omega] at e
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨l,hl⟩ := he
  rw [hl,Nat.cast_mul,Nat.cast_ofNat,map_mul]
  have h := (P_bound hA hy (2^a*w-j)).trans (small_y hA hy).2.le
  simpa using mul_le_mul' (mul_le_mul' (le_refl (A.valuation 2)) (nat_le_one A l)) h

theorem h_tie (hA : ¬ IsUnit (2:A)) (hw : Odd w)
    (hy : A.valuation y ^ (2^a) = A.valuation 2) (hu : 0 < A.valuation u)
    (ht : A.valuation u < 1)
    (hz : ∑ j ∈ Ico 1 (2^a*w+1), term (2^a*w) y u j = 0) :
    ∃ i, i < a ∧ (A.valuation y * A.valuation u)^(2^i) = A.valuation 2 := by
  obtain ⟨hr,hs⟩ := small_y hA hy
  have hN := Nat.le_mul_of_pos_right (2^a) (odd_pos' hw)
  have hd : A.valuation y * A.valuation u < 1 :=
    (mul_lt_mul_of_pos_right hs hu).trans_le (by simpa using ht.le)
  suffices ∃ i, 0 ≤ i ∧ i < a ∧ (A.valuation y * A.valuation u)^(2^i) = A.valuation 2 by
    obtain ⟨i,_,hi⟩ := this; exact ⟨i,hi⟩
  refine tie (Nat.zero_le a) (two_pos' A) (mul_pos hr hu) hd (show (0:A.ValueGroup) < 1 from zero_lt_one) ?_ ?_ hz
  · intro i _ hi
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hp : 1 ≤ 2^i := Nat.pow_pos (by decide)
    refine ⟨mem_Ico.mpr ⟨hp,Nat.lt_succ_of_le (le.trans hN)⟩,?_⟩
    rw [term,map_mul,h_coeff hA hw hy hp le,padicValNat.prime_pow,map_pow,W,mul_pow,mul_one,mul_assoc]
  · intro j hj
    have hj' := (mem_Ico.mp hj).1
    rw [term,map_mul,map_pow]
    by_cases le : j ≤ 2^a
    · obtain ⟨k,hk,he,hs'⟩ := split_index hj' le
      have hle : 2^(padicValNat 2 j) ≤ j := Nat.le_of_dvd hj' pow_padicValNat_dvd
      refine ⟨_,mem_Icc.mpr ⟨Nat.zero_le _,hs'⟩,?_⟩
      rw [h_coeff hA hw hy hj' le,W,mul_one,mul_pow,← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le ht.le hle) zero_le',
        fun hn => mul_lt_mul_of_pos_left ((pow_lt_pow_iff_right_of_lt_one₀ hu ht).mpr
          (lt_of_le_of_ne hle (Ne.symm hn))) (mul_pos (pow_pos (two_pos' A) _) (pow_pos hr _))⟩
    · refine ⟨a,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,?_⟩
      rw [W,mul_one,mul_pow,hy,Nat.sub_self,pow_zero,one_mul]
      have lt := (mul_le_mul_of_nonneg_right (h_tail hA hw hy hj') (zero_le' (a := A.valuation u ^ j))).trans_lt
        (mul_lt_mul_of_pos_left ((pow_lt_pow_iff_right_of_lt_one₀ hu ht).mpr (lt_of_not_ge le)) (two_pos' A))
      exact ⟨lt.le,fun _ => lt⟩

theorem lemma5 (hA : ¬ IsUnit (2:A)) (hw : Odd w)
    (hx : α ∉ A) (hy : β ∉ A) (hne : α ≠ β) (hf : (B (2^a*w)).eval α = 0)
    (hg : (B (2^a*w)).eval β = 0) :
    ∃ i, i < a ∧ (A.valuation α⁻¹ * A.valuation ((β-α)/α))^(2^i) = A.valuation 2 := by
  have ha : α ≠ 0 := fun e => hx (e ▸ A.zero_mem)
  have hp : 0 < A.valuation ((β-α)/α) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((map_ne_zero A.valuation).mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) ha)))
  rw [sub_div,div_self ha] at hp ⊢
  apply h_tie hA hw (outside_value hA hx a w hw hf) hp (rel_small hA hw hx hy hf hg)
  rw [sum_Ico_eq_sub _ (by omega),taylor_sum _ ha,sum_range_one]
  simp [term,P,hf,hg]
end OddBernoulli
