import MorseLean.Distances
noncomputable section
open Finset
namespace OddBernoulli
variable {A : ValuationSubring ℂ} {a w j : ℕ} {y u α β : ℂ}

theorem even_power {i : ℕ} (hi : 1 ≤ i) : Even (2^i : ℕ) :=
  even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))

theorem paired_index (hj : 2 ≤ j) (hle : j ≤ 2^a) :
    let i := padicValNat 2 (j*(j-1))
    1 ≤ i ∧ i ≤ a ∧ 2^i ≤ j := by
  have aux (l : ℕ) (hl : 0 < l) (he : 2 ∣ l) (h : l ≤ j) :
      1 ≤ padicValNat 2 l ∧ padicValNat 2 l ≤ a ∧ 2^padicValNat 2 l ≤ j := by
    obtain ⟨k,hk,eq,hs⟩ := split_index hl (h.trans hle)
    refine ⟨?_,hs,(Nat.le_of_dvd hl pow_padicValNat_dvd).trans h⟩
    by_contra! hn
    rw [show padicValNat 2 l = 0 by omega,pow_zero,one_mul] at eq
    obtain ⟨m,hm⟩ := hk
    omega
  dsimp only
  rw [padicValNat.mul (by omega) (by omega)]
  by_cases h : 2 ∣ j
  · rw [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ j-1 by omega),Nat.add_zero]
    exact aux j (by omega) h le_rfl
  · rw [padicValNat.eq_zero_of_not_dvd h,zero_add]
    exact aux (j-1) (by omega) (by omega) (by omega)

theorem g_tie (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (hy : A.valuation y ^ (2^a) = A.valuation 2) (hu : 0 < A.valuation u)
    (ht : A.valuation u < 1)
    (hz : ∑ j ∈ Ico 2 (2^a*w+1+1), term (2^a*w+1) y u j = 0) :
    ∃ i, 1 ≤ i ∧ i < a ∧ A.valuation u^(2^i) = A.valuation 2 := by
  obtain ⟨hr,_⟩ := small_y hA hy
  have hN := Nat.le_mul_of_pos_right (2^a) (odd_pos' hw)
  have coeff (k : ℕ) (hk : 2 ≤ k) (hl : k ≤ 2^a) :
      A.valuation ((2^a*w+1).choose k : ℂ) = A.valuation 2 ^ (a-padicValNat 2 (k*(k-1))) := by
    rw [cast_val hA (Nat.choose_pos (by omega)),choose_succ_v2 a w k hw hk hl]
  refine tie ha (two_pos' A) hu ht hr ?_ ?_ hz
  · intro i hi hi'
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
    have hp : 2 ≤ 2^i := Nat.one_lt_two_pow (by omega)
    have he := even_power hi
    have ho : Odd (2^a*w+1-2^i) := by
      rw [Nat.odd_sub (by omega)]
      have hh := (even_power ha).mul_right w
      obtain ⟨k,hk⟩ := hh
      exact iff_of_true ⟨k,by omega⟩ he
    have hn : ¬ 2 ∣ 2^i-1 := by rw [even_iff_two_dvd] at he; omega
    refine ⟨mem_Ico.mpr ⟨hp,by omega⟩,?_⟩
    rw [term,map_mul,map_mul,map_pow,coeff _ hp le,padicValNat.mul (by omega) (by omega),
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hn,Nat.add_zero,P_odd hA hy ha ho,W,mul_right_comm]
  · intro j hj
    have hj' := (mem_Ico.mp hj).1
    have hP := P_bound hA hy (2^a*w+1-j)
    rw [term,map_mul,map_mul,map_pow,mul_right_comm]
    by_cases le : j ≤ 2^a
    · obtain ⟨h1,h2,h3⟩ := paired_index hj' le
      refine ⟨_,mem_Icc.mpr ⟨h1,h2⟩,?_⟩
      rw [coeff j hj' le,W]
      constructor
      · exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_of_le_one hu.le ht.le h3)) hP
      intro hn
      exact (mul_le_mul_of_nonneg_left hP zero_le').trans_lt
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
          ((pow_lt_pow_iff_right_of_lt_one₀ hu ht).mpr (lt_of_le_of_ne h3 (Ne.symm hn)))
          (pow_pos (two_pos' A) _)) hr)
    · refine ⟨a,mem_Icc.mpr ⟨ha,le_rfl⟩,?_⟩
      rw [W,Nat.sub_self,pow_zero,one_mul]
      have hh := mul_le_mul' (mul_le_mul' (nat_le_one A ((2^a*w+1).choose j))
        (le_refl (A.valuation u ^ j))) hP
      rw [one_mul] at hh
      have lt := hh.trans_lt (mul_lt_mul_of_pos_right
        ((pow_lt_pow_iff_right_of_lt_one₀ hu ht).mpr (lt_of_not_ge le)) hr)
      exact ⟨lt.le,fun _ => lt⟩

theorem proposition6 (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (hx : α ∉ A) (hy : β ∉ A) (hne : α ≠ β) (hf : (B (2^a*w)).eval α = 0)
    (hg : (B (2^a*w)).eval β = 0) :
    2*(B (2^a*w+1)).eval α ≠ 2*(B (2^a*w+1)).eval β := by
  intro e
  have hn : α ≠ 0 := fun h => hx (h ▸ A.zero_mem)
  have hp : 0 < A.valuation ((β-α)/α) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((map_ne_zero A.valuation).mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) hn)))
  obtain ⟨i,_,hi⟩ := lemma5 hA hw hx hy hne hf hg
  rw [sub_div,div_self hn] at hp hi
  have hv := outside_value hA hx a w hw hf
  obtain ⟨hr,hs⟩ := small_y hA hv
  have ht := rel_small hA hw hx hy hf hg
  have hz : ∑ j ∈ Ico 2 (2^a*w+1+1), term (2^a*w+1) α⁻¹ (β/α-1) j = 0 := by
    rw [sum_Ico_eq_sub _ (by omega),taylor_sum _ hn,← e,sum_range_succ,sum_range_one]
    simp [term,P,hf]
  obtain ⟨s,_,hl,he⟩ := g_tie hA hw ha hv hp ht hz
  exact no_tie hr hs hp ht (hi.trans hv.symm) hl (he.trans hv.symm)

/-- Multiplicative form of v(G(α)) = -w. -/
theorem outside_G (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (hx : α ∉ A) (hf : (B (2^a*w)).eval α = 0) :
    A.valuation 2 ^ w * A.valuation (2*(B (2^a*w+1)).eval α) = 1 := by
  have he := outside_value hA hx a w hw hf
  have ho : Odd (2^a*w+1) := by
    obtain ⟨k,hk⟩ := (even_power ha).mul_right w
    exact ⟨k,by omega⟩
  have hv := P_odd hA he ha ho
  rw [P,inv_inv,map_mul,map_pow,pow_succ,mul_comm (_ ^ (2^a*w)),mul_assoc,pow_mul,he] at hv
  exact mul_left_cancel₀ (small_y hA he).1.ne' (hv.trans (mul_one _).symm)

/-- Unscaled version of Proposition 6 for a positive even index. -/
theorem outside_injOn (hA : ¬ IsUnit (2:A)) (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    Set.InjOn (fun z => (B (n+1)).eval z) {z | (B n).eval z = 0 ∧ z ∉ A} := by
  obtain ⟨a,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,pow_zero,one_mul] at he
    obtain ⟨i,hi⟩ := he
    obtain ⟨l,hl⟩ := hw
    omega
  intro x hx y hy eq
  by_contra ne
  exact proposition6 hA hw ha hx.2 hy.2 ne hx.1 hy.1 (congrArg (fun z : ℂ => 2*z) eq)
end OddBernoulli
