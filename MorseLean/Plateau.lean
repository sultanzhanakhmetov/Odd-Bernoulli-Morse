import MorseLean.Peaks
noncomputable section
open Finset
namespace OddBernoulli.Jets
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : ℕ} {c t : Γ}

def L (c t : Γ) (a i : ℕ) := c^(a-i)*t^(2^i)

theorem plateau (ha : 1 ≤ a) (hc : 0 < c) (ht : 0 < t) (hs : t < 1) :
    ∃ i, 1 ≤ i ∧ i ≤ a ∧ ∀ k, 1 ≤ k → k ≤ a →
      L c t a k ≤ L c t a i ∧ (k ≠ i → k ≠ i+1 → L c t a k < L c t a i) := by
  let f := L c t a
  have pos (j : ℕ) : 0 < f j := mul_pos (pow_pos hc _) (pow_pos ht _)
  have step (j : ℕ) (hj : j < a) : f (j+1)*c = f j*t^(2^j) := by
    unfold f L
    rw [show a-j = a-(j+1)+1 by omega,pow_succ c,pow_succ 2,pow_mul,pow_two]; ac_rfl
  have mono {j k : ℕ} (h : j < k) : t^(2^k) < t^(2^j) :=
    (pow_lt_pow_iff_right_of_lt_one₀ ht hs).mpr (Nat.pow_lt_pow_right (by decide) h)
  let S := (Icc 1 a).filter (fun j => j = a ∨ t^(2^j) ≤ c)
  have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,le_rfl⟩,Or.inl rfl⟩⟩
  let i := S.min' ne
  obtain ⟨hi,he⟩ := mem_filter.mp (show i ∈ S from min'_mem S ne)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have up (j : ℕ) (hj : 1 ≤ j) (hj' : j < i) : f j < f (j+1) := by
    have e : c < t^(2^j) := lt_of_not_ge fun h => hj'.not_ge
      (min'_le S j (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,by omega⟩,Or.inr h⟩))
    apply lt_of_mul_lt_mul_right _ hc.le
    rw [step j (by omega)]
    exact mul_lt_mul_of_pos_left e (pos j)
  have down (j : ℕ) (hj : i < j) (hj' : j < a) : f (j+1) < f j := by
    apply lt_of_mul_lt_mul_right _ hc.le
    rw [step j hj']
    exact mul_lt_mul_of_pos_left ((mono hj).trans_le (he.resolve_left (by omega))) (pos j)
  have bound (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ a) : f k ≤ f i := by
    obtain ⟨m,hm,hmax⟩ := exists_max_image (Icc 1 a) f ⟨i,hi⟩
    apply (hmax k (mem_Icc.mpr ⟨hk,hk'⟩)).trans
    obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
    rcases lt_trichotomy m i with h|h|h
    · exact False.elim ((hmax (m+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).not_gt (up m hm1 h))
    · rw [h]
    by_cases e : m = i+1
    · rw [e]
      apply le_of_mul_le_mul_right _ hc
      rw [step i (by omega)]
      exact mul_le_mul_of_nonneg_left (he.resolve_left (by omega)) (pos i).le
    have hh := down (m-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hm1] at hh
    exact False.elim ((hmax (m-1) (mem_Icc.mpr ⟨by omega,by omega⟩)).not_gt hh)
  refine ⟨i,h1,h2,fun k hk hl => ⟨bound k hk hl,?_⟩⟩
  intro hne hn
  rcases lt_or_gt_of_ne hne with h|h
  · exact (up k hk h).trans_le (bound (k+1) (by omega) (by omega))
  have hh := down (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hk] at hh
  exact hh.trans_le (bound (k-1) (by omega) (by omega))
end OddBernoulli.Jets
