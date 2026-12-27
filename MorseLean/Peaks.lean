import MorseLean.Values
noncomputable section
open Finset
namespace OddBernoulli
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
def W (c d q : Γ) (a i : ℕ) := c^(a-i)*d^(2^i)*q

theorem peak {a b : ℕ} (hb : b ≤ a) {c d q : Γ}
    (hc : 0 < c) (hd : 0 < d) (hs : d < 1) (hq : 0 < q)
    (ht : ∀ i, b ≤ i → i < a → d^(2^i) ≠ c) :
    ∃ i ∈ Icc b a, ∀ k ∈ Icc b a, k ≠ i → W c d q a k < W c d q a i := by
  let f := W c d q a
  have pos (i : ℕ) : 0 < f i := mul_pos (mul_pos (pow_pos hc _) (pow_pos hd _)) hq
  have step (i : ℕ) (hi : i < a) : f (i+1)*c = f i*d^(2^i) := by
    unfold f W
    rw [show a-i = a-(i+1)+1 by omega,pow_succ c,pow_succ 2,pow_mul]
    rw [pow_two]; ac_rfl
  have up (i : ℕ) (hi : i < a) (e : c < d^(2^i)) : f i < f (i+1) := by
    apply lt_of_mul_lt_mul_right _ hc.le
    rw [step i hi]
    exact mul_lt_mul_of_pos_left e (pos i)
  have down (i : ℕ) (hi : i < a) (e : d^(2^i) < c) : f (i+1) < f i := by
    apply lt_of_mul_lt_mul_right _ hc.le
    rw [step i hi]
    exact mul_lt_mul_of_pos_left e (pos i)
  obtain ⟨i,hi,hm⟩ := exists_max_image (Icc b a) f ⟨b,mem_Icc.mpr ⟨le_rfl,hb⟩⟩
  refine ⟨i,hi,?_⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  intro k hk hne
  obtain ⟨h3,h4⟩ := mem_Icc.mp hk
  have mono {j l : ℕ} (h : j ≤ l) : d^(2^l) ≤ d^(2^j) :=
    pow_le_pow_of_le_one hd.le hs.le (Nat.pow_le_pow_right (by decide) h)
  rcases lt_or_gt_of_ne hne with h|h
  · have e : c < d^(2^(i-1)) := by
      rcases lt_or_gt_of_ne (ht (i-1) (by omega) (by omega)) with he|he
      · have hh := down _ (by omega) he
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
        exact False.elim ((hm _ (mem_Icc.mpr ⟨by omega,by omega⟩)).not_gt hh)
      exact he
    exact (up k (by omega) (e.trans_le (mono (by omega)))).trans_le
      (hm (k+1) (mem_Icc.mpr ⟨by omega,by omega⟩))
  · have e : d^(2^i) < c := by
      rcases lt_or_gt_of_ne (ht i h1 (by omega)) with he|he
      · exact he
      exact False.elim ((hm (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).not_gt (up i (by omega) he))
    have hh := down (k-1) (by omega) ((mono (by omega)).trans_lt e)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hh
    exact hh.trans_le (hm _ (mem_Icc.mpr ⟨by omega,by omega⟩))

theorem tie {A : ValuationSubring ℂ} {a b : ℕ} (hb : b ≤ a) {c d q : A.ValueGroup}
    (hc : 0 < c) (hd : 0 < d) (hs : d < 1) (hq : 0 < q)
    {S : Finset ℕ} {f : ℕ → ℂ}
    (exactV : ∀ i, b ≤ i → i ≤ a → 2^i ∈ S ∧ A.valuation (f (2^i)) = W c d q a i)
    (bound : ∀ j ∈ S, ∃ i ∈ Icc b a, A.valuation (f j) ≤ W c d q a i ∧
      (j ≠ 2^i → A.valuation (f j) < W c d q a i))
    (hz : ∑ j ∈ S, f j = 0) : ∃ i, b ≤ i ∧ i < a ∧ d^(2^i) = c := by
  by_contra! hn
  obtain ⟨i,hi,hm⟩ := peak hb hc hd hs hq hn
  obtain ⟨hmem,he⟩ := exactV i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have hp : 0 < A.valuation (f (2^i)) := by
    rw [he]; exact mul_pos (mul_pos (pow_pos hc _) (pow_pos hd _)) hq
  have hlt : A.valuation (∑ j ∈ S.erase (2^i), f j) < A.valuation (f (2^i)) := by
    apply A.valuation.map_sum_lt hp.ne'
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_erase.mp hj
    obtain ⟨k,hk,hle,hlt⟩ := bound j hj2
    rw [he]
    by_cases h : k = i
    · subst k; exact hlt hj1
    exact hle.trans_lt (hm k hk h)
  have eq := A.valuation.map_add_eq_of_lt_left hlt
  rw [add_sum_erase _ _ hmem,hz,map_zero] at eq
  exact hp.ne eq

theorem no_tie {a i s : ℕ} {r t : Γ} (hr : 0 < r) (hs : r < 1)
    (ht : 0 < t) (hu : t < 1) (hi : (r*t)^(2^i) = r^(2^a))
    (hsa : s < a) : t^(2^s) ≠ r^(2^a) := by
  intro e
  have htr : t < r := by
    apply (pow_lt_pow_iff_left₀ ht.le hr.le (by positivity : (2:ℕ)^s ≠ 0)).mp
    rw [e]; exact (pow_lt_pow_iff_right_of_lt_one₀ hr hs).mpr (Nat.pow_lt_pow_right (by decide) hsa)
  have mono {j k : ℕ} (h : j ≤ k) : t^(2^k) ≤ t^(2^j) :=
    pow_le_pow_of_le_one ht.le hu.le (Nat.pow_le_pow_right (by decide) h)
  rcases le_or_gt s i with h|h
  · have lt : r*t < t := by simpa using mul_lt_mul_of_pos_right hs ht
    have hh := ((pow_lt_pow_iff_left₀ (mul_pos hr ht).le ht.le
      (by positivity : (2:ℕ)^i ≠ 0)).mpr lt).trans_le (mono h)
    exact hh.ne (hi.trans e.symm)
  · have lt : t^2 < r*t := by rw [pow_two]; exact mul_lt_mul_of_pos_right htr ht
    have hh := mono (show i+1 ≤ s from h)
    rw [pow_succ',pow_mul] at hh
    exact (hh.trans_lt ((pow_lt_pow_iff_left₀ zero_le' zero_le'
      (by positivity : (2:ℕ)^i ≠ 0)).mpr lt)).ne (e.trans hi.symm)
end OddBernoulli
