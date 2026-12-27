import MorseLean.ClosePair
noncomputable section
open Finset IsLocalRing
namespace OddBernoulli.Jets
variable {A : ValuationSubring ℂ} {a w i n : ℕ} {z : ℂ}

theorem nonzero_class {K : Type*} [Field K] {b : K} (hn : 0 < n)
    (he : b^n = (b+1)^n) : b ≠ 0 ∧ b+1 ≠ 0 := by
  have hb : b ≠ 0 := by intro e; simp [e,zero_pow hn.ne'] at he
  exact ⟨hb,fun h => pow_ne_zero n hb (he.trans (by rw [h,zero_pow hn.ne']))⟩

theorem jump (hA : ¬ IsUnit (2:A)) (x : A) (hx : Class x n) (hn : 0 < n) (i : ℕ) :
    A.valuation (R (A.subtype x) (2^i) - R (A.subtype x) (2^(i+1))) = 1 := by
  let d := (x+(x+1)^(2^i))-(x+(x+1)^(2^(i+1)))
  obtain ⟨h0,h1⟩ := nonzero_class hn hx
  have hr : residue A d ≠ 0 := by
    simp only [d,map_sub,map_add,map_pow,map_one,sub_ne_zero,ne_eq,add_right_inj]
    intro e
    rw [pow_succ',pow_mul] at e
    have he := pow2_inj (red_two hA) _ _ i e
    rw [sq] at he
    have hh := mul_left_cancel₀ h1 ((mul_one (residue A x+1)).trans he)
    exact h0 (add_eq_right.mp hh.symm)
  have hv := (A.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hr)
  change A.valuation (A.subtype d) = 1 at hv
  simpa [d,R] using hv

def diff (x z : ℂ) (n i j : ℕ) :=
  T x z (n+1) j - R x (2^(i+1))*T x z n j

theorem lead (hA : ¬ IsUnit (2:A)) (hw : Odd w) (x : A) (hx : Class x (2^a*w))
    (hi : 1 ≤ i) (hl : i ≤ a) :
    A.valuation (diff (A.subtype x) z (2^a*w) i (2^i)) = L (A.valuation 2) (A.valuation z) a i := by
  obtain ⟨he,hr⟩ := lemma7 hA x hx hw hi hl
  let X := A.subtype x
  let h := Cj X (2^a*w) (2^i)
  let g := Cj X (2^a*w+1) (2^i)
  have eq : A.valuation ((R X (2^i)-R X (2^(i+1)))*h) = A.valuation 2^(a-i) := by
    rw [map_mul,jump hA x hx (Nat.mul_pos (by positivity) (odd_pos' hw)),one_mul]; exact he
  have lt : A.valuation (g-R X (2^i)*h) < A.valuation ((R X (2^i)-R X (2^(i+1)))*h) :=
    hr.trans_eq eq.symm
  have ev := (A.valuation.map_add_eq_of_lt_left lt).trans eq
  have e : diff X z (2^a*w) i (2^i) =
      ((R X (2^i)-R X (2^(i+1)))*h+(g-R X (2^i)*h))*z^(2^i) := by
    unfold diff T h g; ring
  rw [e,map_mul,map_pow,ev]; rfl

theorem rest (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (x : A) (hx : Class x (2^a*w)) (hp : 0 < A.valuation z) (ht : A.valuation z < 1)

    (hm : ∀ k, 1 ≤ k → k ≤ a →
      L (A.valuation 2) (A.valuation z) a k ≤ L (A.valuation 2) (A.valuation z) a i ∧
      (k ≠ i → k ≠ i+1 → L (A.valuation 2) (A.valuation z) a k < L (A.valuation 2) (A.valuation z) a i))
    (j : ℕ) (hj : 2 ≤ j) (hne : j ≠ 2^i) :
    A.valuation (diff (A.subtype x) z (2^a*w) i j) < L (A.valuation 2) (A.valuation z) a i := by
  obtain ⟨k,hk,hka,hkj,hb⟩ := pair_bound (z:=z) hA hw x ha hj
  have bound : A.valuation (diff (A.subtype x) z (2^a*w) i j) ≤
      A.valuation 2^(a-k)*A.valuation z^j := by
    apply A.valuation.map_sub_le (hb _ (by simp))
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le' (R_le A x _)).trans (hb _ (by simp))
  obtain ⟨hle,hs⟩ := hm k hk hka
  rcases hkj.eq_or_lt with e|e
  · subst j
    by_cases hh : k = i+1
    · subst k
      have hr := (lemma7 hA x hx hw hk hka).2
      apply lt_of_lt_of_le _ hle
      rw [diff,T,T,← mul_assoc,← sub_mul,map_mul,map_pow]
      exact mul_lt_mul_of_pos_right hr (pow_pos hp _)
    exact bound.trans_lt (hs (fun e => hne (by rw [e])) hh)
  exact bound.trans_lt ((mul_lt_mul_of_pos_left
    ((pow_lt_pow_iff_right_of_lt_one₀ hp ht).mpr e) (pow_pos (two_pos' A) _)).trans_le hle)

theorem far_pair (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (x : A) (hx : Class x (2^a*w)) (hp : 0 < A.valuation z) (ht : A.valuation z < 1)
    (hc : A.valuation 2 < A.valuation z)
    (hh : (∑ j ∈ S (2^a*w), T (A.subtype x) z (2^a*w) j) = -T (A.subtype x) z (2^a*w) 1)
    (hg : (∑ j ∈ S (2^a*w), T (A.subtype x) z (2^a*w+1) j) = 0) : False := by
  obtain ⟨i,hi,hl,hm⟩ := plateau ha (two_pos' A) hp ht
  let f := diff (A.subtype x) z (2^a*w) i
  have he : A.valuation (f (2^i)) = L (A.valuation 2) (A.valuation z) a i := lead hA hw x hx hi hl
  have hmem : 2^i ∈ S (2^a*w) := by
    have hh' := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans_lt (longer hA hx hw)
    exact mem_Ico.mpr ⟨Nat.one_lt_two_pow (by omega),by omega⟩
  have hr : A.valuation (∑ j ∈ (S (2^a*w)).erase (2^i), f j) < A.valuation (f (2^i)) := by
    rw [he]
    apply A.valuation.map_sum_lt (mul_pos (pow_pos (two_pos' A) _) (pow_pos hp _)).ne'
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact rest hA hw ha x hx hp ht hm j (mem_Ico.mp hj).1 hne
  have hs := A.valuation.map_add_eq_of_lt_left hr
  rw [add_sum_erase _ _ hmem,he] at hs
  unfold f diff at hs
  rw [sum_sub_distrib,← mul_sum,hh,hg,mul_neg,sub_neg_eq_add,zero_add,map_mul] at hs
  have hb := jet_le hA x z (2^a*w) 1
  rw [Nat.choose_one_right,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,odd_val hA hw,
      mul_one,pow_one] at hb
  have hh1 : A.valuation 2 ^ a * A.valuation z < L (A.valuation 2) (A.valuation z) a 1 := by
    unfold L
    rw [pow_one,pow_two,← mul_assoc]
    conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel ha]
    rw [pow_succ]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc (pow_pos (two_pos' A) _)) hp
  exact ((mul_le_of_le_one_left zero_le' (R_le A x _)).trans hb |>.trans_lt
    (hh1.trans_le (hm 1 le_rfl ha).1)).ne hs

theorem proposition8 (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (x y : A) (he : residue A x = residue A y) (hne : x ≠ y)
    (hf : (B (2^a*w)).eval (A.subtype x) = 0)
    (hg : (B (2^a*w)).eval (A.subtype y) = 0) :
    (B (2^a*w+1)).eval (A.subtype x) ≠ (B (2^a*w+1)).eval (A.subtype y) := by
  intro eq
  have hx := root_class hA x (Nat.mul_pos (by positivity) (odd_pos' hw)) ((even_power ha).mul_right w) hf
  let z := A.subtype y - A.subtype x
  have hp : 0 < A.valuation z := lt_of_le_of_ne zero_le'
    (Ne.symm ((map_ne_zero A.valuation).mpr (sub_ne_zero.mpr fun e => hne (Subtype.ext e.symm))))
  have ht := (A.valuation_lt_one_iff (y-x)).mp ((residue_eq_zero_iff _).mp (by rw [map_sub,he,sub_self]))
  change A.valuation (A.subtype (y-x)) < 1 at ht
  rw [map_sub] at ht
  have heq : A.subtype x+z = A.subtype y := add_sub_cancel _ _
  obtain ⟨hh,hg'⟩ := sums (A.subtype x) z _ hf (by rw [heq,hg]) (by rw [heq,eq])
  rcases le_or_gt (A.valuation z) (A.valuation 2) with h|h
  · exact close_pair hA hw ha x hx hp h hh hg'
  exact far_pair hA hw ha x hx hp ht h hh hg'
end OddBernoulli.Jets
