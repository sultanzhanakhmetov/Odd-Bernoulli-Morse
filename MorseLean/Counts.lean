import MorseLean.Reciprocal
noncomputable section
open Polynomial IsLocalRing
namespace OddBernoulli
open scoped Classical
-- The default branch is never used at the roots under consideration.
def invA (A : ValuationSubring ℂ) (α : ℂ) : A :=
  if h : α⁻¹ ∈ A then ⟨α⁻¹,h⟩ else 0

variable {A : ValuationSubring ℂ} {a w : ℕ}

theorem invA_root (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    {α : ℂ} (hf : α ∈ (B (2^a*w)).roots) :
    A.subtype (invA A α) = α⁻¹ ∧ invA A α ≠ 0 := by
  have hv : 1 ≤ A.valuation α := by
    rcases partition hA a w hw ha (mem_roots'.mp hf).2 with h|h
    · exact h.1.le
    · exact h.1.ge
  have hn : α ≠ 0 := by
    intro e
    rw [e,map_zero] at hv
    exact (not_le_of_gt zero_lt_one) hv
  have hm : α⁻¹ ∈ A := by
    apply (A.valuation_le_one_iff _).mp
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hv
  rw [invA,dif_pos hm]
  exact ⟨rfl, fun e => inv_ne_zero hn (congrArg A.subtype e)⟩

def cluster (A : ValuationSubring ℂ) (α : ℂ) : ResidueField A :=
  (residue A) (invA A α)

theorem cluster_zero (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    {α : ℂ} (hf : α ∈ (B (2^a*w)).roots) :
    cluster A α = 0 ↔ α ∉ A := by
  have hz := (invA_root hA hw ha hf).1
  constructor
  · intro he hin
    have hv := (A.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp he)
    change A.valuation (A.subtype (invA A α)) < 1 at hv
    have h1 := (integral_class hA ⟨α,hin⟩ a w hw ha (mem_roots'.mp hf).2).1
    change A.valuation α = 1 at h1
    rw [hz,map_inv₀,h1,inv_one] at hv
    exact lt_irrefl _ hv
  · intro hn
    obtain ⟨z,_,he,hz'⟩ := outside_coord hn
    have e : invA A α = z := Subtype.ext (hz.trans he.symm)
    rw [cluster,e,hz']

theorem reduced_count {S : Type*} [Field S] (h : (2:S) = 0)
    (hw : Odd w) (y : S) (hy : (1+y)^w = 1) :
    ((1+X)^w + 1 : S[X]) ≠ 0 ∧
    (((1+X)^w + 1 : S[X])^(2^a)).roots.count y = 2^a := by
  have hp : w ≠ 0 := by obtain ⟨k,hk⟩ := hw; omega
  have hv : 1+y ≠ 0 := by intro e; rw [e,zero_pow hp] at hy; exact zero_ne_one hy
  let P : S[X] := (1+X)^w + 1
  have hd : P.derivative.eval y ≠ 0 := by
    simp [P, derivative_pow, odd_cast_one h hw, pow_ne_zero _ hv]
  have hn : P ≠ 0 := fun e => hd (by rw [e,map_zero,eval_zero])
  have hr : P.IsRoot y := by
    unfold P; rw [IsRoot.def,eval_add,eval_pow,eval_add,eval_one,eval_X,hy,one_add_one_eq_two,h]
  have he : P.rootMultiplicity y = 1 :=
    le_antisymm (le_of_not_gt fun hh => hd ((one_lt_rootMultiplicity_iff_isRoot hn).mp hh).2)
      ((rootMultiplicity_pos hn).mpr hr)
  refine ⟨hn,?_⟩
  rw [roots_pow,Multiset.count_nsmul,count_roots,he,mul_one]

theorem cluster_count (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (y : ResidueField A) (hy : (1+y)^w = 1) :
    ((B (2^a*w)).roots.map (cluster A)).count y = 2^a := by
  obtain ⟨s,hc⟩ := model_exists A hA
  obtain ⟨hp,hcount⟩ := reduced_count (a:=a) (red_two hA) hw y hy
  let p := s.recip (2^a*w)
  have hm : p.map (residue A) ≠ 0 := by
    rw [s.recip_reduction hA a w hw ha]
    exact pow_ne_zero _ hp
  have hn : p ≠ 0 := fun e => hm (by rw [e,Polynomial.map_zero])
  have he : Even (2^a*w) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2^k*w, by rw [pow_succ',mul_assoc,two_mul]⟩
  have hl : 2 ≤ 2^a*w := by
    have hw' : 0 < w := by obtain ⟨k,hk⟩ := hw; omega
    exact (Nat.one_lt_two_pow ha.ne').trans_le (Nat.le_mul_of_pos_right _ hw')
  have hnd : ((B (2^a*w)).roots.map (invA A)).Nodup := by
    refine Multiset.Nodup.map_on ?_ (B_nodup _ hl he)
    intro x hx z hz e
    apply inv_injective
    rw [← (invA_root hA hw ha hx).1, ← (invA_root hA hw ha hz).1, e]
  have hlift : (B (2^a*w)).roots.map (invA A) ≤ p.roots := by
    apply (Multiset.le_iff_subset hnd).mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨hi,hi'⟩ := invA_root hA hw ha hx
    have hx' := (mem_roots'.mp hx).2
    rw [mem_roots hn,IsRoot.def,s.recip_eval]
    apply Subtype.ext
    change A.subtype _ = 0
    rw [s.scale_eval hc _ _ hi',map_one,hi,one_div,inv_inv, hx',mul_zero,mul_zero]
  have hc0 : p.roots.card ≤ 2^a*w := (card_roots' p).trans (s.recip_degree _)
  have heq := Multiset.eq_of_le_of_card_le hlift (by rw [Multiset.card_map,B_count]; exact hc0)
  have hcard : p.roots.card = p.natDegree := by
    apply le_antisymm (card_roots' p)
    rw [← heq,Multiset.card_map,B_count]
    exact s.recip_degree _
  rw [show cluster A = (residue A) ∘ invA A from rfl, ← Multiset.map_map, heq,
      roots_map_of_map_ne_zero_of_card_eq_natDegree _ hm hcard,s.recip_reduction hA a w hw ha]
  exact hcount


theorem cluster_integral (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (x : A) (hf : A.subtype x ∈ (B (2^a*w)).roots) :
    cluster A (A.subtype x) = (residue A x)⁻¹ := by
  have hx := (integral_class hA x a w hw ha (mem_roots'.mp hf).2).1
  have hn : A.subtype x ≠ 0 := by
    change A.valuation (A.subtype x) = 1 at hx
    intro e
    rw [e,map_zero] at hx
    exact zero_ne_one hx
  have he : invA A (A.subtype x) * x = 1 := by
    apply (show Function.Injective A.subtype from fun _ _ h => Subtype.ext h)
    rw [map_mul,(invA_root hA hw ha hf).1,inv_mul_cancel₀ hn,map_one]
  exact eq_inv_of_mul_eq_one_left (by rw [cluster,← map_mul,he,map_one])

theorem each_class (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (η : ResidueField A) (hη : η^w = 1) :
    ((B (2^a*w)).roots.map (cluster A)).count (η-1) = 2^a :=
  cluster_count hA hw ha _ (by rw [add_sub_cancel, hη])

theorem outside_count (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a) :
    ((B (2^a*w)).roots.map (cluster A)).count 0 = 2^a :=
  cluster_count hA hw ha _ (by rw [add_zero,one_pow])

end OddBernoulli
