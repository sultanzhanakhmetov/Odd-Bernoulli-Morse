import MorseLean.Counts
import MorseLean.ResidueValues
noncomputable section
open Polynomial IsLocalRing
open scoped Classical
namespace OddBernoulli.Quad
variable {A : ValuationSubring ℂ} {w : ℕ}

theorem lift_unity (hw : Odd w) (η : ResidueField A) (he : η^w = 1) :
    ∃ z : A, z^w=1 ∧ residue A z=η := by
  let p : A[X] := X^w-C 1
  let q := p.map A.subtype
  have hp : p.Monic := monic_X_pow_sub_C _ (odd_pos' hw).ne'
  have hq : q ≠ 0 := (hp.map _).ne_zero
  have heq (z : ℂ) (hz : z ∈ q.roots) : z^w=1 := by
    have e := (mem_roots'.mp hz).2
    simpa [q,p,IsRoot.def,sub_eq_zero] using e
  have hnd : q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    apply le_of_not_gt
    intro e
    obtain ⟨h,h'⟩ := (one_lt_rootMultiplicity_iff_isRoot hq).mp e
    have hn : z ≠ 0 := by
      intro ez
      have hh := heq z ((mem_roots hq).mpr h)
      simp [ez,zero_pow (odd_pos' hw).ne'] at hh
    have hn' : (w:ℂ) ≠ 0 := by exact_mod_cast (odd_pos' hw).ne'
    simp [IsRoot.def,q,p,derivative_pow,hn',pow_ne_zero _ hn] at h'
  let g : ℂ → A := fun z => invA A z⁻¹
  have eg (z : ℂ) (hz : z ∈ q.roots) : A.subtype (g z) = z := by
    have hv : A.valuation z ^ w = 1 := by rw [← map_pow,heq z hz,map_one]
    have hm : z ∈ A := (A.valuation_le_one_iff _).mp
      ((pow_left_inj₀ zero_le' zero_le' (odd_pos' hw).ne').mp (hv.trans (one_pow _).symm)).le
    simp [g,invA,hm]
  have hle : q.roots.map g ≤ p.roots := by
    apply (Multiset.le_iff_subset (Multiset.Nodup.map_on _ hnd)).mpr
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
      apply (mem_roots hp.ne_zero).mpr
      apply IsRoot.of_map (f:=A.subtype) _ (show Function.Injective A.subtype from fun _ _ h => Subtype.ext h)
      rw [eg y hy]; exact (mem_roots'.mp hy).2
    · intro z hz y hy e
      rw [← eg z hz,← eg y hy,e]
  have hcard : p.roots.card = p.natDegree := by
    apply le_antisymm (card_roots' p)
    have hh := Multiset.card_le_card hle
    rw [Multiset.card_map, splits_iff_card_roots.mp (IsAlgClosed.splits q)] at hh
    rw [show q.natDegree = p.natDegree from natDegree_map_eq_of_injective (show Function.Injective A.subtype from fun _ _ h => Subtype.ext h) p] at hh
    exact hh
  have hm := roots_map_of_map_ne_zero_of_card_eq_natDegree (residue A) (hp.map _).ne_zero hcard
  have hη : η ∈ (p.map (residue A)).roots := by
    rw [mem_roots (hp.map _).ne_zero]
    simp [IsRoot.def,p,he]
  rw [← hm] at hη
  obtain ⟨z,hz,ez⟩ := Multiset.mem_map.mp hη
  exact ⟨z,by simpa [IsRoot.def,p,sub_eq_zero] using (mem_roots'.mp hz).2,ez⟩

theorem center (hA : ¬ IsUnit (2:A)) (hw : Odd w) (a : A)
    (hf : (B (2*w)).eval (A.subtype a) = 0) :
    ∃ x : A, residue A x = residue A a ∧ x^w = (x+1)^w := by
  obtain ⟨_,η,hη,hne,ha⟩ := integral_class hA a 1 w hw (by decide) hf
  obtain ⟨z,hz,ez⟩ := lift_unity hw η hη
  have hu : IsUnit (z-1) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_sub,ez,map_one]; exact sub_ne_zero.mpr hne)
  obtain ⟨x,hx⟩ := hu.dvd (a:=1)
  refine ⟨x,?_,?_⟩
  · have h := congrArg (residue A) hx
    rw [map_one,map_mul,map_sub,map_one,ez] at h
    rw [ha,eq_div_iff (sub_ne_zero.mpr hne),mul_comm]; exact h.symm
  · rw [show x+1=z*x by linear_combination hx,mul_pow,hz,one_mul]

theorem companion (hA : ¬ IsUnit (2:A)) (hw : Odd w) (a : A)
    (hf : (B (2*w)).eval (A.subtype a) = 0) :
    ∃ b : A, residue A b = residue A a ∧ b ≠ a ∧ (B (2*w)).eval (A.subtype b) = 0 := by
  let m := (B (2*w)).roots
  have hn : 2 ≤ 2*w := by have := odd_pos' hw; omega
  have ha : A.subtype a ∈ m := by
    apply (mem_roots _).mpr hf
    intro h
    have hd := B_degree (2*w)
    rw [h,natDegree_zero] at hd; omega
  obtain ⟨_,η,hη,hne,hr⟩ := integral_class hA a 1 w hw (by decide) hf
  have cl : cluster A (A.subtype a) = η-1 := by
    rw [cluster_integral hA hw (a:=1) (by decide) a ha,hr,one_div,inv_inv]
  have hc : (m.map (cluster A)).count (cluster A (A.subtype a)) = 2 := by
    rw [cl]; exact each_class hA hw (a:=1) (by decide) η hη
  have hm : cluster A (A.subtype a) ∈ (m.erase (A.subtype a)).map (cluster A) := by
    rw [Multiset.map_erase_of_mem _ _ ha,← Multiset.count_pos,Multiset.count_erase_self,hc]; decide
  obtain ⟨z,hz,ez⟩ := Multiset.mem_map.mp hm
  have h := Multiset.mem_of_mem_erase hz
  have hin : z ∈ A := by
    by_contra e
    exact sub_ne_zero.mpr hne (cl.symm.trans (ez.symm.trans ((cluster_zero hA hw (a:=1) (by decide) h).mpr e)))
  let b : A := ⟨z,hin⟩
  refine ⟨b,?_,?_,(mem_roots'.mp h).2⟩
  · apply inv_injective
    rw [← cluster_integral hA hw (a:=1) (by decide) b h,← cluster_integral hA hw (a:=1) (by decide) a ha]; exact ez
  intro e
  have eq : z = A.subtype a := congrArg A.subtype e
  exact (B_nodup _ hn (even_two.mul_right w)).notMem_erase (eq ▸ hz)
end OddBernoulli.Quad
