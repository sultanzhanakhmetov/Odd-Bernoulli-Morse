import MorseLean.LocalDigits
noncomputable section
open IsLocalRing
namespace OddBernoulli.Quad
open Tower Digit
variable {A : ValuationSubring ℂ} {w k : ℕ} {x u v : A} {c : Scale A}

theorem even_core (a b : A) (ha : a ∈ core A k) (hb : b ∈ core A k)
    (e : residue A a = residue A b) : 2 ∣ a-b := by
  obtain ⟨z,_,hz⟩ := Tower.halve ((core A k).sub_mem ha hb) (by rw [map_sub,e,sub_self])
  exact ⟨z,hz⟩

theorem lemma3 (hA : ¬ IsUnit (2:A)) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (hw : Odd w) (hn : 1 < w) (hm : x ∈ core A k) (hx : x^(2*w)=(x+1)^(2*w))
    (hu : residue A u = 0) (hv : residue A v = 0) (hne : u ≠ v)
    (ha : c.F (x+u) 1 (2*w)=0) (hb : c.F (x+v) 1 (2*w)=0) :
    ∃ s ∈ core A k, ∃ p ∈ core A k, u+v=2*s ∧ u*v=2*p ∧
    2 ∣ s-(x*(x+1)+1) ∧ 2 ∣ p-((x*(x+1))^2+x*(x+1)+1) ∧
    4 ∣ c.F x 1 (2*w) - 2*p*jet c x (2*w) 2 := by
  let g := jet c x (2*w)
  let R := core A k
  have ht := R.mul_mem hm (R.add_mem hm R.one_mem)
  have hg := jet_mem hA hc hm (2*w)
  obtain ⟨h2,h3,bc,dc⟩ := digits hA c x hw (by omega : 4 ≤ 2*w) rfl hx
  obtain ⟨e,l⟩ := h_eq hne g (2*w) ((jet_sum c hc x u _).trans ha) ((jet_sum c hc x v _).trans hb)
  obtain ⟨s,sm,p,pm,hs,hp,⟨b,bm,eb,rb⟩,d',_,ed,rd⟩ :=
    coeff_core g hg (by omega : 4 ≤ 2*w) hu hv e l h2 h3
  refine ⟨s,sm,p,pm,hs,hp,even_core _ _ sm (R.add_mem ht R.one_mem) ?_,
    even_core _ _ pm (R.add_mem (R.add_mem (R.pow_mem ht 2) ht) R.one_mem) ?_,?_⟩
  · apply mul_right_cancel₀ h2
    rw [← dc d' ed,rd]
    apply neg_eq_of_add_eq_zero_left _ |>.symm
    rw [← two_mul,red_two hA,zero_mul]
  · exact mul_right_cancel₀ h2 (rb.symm.trans (bc b eb))
  · obtain ⟨z,hz⟩ := even_core _ _ bm (R.mul_mem pm (hg 2)) (by rw [map_mul];exact rb)
    have he : c.F x 1 (2*w)=2*b := by simpa [g,jet] using eb
    exact ⟨z,by linear_combination he+2*hz⟩
end OddBernoulli.Quad
