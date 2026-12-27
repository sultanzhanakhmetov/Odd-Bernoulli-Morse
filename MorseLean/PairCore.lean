import MorseLean.Horner
import MorseLean.CenterCore
noncomputable section
open IsLocalRing
namespace OddBernoulli.Quad
open Tower Digit
variable {A : ValuationSubring ℂ} {k n : ℕ} {u v : A}

theorem coeff_core (g : ℕ → A) (hg : ∀ j, g j ∈ core A k)
    (hn : 4 ≤ n) (hu : residue A u = 0) (hv : residue A v = 0)
    (he : g 0 = u*v*lin g (u+v) (u*v) n 1)
    (hl : lin g (u+v) (u*v) (n+1) 0 = 0)
    (h2 : residue A (g 2) ≠ 0) (h3 : residue A (g 3) = 0) :
    ∃ s ∈ core A k, ∃ p ∈ core A k, u+v=2*s ∧ u*v=2*p ∧
      (∃ b ∈ core A k, g 0=2*b ∧ residue A b=residue A p*residue A (g 2)) ∧
      (∃ b ∈ core A k, g 1=2*b ∧ residue A b= -(residue A s*residue A (g 2))) := by
  let C := lin g (u+v) (u*v) n 1
  let D := lin g (u+v) (u*v) (n-1) 2
  have red (m j : ℕ) (hm : 2 ≤ m) :
      residue A (lin g (u+v) (u*v) m j) = residue A (g (j+1)) := by
    obtain ⟨l,rfl⟩ : ∃ l, m=l+2 := ⟨m-2,by omega⟩
    rw [lin]; simp [hu,hv]
  have hC : residue A C = residue A (g 2) := red n 1 (by omega)
  have hD : residue A D = 0 := (red (n-1) 2 (by omega)).trans h3
  have hc : IsUnit C := (residue_ne_zero_iff_isUnit _).mp (hC.symm ▸ h2)
  change g 0 = u*v*C at he
  have eq : g 1 + (u+v)*C - u*v*D = 0 := by
    have h : lin g (u+v) (u*v) (n+1) 0 = g 1+(u+v)*C-u*v*D := by
      unfold C D
      obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
      rfl
    exact h.symm.trans hl
  obtain ⟨b,hb,eb⟩ := halve (hg 0) (by rw [he];simp [hu])
  obtain ⟨d,hd,ed⟩ := halve (hg 1) (by
    have h := congrArg (residue A) eq
    simpa [hu,hv] using h)
  obtain ⟨p,ep⟩ := hc.dvd (a:=b)
  have hp : u*v = 2*p := by
    apply hc.mul_left_cancel
    linear_combination -he + eb + 2*ep
  obtain ⟨s,es⟩ := hc.dvd (a:=p*D-d)
  have hs : u+v=2*s := by
    apply hc.mul_left_cancel
    rw [hp,ed] at eq
    linear_combination eq + 2*es
  have both (l : ℕ) : u+v ∈ level A k l ∧ u*v ∈ level A k l := by
    induction l with
    | zero => exact ⟨Subring.mem_top _,Subring.mem_top _⟩
    | succ l ih =>
      have hm := lin_mem (level A k l) (fun j => hg j l) ih.1 ih.2
      have pm : p ∈ level A k l := cancel_unit hc l (hm n 1) (ep ▸ hb l)
      have sm : s ∈ level A k l := cancel_unit hc l (hm n 1)
        (es ▸ (level A k l).sub_mem ((level A k l).mul_mem pm (hm (n-1) 2)) (hd l))
      exact ⟨lift_even ih.1 ⟨s,sm,hs⟩,lift_even ih.2 ⟨p,pm,hp⟩⟩
  have hm := lin_mem (core A k) hg (fun l => (both l).1) (fun l => (both l).2)
  have pm : p ∈ core A k := fun l => cancel_unit hc l (hm n 1 l) (ep ▸ hb l)
  have sm : s ∈ core A k := fun l => cancel_unit hc l (hm n 1 l)
    (es ▸ ((core A k).sub_mem ((core A k).mul_mem pm (hm (n-1) 2)) hd) l)
  refine ⟨s,sm,p,pm,hs,hp,⟨b,hb,eb,by rw [ep,map_mul,hC,mul_comm]⟩,d,hd,ed,?_⟩
  have hh := congrArg (residue A) es
  rw [map_sub,map_mul,hD,mul_zero,zero_sub,map_mul,hC,mul_comm] at hh
  exact neg_eq_iff_eq_neg.mp hh
end OddBernoulli.Quad
