import MorseLean.LemmaThree
noncomputable section
open IsLocalRing
namespace OddBernoulli.Quad
open Tower Digit
variable {A : ValuationSubring ℂ} {w k n : ℕ} {x u : A}

set_option maxHeartbeats 650000 in
theorem split_center {R : Type*} [CommRing R] {x : R} (c : Scale R) (hw : Odd w) (hn : 2 ≤ n) (en : n=2*w)
    (hx : x^n=(x+1)^n) (ht : 2 ∣ (x*(x+1))^2+x*(x+1)+1) :
    4 ∣ c.F x 1 (n+1)-x^n*(1+2*x^2) := by
  let J := Ideal.span ({2} : Set R)
  let f := Ideal.Quotient.mk J
  have h : (2:R ⧸ J) = 0 := by
    rw [← map_ofNat f 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have md (z : R) : 2 ∣ z ↔ f z = 0 := Ideal.mem_span_singleton.symm.trans
    Ideal.Quotient.eq_zero_iff_mem.symm
  have hi := congrArg f c.inv3
  have e : (3:R ⧸ J) = 1 := by linear_combination h
  rw [map_mul,map_ofNat,e,one_mul,map_one] at hi
  let t := x*(x+1)
  let U := x^n
  let V := Scale.T x 1 (n-1)
  have rel : V*t=U*(1+2*x) := by
    have a : x^(n-1)*x=U := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have b : (x+1)^(n-1)*(x+1)=U := by rw [← pow_succ,Nat.sub_add_cancel (by omega),← hx]
    unfold V Scale.T t
    linear_combination (x+1)*a+x*b
  have eq : f V*f t=f U := by
    have v := congrArg f rel
    simpa only [map_mul,map_add,map_one,map_ofNat,h,zero_mul,add_zero,mul_one] using v
  have qt := (md _).mp ht
  change f (t^2+t+1)=0 at qt
  rw [map_add,map_add,map_pow,map_one] at qt
  have hc : Odd ((n+1).choose 2) := en.symm ▸ choose_odd hw
  have ho : Odd (n+1) := ⟨w,by omega⟩
  have div : 2 ∣ U*(x-x^2)-((n+1:ℕ):R)*U+c.third*((n+1).choose 2:R)*V := by
    apply (md _).mpr
    simp only [map_mul,map_sub,map_pow,map_natCast,odd_cast_one h hc,odd_cast_one h ho,
      map_add,hi,one_mul]
    have q : f x-(f x)^2= -f t := by
      unfold t
      rw [map_mul,map_add,map_one]
      linear_combination f x*h
    rw [q]
    linear_combination (f t+1)*eq - f V*qt + f V*h
  obtain ⟨b,hb⟩ := div
  obtain ⟨r,hr⟩ := c.mod_four x 1 (n+1) (by omega)
  have ht1 : Scale.T x 1 (n+1)=U*(1+2*x) := by
    unfold U;rw [Scale.T,pow_succ,pow_succ,← hx];ring
  have ht0 : Scale.T x 1 n=2*U := by unfold U;rw [Scale.T,← hx,two_mul]
  refine ⟨b+r,?_⟩
  rw [hr,ht1,Nat.add_sub_cancel,ht0,show n+1-2=n-1 by omega,one_pow,one_pow]
  unfold V U at hb
  unfold U
  linear_combination 2*hb

theorem split_shift (c : Scale A) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (hu : 2 ∣ u) (hg : 2 ∣ c.F x 1 n) :
    4 ∣ c.F (x+u) 1 (n+1)-c.F x 1 (n+1) := by
  let g := jet c x (n+1)
  have e := horner0 g u 0 (n+1)
  rw [show g=jet c x (n+1) from rfl,jet_sum c hc,mul_zero,zero_mul,sub_zero,add_zero,lin] at e
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hg
  rw [e,zero_mul,sub_zero,show jet c x (n+1) 0=c.F x 1 (n+1) by simp [jet],
    show jet c x (n+1) (0+1)=((n+1:ℕ):A)*c.F x 1 n by simp [jet],hs,hr]
  refine ⟨(((n+1:ℕ):A)*s+r*lin g (2*r) 0 (n+1) 1)*r,?_⟩
  unfold g
  ring
end OddBernoulli.Quad
