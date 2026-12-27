import MorseLean.PairCore
import MorseLean.CompareMeans
noncomputable section
open IsLocalRing
namespace OddBernoulli.Quad
open Digit
variable {A : ValuationSubring ℂ} {w n : ℕ}

private theorem calcB {R : Type*} [CommRing R] (h : (2:R)=0) (r X Y : R)
    (e : X*r^2=Y*(r+1)^2) :
    X*r^2-(X*r+Y*(r+1))+(X+Y)=((r*(r+1))^2+r*(r+1)+1)*(X+Y) := by
  linear_combination -((r+1)^2)*e - (r*X+(r^4+3*r^3+4*r^2+3*r+1)*Y)*h

private theorem calcD {R : Type*} [CommRing R] (h : (2:R)=0) (r X Y : R)
    (e : X*r^2=Y*(r+1)^2) :
    X*r+r*Y+X=(r*(r+1)+1)*(X+Y) := by
  linear_combination -e - (Y*(r^2+r+1))*h

set_option maxHeartbeats 1000000 in
theorem digits (hA : ¬ IsUnit (2:A)) (c : Scale A) (x : A)
    (hw : Odd w) (hn : 4 ≤ n) (en : n = 2*w) (hx : x^n=(x+1)^n) :
    let f := residue A
    let g := jet c x n
    let t := x*(x+1)
    f (g 2) ≠ 0 ∧ f (g 3) = 0 ∧
    (∀ b : A, g 0=2*b → f b=f (t^2+t+1)*f (g 2)) ∧
    (∀ b : A, g 1=2*b → f b=f (t+1)*f (g 2)) := by
  let f := residue A
  have h := red_two hA
  have ho : Odd (n-1) := ⟨w-1,by omega⟩
  have hc : Odd (n.choose 2) := by
    rw [Nat.choose_two_right,show n*(n-1)=w*(n-1)*2 by rw [en];ring,
      Nat.mul_div_cancel _ (by decide : 0<2)]
    exact hw.mul ho
  have e := congrArg f hx
  rw [map_pow,map_pow,map_add,map_one] at e
  have e2 := (Jets.mod_ratio (i:=1) h (f x) e (by simp;omega)).1
  obtain ⟨l,hl⟩ := c.mod_two_even x 1 (n-2) (by omega) ⟨w-1,by omega⟩
  have h2 : f (jet c x n 2) = f x^(n-2)+(f x+1)^(n-2) := by
    rw [jet,hl,Scale.T]
    simp only [map_mul,map_natCast,odd_cast_one h hc,map_add,map_pow,map_one,map_ofNat,h,
      zero_mul,add_zero,one_mul]
  have cn : (n:A)=2*(w:A) := by rw [en,Nat.cast_mul,Nat.cast_ofNat]
  have h3 : (3:ResidueField A)=1 := by linear_combination h
  have z : (n:ResidueField A)=0 := by rw [en,Nat.cast_mul,Nat.cast_ofNat,h,zero_mul]
  dsimp only
  change f _ ≠ 0 ∧ f _ = 0 ∧ _
  refine ⟨by rw [h2];simpa only [pow_one] using e2,?_,?_⟩
  · have hh := congrArg (fun j : ℕ => (j:ResidueField A)) (Nat.succ_mul_choose_eq (n-1) 2)
    simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n),show 2+1=3 from rfl,
      Nat.cast_mul,Nat.cast_ofNat,z,zero_mul,h3,mul_one] at hh
    rw [jet,map_mul,map_natCast,← hh,zero_mul]
  rw [show n=n-2+2 by omega,pow_add,pow_add] at e
  constructor
  · intro b eb
    obtain ⟨r,hr⟩ := c.mod_four x 1 n (by omega)
    have ht : Scale.T x 1 n = 2*x^n := by rw [Scale.T,← hx,two_mul]
    simp only [jet,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at eb
    have eq : b=x^n-(w:A)*Scale.T x 1 (n-1)+c.third*(n.choose 2:A)*Scale.T x 1 (n-2)+2*r := by
      apply mul_left_cancel₀ (by norm_num : (2:A)≠0)
      rw [← eb,hr,ht,cn];ring
    have hi := congrArg f c.inv3
    rw [map_mul,map_ofNat,h3,one_mul,map_one] at hi
    change f b = f _ * f _
    rw [eq,h2,Scale.T,Scale.T]
    simp only [map_mul,map_natCast,odd_cast_one h hc,odd_cast_one h hw,map_add,map_sub,map_pow,
      map_one,map_ofNat,h,hi,zero_mul,add_zero,one_mul]
    rw [show n-1=n-2+1 by omega,pow_succ,pow_succ]
    conv_lhs => lhs; lhs; rw [show n=n-2+2 by omega,pow_add]
    exact calcB h _ _ _ e
  · intro b eb
    obtain ⟨r,hr⟩ := c.mod_two_odd x 1 (n-1) ho
    have eq : b=(w:A)*c.F x 1 (n-1) := by
      apply mul_left_cancel₀ (by norm_num : (2:A)≠0)
      rw [← eb,jet,Nat.choose_one_right,cn,mul_assoc]
    change f b = f _ * f _
    rw [eq,h2,hr,show n-1-1=n-2 by omega]
    simp only [map_mul,map_natCast,odd_cast_one h hw,map_add,map_pow,map_one,map_ofNat,h,
      zero_mul,add_zero,one_mul]
    rw [show n-1=n-2+1 by omega,pow_succ]
    exact calcD h _ _ _ e
end OddBernoulli.Quad
