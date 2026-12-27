import MorseLean.MeanJets
noncomputable section
open Finset
namespace OddBernoulli.Digit
variable {R : Type*} [CommRing R] {n : ℕ} {s p : R}

theorem correction (c : Scale R) (x : R) (hn : 2 ≤ n) (he : Even n)
    (hc : Odd ((n+1).choose 2)) (hx : x^n=(x+1)^n)
    (hs : 2 ∣ s-(x*(x+1)+1)) (hp : 2 ∣ p-((x*(x+1))^2+x*(x+1)+1)) :
    4 ∣ jet c x (n+1) 0 + 2*jet c x (n+1) 2*(s^2-p) - x^n*(1+2*x) := by
  let J := Ideal.span ({2} : Set R)
  let f := Ideal.Quotient.mk J
  have h2 : (2:R ⧸ J) = 0 := by
    rw [← map_ofNat f 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have mod2 (z : R) : 2 ∣ z ↔ f z = 0 := Ideal.mem_span_singleton.symm.trans
    Ideal.Quotient.eq_zero_iff_mem.symm
  have h3 : f c.third = 1 := by
    have hi := congrArg f c.inv3
    have e : (3:R ⧸ J) = 1 := by linear_combination h2
    rwa [map_mul,map_ofNat,e,one_mul,map_one] at hi
  have hsp : f (s^2-p) = f (x*(x+1)) := by
    have s' := (mod2 _).mp hs
    have p' := (mod2 _).mp hp
    rw [map_sub,sub_eq_zero] at s' p'
    rw [map_sub,map_pow,s',p',map_add,map_add,map_add,map_pow,map_one]
    ring
  have e : 2 ∣ jet c x (n+1) 2*(s^2-p) + c.third*((n+1).choose 2:R)*Scale.T x 1 (n-1)
      - ((n+1:ℕ):R)*x^n := by
    apply (mod2 _).mpr
    have g := jet_two_mod f h2 c x hn he hc hx
    rw [map_mul,map_add] at g
    rw [map_sub,map_add,map_mul,hsp,g,map_mul,map_mul,h3,map_natCast,odd_cast_one h2 hc,
      map_mul,map_natCast,odd_cast_one h2 (Jets.one_more he)]
    linear_combination (f (Scale.T x 1 (n-1)))*h2
  obtain ⟨b,hb⟩ := e
  obtain ⟨r,hr⟩ := c.mod_four x 1 _ (by omega : 2 ≤ n+1)
  have ht : Scale.T x 1 (n+1) = x^n*(1+2*x) := by
    rw [Scale.T,pow_succ,pow_succ,← hx]; ring
  have ht' : Scale.T x 1 n = 2*x^n := by rw [Scale.T,← hx,two_mul]
  refine ⟨b+r,?_⟩
  rw [jet,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,hr,
    Nat.add_sub_cancel,show n+1-2=n-1 by omega,ht,ht',one_pow,one_pow]
  linear_combination 2*hb
end OddBernoulli.Digit
