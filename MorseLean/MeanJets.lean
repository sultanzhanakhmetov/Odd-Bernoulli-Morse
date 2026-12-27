import MorseLean.QuadraticTrace
noncomputable section
open Finset
namespace OddBernoulli.Digit
variable {A : ValuationSubring ℂ} {R : Type*} [CommRing R] {n : ℕ}
def jet (c : Scale R) (x : R) (n j : ℕ) := (n.choose j:R)*c.F x 1 (n-j)

theorem jet_sum (c : Scale A) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (x z : A) (n : ℕ) :
    ∑ j ∈ range (n+1), jet c x n j*z^j = c.F (x+z) 1 n := by
  apply Subtype.ext
  change A.subtype _ = A.subtype _
  rw [map_sum, Jets.liftF c hc,map_add,← Jets.expansion]
  apply sum_congr rfl
  intro j _
  rw [jet,map_mul,map_mul,map_pow,map_natCast,Jets.liftF c hc,Jets.T,Jets.Cj]

theorem third_jet (c : Scale R) (x : R) (hn : 2 ≤ n) :
    3*jet c x (n+1) 3 = ((n+1:ℕ):R)*jet c x n 2 := by
  have h := congrArg (fun j : ℕ => (j:R)) (Nat.succ_mul_choose_eq n 2)
  simp only [Nat.cast_mul, Nat.succ_eq_add_one,show 2+1=3 from rfl,Nat.cast_ofNat] at h
  rw [jet,jet,show n+1-3=n-2 by omega,← mul_assoc,← mul_assoc,mul_comm (3:R),← h]

theorem choose_odd {w : ℕ} (hw : Odd w) :
    Odd ((2*w+1).choose 2) := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,show (2*w+1)*(2*w) = ((2*w+1)*w)*2 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact Odd.mul ⟨w,rfl⟩ hw

theorem jet_two_mod {S : Type*} [CommRing S] (f : R →+* S) (h : (2:S)=0)
    (c : Scale R) (x : R) (hn : 2 ≤ n) (he : Even n) (hc : Odd ((n+1).choose 2))
    (hx : x^n=(x+1)^n) :
    f (jet c x (n+1) 2 * (x*(x+1))) = f (x^n + Scale.T x 1 (n-1)) := by
  have ho : Odd (n+1-2) := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k-1,by omega⟩
  obtain ⟨r,hr⟩ := c.mod_two_odd x 1 _ ho
  have e := congrArg f hx
  rw [map_pow,map_pow,map_add,map_one] at e
  rw [jet,hr,show n+1-2 = n-1 by omega,show n-1-1 = n-2 by omega,Scale.T]
  simp only [map_mul,map_one,map_pow,map_add,map_natCast,map_ofNat,h,zero_mul,add_zero,
    one_mul,odd_cast_one h hc]
  rw [show n-1=n-2+1 by omega,pow_succ,pow_succ]
  rw [show n=n-2+2 by omega,pow_add,pow_add] at e
  conv_rhs => lhs; rhs; rw [show n=n-2+2 by omega]
  rw [pow_add (f x) (n-2) 2]
  linear_combination (f x+1)*e + ((f x+1)^(n-2)*f x*(f x+1)^2)*h
end OddBernoulli.Digit
