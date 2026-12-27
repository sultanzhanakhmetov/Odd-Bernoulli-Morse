import MorseLean.SecondDigit
noncomputable section
namespace OddBernoulli.Digit.Data
variable {R K : Type*} [CommRing R] [Field K] {f : R →+* K} (d : Data f)
include d

theorem move (x : R) (a k : ℕ) (h : f x ^ (2^(k+1)) = f x) :
    let X := x^(2^(a+1))
    let Y := (x+1)^(2^(a+1))
    Y^(2^(k+1)) = X^(2^(k+1))+Y-X := by
  dsimp only
  rw [← pow_mul,← pow_mul,← pow_add,show a+1+(k+1) = a+(k+1)+1 by omega,
    d.shift x (a+(k+1)),d.shift x a]
  have e : 2*x^(2^(a+(k+1))) = 2*x^(2^a) := by
    rw [d.twice,map_pow,map_pow,Nat.add_comm a,pow_add,pow_mul,h]
  rw [e]
  ring

theorem recover {X Y : R} {w q : ℕ} (hw : Odd w) (hq : Even q)
    (hx : f X ≠ 0) (hy : f Y ≠ 0) (hs : f Y = f X+1)
    (hf : f X^q = f X) (hm : Y^q = X^q+Y-X) (he : X^w + Y^w = 0) :
    (-X^w)^q = (-X^w)*(1+2*X) := by
  have hY : f Y^q = f Y := by rw [← map_pow,hm,map_sub,map_add,map_pow,hf]; ring
  have hp : Y^w = -X^w := eq_neg_of_add_eq_zero_right he
  have hcross : Y^q*X = -(X^q*Y) := by
    apply d.uniq hw
    · rw [map_mul,map_pow,hY]; exact mul_ne_zero hy hx
    · rw [map_mul,map_neg,map_mul,map_pow,map_pow,hY,hf,mul_comm]
      apply eq_neg_of_add_eq_zero_left
      rw [← two_mul,d.two,zero_mul]
    rw [mul_pow,hw.neg_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm q w,pow_mul,pow_mul,hp,hq.neg_pow]
    ring
  have hu : IsUnit (X+Y) := d.unit (by
    rw [map_add,hs,← add_assoc,← two_mul,d.two,zero_mul,zero_add]; exact one_ne_zero)
  have hz : 2*(1+X+Y) = 0 := (d.test _).mpr (by
    rw [map_add,map_add,map_one,hs,add_comm 1,← two_mul,d.two,zero_mul])
  have ex : X^q = X*(1+2*Y) := by
    apply hu.mul_left_cancel
    rw [hm] at hcross
    linear_combination hcross - (X*Y)*hz
  have e : 2*(Y+1) = 2*X := by
    rw [d.twice,map_add,map_one,hs,add_assoc,one_add_one_eq_two,d.two,add_zero]
  rw [hq.neg_pow,← pow_mul,Nat.mul_comm w q,pow_mul,ex,mul_pow,d.odd_power Y w hw]
  linear_combination (X^w)*e + (X*X^w)*d.four
end OddBernoulli.Digit.Data
