import MorseLean.Value17
import MorseLean.LocalMean
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {R K : Type*} [CommRing R] [Field K] {f : R →+* K} {w k : ℕ}

/-- With equal rather than opposite w-th powers the same argument fixes U. -/
theorem fixed_center (d : Data f) (x : R) (hw : Odd w)
    (hp : ∀ η : K, η^w = 1 → η^(2^(k+1)) = η)
    (he : x^(2*w) = (x+1)^(2*w)) : (x^(2*w))^(2^(k+1)) = x^(2*w) := by
  have hv := congrArg f he
  rw [map_pow,map_pow,map_add,map_one] at hv
  obtain ⟨hb,hc⟩ := Jets.nonzero_class (Nat.mul_pos (by decide : 0 < 2) (odd_pos' hw)) hv
  rw [Nat.mul_comm,pow_mul,pow_mul] at hv
  have hfix := fixed d.two k hp hb (pow2_inj d.two _ _ 1 hv)
  let X := x^2
  let Y := (x+1)^2
  let q := 2^(k+1)
  have hX : f X^q = f X := by unfold X; rw [map_pow,← pow_mul,Nat.mul_comm,pow_mul,hfix]
  have hY : f Y^q = f Y := by
    unfold Y q
    rw [map_pow,map_add,map_one,← pow_mul,Nat.mul_comm,pow_mul,Jets.frob d.two,hfix]
  have hm : Y^q = X^q+Y-X := d.move x 0 k hfix
  rw [pow_mul,pow_mul] at he
  have e : X^w = Y^w := he
  have hcross : Y^q*X = X^q*Y := by
    apply d.uniq hw
    · rw [map_mul,map_pow,hY]
      unfold Y X
      rw [map_pow,map_pow,map_add,map_one]; exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hb)
    · rw [map_mul,map_mul,map_pow f Y q,map_pow f X q,hX,hY,mul_comm]
    rw [mul_pow,mul_pow,← pow_mul Y q w,← pow_mul X q w,Nat.mul_comm q w,pow_mul Y w q,pow_mul X w q,e]
  have hu : IsUnit (Y-X) := d.unit (by
    unfold Y X
    rw [map_sub,map_pow,map_pow,map_add,map_one,show (2:ℕ) = 2^1 by decide,Jets.frob d.two,add_sub_cancel_left]
    exact one_ne_zero)
  have eq : X^q = X := by
    apply hu.mul_left_cancel
    rw [hm] at hcross
    linear_combination -hcross
  rw [pow_mul,← pow_mul,Nat.mul_comm w,pow_mul]
  exact congrArg (fun z => z^w) eq

variable {A : ValuationSubring ℂ}

theorem mean_digit {S : Type*} [CommRing S] (d : Data f) (g : S →+* R) (x m : S) (hw : Odd w)
    (hp : ∀ η : K, η^w = 1 → η^(2^(k+1)) = η)
    (hx : x^(2*w)=(x+1)^(2*w)) (hm : 4 ∣ m-x^(2*w)*(1+2*x)) :
    IsUnit (g m) ∧ (g m)^(2^(k+1)) = g m*(1+2*g x) := by
  have e := congrArg (g) hx
  rw [map_pow,map_pow,map_add,map_one] at e
  have u : IsUnit (g x) := by
    apply d.unit
    have h := congrArg f e
    rw [map_pow,map_pow,map_add,map_one] at h
    exact (Jets.nonzero_class (Nat.mul_pos (by decide : 0 < 2) (odd_pos' hw)) h).1
  obtain ⟨r,hr⟩ := hm
  have eq := congrArg (g) hr
  rw [map_sub,map_mul,map_pow,map_add,map_one,map_mul,map_ofNat,map_mul,map_ofNat,
    d.four,zero_mul,sub_eq_zero] at eq
  rw [eq]
  have hs := invol d (g x)
  constructor
  · exact (u.pow _).mul (d.unit (by rw [map_add,map_one,map_mul,map_ofNat,d.two,zero_mul,add_zero]; exact one_ne_zero))
  rw [mul_pow,fixed_center d _ hw hp e,pow_succ' 2 k,pow_mul (1+_),hs,one_pow,mul_one,mul_assoc,← sq,hs,mul_one]

theorem compare_means (hA : ¬ IsUnit (2:A)) (x y m : A) (hw : Odd w)
    (hx : x^(2*w)=(x+1)^(2*w)) (hy : y^(2*w)=(y+1)^(2*w))
    (hm : 4 ∣ m-x^(2*w)*(1+2*x)) (hn : 4 ∣ m-y^(2*w)*(1+2*y)) :
    residue A x = residue A y := by
  obtain ⟨k,hp⟩ := period (K:=ResidueField A) hw
  obtain ⟨hu,h1⟩ := mean_digit (ringData hA) (proj A) x m hw hp hx hm
  have h2 := (mean_digit (ringData hA) (proj A) y m hw hp hy hn).2
  exact (ringData hA).twice.mp (add_left_cancel (hu.mul_left_cancel (h1.symm.trans h2)))
end OddBernoulli.Digit
