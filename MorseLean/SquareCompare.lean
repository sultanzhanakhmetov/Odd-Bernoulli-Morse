import MorseLean.CompareMeans
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {R K : Type*} [CommRing R] [Field K] {f : R →+* K} {w k : ℕ}

variable {A : ValuationSubring ℂ}
theorem square_digit {S : Type*} [CommRing S] (d : Data f) (g : S →+* R) (x m : S) (hw : Odd w)
    (hp : ∀ η : K, η^w = 1 → η^(2^(k+1)) = η)
    (hx : x^(2*w)=(x+1)^(2*w)) (hm : 4 ∣ m-x^(2*w)*(1+2*x^2)) :
    IsUnit (g m) ∧ (g m)^(2^(k+1)) = g m*(1+2*(g x)^2) := by
  have e := congrArg (g) hx
  rw [map_pow,map_pow,map_add,map_one] at e
  have u : IsUnit (g x) := by
    apply d.unit
    have h := congrArg f e
    rw [map_pow,map_pow,map_add,map_one] at h
    exact (Jets.nonzero_class (Nat.mul_pos (by decide : 0 < 2) (odd_pos' hw)) h).1
  obtain ⟨r,hr⟩ := hm
  have eq := congrArg (g) hr
  rw [map_sub,map_mul,map_pow,map_add,map_one,map_mul,map_ofNat,map_mul,map_ofNat,map_pow,
    d.four,zero_mul,sub_eq_zero] at eq
  rw [eq]
  have hs := invol d ((g x)^2)
  constructor
  · exact (u.pow _).mul (d.unit (by rw [map_add,map_one,map_mul,map_ofNat,d.two,zero_mul,add_zero]; exact one_ne_zero))
  rw [mul_pow,fixed_center d _ hw hp e,pow_succ' 2 k,pow_mul (1+_),hs,one_pow,mul_one,mul_assoc,← sq,hs,mul_one]

theorem compare_squares (hA : ¬ IsUnit (2:A)) (x y m : A) (hw : Odd w)
    (hx : x^(2*w)=(x+1)^(2*w)) (hy : y^(2*w)=(y+1)^(2*w))
    (hm : 4 ∣ m-x^(2*w)*(1+2*x^2)) (hn : 4 ∣ m-y^(2*w)*(1+2*y^2)) :
    residue A x = residue A y := by
  obtain ⟨k,hp⟩ := period (K:=ResidueField A) hw
  obtain ⟨hu,h1⟩ := square_digit (ringData hA) (proj A) x m hw hp hx hm
  have h2 := (square_digit (ringData hA) (proj A) y m hw hp hy hn).2
  have h := (ringData hA).twice.mp (add_left_cancel (hu.mul_left_cancel (h1.symm.trans h2)))
  rw [map_pow,map_pow,red_proj,red_proj] at h
  exact pow2_inj (red_two hA) _ _ 1 (by simpa only [pow_one] using h)
end OddBernoulli.Digit
