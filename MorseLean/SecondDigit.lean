import MorseLean.ResidueValues
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {A : ValuationSubring ℂ}
def I (A : ValuationSubring ℂ) : Ideal A :=
  Ideal.span ({2} : Set A) * maximalIdeal A
abbrev D (A : ValuationSubring ℂ) := A ⧸ I A
abbrev proj (A : ValuationSubring ℂ) := Ideal.Quotient.mk (I A)
def red (A : ValuationSubring ℂ) : D A →+* ResidueField A :=
  Ideal.Quotient.lift _ (residue A) (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    rw [map_mul,(residue_eq_zero_iff _).mpr hz,mul_zero])

@[simp] theorem red_proj (x : A) : red A (proj A x) = residue A x := rfl

theorem detect (x : D A) : 2*x = 0 ↔ red A x = 0 := by
  obtain ⟨z,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=I A)) x
  change 2*proj A z = 0 ↔ red A (proj A z) = 0
  rw [red_proj,← map_ofNat (proj A) 2,← map_mul,Ideal.Quotient.eq_zero_iff_mem,
    residue_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := Ideal.mem_span_singleton_mul.mp h
    rwa [← mul_left_cancel₀ (by norm_num : (2:A) ≠ 0) he]
  exact fun h => Ideal.mem_span_singleton_mul.mpr ⟨z,h,rfl⟩

theorem unitD {x : D A} (h : red A x ≠ 0) : IsUnit x := by
  obtain ⟨z,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=I A)) x
  exact ((residue_ne_zero_iff_isUnit z).mp h).map (proj A)

variable {R K : Type*} [CommRing R] [Field K]
structure Data (f : R →+* K) : Prop where
  two : (2:K) = 0
  test : ∀ x : R, 2*x = 0 ↔ f x = 0
  unit : ∀ {x : R}, f x ≠ 0 → IsUnit x

theorem ringData (hA : ¬ IsUnit (2:A)) : Data (red A) :=
  ⟨red_two hA,detect,fun h => unitD h⟩

namespace Data
variable {f : R →+* K} (d : Data f)
include d

theorem four : (4:R) = 0 := by
  have h := (d.test 2).mpr (by rw [map_ofNat,d.two])
  norm_num at h
  exact h

theorem twice {x y : R} : 2*x = 2*y ↔ f x = f y := by
  rw [← sub_eq_zero,← mul_sub,d.test,map_sub,sub_eq_zero]

theorem uniq {x y : R} {w : ℕ} (hw : Odd w) (hn : f x ≠ 0)
    (he : f x = f y) (hp : x^w = y^w) : x = y := by
  have aux (n : ℕ) : ∃ u : R, x^(n+1)-y^(n+1) = u*(x-y) ∧
      f u = ((n+1:ℕ):K)*f x^n := by
    induction n with
    | zero => exact ⟨1,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu,h⟩ := ih
      refine ⟨x^(n+1)+y*u,?_,?_⟩
      · rw [pow_succ x (n+1),pow_succ y (n+1)]
        linear_combination y*hu
      rw [map_add,map_pow,map_mul,h,← he,pow_succ]
      push_cast
      ring
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (odd_pos' hw).ne'
  obtain ⟨u,hu,h⟩ := aux n
  have hunit : IsUnit u := d.unit (by rw [h,odd_cast_one d.two hw,one_mul]; exact pow_ne_zero _ hn)
  apply sub_eq_zero.mp
  apply hunit.mul_left_cancel
  rw [← hu,hp,sub_self,mul_zero]

theorem shift (x : R) (i : ℕ) :
    (x+1)^(2^(i+1)) = x^(2^(i+1))+1+2*x^(2^i) := by
  induction i with
  | zero => norm_num; ring
  | succ i ih =>
    rw [pow_succ 2 (i+1),pow_mul,pow_mul,ih]
    linear_combination (x^(2^i)*(x^(2^(i+1))+1+x^(2^i)))*d.four

theorem odd_power (x : R) (w : ℕ) (hw : Odd w) : (1+2*x)^w = 1+2*x := by
  have h : (1+2*x)^2 = 1 := by linear_combination (x+x^2)*d.four
  obtain ⟨k,rfl⟩ := hw
  rw [pow_succ,pow_mul,h,one_pow,one_mul]
end Data
end OddBernoulli.Digit
