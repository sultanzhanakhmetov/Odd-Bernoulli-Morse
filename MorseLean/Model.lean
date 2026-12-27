import MorseLean.Congruences
noncomputable section
open Polynomial Finset IsLocalRing
namespace OddBernoulli
namespace Scale
variable {R S : Type*} [CommRing R] [CommRing S] (s : Scale R)
def map (f : R →+* S) : Scale S where
  c j := f (s.c j)
  third := f s.third
  c0 := by rw [s.c0,map_one]
  c1 := by rw [s.c1,map_neg,map_one]
  c2 := by rw [s.c2,map_mul,map_ofNat]
  inv3 := by rw [← map_ofNat f 3, ← map_mul, s.inv3, map_one]
  tail j hj := by simpa only [map_ofNat] using map_dvd f (s.tail j hj)

def poly := (s.map C).F X 1

theorem poly_four (n : ℕ) (hn : 2 ≤ n) :
    ∃ Q : R[X], s.poly n = T X 1 n - (n:R[X])*T X 1 (n-1) +
      C (2*s.third)*(n.choose 2 : R[X])*T X 1 (n-2) + 4*Q := by
  simpa only [poly, map, one_pow, mul_one, map_mul, map_ofNat] using
    (s.map C).mod_four X 1 n hn

theorem poly_even (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    ∃ Q : R[X], s.poly n = X^n + (X+1)^n + 2*Q := by
  simpa only [poly, T, mul_one] using (s.map C).mod_two_even X 1 n hn he

theorem poly_odd (n : ℕ) (ho : Odd n) :
    ∃ Q : R[X], s.poly n = X^n + X*(X+1)^(n-1) + X^(n-1) + 2*Q := by
  simpa only [poly, mul_one, one_mul] using (s.map C).mod_two_odd X 1 n ho

end Scale
variable (A : ValuationSubring ℂ) (hA : ¬ IsUnit (2 : A))
include hA in
theorem model_exists : ∃ s : Scale A, ∀ j, A.subtype (s.c j) = (d j : ℂ) := by
  choose b hb using lift_B A hA
  let c : ℕ → A := fun j => if j = 0 then 1 else 2^(j-1)*b j
  have hc (j : ℕ) : A.subtype (c j) = (d j : ℂ) := by
    cases j with
    | zero => simp [c,d]
    | succ j =>
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul, map_pow,
        map_ofNat, hb]
      simp [d, pow_succ, mul_assoc]
  have inj : Function.Injective A.subtype := fun _ _ h => Subtype.ext h
  have h2 : A.subtype (b 2) = 1/3 := by
    rw [hb, bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    norm_num
  refine ⟨⟨c,b 2,by simp [c],?_,?_,?_,?_⟩, hc⟩
  · apply inj
    rw [hc,map_neg,map_one]
    norm_num [d,bernoulli_one]
  · simp [c]
  · apply inj
    rw [map_mul,map_ofNat,h2,map_one]
    norm_num
  · intro j hj
    by_cases e : j = 3
    · subst j
      have h3 : c 3 = 0 := by
        apply inj
        rw [hc, map_zero, d, bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1),
          bernoulli'_odd_eq_zero (by exact ⟨1,rfl⟩) (by decide)]
        simp
      rw [h3]
      exact dvd_zero _
    · simp only [c, if_neg (show j ≠ 0 by omega)]
      refine dvd_mul_of_dvd_left ?_ _
      rw [show (4:A) = 2^2 by ring]
      exact pow_dvd_pow _ (by omega)

namespace Scale
variable {A : ValuationSubring ℂ} (s : Scale A)
theorem poly_map (hc : ∀ j, A.subtype (s.c j) = (d j : ℂ)) (n : ℕ) :
    (s.poly n).map A.subtype = 2 * B n := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) (expand n)
  rw [Polynomial.map_mul,Polynomial.map_ofNat] at h
  unfold B
  rw [h]
  simp only [poly, map, F, term, T, one_pow, mul_one, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_natCast, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, hc, map_mul, map_natCast,
    eq_ratCast]

theorem scale_eval (hc : ∀ j, A.subtype (s.c j) = (d j : ℂ)) (x z : A)
    (hz : z ≠ 0) (n : ℕ) :
    A.subtype (s.F x z n) =
      A.subtype z ^ n * (2 * (B n).eval (A.subtype x / A.subtype z)) := by
  have h : A.subtype z ≠ 0 := fun e => hz (Subtype.ext e)
  have ev (t : ℂ) : (2 * B n).eval t = 2 * (B n).eval t := by rw [eval_mul,eval_ofNat]
  rw [← ev, ← s.poly_map hc]
  simp only [poly, map, F, term, T, one_pow, mul_one, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_natCast, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eval_finset_sum, eval_mul,
    eval_C, eval_X, eval_pow, eval_natCast, eval_add, eval_one, map_sum, map_mul, map_add,
    map_pow, map_natCast, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [show A.subtype x / A.subtype z + 1 = (A.subtype x + A.subtype z) / A.subtype z by field_simp,
    div_pow,div_pow, ← add_div]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel (mem_range_succ_iff.mp hj),pow_add]
  field_simp
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ h)]

end Scale
end OddBernoulli
