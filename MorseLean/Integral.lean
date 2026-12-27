import MorseLean.Edge
noncomputable section
open IsLocalRing
namespace OddBernoulli
namespace Scale
variable {R : Type*} [CommRing R] (s : Scale R)

theorem even_image {S : Type*} [CommRing S] (f : R →+* S) (h2 : (2:S) = 0)
    (x : R) (n : ℕ) (hn : 1 ≤ n) (he : Even n) (hf : s.F x 1 n = 0) :
    f x ^ n = (f x + 1)^n := by
  obtain ⟨r,hr⟩ := s.mod_two_even x 1 n hn he
  rw [hr] at hf
  have h := congrArg f hf
  simp only [T, map_add, map_pow, map_mul, map_one, map_ofNat, h2, zero_mul,
    add_zero, map_zero] at h
  have hneg : ∀ u : S, -u = u := by
    intro u
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul, h2, zero_mul]
  exact (eq_neg_of_add_eq_zero_left h).trans (hneg _)

theorem odd_image {S : Type*} [CommRing S] (f : R →+* S) (h2 : (2:S) = 0)
    (x : R) (n : ℕ) (ho : Odd (n+1)) (hf : s.F x 1 (n+1) = 0) :
    f x ^ n * (f x+1) = f x * (f x+1)^n := by
  obtain ⟨r,hr⟩ := s.mod_two_odd x 1 _ ho
  rw [hr] at hf
  have h := congrArg f hf
  simp only [Nat.add_sub_cancel, map_add, map_pow, map_mul, map_one, map_ofNat, h2,
    zero_mul, add_zero, map_zero, one_mul, pow_succ] at h
  linear_combination h - (f x * (f x + 1)^n) * h2

-- This argument also works in the possibly nonreduced ring R/(2).
theorem halve {S : Type*} [CommRing S] {x y : S} (hx : IsUnit x)
    (n k : ℕ) (hk : n+2 = k*2) (he : x^(n+2) = y^(n+2))
    (ho : x^n*y = x*y^n) : x^k = y^k := by
  have hc : x^3 = y^3 := by
    apply (hx.pow (n+2)).mul_left_cancel
    conv_lhs => lhs; rw [he]
    rw [pow_add, pow_add]
    linear_combination -(x^2*y^2) * ho
  apply (hx.pow (n+2)).mul_left_cancel
  conv_rhs => lhs; rw [he]
  rw [← pow_add, ← pow_add, hk, show k*2+k = 3*k by omega, pow_mul, pow_mul,hc]

variable [IsLocalRing R]
theorem integral_units (h : ¬ IsUnit (2:R)) (x : R) (n : ℕ)
    (hn : 1 ≤ n) (he : Even n) (hf : s.F x 1 n = 0) :
    IsUnit x ∧ IsUnit (x+1) := by
  have hi := s.even_image (residue R) (red_two h) x n hn he hf
  have hx : residue R x ≠ 0 := by
    intro e
    rw [e, zero_pow (by omega : n ≠ 0), zero_add, one_pow] at hi
    exact zero_ne_one hi
  refine ⟨(residue_ne_zero_iff_isUnit _).mp hx, (residue_ne_zero_iff_isUnit _).mp ?_⟩
  intro e
  rw [map_add,map_one] at e
  rw [e, zero_pow (by omega : n ≠ 0)] at hi
  exact pow_ne_zero _ hx hi

theorem no_integral_common [IsDomain R] [CharZero R]
    (h : ¬ IsUnit (2:R)) (x : R) (n : ℕ) (he : Even (n+2))
    (hf : s.F x 1 (n+2) = 0) (hg : s.F x 1 (n+1) = 0) : False := by
  obtain ⟨k,hk⟩ : ∃ k, n+2 = k*2 := by obtain ⟨k,e⟩ := he; exact ⟨k,by omega⟩
  have ho : Odd (n+1) := ⟨k-1, by omega⟩
  have hx := (s.integral_units h x _ (by omega) he hf).1
  let I := Ideal.span ({2} : Set R)
  let f := Ideal.Quotient.mk I
  have h2 : (2:R ⧸ I) = 0 := by
    rw [← map_ofNat f 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hh := halve (hx.map f) n k hk (s.even_image f h2 x _ (by omega) he hf)
    (s.odd_image f h2 x n ho hg)
  have hd : 2 ∣ (x+1)^k - x^k := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change f _ = 0
    rw [map_sub,map_pow,map_pow,map_add,map_one,hh,sub_self]
  obtain ⟨r,hr⟩ := hd
  have ht : T x 1 (n+2) = 2*(x^(n+2)+2*r*(x^k+r)) := by
    have e : (x+1)^k = 2*r+x^k := sub_eq_iff_eq_add.mp hr
    rw [T,hk,pow_mul,pow_mul,e]
    ring
  have hc : (n+2).choose 2 = k*(n+1) := by
    rw [Nat.choose_two_right, show n+2-1 = n+1 by omega,hk,
      Nat.mul_right_comm k 2 (n+1), Nat.mul_div_cancel _ (by decide : 0 < 2)]
  obtain ⟨q,hq⟩ := s.mod_four x 1 _ (by omega : 2 ≤ n+2)
  rw [hq, ht, hc, Nat.add_sub_cancel, show n+2-1 = n+1 by omega, one_pow, one_pow,
      mul_one,mul_one, Nat.cast_mul] at hf
  have en : ((n+2:ℕ):R) = (k:R)*2 := by rw [hk,Nat.cast_mul,Nat.cast_ofNat]
  rw [en] at hf
  have hd2 : x^(n+2)+2*r*(x^k+r) - (k:R)*T x 1 (n+1) +
      s.third*((k:R)*(↑(n+1):R))*T x 1 n + 2*q = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
    linear_combination hf
  have hr2 := red_two h
  have h3 : (3 : ResidueField R) = 1 := by linear_combination hr2
  have hi := congrArg (residue R) s.inv3
  rw [map_mul,map_ofNat,h3,one_mul,map_one] at hi
  have hg' := s.odd_image (residue R) hr2 x n ho hg
  have eq : residue R (T x 1 (n+1)) = residue R (T x 1 n) := by
    simp only [T,map_mul,map_add,map_pow,map_one,pow_succ]
    linear_combination hg' + (residue R x * (residue R x + 1)^n - residue R x ^ n) * hr2
  have heq := congrArg (residue R) hd2
  rw [map_add,map_add,map_sub,map_add,map_mul,map_mul,map_ofNat,hr2,zero_mul,zero_mul,
    add_zero,map_mul,eq,map_mul,map_mul,hi,one_mul,map_mul,map_natCast,map_natCast,
    odd_cast_one hr2 ho,mul_one,sub_add_cancel,map_mul,map_ofNat,hr2,zero_mul,add_zero,
    map_zero,map_pow] at heq
  exact pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr hx) heq
end Scale
end OddBernoulli
