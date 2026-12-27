import MorseLean.Tower
import MorseLean.LocalMean
noncomputable section
open IsLocalRing Polynomial
namespace OddBernoulli.Tower
variable {A : ValuationSubring ℂ} {k : ℕ} {x y : A}
theorem halve (hx : x ∈ core A k) (h : residue A x = 0) :
    ∃ z ∈ core A k, x = 2*z := by
  let q := 2^(k+1)-1
  have hq : 0 < q := by have := Nat.one_lt_two_pow (by omega : k+1 ≠ 0); unfold q; omega
  have u : IsUnit (x^q-1) := (residue_ne_zero_iff_isUnit _).mp (by simp [h,zero_pow hq.ne'])
  have aux (n : ℕ) : ∃ z ∈ level A k n, x = 2*z := by
    obtain ⟨hm,b,hb,eb⟩ := next.mp (show x ∈ level A k (n+1) from hx (n+1))
    obtain ⟨z,hz⟩ := u.dvd (a:=b)
    refine ⟨z,cancel_unit u n ((level A k n).sub_mem ((level A k n).pow_mem hm _) (level A k n).one_mem)
      (by rw [← hz];exact hb),u.mul_left_cancel ?_⟩
    rw [show 2^(k+1)=q+1 by unfold q;omega,pow_succ,hz] at eb
    linear_combination eb
  obtain ⟨z,_,hz⟩ := aux 0
  refine ⟨z,?_,hz⟩
  intro n
  obtain ⟨t,ht,et⟩ := aux n
  rwa [mul_left_cancel₀ (by norm_num : (2:A) ≠ 0) (hz.symm.trans et)]

theorem sat (_hA : ¬ IsUnit (2:A)) (hx : x ∈ core A k) (hxy : x*y ∈ core A k)
    (e : ℕ) (hd : x ∣ (2:A)^e) : y ∈ core A k := by
  induction e generalizing x with
  | zero =>
    rw [pow_zero] at hd
    exact fun n => cancel_unit (isUnit_of_dvd_one hd) n (hx n) (hxy n)
  | succ e ih =>
    by_cases hu : IsUnit x
    · exact fun n => cancel_unit hu n (hx n) (hxy n)
    have hr : residue A x = 0 := not_ne_iff.mp (fun he => hu ((residue_ne_zero_iff_isUnit _).mp he))
    obtain ⟨z,hz,ez⟩ := halve hx hr
    obtain ⟨t,ht,et⟩ := halve hxy (by rw [map_mul,hr,zero_mul])
    rw [ez,mul_assoc] at et
    rw [← mul_left_cancel₀ (by norm_num : (2:A) ≠ 0) et] at ht
    rw [ez,pow_succ',mul_dvd_mul_iff_left (by norm_num : (2:A) ≠ 0)] at hd
    exact ih hz ht hd

theorem nat_factor (hA : ¬ IsUnit (2:A)) {m : ℕ} (hm : m ≠ 0) :
    ∃ e, (m:A) ∣ (2:A)^e := by
  obtain ⟨e,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hu : IsUnit (w:A) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_natCast,odd_cast_one (red_two hA) hw];exact one_ne_zero)
  obtain ⟨v,hv⟩ := hu.dvd (a:=1)
  refine ⟨e,v,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← hv,mul_one]

theorem alg_factor (hA : ¬ IsUnit (2:A)) (hx : x ≠ 0) (ha : IsAlgebraic ℚ (A.subtype x)) :
    ∃ e, x ∣ (2:A)^e := by
  have hz := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha
  have h : IsAlgebraic ℤ x := by
    obtain ⟨p,hp,he⟩ := hz
    refine ⟨p,hp,?_⟩
    apply Subtype.ext
    change A.subtype.toIntAlgHom (aeval x p) = 0
    rwa [← aeval_algHom_apply]
  obtain ⟨r,hr,hd⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨e,he⟩ := nat_factor hA (Int.natAbs_ne_zero.mpr hr)
  refine ⟨e,dvd_trans ?_ he⟩
  rw [algebraMap_int_eq] at hd
  change x ∣ (r:A) at hd
  rcases Int.natAbs_eq r with h|h
  · rw [h,Int.cast_natCast] at hd;exact hd
  · rw [h,Int.cast_neg,Int.cast_natCast,dvd_neg] at hd;exact hd

theorem rational (hA : ¬ IsUnit (2:A)) (q : ℚ) (he : A.subtype x = (q:ℂ)) :
    x ∈ core A k := by
  obtain ⟨e,hd⟩ := nat_factor hA q.den_ne_zero
  have h : (q.den:A)*x = (q.num:A) := by
    apply Subtype.ext
    change A.subtype ((q.den:A)*x) = A.subtype (q.num:A)
    rw [map_mul,map_natCast,he,map_intCast]
    exact_mod_cast Rat.den_mul_eq_num q
  apply sat hA (natCast_mem (core A k) q.den) _ e hd
  rw [h]
  exact intCast_mem _ _

theorem alg_value {n : ℕ} (hn : 0 < n) (hf : (B n).eval (A.subtype x) = 0)
    (m : ℕ) : IsAlgebraic ℚ (2*(B m).eval (A.subtype x)) := by
  have ha : IsAlgebraic ℚ (A.subtype x) := by
    refine ⟨Polynomial.bernoulli n,?_,?_⟩
    · intro h
      have e := B_degree n
      simp [B,h] at e
      omega
    · rwa [aeval_def,← eval_map]
  have h : ∀ p : ℚ[X], IsAlgebraic ℚ ((p.map (algebraMap ℚ ℂ)).eval (A.subtype x)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add,eval_add]; exact hp.add hq
    | monomial j b =>
      rw [map_monomial,eval_monomial]
      exact (isIntegral_algebraMap.isAlgebraic).mul (ha.pow _)
  have ht : IsAlgebraic ℚ (2:ℂ) := by
    simpa using (isIntegral_algebraMap (A:=ℂ) (x:= (2:ℚ))).isAlgebraic
  exact ht.mul (h _)
end OddBernoulli.Tower
