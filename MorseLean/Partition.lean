import MorseLean.Integral
noncomputable section
open IsLocalRing Polynomial
namespace OddBernoulli

variable {A : ValuationSubring ℂ} {α : ℂ}

theorem outside_coord (ha : α ∉ A) :
    ∃ z : A, z ≠ 0 ∧ A.subtype z = α⁻¹ ∧ residue A z = 0 := by
  have hn : α ≠ 0 := fun h => ha (h ▸ A.zero_mem)
  let z : A := ⟨α⁻¹, (A.mem_or_inv_mem _).resolve_left ha⟩
  have hz : z ≠ 0 := fun e => inv_ne_zero hn (congrArg A.subtype e)
  refine ⟨z,hz,rfl,not_ne_iff.mp ?_⟩
  intro h
  obtain ⟨u,hu⟩ := ((residue_ne_zero_iff_isUnit _).mp h).dvd (a := 1)
  have e := congrArg A.subtype hu
  rw [map_one,map_mul] at e
  change 1 = α⁻¹ * A.subtype u at e
  have he : α = A.subtype u := by
    calc
      α = α * 1 := (mul_one _).symm
      _ = _ := by rw [e, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact ha (he.symm ▸ u.property)

theorem outside_value (hA : ¬ IsUnit (2:A)) (ha : α ∉ A)
    (a w : ℕ) (hw : Odd w) (hf : (B (2^a*w)).eval α = 0) :
    A.valuation (α⁻¹) ^ (2^a) = A.valuation 2 := by
  obtain ⟨z,hz,he,hr⟩ := outside_coord ha
  obtain ⟨s,hc⟩ := model_exists A hA
  have h0 : s.F 1 z (2^a*w) = 0 := by
    apply Subtype.ext
    change A.subtype _ = 0
    rw [s.scale_eval hc _ _ hz,map_one,he,one_div,inv_inv,hf,mul_zero,mul_zero]
  obtain ⟨u,hu⟩ := s.inverse_edge hA z hr a w hw h0
  rw [← he, ← map_pow]
  symm
  apply (A.valuation_eq_iff _ _).mpr
  refine ⟨u,?_⟩
  have eq := congrArg A.subtype hu
  rw [map_mul, map_ofNat] at eq
  rw [mul_comm]
  exact eq

theorem pow2_inj {S : Type*} [Field S] (h : (2:S) = 0)
    (x y : S) (a : ℕ) (he : x^(2^a) = y^(2^a)) : x = y := by
  induction a with
  | zero => simpa using he
  | succ a ih =>
    rw [pow_succ,pow_mul,pow_mul] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact ih e
    · have hn : -(y^(2^a)) = y^(2^a) := by
        apply neg_eq_of_add_eq_zero_left
        rw [← two_mul,h,zero_mul]
      exact ih (e.trans hn)

theorem integral_class (hA : ¬ IsUnit (2:A)) (x : A)
    (a w : ℕ) (hw : Odd w) (ha : 0 < a) (hf : (B (2^a*w)).eval (A.subtype x) = 0) :
    A.valuation (A.subtype x) = 1 ∧
    ∃ η : ResidueField A, η^w = 1 ∧ η ≠ 1 ∧ residue A x = 1/(η-1) := by
  obtain ⟨s,hc⟩ := model_exists A hA
  have h0 : s.F x 1 (2^a*w) = 0 := by
    apply Subtype.ext
    change A.subtype _ = 0
    rw [s.scale_eval hc _ _ one_ne_zero,map_one,div_one,hf,mul_zero,mul_zero]
  have hn : 1 ≤ 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide))
    (by obtain ⟨k,hk⟩ := hw; omega)
  have he : Even (2^a*w) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2^k*w, by rw [pow_succ',mul_assoc,two_mul]⟩
  have hx := (s.integral_units hA x _ hn he h0).1
  have h := s.even_image (residue A) (red_two hA) x _ hn he h0
  rw [Nat.mul_comm,pow_mul,pow_mul] at h
  have e := pow2_inj (red_two hA) _ _ a h
  have hnz := (residue_ne_zero_iff_isUnit x).mpr hx
  refine ⟨(A.valuation_eq_one_iff _).mp hx,(residue A x + 1)/residue A x,?_,?_,?_⟩
  · rw [div_pow,← e,div_self (pow_ne_zero _ hnz)]
  · intro heq
    have := (div_eq_one_iff_eq hnz).mp heq
    exact one_ne_zero (add_eq_left.mp this)
  · rw [div_sub_one hnz,add_sub_cancel_left,one_div,one_div,inv_inv]

theorem partition (hA : ¬ IsUnit (2:A)) (a w : ℕ) (hw : Odd w) (ha : 0 < a)
    (hf : (B (2^a*w)).eval α = 0) :
    (1 < A.valuation α ∧ A.valuation (α⁻¹) ^ (2^a) = A.valuation 2) ∨
    (A.valuation α = 1 ∧ ∃ (x : A) (η : ResidueField A),
      A.subtype x = α ∧ η^w = 1 ∧ η ≠ 1 ∧ residue A x = 1/(η-1)) := by
  by_cases h : α ∈ A
  · obtain ⟨hv,η,he⟩ := integral_class hA ⟨α,h⟩ a w hw ha hf
    exact Or.inr ⟨hv,⟨α,h⟩,η,rfl,he⟩
  · exact Or.inl ⟨lt_of_not_ge (fun e => h ((A.valuation_le_one_iff _).mp e)),
      outside_value hA h a w hw hf⟩
end OddBernoulli
