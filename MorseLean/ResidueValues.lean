import MorseLean.FarPair
noncomputable section
open IsLocalRing
namespace OddBernoulli.Jets
variable {A : ValuationSubring ℂ} {n a w i : ℕ}

/-- The quotient in Lemma 7, formed before reducing modulo the maximal ideal. -/
theorem lemma7_residue (hA : ¬ IsUnit (2:A)) (x : A) (hx : Class x (2^a*w))
    (hw : Odd w) (hi : 1 ≤ i) (hl : i ≤ a) :
    ∃ q : A, A.subtype q = Cj (A.subtype x) (2^a*w+1) (2^i) / Cj (A.subtype x) (2^a*w) (2^i) ∧
      residue A q = residue A x + (residue A x + 1)^(2^i) := by
  let g := Cj (A.subtype x) (2^a*w+1) (2^i)
  let h := Cj (A.subtype x) (2^a*w) (2^i)
  let r := x+(x+1)^(2^i)
  obtain ⟨he,hr⟩ := lemma7 hA x hx hw hi hl
  have hp : 0 < A.valuation h := he.symm ▸ pow_pos (two_pos' A) (a-i)
  have hn : h ≠ 0 := (map_ne_zero A.valuation).mp hp.ne'
  have lt : A.valuation (g/h - A.subtype r) < 1 := by
    rw [div_sub' hn,mul_comm h (A.subtype r),map_div₀,div_lt_iff₀ hp,one_mul]
    have er : A.subtype r = R (A.subtype x) (2^i) := by simp [R,r]
    rw [er]
    exact hr.trans_eq he.symm
  let e : A := ⟨g/h - A.subtype r,(A.valuation_le_one_iff _).mp lt.le⟩
  have h0 : residue A e = 0 := (residue_eq_zero_iff _).mpr ((A.valuation_lt_one_iff e).mpr lt)
  exact ⟨e+r,by rw [map_add,show A.subtype e = g/h-A.subtype r from rfl,sub_add_cancel],
    by simp [h0,r]⟩

/-- Formula (16), valid even for the quadratic classes. -/
theorem value16 (hA : ¬ IsUnit (2:A)) (hn : 0 < n) (he : Even n)
    (x : A) (hf : (B n).eval (A.subtype x) = 0) :
    ∃ v : A, A.subtype v = 2*(B (n+1)).eval (A.subtype x) ∧
      residue A v = (residue A x)^n := by
  obtain ⟨s,hc⟩ := model_exists A hA
  refine ⟨s.F x 1 (n+1),liftF s hc x _,?_⟩
  obtain ⟨q,hq⟩ := s.mod_two_odd x 1 _ (one_more he)
  have h := root_class hA x hn he hf
  unfold Class at h
  rw [hq]
  simp only [Nat.add_sub_cancel,map_add,map_pow,map_one,map_mul,map_ofNat,
    red_two hA,zero_mul,add_zero,one_mul,pow_succ (residue A x) n,← h]
  linear_combination ((residue A x)^n * residue A x)*(red_two hA)

/-- Distinct residue powers suffice. This does not assert injectivity of the power map. -/
theorem different_powers (hA : ¬ IsUnit (2:A)) (hn : 0 < n) (he : Even n)
    (x y : A) (hf : (B n).eval (A.subtype x) = 0) (hg : (B n).eval (A.subtype y) = 0)
    (hne : (residue A x)^n ≠ (residue A y)^n) :
    (B (n+1)).eval (A.subtype x) ≠ (B (n+1)).eval (A.subtype y) := by
  intro e
  obtain ⟨v,hv,rv⟩ := value16 hA hn he x hf
  obtain ⟨u,hu,ru⟩ := value16 hA hn he y hg
  have eq : v = u := by
    apply Subtype.ext
    change A.subtype v = A.subtype u
    rw [hv,hu,e]
  exact hne (rv.symm.trans ((congrArg (residue A) eq).trans ru))
end OddBernoulli.Jets
