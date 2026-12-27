import MorseLean.Values
import MorseLean.Reciprocal
import MorseLean.Translation
noncomputable section
open IsLocalRing Polynomial Finset
namespace OddBernoulli
variable {A : ValuationSubring ℂ} {a w : ℕ} {α β : ℂ}

theorem rel_small (hA : ¬ IsUnit (2:A)) (hw : Odd w)
    (hx : α ∉ A) (hy : β ∉ A) (hf : (B (2^a*w)).eval α = 0)
    (hg : (B (2^a*w)).eval β = 0) : A.valuation (β/α-1) < 1 := by
  obtain ⟨x,hx0,ex,rx⟩ := outside_coord hx
  obtain ⟨y,hy0,ey,ry⟩ := outside_coord hy
  obtain ⟨s,hc⟩ := model_exists A hA
  have lift (z : A) (hz : z ≠ 0) (rz : residue A z = 0) (γ : ℂ)
      (ez : A.subtype z = γ⁻¹) (h : (B (2^a*w)).eval γ = 0) :
      ∃ l u : A, residue A l = 1 ∧ residue A u = 1 ∧ 2*l+z^(2^a)*u = 0 := by
    obtain ⟨l,u,hl,hu,eq⟩ := two_units hA s z rz a w hw
    refine ⟨l,u,hl,hu,?_⟩
    rw [← eq]
    apply Subtype.ext
    change A.subtype _ = 0
    rw [s.scale_eval hc _ _ hz,map_one,ez,one_div,inv_inv,h,mul_zero,mul_zero]
  obtain ⟨l,u,hl,hu,h⟩ := lift x hx0 rx α ex hf
  obtain ⟨m,v,hm,hv,g⟩ := lift y hy0 ry β ey hg
  have he := (pow_left_inj₀ zero_le' zero_le' (by positivity : (2:ℕ)^a ≠ 0)).mp
    ((outside_value hA hx a w hw hf).trans (outside_value hA hy a w hw hg).symm)
  have hb : β ≠ 0 := fun e => hy (e ▸ A.zero_mem)
  have hd : A.valuation (β/α) = 1 := by
    rw [show β/α = α⁻¹/β⁻¹ by simp [div_eq_mul_inv,mul_comm],map_div₀,he,
      div_self (by exact (map_ne_zero A.valuation).mpr (inv_ne_zero hb))]
  let d : A := ⟨β/α,(A.valuation_le_one_iff _).mp hd.le⟩
  have xy : x = d*y := by
    apply Subtype.ext
    change A.subtype x = A.subtype (d*y)
    rw [ex,map_mul,ey,show A.subtype d = β/α from rfl]
    field_simp
  rw [xy,mul_pow] at h
  have e : d^(2^a)*u*m = v*l := by
    apply mul_left_cancel₀ (pow_ne_zero (2^a) hy0)
    linear_combination m*h - l*g
  have re := congrArg (residue A) e
  simp only [map_mul,map_pow,hl,hu,hm,hv,mul_one] at re
  have rd := pow2_inj (red_two hA) (residue A d) 1 a (by rwa [one_pow])
  have eq := (A.valuation_lt_one_iff (d-1)).mp ((residue_eq_zero_iff _).mp (by simp [rd]))
  change A.valuation (A.subtype (d-1)) < 1 at eq
  rw [map_sub,map_one] at eq
  exact eq

def term (n : ℕ) (y u : ℂ) (j : ℕ) := (n.choose j : ℂ) * P (n-j) y * u^j

theorem taylor_sum (n : ℕ) (hx : α ≠ 0) (β : ℂ) :
    ∑ j ∈ range (n+1), term n α⁻¹ (β/α-1) j = α⁻¹^n * (2*(B n).eval β) := by
  let f := (2 * B n).comp (C α + X)
  have hd : f.natDegree < n+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_comp_le.trans
    have h1 : (2 * B n).natDegree ≤ n := by
      apply natDegree_mul_le.trans
      simp [B_degree]
    have h2 : (C α + X).natDegree ≤ 1 := by apply (natDegree_add_le _ _).trans; simp
    simpa using Nat.mul_le_mul h1 h2
  have eq : f.eval (α*(β/α-1)) = 2*(B n).eval β := by
    rw [show α*(β/α-1) = β-α by field_simp]
    simp [f,eval_comp,add_sub_cancel]
  rw [← eq,eval_eq_sum_range' hd,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := mem_range_succ_iff.mp hj
  have hc : f.coeff j = (n.choose j : ℂ)*(2*(B (n-j)).eval α) := by
    simpa only [f,B,BK,eval_mul,eval_ofNat] using translate_twice α n j h
  have ee : α⁻¹^n * α^j = α⁻¹^(n-j) := by
    conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel h]
    rw [pow_add,mul_assoc,← mul_pow,inv_mul_cancel₀ hx,one_pow,mul_one]
  rw [hc,term,P,inv_inv,mul_pow,← ee]
  ring
end OddBernoulli
