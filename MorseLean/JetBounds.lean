import MorseLean.IntegralJets
noncomputable section
open Finset Polynomial
namespace OddBernoulli.Jets
variable {A : ValuationSubring ℂ} {a w j n : ℕ} {z : ℂ}

def T (x z : ℂ) (n j : ℕ) := Cj x n j * z^j

theorem expansion (n : ℕ) (x z : ℂ) :
    ∑ j ∈ range (n+1), T x z n j = 2*(B n).eval (x+z) := by
  let f := (2 * B n).comp (C x + X)
  have hd : f.natDegree < n+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_comp_le.trans
    have h1 : (2 * B n).natDegree ≤ n := by
      apply natDegree_mul_le.trans
      simp [B_degree]
    have h2 : (C x + X).natDegree ≤ 1 := by apply (natDegree_add_le _ _).trans; simp
    simpa using Nat.mul_le_mul h1 h2
  have eq : f.eval z = 2*(B n).eval (x+z) := by simp [f,eval_comp]
  rw [← eq,eval_eq_sum_range' hd]
  apply sum_congr rfl
  intro j hj
  have h := mem_range_succ_iff.mp hj
  have hc : f.coeff j = Cj x n j := by
    simpa only [Cj,f,B,BK,eval_mul,eval_ofNat] using translate_twice x n j h
  rw [hc,T]

theorem jet_le (hA : ¬ IsUnit (2:A)) (x : A) (z : ℂ) (n j : ℕ) :
    A.valuation (T (A.subtype x) z n j) ≤ A.valuation (n.choose j : ℂ)*A.valuation z^j := by
  rw [T,Cj,map_mul,map_mul,map_pow]
  apply mul_le_mul_of_nonneg_right _ zero_le'
  simpa using mul_le_mul_of_nonneg_left (F_le hA x (n-j)) (zero_le' (a := A.valuation (n.choose j : ℂ)))

theorem pair_bound (hA : ¬ IsUnit (2:A)) (hw : Odd w) (x : A) (ha : 0 < a)
    (hj : 2 ≤ j) :
    ∃ i, 1 ≤ i ∧ i ≤ a ∧ 2^i ≤ j ∧
      ∀ n ∈ ({2^a*w,2^a*w+1} : Finset ℕ),
        A.valuation (T (A.subtype x) z n j) ≤ A.valuation 2^(a-i)*A.valuation z^j := by
  by_cases hl : j ≤ 2^a
  · obtain ⟨h1,h2,h3⟩ := paired_index hj hl
    refine ⟨_,h1,h2,h3,?_⟩
    intro n hn
    apply (jet_le hA x z n j).trans
    apply mul_le_mul_of_nonneg_right _ zero_le'
    have hn' := hl.trans (Nat.le_mul_of_pos_right _ (odd_pos' hw))
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl
    · rw [cast_val hA (Nat.choose_pos hn'),choose_v2 a w j hw (by omega) hl,
        padicValNat.mul (by omega : j ≠ 0) (by omega : j-1 ≠ 0)]
      exact pow_le_pow_of_le_one zero_le' (small_two hA).le (by omega)
    · rw [cast_val hA (Nat.choose_pos (by omega)),choose_succ_v2 a w j hw hj hl]
  · refine ⟨a,ha,le_rfl,by omega,?_⟩
    intro n _
    rw [Nat.sub_self,pow_zero]
    exact (jet_le hA x z n j).trans (mul_le_mul_of_nonneg_right (nat_le_one A _) zero_le')

theorem unique_sum {S : Finset ℕ} {f : ℕ → ℂ} {k : ℕ} (hk : k ∈ S)
    (hp : 0 < A.valuation (f k)) (h : ∀ j ∈ S, j ≠ k → A.valuation (f j) < A.valuation (f k)) :
    ∑ j ∈ S, f j ≠ 0 := by
  have hlt : A.valuation (∑ j ∈ S.erase k, f j) < A.valuation (f k) := by
    apply A.valuation.map_sum_lt hp.ne'
    intro j hj
    exact h j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  intro e
  have eq := A.valuation.map_add_eq_of_lt_left hlt
  rw [add_sum_erase _ _ hk,e,map_zero] at eq
  exact hp.ne eq
end OddBernoulli.Jets
