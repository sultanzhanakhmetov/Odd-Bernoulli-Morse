import MorseLean.ResidueValues
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {A : ValuationSubring ℂ} {a w : ℕ}

def Recovery (A : ValuationSubring ℂ) (n : ℕ) : Prop :=
  ∀ x y : A, (B n).eval (A.subtype x) = 0 → (B n).eval (A.subtype y) = 0 →
    (B (n+1)).eval (A.subtype x) = (B (n+1)).eval (A.subtype y) → residue A x = residue A y

theorem mixed (hA : ¬ IsUnit (2:A)) (ha : 0 < a) (hw : Odd w)
    {α : ℂ} (hx : α ∉ A) (hf : (B (2^a*w)).eval α = 0) (y : A) :
    (B (2^a*w+1)).eval α ≠ (B (2^a*w+1)).eval (A.subtype y) := by
  intro eq
  have h := outside_G hA hw ha hx hf
  rw [eq] at h
  have lt := pow_lt_one₀ (zero_le' (a:=A.valuation 2)) (small_two hA) (odd_pos' hw).ne'
  exact ((mul_le_of_le_one_right zero_le' (Jets.F_le hA y _)).trans_lt lt).ne h

theorem assemble (hA : ¬ IsUnit (2:A)) (ha : 0 < a) (hw : Odd w)
    (recov : Recovery A (2^a*w)) : Morse (B (2^a*w+1)) := by
  have hn : 2 ≤ 2^a*w := (Nat.one_lt_two_pow ha.ne').trans_le (Nat.le_mul_of_pos_right _ (odd_pos' hw))
  refine (morse_iff _).mpr ⟨simple_even _ hn ((even_power ha).mul_right w),?_⟩
  intro α hf β hg eq
  change (B (2^a*w)).eval α = 0 at hf
  change (B (2^a*w)).eval β = 0 at hg
  by_cases hx : α ∈ A
  · by_cases hy : β ∈ A
    · let x : A := ⟨α,hx⟩
      let y : A := ⟨β,hy⟩
      have he := recov x y hf hg eq
      have h : x = y := by
        by_contra hne
        exact Jets.proposition8 hA hw ha x y he hne hf hg eq
      exact congrArg A.subtype h
    exact False.elim (mixed hA ha hw hy hg ⟨α,hx⟩ eq.symm)
  by_cases hy : β ∈ A
  · exact False.elim (mixed hA ha hw hx hf ⟨β,hy⟩ eq)
  exact outside_injOn hA _ hn ((even_power ha).mul_right w) ⟨hf,hx⟩ ⟨hg,hy⟩ eq
end OddBernoulli.Digit
