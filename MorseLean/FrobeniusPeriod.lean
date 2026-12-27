import MorseLean.ResidueValues
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {K : Type*} [Field K] {w : ℕ}

theorem period (hw : Odd w) :
    ∃ k : ℕ, ∀ η : K, η^w = 1 → η^(2^(k+1)) = η := by
  let f : ℕ → Fin w := fun i => ⟨2^i % w,Nat.mod_lt _ (odd_pos' hw)⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨r,s,hrs,heq⟩ : ∃ r s, r < s ∧ f r = f s := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he⟩
    exact ⟨j,i,h,he.symm⟩
  refine ⟨s-r-1,fun η hη => ?_⟩
  have cp := hw.coprime_two_left.pow_left r
  have he' : w ∣ 2^(s-r-1+1)-1 := by
    apply cp.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,← pow_add,show r+(s-r-1+1)=s by omega]
    have hmod : 2^r%w = 2^s%w := congrArg Fin.val heq
    exact Nat.dvd_of_mod_eq_zero (by
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) hrs.le
      have hh := Nat.mod_add_div (2^r) w
      have hh' := Nat.mod_add_div (2^s) w
      have hn : 2^s-2^r = w*(2^s/w-2^r/w) := by rw [Nat.mul_sub]; omega
      rw [hn,Nat.mul_mod_right])
  obtain ⟨l,hl⟩ := he'
  have hpos : 0 < 2^(s-r-1+1) := by positivity
  rw [show 2^(s-r-1+1) = w*l+1 by omega,pow_succ,pow_mul,hη,one_pow,one_mul]

theorem fixed (h2 : (2:K)=0) (k : ℕ) (hp : ∀ η : K, η^w = 1 → η^(2^(k+1)) = η)
    {b : K} (hb : b ≠ 0) (he : b^w = (b+1)^w) : b^(2^(k+1)) = b := by
  have eq := hp ((b+1)/b) (by rw [div_pow,← he,div_self (pow_ne_zero _ hb)])
  rw [div_pow,Jets.frob h2] at eq
  have hh := (div_eq_div_iff (pow_ne_zero _ hb) hb).mp eq
  linear_combination -hh
end OddBernoulli.Digit
