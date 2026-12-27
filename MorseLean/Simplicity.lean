import MorseLean.Partition
noncomputable section
open Polynomial IsLocalRing
namespace OddBernoulli

theorem no_common (n : ℕ) (he : Even (n+2)) (α : ℂ)
    (hf : (B (n+2)).eval α = 0) (hg : (B (n+1)).eval α = 0) : False := by
  obtain ⟨A,hA⟩ := dyadic_exists
  by_cases ha : α ∈ A
  · let x : A := ⟨α, ha⟩
    obtain ⟨s,hc⟩ := model_exists A hA
    have lift (j : ℕ) (h : (B j).eval α = 0) : s.F x 1 j = 0 := by
      apply Subtype.ext
      change A.subtype _ = 0
      rw [s.scale_eval hc _ _ one_ne_zero,map_one,div_one,show A.subtype x = α from rfl,
        h,mul_zero,mul_zero]
    exact s.no_integral_common hA x n he (lift _ hf) (lift _ hg)
  · obtain ⟨a,w,hw,hw'⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+2 ≠ 0)
    have ha' : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      rw [this,pow_zero,one_mul] at hw'
      obtain ⟨k,hk⟩ := he
      obtain ⟨l,hl⟩ := hw
      omega
    have ho : Odd (n+1) := by obtain ⟨k,hk⟩ := he; exact ⟨k-1,by omega⟩
    have h1 := outside_value hA ha a w hw (hw' ▸ hf)
    have h2 := outside_value hA ha 0 (n+1) ho (by simpa using hg)
    rw [pow_zero,pow_one] at h2
    rw [h2] at h1
    have hsmall : A.valuation 2 < 1 := by
      have hv := (A.valuation_lt_one_iff (2:A)).mp ((mem_maximalIdeal _).mpr hA)
      change A.valuation (A.subtype 2) < 1 at hv
      rwa [map_ofNat] at hv
    have hpow : 1 < 2^a := Nat.one_lt_two_pow ha'.ne'
    have hne : A.valuation 2 ≠ 0 := ((_root_.map_ne_zero A.valuation).mpr (by norm_num : (2:ℂ) ≠ 0))
    have ht := pow_lt_one₀ (zero_le' : (0 : A.ValueGroup) ≤ A.valuation 2) hsmall (by omega : 2^a-1 ≠ 0)
    have hh : A.valuation 2 ^ (2^a-1) * A.valuation 2 = 1 * A.valuation 2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega),one_mul,h1]
    exact ht.ne (mul_right_cancel₀ hne hh)

theorem simple_even (N : ℕ) (hn : 2 ≤ N) (he : Even N) (α : ℂ)
    (hf : (B N).eval α = 0) : (B N).derivative.eval α ≠ 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  exact fun h => no_common n he α hf ((critical_iff (n+1) α).mp h)

theorem critical_simple (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) (α : ℂ)
    (h : (B m).derivative.eval α = 0) : (B m).derivative.derivative.eval α ≠ 0 := by
  obtain ⟨k,rfl⟩ := ho
  exact (second_iff (2*k) α).mpr
    (simple_even _ (by omega) ⟨k,by omega⟩ _ ((critical_iff (2*k) α).mp h))

theorem remaining_goal :
    MainGoal ↔ ∀ n : ℕ, 2 ≤ n → Even n →
      Set.InjOn (fun z => (B (n+1)).eval z) {z | (B n).eval z = 0} := by
  rw [reduce_main]
  exact ⟨fun h n hn he => (h n hn he).2,fun h n hn he => ⟨simple_even n hn he,h n hn he⟩⟩
end OddBernoulli
