import MorseLean.SecondDigit
noncomputable section
namespace OddBernoulli.Digit
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem truncate (s : Scale R) (f : R →+* S) (h4 : (4:S) = 0)
    (x : R) (hn : 2 ≤ n) (he : 2 ∣ n.choose 2) :
    f (s.F x 1 n) = f x^n + (f x+1)^n - (n:S)*(f (Scale.T x 1 (n-1))) := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨q,hq⟩ := s.mod_four x 1 n hn
  rw [hq,hk]
  simp only [Scale.T,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_natCast,Nat.cast_mul,
    Nat.cast_ofNat,h4,zero_mul,add_zero,mul_one,one_pow]
  linear_combination (f s.third*(k:S)*(f x^(n-2)+(f x+1)^(n-2)))*h4

theorem modfour (s : Scale R) (f : R →+* S) (h4 : (4:S) = 0) (x : R)
    (hn : 2 ≤ n) (hd : 4 ∣ n) (hf : s.F x 1 n = 0) :
    f x^n + (f x+1)^n = 0 ∧ f (s.F x 1 (n+1)) = -(f x)^n := by
  obtain ⟨k,hk⟩ := hd
  have he : 2 ∣ n.choose 2 := by
    rw [Nat.choose_two_right,show n*(n-1) = 2*(k*(n-1))*2 by rw [hk]; ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have he' : 2 ∣ (n+1).choose 2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,show (n+1)*n = 2*(k*(n+1))*2 by rw [hk]; ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have hc : (n:S) = 0 := by rw [hk,Nat.cast_mul,Nat.cast_ofNat,h4,zero_mul]
  have h := truncate s f h4 x hn he
  rw [hf,map_zero,hc,zero_mul,sub_zero] at h
  refine ⟨h.symm,?_⟩
  rw [truncate s f h4 x (by omega : 2 ≤ n+1) he',Nat.add_sub_cancel,Scale.T,
    map_add,map_pow,map_pow,map_add,map_one,← h,mul_zero,sub_zero,pow_succ,pow_succ]
  linear_combination -(f x+1)*h
end OddBernoulli.Digit
