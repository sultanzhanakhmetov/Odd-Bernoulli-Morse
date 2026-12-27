import MorseLean.Partition
import MorseLean.Dyadic
noncomputable section
open IsLocalRing Polynomial
namespace OddBernoulli
variable {A : ValuationSubring ℂ} {a : ℕ} {y : ℂ}

def P (n : ℕ) (z : ℂ) := z^n * (2 * (B n).eval z⁻¹)

theorem small_two (hA : ¬ IsUnit (2:A)) : A.valuation 2 < 1 := by
  have hv := (A.valuation_lt_one_iff (2:A)).mp ((mem_maximalIdeal _).mpr hA)
  change A.valuation (A.subtype 2) < 1 at hv
  rwa [map_ofNat] at hv

theorem small_y (hA : ¬ IsUnit (2:A)) (hy : A.valuation y ^ (2^a) = A.valuation 2) :
    0 < A.valuation y ∧ A.valuation y < 1 := by
  have h : A.valuation 2 ≠ 0 := (map_ne_zero A.valuation).mpr (by norm_num)
  constructor
  · refine lt_of_le_of_ne zero_le' fun e => h ?_
    rw [← hy,← e,zero_pow (by positivity)]
  · exact lt_of_not_ge fun e => (small_two hA).not_ge (hy ▸ one_le_pow₀ e)

theorem two_units (hA : ¬ IsUnit (2:A)) (s : Scale A) (z : A)
    (hz : residue A z = 0) (b k : ℕ) (hk : Odd k) :
    ∃ l u : A, residue A l = 1 ∧ residue A u = 1 ∧
      s.F 1 z (2^b*k) = 2*l + z^(2^b)*u := by
  have hp : 1 ≤ 2^b*k := Nat.mul_pos (Nat.pow_pos (by decide)) (by obtain ⟨i,hi⟩ := hk; omega)
  obtain ⟨u,r,he,hu⟩ := edge_expansion hA z hz b k hk
  cases b with
  | zero =>
    obtain ⟨q,hq⟩ := s.mod_two 1 z _ hp
    simp only [pow_zero,one_mul,pow_one] at he hq ⊢
    refine ⟨1+z*r+z^2*q,u-(k:A)*Scale.T 1 z (k-1),by simp [hz],?_,?_⟩
    · simp [Scale.T,hu,hz,← two_mul,red_two hA]
    · rw [hq,Scale.T,one_pow,he]; ring
  | succ b =>
    obtain ⟨q,hq⟩ := s.mod_two_even 1 z _ hp (by rw [pow_succ,Nat.mul_right_comm]; exact even_two.mul_left _)
    refine ⟨1+z*(r+q),u,by simp [hz],hu,?_⟩
    rw [hq,Scale.T,one_pow,he]; ring

theorem lemma4 (hA : ¬ IsUnit (2:A)) (hy : A.valuation y ^ (2^a) = A.valuation 2)
    (b k : ℕ) (hk : Odd k) :
    (b < a → A.valuation (P (2^b*k) y) = A.valuation y ^ (2^b)) ∧
    (a ≤ b → A.valuation (P (2^b*k) y) ≤ A.valuation 2) ∧
    (a < b → A.valuation (P (2^b*k) y) = A.valuation 2) := by
  obtain ⟨hp,hs⟩ := small_y hA hy
  let z : A := ⟨y,(A.valuation_le_one_iff _).mp hs.le⟩
  have hz : z ≠ 0 := fun e => hp.ne' (by change A.valuation (A.subtype z) = 0; rw [e,map_zero,map_zero])
  obtain ⟨s,hc⟩ := model_exists A hA
  obtain ⟨l,u,hl,hu,h⟩ := two_units hA s z ((residue_eq_zero_iff _).mpr
    ((A.valuation_lt_one_iff z).mpr hs)) b k hk
  have eq := congrArg A.subtype h
  rw [s.scale_eval hc _ _ hz,map_one,one_div,map_add,map_mul,map_ofNat,map_mul,map_pow] at eq
  have unitV (v : A) (hv : residue A v = 1) : A.valuation (A.subtype v) = 1 :=
    (A.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp (by rw [hv]; exact one_ne_zero))
  have h1 : A.valuation (2*A.subtype l) = A.valuation 2 := by rw [map_mul,unitV l hl,mul_one]
  have h2 : A.valuation (A.subtype z ^ (2^b)*A.subtype u) = A.valuation y ^ (2^b) := by
    rw [map_mul,unitV u hu,mul_one,map_pow]; rfl
  change P (2^b*k) y = _ at eq
  rw [eq]
  refine ⟨fun lt => (A.valuation.map_add_eq_of_lt_right ?_).trans h2,
    fun le => (A.valuation.map_add _ _).trans (max_le h1.le ?_),
    fun lt => (A.valuation.map_add_eq_of_lt_left ?_).trans h1⟩
  · rw [h1,h2,← hy]; exact (pow_lt_pow_iff_right_of_lt_one₀ hp hs).mpr (Nat.pow_lt_pow_right (by decide) lt)
  · rw [h2,← hy]; exact pow_le_pow_of_le_one hp.le hs.le (Nat.pow_le_pow_right (by decide) le)
  · rw [h1,h2,← hy]; exact (pow_lt_pow_iff_right_of_lt_one₀ hp hs).mpr (Nat.pow_lt_pow_right (by decide) lt)

theorem odd_pos' {k : ℕ} (hk : Odd k) : 0 < k := by obtain ⟨i,hi⟩ := hk; omega

theorem P_zero (A : ValuationSubring ℂ) (y : ℂ) : A.valuation (P 0 y) = A.valuation 2 := by
  simp [P,B]

theorem P_multiple (hA : ¬ IsUnit (2:A)) (hy : A.valuation y ^ (2^a) = A.valuation 2)
    {m : ℕ} (hd : 2^a ∣ m) :
    A.valuation (P m y) ≤ A.valuation 2 ∧
    (2^(a+1) ∣ m → A.valuation (P m y) = A.valuation 2) := by
  by_cases h : m = 0
  · simp [h,P_zero]
  obtain ⟨b,k,hk,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h
  have aux (i : ℕ) (hi : 2^i ∣ 2^b*k) : i ≤ b :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((hk.coprime_two_left.pow_left i).dvd_of_dvd_mul_right hi)
  exact ⟨(lemma4 hA hy b k hk).2.1 (aux a hd),
    fun hh => (lemma4 hA hy b k hk).2.2 (aux _ hh)⟩

theorem P_bound (hA : ¬ IsUnit (2:A)) (hy : A.valuation y ^ (2^a) = A.valuation 2)
    (m : ℕ) : A.valuation (P m y) ≤ A.valuation y := by
  have hs := (small_y hA hy).2
  have aux (i : ℕ) : A.valuation y ^ (2^i) ≤ A.valuation y :=
    pow_le_of_le_one zero_le' hs.le (by positivity)
  by_cases h : 2^a ∣ m
  · exact (P_multiple hA hy h).1.trans (hy ▸ aux a)
  obtain ⟨b,k,hk,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 from fun e => h (e ▸ dvd_zero _))
  rw [(lemma4 hA hy b k hk).1 (lt_of_not_ge fun e => h (dvd_mul_of_dvd_left (pow_dvd_pow 2 e) k))]
  exact aux b

theorem P_odd (hA : ¬ IsUnit (2:A)) (hy : A.valuation y ^ (2^a) = A.valuation 2)
    (ha : 0 < a) {m : ℕ} (hm : Odd m) : A.valuation (P m y) = A.valuation y := by
  simpa using (lemma4 hA hy 0 m hm).1 ha

theorem cast_val (hA : ¬ IsUnit (2:A)) {m : ℕ} (hm : 0 < m) :
    A.valuation (m:ℂ) = A.valuation 2 ^ padicValNat 2 m := by
  obtain ⟨b,k,hk,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hv := (A.valuation_eq_one_iff (k:A)).mp ((residue_ne_zero_iff_isUnit _).mp
    (by rw [map_natCast,odd_cast_one (red_two hA) hk]; exact one_ne_zero))
  change A.valuation (A.subtype (k:A)) = 1 at hv
  rw [map_natCast] at hv
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,hv,mul_one,
    padicValNat.mul (by positivity) (odd_pos' hk).ne',padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by obtain ⟨i,hi⟩ := hk; omega : ¬ 2 ∣ k),Nat.add_zero]
end OddBernoulli
