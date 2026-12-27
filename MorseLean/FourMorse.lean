import MorseLean.Cubic
import MorseLean.Assembly
import MorseLean.Value17
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {A : ValuationSubring ℂ} {a w : ℕ}

theorem recovery_four (hA : ¬ IsUnit (2:A)) (ha : 2 ≤ a) (hw : Odd w) :
    Recovery A (2^a*w) := by
  intro x y hx hy eq
  obtain ⟨k,hp⟩ := period (K:=ResidueField A) hw
  obtain ⟨s,hc⟩ := model_exists A hA
  have lift (t : A) (h : (B (2^a*w)).eval (A.subtype t) = 0) : s.F t 1 (2^a*w) = 0 := by
    apply Subtype.ext
    change A.subtype _ = 0
    rw [Jets.liftF s hc,h,mul_zero]
  have ev : s.F x 1 (2^a*w+1) = s.F y 1 (2^a*w+1) := by
    apply Subtype.ext
    change A.subtype _ = A.subtype _
    rw [Jets.liftF s hc,Jets.liftF s hc,eq]
  obtain ⟨hu,h1⟩ := value17_aux hA s x ha hw hp (lift x hx)
  obtain ⟨_,h2⟩ := value17_aux hA s y ha hw hp (lift y hy)
  rw [← ev] at h2
  have hh := add_left_cancel (hu.mul_left_cancel (h1.symm.trans h2))
  have h := (ringData hA).twice.mp hh
  rw [map_pow,map_pow,red_proj,red_proj] at h
  exact pow2_inj (red_two hA) _ _ a h

theorem morse_four (n : ℕ) (hn : 0 < n) (hd : 4 ∣ n) : Morse (B (n+1)) := by
  obtain ⟨A,hA⟩ := dyadic_exists
  obtain ⟨a,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have ha : 2 ≤ a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((hw.coprime_two_left.pow_left 2).dvd_of_dvd_mul_right hd)
  exact assemble hA (by omega) hw (recovery_four hA ha hw)

theorem morse_four_mul_add_one (k : ℕ) (hk : 0 < k) : Morse (B (4*k+1)) :=
  morse_four _ (by omega) (dvd_mul_right _ _)

/-- The exact remaining obligation in a single chosen dyadic valuation ring. -/
theorem quadratic_reduction (hA : ¬ IsUnit (2:A)) :
    MainGoal ↔ ∀ w : ℕ, Odd w → 1 < w → Recovery A (2*w) := by
  constructor
  · intro h w hw _ x y hx hy eq
    have he := (reduce_main.mp h _ (by have := odd_pos' hw; omega : 2 ≤ 2*w) (even_two.mul_right w)).2
    have hxy : x = y := Subtype.ext (@he (A.subtype x) hx (A.subtype y) hy eq)
    rw [hxy]
  intro h
  apply reduce_main.mpr
  intro n hn he
  refine (morse_iff _).mp ?_
  obtain ⟨a,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  by_cases ha : 2 ≤ a
  · exact morse_four _ (by omega) (four_dvd ha w)
  have ha' : a = 1 := by
    by_contra ne
    rw [show a = 0 by omega,pow_zero,one_mul] at he
    obtain ⟨i,hi⟩ := he
    obtain ⟨l,hl⟩ := hw
    omega
  subst a
  by_cases ww : w = 1
  · subst w; exact morse_three
  apply assemble hA (by decide) hw
  simpa only [pow_one] using h w hw (by have := odd_pos' hw; omega)
end OddBernoulli.Digit
