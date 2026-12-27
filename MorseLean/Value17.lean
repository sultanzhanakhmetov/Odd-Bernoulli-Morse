import MorseLean.Recovery
import MorseLean.FrobeniusPeriod
import MorseLean.ModFourJets
noncomputable section
open IsLocalRing
namespace OddBernoulli.Digit
variable {A : ValuationSubring ℂ} {a w k : ℕ}

section
variable {R K : Type*} [CommRing R] [Field K] {f : R →+* K}

theorem gen (d : Data f) (x : R) (hw : Odd w) (hb : f x ≠ 0) (hc : f x+1 ≠ 0)
    (hfix : f x ^ (2^(k+1)) = f x)
    (hr : (x^(2^(a+1)))^w + ((x+1)^(2^(a+1)))^w = 0) :
    (-(x^(2^(a+1)))^w)^(2^(k+1)) = (-(x^(2^(a+1)))^w)*(1+2*x^(2^(a+1))) := by
  refine d.recover hw (even_power (Nat.succ_pos k)) ?_ ?_ ?_ ?_ (d.move x a k hfix) hr
  · rw [map_pow]; exact pow_ne_zero _ hb
  · rw [map_pow,map_add,map_one]; exact pow_ne_zero _ hc
  · rw [map_pow,map_pow,map_add,map_one,Jets.frob d.two]
  · rw [map_pow,← pow_mul,Nat.mul_comm,pow_mul,hfix]

theorem invol (d : Data f) (x : R) : (1+2*x)^2 = 1 := by
  linear_combination (x+x^2)*d.four

theorem red_mul (d : Data f) (x y : R) : f (x*(1+2*y)) = f x := by
  rw [map_mul,map_add,map_one,map_mul,map_ofNat,d.two,zero_mul,add_zero,mul_one]
end

theorem four_dvd (ha : 2 ≤ a) (w : ℕ) : 4 ∣ 2^a*w :=
  dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) w

theorem value17_aux (hA : ¬ IsUnit (2:A)) (s : Scale A) (x : A)
    (ha : 2 ≤ a) (hw : Odd w)
    (hp : ∀ η : ResidueField A, η^w = 1 → η^(2^(k+1)) = η)
    (hf : s.F x 1 (2^a*w) = 0) :
    let g := proj A (s.F x 1 (2^a*w+1))
    IsUnit g ∧ g^(2^(k+1)) = g*(1+2*(proj A x)^(2^a)) := by
  have d := ringData hA
  have hn : 2 ≤ 2^a*w := (Nat.one_lt_two_pow (by omega : a ≠ 0)).trans_le
    (Nat.le_mul_of_pos_right _ (odd_pos' hw))
  obtain ⟨hr,hg⟩ := modfour s (proj A) d.four x hn (four_dvd ha w) hf
  have he := s.even_image (residue A) d.two x _ (by omega) ((even_power (by omega : 1 ≤ a)).mul_right w) hf
  obtain ⟨hb,hc⟩ := Jets.nonzero_class (by omega : 0 < 2^a*w) he
  rw [Nat.mul_comm,pow_mul,pow_mul] at he
  have hfix := fixed d.two k hp hb (pow2_inj d.two _ _ a he)
  dsimp only
  rw [hg,pow_mul]
  constructor
  · exact ((unitD (show red A (proj A x) ≠ 0 from hb)).pow _ |>.pow _).neg
  rw [pow_mul,pow_mul] at hr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  exact gen d (proj A x) hw hb hc hfix hr

/-- (17) in A/(2𝔪). The fixed representative is characterized by u^q = u.
    Its residue is b^N, and the next digit of the critical value is b^M. -/
theorem value17 (hA : ¬ IsUnit (2:A)) (x : A) (ha : 2 ≤ a) (hw : Odd w)
    (hp : ∀ η : ResidueField A, η^w = 1 → η^(2^(k+1)) = η)
    (hf : (B (2^a*w)).eval (A.subtype x) = 0) :
    ∃ v : A, A.subtype v = 2*(B (2^a*w+1)).eval (A.subtype x) ∧
      IsUnit (proj A v) ∧ ∃ u : D A, red A u = (residue A x)^(2^a*w) ∧
      u^(2^(k+1)) = u ∧ proj A v = u*(1+2*(proj A x)^(2^a)) := by
  obtain ⟨s,hc⟩ := model_exists A hA
  have hz : s.F x 1 (2^a*w) = 0 := by
    apply Subtype.ext
    change A.subtype _ = 0
    rw [Jets.liftF s hc,hf,mul_zero]
  obtain ⟨hu,he⟩ := value17_aux hA s x ha hw hp hz
  let v := s.F x 1 (2^a*w+1)
  let r := 1+2*(proj A x)^(2^a)
  have hr : r^2 = 1 := invol (ringData hA) _
  change (proj A v)^(2^(k+1)) = proj A v*r at he
  refine ⟨v,Jets.liftF s hc x _,hu,proj A v*r,?_,?_,?_⟩
  · obtain ⟨z,hz',hv⟩ := Jets.value16 hA (Nat.mul_pos (by positivity : 0 < 2^a) (odd_pos' hw))
      ((even_power (by omega : 1 ≤ a)).mul_right w) x hf
    have ev : v = z := Subtype.ext ((Jets.liftF s hc x _).trans hz'.symm)
    unfold r
    rw [red_mul (ringData hA),red_proj,ev,hv]
  · rw [mul_pow,he,pow_succ' 2 k,pow_mul r,hr,one_pow,mul_one]
  · change proj A v = proj A v*r*r
    rw [mul_assoc,← sq,hr,mul_one]
end OddBernoulli.Digit
