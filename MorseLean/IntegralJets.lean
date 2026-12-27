import MorseLean.Separation
noncomputable section
open IsLocalRing Finset Polynomial
namespace OddBernoulli
namespace Jets
variable {A : ValuationSubring ℂ} {a w i n j : ℕ}

def Cj (x : ℂ) (n j : ℕ) := (n.choose j : ℂ) * (2*(B (n-j)).eval x)
def R (x : ℂ) (j : ℕ) := x + (x+1)^j

theorem liftF (s : Scale A) (hc : ∀ j, A.subtype (s.c j) = (d j : ℂ)) (x : A) (n : ℕ) :
    A.subtype (s.F x 1 n) = 2*(B n).eval (A.subtype x) := by
  simpa using s.scale_eval hc x 1 one_ne_zero n

theorem F_le (hA : ¬ IsUnit (2:A)) (x : A) (n : ℕ) :
    A.valuation (2*(B n).eval (A.subtype x)) ≤ 1 := by
  obtain ⟨s,hc⟩ := model_exists A hA
  rw [← liftF s hc]
  exact (A.valuation_le_one_iff _).mpr (s.F x 1 n).property

theorem R_le (A : ValuationSubring ℂ) (x : A) (j : ℕ) :
    A.valuation (R (A.subtype x) j) ≤ 1 := by
  apply (A.valuation_le_one_iff _).mpr
  have hh := (x+(x+1)^j).property
  change A.subtype (x+(x+1)^j) ∈ A at hh
  simpa [R] using hh

theorem frob {K : Type*} [Field K] (h : (2:K) = 0) (b : K) (i : ℕ) :
    (b+1)^(2^i) = b^(2^i)+1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,pow_mul,ih]
    linear_combination (b^(2^i))*h

def Class (x : A) (n : ℕ) := (residue A x)^n = (residue A x+1)^n

theorem root_class (hA : ¬ IsUnit (2:A)) (x : A) (hn : 0 < n) (he : Even n)
    (hf : (B n).eval (A.subtype x) = 0) : Class x n := by
  obtain ⟨s,hc⟩ := model_exists A hA
  apply s.even_image (residue A) (red_two hA) x n hn he
  apply Subtype.ext
  change A.subtype _ = 0
  rw [liftF s hc,hf,mul_zero]

theorem mod_ratio {K : Type*} [Field K] (h : (2:K) = 0) (b : K)
    (hc : b^n = (b+1)^n) (hl : 2^i ≤ n) :
    let X := b^(n-2^i)
    let Y := (b+1)^(n-2^i)
    X+Y ≠ 0 ∧ X*b+b*Y+X = (b+(b+1)^(2^i))*(X+Y) := by
  have hb : b ≠ 0 := by
    intro e
    have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^i) hl).ne'
    simp [e,zero_pow hn] at hc
  have eq : b^(n-2^i)*b^(2^i) = (b+1)^(n-2^i)*(b+1)^(2^i) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel hl,hc]
  rw [frob h] at eq
  dsimp only
  rw [frob h]
  constructor
  · intro e
    have hh : b^(n-2^i) = (b+1)^(n-2^i) := by
      linear_combination e - ((b+1)^(n-2^i))*h
    rw [← hh] at eq
    apply pow_ne_zero (n-2^i) hb
    linear_combination -eq
  · linear_combination -eq - ((b+1)^(n-2^i)*(b^(2^i)+1))*h

theorem one_more (he : Even n) : Odd (n+1) := by
  obtain ⟨k,hk⟩ := he
  exact ⟨k,by omega⟩

theorem factor_ratio (hA : ¬ IsUnit (2:A)) (x : A) (hx : Class x n)
    (he : Even n) (hi : 1 ≤ i) (hle : 2^i < n) (s : Scale A) :
    residue A (s.F x 1 (n-2^i)) ≠ 0 ∧
    residue A (s.F x 1 (n+1-2^i)) =
      (residue A x + (residue A x+1)^(2^i)) * residue A (s.F x 1 (n-2^i)) := by
  have hE := (Nat.even_sub hle.le).mpr (iff_of_true he (even_power hi))
  obtain ⟨l,el⟩ := s.mod_two_even x 1 _ (by omega) hE
  obtain ⟨k,ek⟩ := s.mod_two_odd x 1 _ (one_more hE)
  rw [show n+1-2^i = n-2^i+1 by omega,el,ek]
  simp only [Scale.T,Nat.add_sub_cancel,map_add,map_pow,map_one,map_mul,map_ofNat,
    red_two hA,zero_mul,add_zero,one_mul,pow_succ (residue A x) (n-2^i)]
  exact mod_ratio (red_two hA) _ hx hle.le

theorem odd_val (hA : ¬ IsUnit (2:A)) {k : ℕ} (hk : Odd k) :
    A.valuation (k:ℂ) = 1 := by
  rw [cast_val hA (odd_pos' hk),padicValNat.eq_zero_of_not_dvd
    (by obtain ⟨t,ht⟩ := hk; omega : ¬ 2 ∣ k),pow_zero]

theorem ratio_lt (hA : ¬ IsUnit (2:A)) (x : A) (hx : Class x n)
    (he : Even n) (hi : 1 ≤ i) (hle : 2^i < n) :
    A.valuation (Cj (A.subtype x) n (2^i)) = A.valuation (n.choose (2^i) : ℂ) ∧
    A.valuation (Cj (A.subtype x) (n+1) (2^i) -
      R (A.subtype x) (2^i)*Cj (A.subtype x) n (2^i)) < A.valuation (n.choose (2^i) : ℂ) := by
  obtain ⟨s,hc⟩ := model_exists A hA
  obtain ⟨h0,hr⟩ := factor_ratio hA x hx he hi hle s
  have h1 := (A.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp h0)
  change A.valuation (A.subtype _) = 1 at h1
  rw [liftF s hc] at h1
  refine ⟨by rw [Cj,map_mul,h1,mul_one],?_⟩
  have ho := one_more he
  have hu : Odd (n+1-2^i) := (Nat.odd_sub (by omega)).mpr (iff_of_true ho (even_power hi))
  let D : A := ((n+1:ℕ):A)*s.F x 1 (n+1-2^i) -
    ((n+1-2^i:ℕ):A)*(x+(x+1)^(2^i))*s.F x 1 (n-2^i)
  have hd : residue A D = 0 := by
    simp only [D,map_sub,map_mul,map_add,map_one,map_pow,map_natCast,
      odd_cast_one (red_two hA) ho,odd_cast_one (red_two hA) hu,one_mul,hr,sub_self]
  have hv : A.valuation (A.subtype D) < 1 :=
    (A.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp hd)
  have eq : ((n+1-2^i:ℕ):ℂ)*(Cj (A.subtype x) (n+1) (2^i) -
      R (A.subtype x) (2^i)*Cj (A.subtype x) n (2^i)) =
      (n.choose (2^i) : ℂ)*A.subtype D := by
    have hh := congrArg (fun k : ℕ => (k:ℂ)) (Nat.choose_mul_succ_eq n (2^i))
    simp only [Nat.cast_mul] at hh
    simp only [Cj,R,D,map_sub,map_mul,map_add,map_one,map_pow,map_natCast,liftF s hc]
    linear_combination -(2*(B (n+1-2^i)).eval (A.subtype x))*hh
  have hp : 0 < A.valuation (n.choose (2^i) : ℂ) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((map_ne_zero A.valuation).mpr
      (by exact_mod_cast (Nat.choose_pos hle.le).ne')))
  have hv' := congrArg A.valuation eq
  rw [map_mul,odd_val hA hu,one_mul,map_mul] at hv'
  rw [hv']
  simpa using mul_lt_mul_of_pos_left hv hp

theorem longer (hA : ¬ IsUnit (2:A)) {x : A} (hx : Class x (2^a*w)) (hw : Odd w) :
    2^a < 2^a*w := by
  have h : 1 < w := by
    have := odd_pos' hw
    by_contra! hn
    unfold Class at hx
    rw [show w = 1 by omega,mul_one,frob (red_two hA)] at hx
    exact one_ne_zero (add_eq_left.mp hx.symm)
  simpa using Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^a)

/-- Equation (14). The strict difference bound means the quotient
    belongs to A and reduces to b+(b+1)^j, even when h_j is a nonunit. -/
theorem lemma7 (hA : ¬ IsUnit (2:A)) (x : A) (hx : Class x (2^a*w))
    (hw : Odd w) (hi : 1 ≤ i) (hl : i ≤ a) :
    A.valuation (Cj (A.subtype x) (2^a*w) (2^i)) = A.valuation 2 ^ (a-i) ∧
    A.valuation (Cj (A.subtype x) (2^a*w+1) (2^i) -
      R (A.subtype x) (2^i)*Cj (A.subtype x) (2^a*w) (2^i)) < A.valuation 2 ^ (a-i) := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have lt := le.trans_lt (longer hA hx hw)
  have h := ratio_lt hA x hx ((even_power (by omega : 1 ≤ a)).mul_right w) hi lt
  rw [cast_val hA (Nat.choose_pos lt.le),choose_v2 a w _ hw (Nat.pow_pos (by decide)) le,
    padicValNat.prime_pow] at h
  exact h
end Jets
end OddBernoulli
