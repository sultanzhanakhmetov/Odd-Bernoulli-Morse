import MorseLean.Saturated
noncomputable section
namespace OddBernoulli.Tower
variable {R : Type*} [CommRing R] {k w : ℕ}
theorem exponent (hw : Odd w) : ∃ k : ℕ, w ∣ 2^(k+1)-1 := by
  let f : ℕ → Fin w := fun i => ⟨2^i % w,Nat.mod_lt _ (odd_pos' hw)⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨r,s,hrs,heq⟩ : ∃ r s, r < s ∧ f r = f s := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he⟩
    exact ⟨j,i,h,he.symm⟩
  refine ⟨s-r-1,?_⟩
  have cp := hw.coprime_two_left.pow_left r
  show w ∣ 2^(s-r-1+1)-1
  · apply cp.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,← pow_add,show r+(s-r-1+1)=s by omega]
    have hmod : 2^r%w = 2^s%w := congrArg Fin.val heq
    exact Nat.dvd_of_mod_eq_zero (by
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) hrs.le
      have hh := Nat.mod_add_div (2^r) w
      have hh' := Nat.mod_add_div (2^s) w
      have hn : 2^s-2^r = w*(2^s/w-2^r/w) := by rw [Nat.mul_sub]; omega
      rw [hn,Nat.mul_mod_right])

theorem fixed_lift (x : R) (h : w ∣ 2^(k+1)-1) (hx : x^w=(x+1)^w) :
    2 ∣ x^(2^(k+1))-x := by
  obtain ⟨l,hl⟩ := h
  have e : 2^(k+1)=w*l+1 := by have := Nat.two_pow_pos (k+1);omega
  have cross : x*(x+1)^(2^(k+1)) = (x+1)*x^(2^(k+1)) := by
    rw [e,pow_succ,pow_succ,pow_mul,pow_mul,hx];ring
  obtain ⟨u,hu⟩ := binary x 1 (k+1)
  rw [one_pow] at hu
  exact ⟨x*u,by linear_combination x*hu - cross⟩

theorem center_core (x : R) (h : w ∣ 2^(k+1)-1) (hx : x^w=(x+1)^w) :
    x ∈ core R k := by
  intro n
  induction n with
  | zero => exact Subring.mem_top _
  | succ n ih =>
    let B := level R k n
    let y : B := ⟨x,ih⟩
    have hh : y^w=(y+1)^w := by
      apply Subtype.ext
      change B.subtype (y^w) = B.subtype ((y+1)^w)
      rw [map_pow,map_pow,map_add,map_one];exact hx
    obtain ⟨z,hz⟩ := fixed_lift y h hh
    refine next.mpr ⟨ih,z,z.property,?_⟩
    have e := congrArg B.subtype hz
    rw [map_sub,map_pow,map_mul,map_ofNat] at e
    exact e
end OddBernoulli.Tower
