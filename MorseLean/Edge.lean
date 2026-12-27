import MorseLean.Model

noncomputable section
open IsLocalRing
namespace OddBernoulli
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem red_two (h : ¬ IsUnit (2:R)) : (2:ResidueField R) = 0 := by
  rw [← map_ofNat (residue R) 2]
  exact not_ne_iff.mp (fun e => h ((residue_ne_zero_iff_isUnit _).mp e))

theorem odd_cast_one {S : Type*} [CommRing S] (h : (2:S) = 0) {w : ℕ} (hw : Odd w) :
    (w:S) = 1 := by
  obtain ⟨k,rfl⟩ := hw
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,h,zero_mul,Nat.cast_one,zero_add]

private theorem first_term (z : R) (hz : residue R z = 0) (w : ℕ) :
    ∃ u : R, (1+z)^w = 1+z*u ∧ residue R u = w := by
  induction w with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ w ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨1+u+z*u,by rw [pow_succ,hu]; ring,by simp [he,hz,add_comm]⟩

theorem edge_expansion (h : ¬ IsUnit (2:R)) (z : R) (hz : residue R z = 0)
    (a w : ℕ) (hw : Odd w) :
    ∃ u r : R, (1+z)^(2^a*w) = 1+z^(2^a)*u+2*z*r ∧ residue R u = 1 := by
  induction a with
  | zero =>
    obtain ⟨u,hu,he⟩ := first_term z hz w
    exact ⟨u,0,by simpa using hu,he.trans (odd_cast_one (red_two h) hw)⟩
  | succ a ih =>
    obtain ⟨u,r,he,hu⟩ := ih
    let m := 2^a-1
    have hm : 2^a=m+1 := by unfold m; have := Nat.pow_pos (a:=2) (n:=a) (by decide); omega
    refine ⟨u^2, z^m*u + 2*r+2*z^m*z*u*r+2*z*r^2, ?_, by simp [hu]⟩
    rw [pow_succ, Nat.mul_right_comm (2^a) 2 w, pow_mul, he, pow_mul,hm,pow_succ]
    ring

namespace Scale
variable (s : Scale R)
theorem inverse_edge (h : ¬ IsUnit (2:R)) (z : R) (hz : residue R z = 0)
    (a w : ℕ) (hw : Odd w) (hf : s.F 1 z (2^a*w) = 0) :
    Associated (z^(2^a)) (2:R) := by
  have hw' : 0 < w := by obtain ⟨k,hk⟩ := hw; omega
  have hp : 1 ≤ 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw'
  obtain ⟨u,r,he,hu⟩ := edge_expansion h z hz a w hw
  obtain ⟨q,hq⟩ := s.mod_two 1 z _ hp
  rw [hq,T,one_pow,he] at hf
  let v := u
  let c := 2^a*w
  obtain ⟨b,hb,hb'⟩ := first_term z hz (c-1)
  rw [T,one_pow,hb] at hf
  let l : R := 1 + z*r - (c:R)*z + z^2*q
  let t : R := u
  have hv : IsUnit u := (residue_ne_zero_iff_isUnit _).mp (hu ▸ one_ne_zero)
  have hl : IsUnit l := (residue_ne_zero_iff_isUnit _).mp (by simp [l,hz])
  -- The linear correction in the duplication formula is even for a>0.
  by_cases ha : a = 0
  · have eq : z^(2^a)*(u - (c:R)*z*b) = 2*(-l) := by
      unfold l c at *
      subst a
      norm_num at hf ⊢
      linear_combination hf
    have hv' : IsUnit (u - (c:R)*z*b) :=
      (residue_ne_zero_iff_isUnit _).mp (by simp [hu,hz])
    exact (associated_mul_unit_right _ _ hv').trans (eq ▸ associated_mul_unit_left _ _ hl.neg)
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, c = 2*k := by
      cases a with
      | zero => contradiction
      | succ a => exact ⟨2^a*w,by simp [c,pow_succ',mul_assoc]⟩
    have hl' : IsUnit (l - (k:R)*z^2*b) :=
      (residue_ne_zero_iff_isUnit _).mp (by simp [l,hz])
    have eq : z^(2^a)*u = 2*(-(l - (k:R)*z^2*b)) := by
      unfold l
      change 1 + (1 + z^(2^a)*u + 2*z*r) - (c:R)*z*(1+(1+z*b))+2*z^2*q = 0 at hf
      rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hf ⊢
      linear_combination hf
    exact (associated_mul_unit_right _ _ hv).trans (eq ▸ associated_mul_unit_left _ _ hl'.neg)
end Scale
end OddBernoulli
