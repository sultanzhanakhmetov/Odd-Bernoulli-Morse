import MorseLean.Saturated
noncomputable section
open Finset IsLocalRing
namespace OddBernoulli.Quad
open Digit Tower
variable {R : Type*} [CommRing R]

-- Horner reduction modulo Z²-SZ+P. At length m+1 and offset j,
-- the constant is g j - P*lin m (j+1), the slope is lin (m+1) j.
def lin (g : ℕ → R) (S P : R) : ℕ → ℕ → R
  | 0, _ => 0
  | 1, _ => 0
  | m+2, j => g (j+1) + S*lin g S P (m+1) (j+1) - P*lin g S P m (j+2)

theorem horner (g : ℕ → R) {u S P : R} (hu : u^2 = S*u-P) (m j : ℕ) :
    ∑ i ∈ range (m+1), g (j+i)*u^i =
      g j-P*lin g S P m (j+1)+lin g S P (m+1) j*u := by
  induction m generalizing j with
  | zero => simp [lin]
  | succ m ih =>
    rw [sum_range_succ']
    have he : (∑ i ∈ range (m+1), g (j+(i+1))*u^(i+1)) =
        (∑ i ∈ range (m+1), g (j+1+i)*u^i)*u := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [show j+(i+1)=j+1+i by omega,pow_succ,mul_assoc]
    rw [he,ih,Nat.add_zero,pow_zero,mul_one]
    rw [show lin g S P (m+2) j = g (j+1)+S*lin g S P (m+1) (j+1)-P*lin g S P m (j+2) by rw [lin]]
    linear_combination (norm := ring!) (lin g S P (m+1) (j+1))*hu

theorem horner0 (g : ℕ → R) (u v : R) (n : ℕ) :
    ∑ i ∈ range (n+1), g i*u^i =
      g 0-u*v*lin g (u+v) (u*v) n 1+lin g (u+v) (u*v) (n+1) 0*u := by
  simpa only [Nat.zero_add] using horner g (S:=u+v) (P:=u*v) (u:=u) (by ring) n 0

theorem lin_mem (B : Subring R) {g : ℕ → R} {S P : R} (hg : ∀ j, g j ∈ B)
    (hs : S ∈ B) (hp : P ∈ B) (m j : ℕ) : lin g S P m j ∈ B := by
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    match m with
    | 0 | 1 => exact B.zero_mem
    | m+2 =>
      rw [lin]
      exact B.sub_mem (B.add_mem (hg _) (B.mul_mem hs (ih _ (by omega) _)))
        (B.mul_mem hp (ih _ (by omega) _))

variable {A : ValuationSubring ℂ} {k : ℕ} {c : Scale A}
theorem jet_mem (hA : ¬ IsUnit (2:A)) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    {x : A} (hx : x ∈ core A k) (n j : ℕ) : jet c x n j ∈ core A k := by
  let B := core A k
  unfold jet Scale.F
  apply B.mul_mem (natCast_mem B _)
  apply B.sum_mem
  intro i _
  unfold Scale.term Scale.T
  exact B.mul_mem (B.mul_mem (B.mul_mem (rational hA _ (hc i)) (natCast_mem B _))
    (B.pow_mem B.one_mem _)) (B.add_mem (B.pow_mem hx _) (B.pow_mem (B.add_mem hx B.one_mem) _))

theorem h_eq {u v : A} (hne : u ≠ v) (g : ℕ → A) (n : ℕ)
    (hu : ∑ i ∈ range (n+1), g i*u^i = 0)
    (hv : ∑ i ∈ range (n+1), g i*v^i = 0) :
    g 0 = u*v*lin g (u+v) (u*v) n 1 ∧ lin g (u+v) (u*v) (n+1) 0 = 0 := by
  rw [horner0 g u v] at hu
  rw [horner0 g v u,add_comm v u,mul_comm v u] at hv
  have e : lin g (u+v) (u*v) (n+1) 0 = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hu-hv
  rw [e,zero_mul,add_zero] at hu
  exact ⟨sub_eq_zero.mp hu,e⟩
end OddBernoulli.Quad
