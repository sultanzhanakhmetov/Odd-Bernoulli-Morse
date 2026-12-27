import MorseLean.JetBounds
noncomputable section
open Finset
namespace OddBernoulli.Digit
variable {R : Type*} [CommRing R] {u v s p : R}

/-- The power sums of offsets with even trace and norm vanish mod 8 from j=4. -/
theorem trace_tail (hs : u+v = 2*s) (hp : u*v = 2*p) (j : ℕ) (hj : 4 ≤ j) :
    (8:R) ∣ u^j+v^j := by
  have recu (m : ℕ) : u^(m+2)+v^(m+2) =
      2*s*(u^(m+1)+v^(m+1))-2*p*(u^m+v^m) := by
    rw [← hs,← hp,pow_add,pow_add,pow_succ,pow_succ]
    ring
  have e2 : u^2+v^2 = 4*(s^2-p) := by
    linear_combination (u+v+2*s)*hs - 2*hp
  have e3 : u^3+v^3 = 4*(2*s^3-3*s*p) := by
    rw [recu 1,e2,pow_one,pow_one,hs]; ring
  have aux (n : ℕ) : 4 ∣ u^(n+2)+v^(n+2) ∧ 4 ∣ u^(n+3)+v^(n+3) := by
    induction n with
    | zero => exact ⟨⟨_,e2⟩,⟨_,e3⟩⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [show n.succ+3=n+2+2 by omega,recu]
      exact dvd_sub (dvd_mul_of_dvd_right ih.2 _) (dvd_mul_of_dvd_right ih.1 _)
  obtain ⟨n,rfl⟩ : ∃ n, j = n+4 := ⟨j-4,by omega⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := aux n
  refine ⟨s*b-p*a,?_⟩
  rw [recu (n+2),ha,hb]; ring

/-- Trace calculation of §6.2, before substituting the local class data.
    The equation is doubled so it is valid without a division operator. -/
theorem trace_core (g : ℕ → R) (m : ℕ) (hm : 4 ≤ m)
    (hs : u+v = 2*s) (hp : u*v = 2*p)
    (hc : 4 ∣ g 1 - 3*g 3*(2*p)) :
    8 ∣ (∑ j ∈ range m, g j*(u^j+v^j)) - 2*(g 0+2*g 2*(s^2-p)) := by
  have ht : 8 ∣ ∑ j ∈ Ico 4 m, g j*(u^j+v^j) := by
    apply dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (trace_tail hs hp _ (mem_Ico.mp hj).1) _
  obtain ⟨b,hb⟩ := ht
  obtain ⟨a,ha⟩ := hc
  refine ⟨b+s*a+g 3*s^3,?_⟩
  rw [← sum_range_add_sum_Ico _ hm,hb]
  have e2 : u^2+v^2 = 4*(s^2-p) := by
    linear_combination (u+v+2*s)*hs - 2*hp
  have e3 : u^3+v^3 = 4*(2*s^3-3*s*p) := by
    linear_combination ((u+v)^2+2*s*(u+v)+(2*s)^2-3*u*v)*hs - 6*s*hp
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,hs,e2,e3]
  linear_combination (2*s)*ha
end OddBernoulli.Digit
