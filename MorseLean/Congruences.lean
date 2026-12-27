import MorseLean.Expansion

noncomputable section
open Polynomial Finset IsLocalRing
namespace OddBernoulli
variable {R : Type*} [CommRing R]

structure Scale (R : Type*) [CommRing R] where
  c : ℕ → R
  third : R
  c0 : c 0 = 1
  c1 : c 1 = -1
  c2 : c 2 = 2 * third
  inv3 : 3 * third = 1
  tail : ∀ j, 3 ≤ j → 4 ∣ c j

namespace Scale
variable (s : Scale R)
def T (x z : R) (n : ℕ) := x^n + (x+z)^n

def term (x z : R) (n j : ℕ) :=
  s.c j * (n.choose j : R) * z^j * T x z (n-j)

def F (x z : R) (n : ℕ) := ∑ j ∈ range (n+1), s.term x z n j

theorem mod_four (x z : R) (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : R, s.F x z n = T x z n - n*z*T x z (n-1) +
      2*s.third*(n.choose 2 : R)*z^2*T x z (n-2) + 4*z^3*r := by
  unfold F
  rw [show n+1 = n-2+1+1+1 by omega, sum_range_succ', sum_range_succ', sum_range_succ']
  have h : 4*z^3 ∣ ∑ j ∈ range (n-2), s.term x z n (j+1+1+1) := by
    apply dvd_sum
    intro j _
    obtain ⟨v,hv⟩ := s.tail (j+1+1+1) (by omega)
    refine ⟨v * (n.choose (j+1+1+1) : R) * z^j * T x z (n-(j+1+1+1)), ?_⟩
    rw [term, hv, show j+1+1+1 = j+3 from rfl, pow_add]
    ring
  obtain ⟨r,hr⟩ := h
  refine ⟨r, ?_⟩
  rw [hr]
  norm_num [term, s.c0, s.c1, s.c2, Nat.choose_one_right]
  ring

theorem mod_two (x z : R) (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : R, s.F x z n = T x z n - n*z*T x z (n-1) + 2*z^2*r := by
  by_cases h : 2 ≤ n
  · obtain ⟨r,hr⟩ := s.mod_four x z n h
    exact ⟨s.third*(n.choose 2 : R)*T x z (n-2) + 2*z*r, by rw [hr]; ring⟩
  · have : n = 1 := by omega
    subst n
    exact ⟨0, by simp [F, term, sum_range_succ, s.c0,s.c1]; ring⟩

theorem mod_two_even (x z : R) (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    ∃ r : R, s.F x z n = T x z n + 2*z*r := by
  obtain ⟨r,hr⟩ := s.mod_two x z n hn
  obtain ⟨k,hk⟩ := he
  refine ⟨z*r - k*T x z (n-1), ?_⟩
  rw [hr, hk, Nat.cast_add]
  ring

theorem mod_two_odd (x z : R) (n : ℕ) (ho : Odd n) :
    ∃ r : R, s.F x z n = x^n + x*(x+z)^(n-1) + z*x^(n-1) + 2*z*r := by
  obtain ⟨k,rfl⟩ := ho
  obtain ⟨r,hr⟩ := s.mod_two x z _ (show 1 ≤ 2*k+1 by omega)
  refine ⟨z*r - k*T x z (2*k) - x^(2*k), ?_⟩
  rw [hr]
  simp only [T, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, pow_succ]
  ring

end Scale
end OddBernoulli
