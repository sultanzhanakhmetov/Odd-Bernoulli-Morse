import Mathlib.RingTheory.Int.Basic
import MorseLean.Identities
import MorseLean.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial Finset IsLocalRing
namespace OddBernoulli

def d (n : ℕ) : ℚ := 2^n * _root_.bernoulli n

theorem expand (n : ℕ) : 2 * Polynomial.bernoulli n =
    ∑ j ∈ range (n+1), C (d j * n.choose j) * (X^(n-j) + (X+1)^(n-j)) := by
  rw [duplication, Polynomial.bernoulli, Polynomial.sum_comp, Polynomial.sum_comp, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : (2:ℚ)^n * (1/2)^(n-j) = 2^j := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel (show j ≤ n from mem_range_succ_iff.mp hj), pow_add]
    rw [one_div, inv_pow]
    field_simp
  have hp : (2:ℚ[X])^n * C (1/2)^(n-j) = 2^j := by simpa only [map_mul,map_pow,map_ofNat] using congrArg (C (R:=ℚ)) h
  rw [monomial_comp, monomial_comp, mul_pow, mul_pow (C (1/2)) (X+1)]
  simp only [d, map_mul, map_pow, map_ofNat]
  linear_combination (C (_root_.bernoulli j) * C (n.choose j : ℚ) *
    (X^(n-j)+(X+1)^(n-j))) * hp

theorem d_rec (n : ℕ) :
    (1-2^n) * (2 * _root_.bernoulli n) =
      ∑ j ∈ range n, d j * n.choose j := by
  have h := congrArg (fun p : ℚ[X] => p.eval 0) (expand n)
  simp only [eval_mul, eval_finset_sum, eval_C, eval_add, eval_pow, eval_X,
    eval_one, zero_add, one_pow, bernoulli_eval_zero, eval_ofNat] at h
  rw [sum_range_succ] at h
  have he : (∑ j ∈ range n, d j * n.choose j * (0^(n-j)+1)) =
      ∑ j ∈ range n, d j * n.choose j := by
    refine sum_congr rfl fun j hj => ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj)), zero_add, mul_one]
  rw [he, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one] at h
  unfold d at *
  linear_combination h

theorem dyadic_exists : ∃ A : ValuationSubring ℂ, ¬ IsUnit (2 : A) := by
  let I : Ideal ℤ := Ideal.span {(2:ℤ)}
  haveI : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  let S := Localization.AtPrime I
  have hv : ∀ y : I.primeCompl, IsUnit (algebraMap ℤ ℂ y.val) := by
    intro y
    have hy : y.val ≠ 0 := fun e => y.prop (e ▸ I.zero_mem)
    exact isUnit_iff_ne_zero.mpr (by simpa using hy)
  let f : S →+* ℂ := IsLocalization.lift hv
  obtain ⟨A,h,hl⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun hu => ?_⟩
  have hs : IsUnit (algebraMap ℤ S 2) :=
    IsUnit.of_map (f.codRestrict A.toSubring h) _ (by rw [map_ofNat, map_ofNat]; exact hu)
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff S I 2).mp hs)
    (Ideal.mem_span_singleton.mpr dvd_rfl)

variable (A : ValuationSubring ℂ) (hA : ¬ IsUnit (2 : A))
include hA in
theorem lift_B (n : ℕ) : ∃ u : A, A.subtype u = (2 : ℂ) * ↑(_root_.bernoulli n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨2, by rw [map_ofNat]; simp [hn]⟩
    have ht : IsUnit (1 - (2:A)^n) := by
      apply (isUnit_or_isUnit_one_sub_self _).resolve_left
      exact fun hu => hA (isUnit_of_dvd_unit (dvd_pow_self _ hn) hu)
    have hs : ∃ u : A, A.subtype u = ((∑ j ∈ range n, d j * n.choose j : ℚ) : ℂ) := by
      have hm (j : ℕ) (hj : j ∈ range n) : ∃ z : A, A.subtype z = (d j : ℂ) := by
        cases j with
        | zero => exact ⟨1, by simp [d]⟩
        | succ k =>
          obtain ⟨z,hz⟩ := ih _ (mem_range.mp hj)
          exact ⟨2^k*z, by rw [map_mul, map_pow, map_ofNat,hz]; simp [d, pow_succ, mul_assoc]⟩
      choose! z hz using hm
      refine ⟨∑ j ∈ range n, z j * (n.choose j : A), ?_⟩
      rw [map_sum, Rat.cast_sum]
      exact sum_congr rfl fun j hj => by rw [map_mul, map_natCast, hz j hj, Rat.cast_mul, Rat.cast_natCast]
    obtain ⟨u,hu⟩ := hs
    obtain ⟨v,hv⟩ := ht.dvd (a := u)
    rw [hv, map_mul, ← d_rec] at hu
    simp only [map_sub, map_one, map_pow, map_ofNat, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_mul] at hu
    exact ⟨v, mul_left_cancel₀ (show (1 : ℂ)-2^n ≠ 0 by simpa using (ht.map A.subtype).ne_zero) hu⟩
end OddBernoulli
