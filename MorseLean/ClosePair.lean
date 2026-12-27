import MorseLean.JetBounds
import MorseLean.Plateau
noncomputable section
open Finset
namespace OddBernoulli.Jets
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a i j : ℕ} {c t : Γ}
theorem close_bound (hc : 0 < c) (hs : c < 1) (hp : 0 < t) (ht : t ≤ c)
    (hi : 1 ≤ i) (hl : i ≤ a) (hj : 3 ≤ j) (hk : 2^i ≤ j) :
    c*c^(a-i)*t^j < t*L c t a 1 := by
  have hn : i+2 ≤ j := by
    by_cases h : i = 1
    · omega
    have aux : ∀ m : ℕ, 2 ≤ m → m+2 ≤ 2^m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ]; omega
    exact (aux i (by omega)).trans hk
  have e : t^(j-3) ≤ c^(i-1) :=
    (pow_le_pow_left₀ hp.le ht _).trans (pow_le_pow_of_le_one hc.le hs.le (by omega))
  have h : t^j ≤ c^(i-1)*t^3 := by
    rw [← Nat.sub_add_cancel hj,pow_add]
    exact mul_le_mul_of_nonneg_right e zero_le'
  apply (mul_le_mul_of_nonneg_left h (zero_le' (a := c*c^(a-i)))).trans_lt
  have eq : c*c^(a-i)*(c^(i-1)*t^3) = c*(t*L c t a 1) := by
    unfold L
    rw [show a-1 = a-i+(i-1) by omega,pow_add,pow_one,pow_succ t 2]; ac_rfl
  rw [eq]
  have hpos : 0 < t*L c t a 1 := mul_pos hp (mul_pos (pow_pos hc _) (pow_pos hp _))
  simpa using mul_lt_mul_of_pos_right hs hpos

variable {A : ValuationSubring ℂ} {w : ℕ} {z : ℂ}
def S (n : ℕ) := Ico 2 (n+2)

theorem sums (x z : ℂ) (n : ℕ) (hf : (B n).eval x = 0)
    (hg : (B n).eval (x+z) = 0) (eq : (B (n+1)).eval x = (B (n+1)).eval (x+z)) :
    (∑ j ∈ S n, T x z n j) = -T x z n 1 ∧ (∑ j ∈ S n, T x z (n+1) j) = 0 := by
  unfold S
  constructor
  · rw [sum_Ico_eq_sub _ (by omega),sum_range_succ,expansion,sum_range_succ,sum_range_one]
    have hh : T x z n (n+1) = 0 := by simp [T,Cj]
    have h0 : T x z n 0 = 0 := by simp [T,Cj,hf]
    rw [hh,h0,hg]; ring
  · rw [sum_Ico_eq_sub _ (by omega),expansion,← eq,sum_range_succ,sum_range_one]
    simp [T,Cj,hf]

theorem quadratic (x z : ℂ) (n : ℕ) :
    2*T x z (n+1) 2 = ((n+1:ℕ):ℂ)*z*T x z n 1 := by
  have h := congrArg (fun k : ℕ => (k:ℂ)) (Nat.succ_mul_choose_eq n 1)
  simp only [Nat.cast_mul,Nat.succ_eq_add_one,show 1+1=2 from rfl,Nat.cast_ofNat] at h
  unfold T Cj
  rw [show n+1-2 = n-1 by omega]
  linear_combination -(2*(B (n-1)).eval x*z^2)*h

theorem close_pair (hA : ¬ IsUnit (2:A)) (hw : Odd w) (ha : 0 < a)
    (x : A) (hx : Class x (2^a*w)) (hp : 0 < A.valuation z) (ht : A.valuation z ≤ A.valuation 2)
    (hh : (∑ j ∈ S (2^a*w), T (A.subtype x) z (2^a*w) j) = -T (A.subtype x) z (2^a*w) 1)
    (hg : (∑ j ∈ S (2^a*w), T (A.subtype x) z (2^a*w+1) j) = 0) : False := by
  let n := 2^a*w
  let H := T (A.subtype x) z n
  let G := T (A.subtype x) z (n+1)
  let l := L (A.valuation 2) (A.valuation z) a 1
  have hm : 2 ∈ S n := mem_Ico.mpr ⟨le_rfl,by have := Nat.mul_pos (by positivity : 0 < 2^a) (odd_pos' hw); unfold n; omega⟩
  have he : A.valuation (H 2) = l := by
    unfold H T l L n
    rw [map_mul,map_pow]
    exact congrArg (fun v => v*A.valuation z^2) (lemma7 hA x hx hw (le_refl 1) ha).1
  have hpos : 0 < l := mul_pos (pow_pos (two_pos' A) _) (pow_pos hp _)
  have tail (j : ℕ) (hj : 3 ≤ j) (k : ℕ) (hk : k ∈ ({n,n+1} : Finset ℕ)) :
      A.valuation 2 * A.valuation (T (A.subtype x) z k j) < A.valuation z*l := by
    obtain ⟨i,hi,hl,hd,hb⟩ := pair_bound (z:=z) hA hw x ha (by omega : 2 ≤ j)
    apply (mul_le_mul_of_nonneg_left (hb k hk) zero_le').trans_lt
    rw [← mul_assoc]
    exact close_bound (two_pos' A) (small_two hA) hp ht hi hl hj hd
  have hr : A.valuation (∑ j ∈ (S n).erase 2, H j) < A.valuation (H 2) := by
    rw [he]
    apply A.valuation.map_sum_lt hpos.ne'
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have h2 := (mem_Ico.mp hj).1
    exact lt_of_mul_lt_mul_left ((tail j (by omega) n (by simp)).trans_le
      (mul_le_mul_of_nonneg_right ht hpos.le)) zero_le'
  have h1 := A.valuation.map_add_eq_of_lt_left hr
  change (∑ j ∈ S n, H j) = -H 1 at hh
  rw [add_sum_erase _ _ hm,hh,A.valuation.map_neg,he] at h1
  have h2 := congrArg A.valuation (quadratic (A.subtype x) z n)
  have ho := one_more ((even_power ha).mul_right w)
  change A.valuation (2*G 2) = A.valuation (((n+1:ℕ):ℂ)*z*H 1) at h2
  rw [map_mul,map_mul,map_mul,odd_val hA ho,one_mul,h1] at h2
  have hgp : 0 < A.valuation (G 2) := by
    refine lt_of_le_of_ne zero_le' fun e => (mul_pos hp hpos).ne ?_
    rw [← h2,← e,mul_zero]
  refine unique_sum (f:=G) hm hgp ?_ hg
  intro j hj hn
  have h := (mem_Ico.mp hj).1
  exact lt_of_mul_lt_mul_left ((tail j (by omega) (n+1) (by simp)).trans_eq h2.symm) zero_le'
end OddBernoulli.Jets
