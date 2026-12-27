import MorseLean.MeanFormula
noncomputable section
open Finset
namespace OddBernoulli.Digit
variable {A : ValuationSubring ℂ} {w : ℕ}

/-- Lemma 9 from the local data of Lemma 3. The center satisfies
    (x+1)^N = x^N. The congruence is in A modulo 4, with U=x^N. -/
theorem mean_of_local_data (c : Scale A) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (x u v s p : A) (hw : Odd w)
    (hx : x^(2*w) = (x+1)^(2*w))
    (hs : u+v = 2*s) (hp : u*v = 2*p)
    (hs' : 2 ∣ s-(x*(x+1)+1)) (hp' : 2 ∣ p-((x*(x+1))^2+x*(x+1)+1))
    (h10 : 4 ∣ c.F x 1 (2*w) - 2*p*jet c x (2*w) 2) :
    ∃ m : A, 2*A.subtype m =
      2*(B (2*w+1)).eval (A.subtype (x+u)) + 2*(B (2*w+1)).eval (A.subtype (x+v)) ∧
      4 ∣ m-x^(2*w)*(1+2*x) := by
  let n := 2*w
  have hn : 2 ≤ n := by unfold n; have := odd_pos' hw; omega
  let g := jet c x (n+1)
  have h1 : g 1 = ((n+1:ℕ):A)*c.F x 1 n := by simp [g,jet]
  have hd : 4 ∣ g 1-3*g 3*(2*p) := by
    obtain ⟨r,hr⟩ := h10
    refine ⟨((n+1:ℕ):A)*r,?_⟩
    rw [h1,show 3*g 3 = _ from third_jet c x hn]
    change c.F x 1 n - 2*p*jet c x n 2 = 4*r at hr
    linear_combination ((n+1:ℕ):A)*hr
  obtain ⟨r,hr⟩ := trace_core g (n+1+1) (by omega) hs hp hd
  conv_lhs at hr => lhs; simp only [mul_add,sum_add_distrib]
  unfold g at hr
  rw [jet_sum c hc,jet_sum c hc] at hr
  obtain ⟨b,hb⟩ := correction c x hn (even_two.mul_right w) (choose_odd hw) hx hs' hp'
  refine ⟨x^n*(1+2*x)+4*(r+b),?_,⟨r+b,by unfold n; ring⟩⟩
  rw [← Jets.liftF c hc,← Jets.liftF c hc,← map_add,← map_ofNat A.subtype 2,← map_mul]
  apply congrArg A.subtype
  change 2*(x^n*(1+2*x)+4*(r+b)) = c.F (x+u) 1 (n+1)+c.F (x+v) 1 (n+1)
  linear_combination -hr - 2*hb
end OddBernoulli.Digit
