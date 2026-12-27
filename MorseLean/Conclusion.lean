import MorseLean.Packets
import MorseLean.SquareCompare
noncomputable section
open IsLocalRing
namespace OddBernoulli
namespace Quad
open Digit
variable {A : ValuationSubring ℂ} {k w : ℕ} {a b g : A}

/-- A single shared critical value determines the residue class. -/
theorem recover (hA : ¬ IsUnit (2:A)) (hw : Odd w)
    (P : Packet A k w a g) (Q : Packet A k w b g) : residue A a=residue A b := by
  rw [← P.red,← Q.red]
  by_cases h : g+P.pair.other = g+Q.pair.other
  · have eq : P.m=Q.m := mul_left_cancel₀ (by norm_num : (2:A)≠0)
      (P.trace_eq.trans (h.trans Q.trace_eq.symm))
    exact compare_means hA P.x Q.x P.m hw P.center_eq Q.center_eq P.mean (eq.symm ▸ Q.mean)
  · have hm := Pair.force hA P.pair Q.pair h
    exact compare_squares hA P.x Q.x g hw P.center_eq Q.center_eq (P.split hm) (Q.split hm)

theorem recovery_quadratic (hA : ¬ IsUnit (2:A)) (hw : Odd w) (hn : 1<w) :
    Recovery A (2*w) := by
  intro x y hx hy eq
  obtain ⟨k,hk⟩ := Tower.exponent hw
  obtain ⟨c,hc⟩ := model_exists A hA
  have ev : c.F x 1 (2*w+1) = c.F y 1 (2*w+1) := by
    apply Subtype.ext
    change A.subtype _ = A.subtype _
    rw [Jets.liftF c hc,Jets.liftF c hc,eq]
  obtain ⟨P⟩ := packet hA hc hw hn hk x hx
  have h := packet hA hc hw hn hk y hy
  rw [← ev] at h
  obtain ⟨Q⟩ := h
  exact recover hA hw P Q
end Quad

theorem mainGoal_proved : MainGoal := by
  obtain ⟨A,hA⟩ := dyadic_exists
  exact (Digit.quadratic_reduction hA).mpr fun _ hw hn => Quad.recovery_quadratic hA hw hn

theorem odd_bernoulli_morse (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    Morse (B m) := mainGoal_proved m hm ho
end OddBernoulli
