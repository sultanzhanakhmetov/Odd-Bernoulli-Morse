import MorseLean

/- Restate the theorem directly in Mathlib notation. This statement does
   not refer to the local abbreviations B, Morse, or MainGoal. -/
theorem bernoulli_morse_explicit (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    let P := (Polynomial.bernoulli m).map (algebraMap ℚ ℂ)
    (∀ z : ℂ, P.derivative.eval z = 0 → P.derivative.derivative.eval z ≠ 0) ∧
    (∀ x y : ℂ, P.derivative.eval x = 0 → P.derivative.eval y = 0 →
      P.eval x = P.eval y → x = y) := by
  obtain ⟨hs, hi⟩ := OddBernoulli.odd_bernoulli_morse m hm ho
  exact ⟨hs, fun _ _ hx hy he => hi hx hy he⟩

#print axioms bernoulli_morse_explicit
