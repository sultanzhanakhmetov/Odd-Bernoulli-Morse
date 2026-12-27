# Odd Bernoulli Polynomials Are Morse — Lean 1.0.1

Formalization of the main theorem of Sultan Zhanakhmetov, [Hexagon 2612.06759v1](https://hexagonmath.org/pdf/2612.06759v1).
Developed with ChatGPT. Lean 4.24.0 and Mathlib v4.24.0.

## Status

The declaration `OddBernoulli.mainGoal_proved : OddBernoulli.MainGoal`
proves the full assertion over ℂ. Its expanded form is

```lean
theorem odd_bernoulli_morse (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    Morse (B m) := mainGoal_proved m hm ho
```

Here B is Mathlib's Bernoulli polynomial mapped from ℚ to ℂ. Morse requires
a nonzero second derivative at each zero of the first derivative and
injectivity of the polynomial on that critical set. There are no local
hypotheses in the result. Start with Basic.lean and Conclusion.lean.
The formal proof uses an alternative local argument in the quadratic case.

## Files and relation to the paper

* Basic, Identities, Translation, Dyadic, Cubic — setup, reflection and duplication,
  equations (3)–(5), and the full case m = 3.
* Expansion — exact expansion by duplication, existence of a valuation subring A
  of ℂ in which 2 is a nonunit (via the localization of ℤ at 2), and integrality
  of 2B_j at zero by induction. Here the local ring is chosen algebraically,
  independently of the usual complex absolute value.
* Congruences and Model — integral lifts of 2^j B_j, polynomial formulas (1)
  and (2), and their homogeneous versions. In detail, `model_exists` constructs
  a scale s for every such A. `Scale.poly_map` identifies its polynomial with
  2B_n under the inclusion A → ℂ. `Scale.poly_even`, `Scale.poly_odd` and
  `Scale.poly_four` exhibit remainders 2Q or 4Q with Q in A[X].
  The element s.third satisfies 3 s.third = 1.
* Edge and Partition — for N = 2^a w with a positive and w odd, each exterior
  root α has multiplicative valuation |α⁻¹|^(2^a) = |2|. This is v(α) = −1/2^a
  in additive notation with v(2) = 1. Each integral root is a unit with residue
  1/(η−1), where η^w = 1 and η ≠ 1.
* Integral and Simplicity — exclusion of a common root of B_N and B_{N−1}
  and the consequence for all complex critical points.
* Reciprocal and Counts — exact counts. The label is the residue of 1/α.
  `invA_root` proves the default branch of invA is never used on these roots.
  By `cluster_zero`, label 0 means a nonintegral root. By `cluster_integral`,
  the label in a unit class is the inverse of its usual residue. `each_class`
  counts exactly 2^a roots with label η−1 for every η^w = 1, including η = 1.
  `outside_count` states that special case separately. Counts are on the original
  complex root multiset, proved to have no repetitions.

## Section 4 (checkpoint 0.3)

All statements use any valuation subring A of ℂ in which 2 is a nonunit.
Write |x| for A.valuation x, c = |2|, M = 2^a, N = M w with w odd.
A larger additive valuation means a smaller multiplicative value.
The letter P denotes the evaluated reciprocal expression. Its argument is
nonzero wherever the valuation hypothesis holds.

* Values.lean, Lemma 4. For m = 2^b k with k odd, two_units gives an integral
  lift of P_m(y) as 2l + y^(2^b) u, with both units reducing to 1.
  Under |y|^M = c, lemma4 compares the summands. P_multiple handles every
  multiple of M including zero. P_bound and P_odd are the two corollaries.
* Relative.lean. For distinct exterior roots take y = 1/α and u = β/α − 1.
  The same two-unit decomposition gives |u| < 1 by reduction of the ratio.
  taylor_sum is the scaled polynomial identity with all terms included.
* Peaks.lean. W(c,d,q,a,i) = c^(a−i) d^(2^i) q. If no adjacent pair ties,
  peak gives a unique maximum. The valuation inequality in tie then excludes
  a vanishing sum when the maxima are attained at the indicated powers of two
  and all intervening indices are strictly dominated.
* Distances.lean, Lemma 5. For H = 2B_N, use d = |y||u| and q = 1.
  A tie forces (|y||u|)^(2^i) = c for some 0 ≤ i < a.
  Equivalently v(u) = 2^(−i) − 2^(−a) in additive notation.
* Separation.lean, Proposition 6. For G = 2B_{N+1}, the constant term
  cancels and the linear coefficient vanishes. Use d = |u| and q = |y|.
  A tie would give |u|^(2^s) = c with 1 ≤ s < a, excluded by no_tie.
  outside_G proves |2|^w |G(α)| = 1. outside_injOn removes the scaling
  and factorization of the index. It applies to all even N ≥ 2.

## Section 5 and equation (16) (checkpoint 0.4)

New results are in OddBernoulli.Jets. Section 5 of v1 treats two integral
roots with the SAME residue. Section 6 considers DIFFERENT residues.

* IntegralJets.lean proves lemma7 for any integral center satisfying
  Class x N, i.e. b^N = (b+1)^N in the residue field, where b is the
  residue of x. The coefficient Cj x n j is the j-th coefficient of
  2B_n(x+Z). The equivalent strict inequality avoids dividing by a
  nonunit in the valuation ring. ResidueValues.lean also proves the literal
  quotient statement lemma7_residue, including its integrality.
* JetBounds.lean proves exact Taylor summation and joint bounds on H and G
  at all indices j ≥ 2. Here H = 2B_N and G = 2B_{N+1}.
* Plateau.lean locates the possible largest terms of c^(a-i)t^(2^i)
  at two consecutive indices, where c = |2| and t = |z|, z the root difference.
* ClosePair.lean treats 0 < t ≤ c directly. The H sum from index 2
  has magnitude given by its quadratic term. The exact derivative identity
  then gives the size of the quadratic G term. Every later G term is smaller.
* FarPair.lean treats c < t < 1 by forming G − R_{i+1} H on indices ≥ 2,
  where R_s = x + (x+1)^(2^s) and i is the first maximizing exponent.
  Its term at 2^i strictly dominates, because consecutive R_s differ
  by a unit. The omitted linear H term is too small to cancel it.
  This proves proposition8 directly, without needing (15) as a separate result.
  The statement uses B_N and B_{N+1} without the common factor 2.
* ResidueValues.lean proves value16 and different_powers. If b and d
  are distinct residues, b^N ≠ d^N is sufficient to separate the values.

## Section 6 (checkpoint 0.5)

All new declarations are in OddBernoulli.Digit.

* FourMorse.lean proves morse_four_mul_add_one without any hypotheses on
  roots or valuation rings. Assembly.lean combines the simple-root theorem,
  exterior injectivity, mixed separation, and Proposition 8. The remaining
  property Recovery A n says equal values at integral roots force equal residues.
  For any dyadic A, quadratic_reduction proves MainGoal is equivalent to
  Recovery A (2*w) for all odd w > 1.
* SecondDigit.lean constructs D = A/(2𝔪), with 𝔪 the maximal ideal of A.
  In D, 2x = 2y iff x and y have the same residue. Data.uniq proves that
  units with the same residue and the same odd power coincide.
* FrobeniusPeriod.lean gives a common q = 2^(k+1) fixing the residues.
  ModFourJets.lean reduces the Bernoulli identities for 4 | N.
  Recovery.lean and Value17.lean prove (17) directly in D. Set X = x^M
  and Y = (x+1)^M. Then X^w + Y^w = 0, G = -X^w, and Y^q-X^q = Y-X.
  Comparing odd powers yields Y^q X = -X^q Y. This gives G^q = G(1+2X).
  Equivalently G = u(1+2X) with u^q = u and residue b^N. There is no
  assumption of a Teichmüller lift on the original field. Equal values
  force equal residues by cancellation and injectivity of Frobenius.
* QuadraticTrace.lean, MeanJets.lean, MeanFormula.lean and LocalMean.lean
  prove the calculation of Lemma 9 from the specified local hypotheses.
  For the center x with x^N = (x+1)^N, write u+v = 2s and uv = 2p.
  Given (8) as divisibilities modulo 2 and H₀ ≡ 2pH₂ modulo 4 from (10),
  mean_of_local_data gives an integral mean m of the two actual scaled
  Bernoulli values with m ≡ x^N(1+2x) modulo 4. The model parameter c
  with property hc is supplied by model_exists.
* CompareMeans.lean proves compare_means. Two centers satisfying the
  stated congruences for a common mean have the same residue.

## Quadratic classes and conclusion (1.0)

* Centers constructs a center x and a second root in each occupied integral
  class for N = 2w, w odd and greater than one. Write the roots as x+u, x+v.
* Tower, Saturated and CenterCore construct the intersection of the descending
  subrings obtained by requiring (z^q−z)/2 to lie in the preceding subring,
  with q a power of 2 congruent to 1 modulo w. This intersection contains
  the centers. A member of residue zero can be divided by 2 inside it.
  The cancellation theorem sat applies when the multiplier divides a power of 2.
* Horner and PairCore reduce modulo Z²−(u+v)Z+uv and prove membership of
  s=(u+v)/2 and p=uv/2 in this intersection. LocalDigits and LemmaThree
  prove the local divisibilities used for the mean, including the mod 4 condition.
* PairValues proves a dichotomy. If two pairs share a scaled value g
  and have different sums, the difference of products equals g times the
  difference of sums. Algebraicity permits cancellation in the intersection.
  The affine expression in u then puts u in the intersection too.
* SplitDigit gives g ≡ x^N(1+2x²) modulo 4 in that case. SquareCompare
  recovers the residue from its square. In the equal-sums case the means
  already agree, so CompareMeans applies directly.
* Packets supplies these data for every integral root. Conclusion proves
  recovery_quadratic and combines it with quadratic_reduction.

## Earlier proof choices

For simplicity the proof does not assume a theorem of Dilcher. It avoids
the local quadratic splitting argument of Section 3. If x is a common integral
root, put y = x+1, N = 2k and work first in A/(2), which may have nilpotents.
The two root equations imply x^N = y^N and x^(N−2)y = xy^(N−2).
Since x is a unit they imply x³ = y³, then x^k = y^k by cancellation.
Lifting gives x^N + y^N ≡ 2x^N modulo 4. Substituting in (2), dividing by 2
in A and reducing in the residue field forces the residue of x^N to vanish.
Exterior common roots are impossible by the incompatible inverse valuations.

For counts we reduce the homogeneous reciprocal polynomial at (1,Y).
The result is ((1+Y)^w+1)^(2^a). The inner polynomial has simple roots.
The proof compares multisets under reduction, using the degree bound and the
already proved simplicity. This counting argument requires no classification of ramification degrees.

## Reproduction

In a fresh copy with elan, Git, Bash and network access, run

```sh
lake update
lake exe cache get Mathlib.NumberTheory.BernoulliPolynomials Mathlib.Data.Complex.Basic Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.LinearCombination Mathlib.Data.Nat.Choose.Lucas Mathlib.NumberTheory.Padics.PadicVal.Basic Mathlib.RingTheory.Int.Basic Mathlib.RingTheory.Valuation.LocalSubring Mathlib.RingTheory.Localization.AtPrime.Basic Mathlib.RingTheory.LocalRing.ResidueField.Basic Mathlib.Tactic.FieldSimp Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.Algebra.Polynomial.FieldDivision
bash verify.sh
```


## Verification of the statement

Statement.lean spells out both conclusions using Mathlib's Bernoulli
polynomial directly. Its proof uses the main theorem of the project.
This is a check of the statement, not a second proof of it.

The GitHub Actions workflow is at .github/workflows/verify.yml.
Put this directory's contents at the repository root, including .github.
The workflow runs on pushes, pull requests and manual dispatch.
It compiles every project module with warnings treated as errors and checks
the axiom reports for mainGoal_proved, odd_bernoulli_morse and
bernoulli_morse_explicit. The expected output is pinned to Lean 4.24.0.
The bundled audit records the local check. See the Actions tab for CI results.

The bundled audit.log is from a clean rebuild of the project sources
extracted from MorseLean-v1.0.zip, with the previously installed Lean
toolchain and Mathlib dependencies. The local run set LEAN_PATH directly
to those dependencies and an empty project output directory in place of
the lake env lookup. The build did not reuse any project .olean files.
The final statement was checked against this rebuild. The source hashes
in SHA256SUMS cover the project, toolchain selection, workflow and scripts.
No compiled modules are distributed.
