# Three-variable Rado boundedness (`minColours a ≤ 12`, and `≤ 4` for `|aᵢ| ≤ 8`)

This repository contains a standalone Lean 4.35.0 formalization of two results on homogeneous three-variable linear equations `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`) whose coefficients fail Rado's columns condition:

1. **Uniform 12-colour upper bound (`minColours a ≤ 12`):** Every non-Rado homogeneous three-variable linear equation admits a 12-colouring of the positive integers without monochromatic solutions (`avoidsColoring_twelve`, `minColours_le_twelve`). This halves the 2006 bound `minColours a ≤ 24` of Jacob Fox and Daniel J. Kleitman (*On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84-100, [DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004), Theorem 2) and improves v1.0.0 of this package (`minColours a ≤ 16`) by 4 colours, with no small-case enumeration or brute-force search.
2. **Four colours for small coefficients (`minColours a ≤ 4` for `0 < |aᵢ| ≤ 8`):** Every non-Rado homogeneous three-variable linear equation with nonzero integer coefficients satisfying `|a i| ≤ 8` admits a 4-colouring of the positive integers without monochromatic solutions (`avoidsColoring_four_of_coeff_le_eight`, `minColours_le_four_of_coeff_le_eight`). No such equation is 4-regular, extending the `1 ≤ a, b, c ≤ 5` range established by Yuan Chang, Jesús A. De Loera, and William J. Wesley ([arXiv:2210.03262](https://arxiv.org/abs/2210.03262), 2022).

Combined with the literature lower bound `minColours ![1, 2, -5] ≥ 4` (Guy, *Unsolved Problems in Number Theory*, 1994, E14, cited in Fox-Kleitman 2006, Section 1; an external literature fact not formalized in Lean here), the 12-colour bound narrows the known range for the sharp homogeneous three-variable threshold (`max minColours a`, Ben Green's Open Problem 21 / `Green21.green_21.variants.fox_kleitman_sharp`) from `[4, 24]` (previously `[4, 16]` in v1.0.0) to `[4, 12]`. Fox-Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including inhomogeneous equations, whose upper bound `36` from Theorem 3(1) is unchanged.

## Main statements

The definitions `RadoCondition` and `minColours` match `Green21.RadoCondition` and `Green21.minColours` from `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`):

- `RadoCondition a`: `∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0`.
- `AvoidsColoring a r`: `∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0`.
- `minColours a`: `sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}`.

The six compared theorems in [comparator.json](comparator.json) are:

1. `RadoBoundedness.avoidsColoring_twelve`: for every `a : Fin 3 → ℤ` with `¬ RadoCondition a`, `AvoidsColoring a 12` holds. This directly exhibits the witnessing 12-colouring `col : ℕ → Fin 12` and rules out `sInf` vacuity.
2. `RadoBoundedness.minColours_le_twelve`: for every `a : Fin 3 → ℤ` with `¬ RadoCondition a`, `minColours a ≤ 12`.
3. `RadoBoundedness.avoidsColoring_sixteen`: backward-compatible 16-colour witnessing theorem from v1.0.0.
4. `RadoBoundedness.minColours_le_sixteen`: backward-compatible 16-colour bound from v1.0.0.
5. `RadoBoundedness.avoidsColoring_four_of_coeff_le_eight`: for every `a : Fin 3 → ℤ` with `∀ i, a i ≠ 0 ∧ |a i| ≤ 8` and `¬ RadoCondition a`, `AvoidsColoring a 4` holds.
6. `RadoBoundedness.minColours_le_four_of_coeff_le_eight`: for every such `a : Fin 3 → ℤ`, `minColours a ≤ 4`.

`RadoBoundedness/MainBound.lean` also includes the immediate corollaries `minColours_le_fifteen` (`minColours a ≤ 15`) and `minColours_le_twentyFour` (`minColours a ≤ 24`).

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module (`RadoCondition`, `AvoidsColoring`, `minColours`, and the six compared theorems with `sorry`).
- `Solution.lean`: imports `RadoBoundedness` and supplies complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `RadoBoundedness.lean`: root library module re-exporting the 12-colour bound (`MainBound`) and the 4-colour small-coefficient bound (`FourColours.Main`).
- `RadoBoundedness/Defs.lean`: core definitions (`RadoCondition`, `AvoidsColoring`, `minColours`, `AvoidsThree`, `NonRadoThree`) and invariance lemmas under negation, nonzero scaling, and coordinate permutations.
- `RadoBoundedness/PadicColoring.lean`: Cayley 3-colouring, greedy 4-colouring of the 3-generator difference graph on `ℕ`, Fox-Kleitman Lemma 4 (`avoidsThree_of_distinct_vp`), 3-fold circular strengthenings of Fox-Kleitman Lemmas 5 and 6 (`avoidsThree_of_two_equal_vp`, `avoidsThree_of_one_pos_vp`), and prime-by-prime aggregation at `M = 12` (`three_inequalities_of_not_avoids_twelve`).
- `RadoBoundedness/ArchimedeanColoring.lean`: two-base product logarithmic 12-colourings `prodLogCol` (`3 × 4` and `4 × 3`) and single-base logarithmic 12-colourings `logCol 12 R` (`k = 0` and two-sided `k = 1`, with no infinite covering loop).
- `RadoBoundedness/MainBound.lean`: normalization to coprime sorted triples with `0 < a₁`, exact algebraic contradictions against the three `M = 12` prime-product inequalities across all five sign and size configurations, and the top-level theorems `avoidsColoring_twelve`, `minColours_le_twelve`, `minColours_le_fifteen`, `avoidsColoring_sixteen`, `minColours_le_sixteen`, and `minColours_le_twentyFour`.
- `RadoBoundedness/FourColours/Basic.lean`: `FourGood a b c` (`AvoidsThree a b (-c) 4`) and list bookkeeping lemmas.
- `RadoBoundedness/FourColours/PadicClass.lean`: `p`-adic class colourings `(v_p(n) mod m, (n / p ^ v_p(n)) mod p ^ k)`, the Boolean checker `padicCheck`, and its soundness theorem `padicColour_not_monochromatic`.
- `RadoBoundedness/FourColours/LogClass.lean`: digit-count colourings `Nat.log R n mod M` with `R ∈ {2, 3, 7}` for the four equations `3x + 6y = z`, `7x + 8y = z`, `x + 2y = 6z`, and `x + 8y = 3z`.
- `RadoBoundedness/FourColours/Certificates.lean`: 187 theorems covering every coprime non-regular equation `a x + b y = c z` with `1 ≤ a ≤ b ≤ 8` and `1 ≤ c ≤ 8` (183 checked by Lean's kernel via `decide +kernel`, plus the 4 equations from `LogClass`).
- `RadoBoundedness/FourColours/Main.lean`: reduction of arbitrary non-Rado triples with `0 < |aᵢ| ≤ 8` to the 187 normalized equations (`coverCheck_eq_true` via `decide +kernel`) and the top-level theorems `avoidsColoring_four_of_coeff_le_eight` and `minColours_le_four_of_coeff_le_eight`.
- `comparator.json`: Palomar Comparator configuration for the six compared theorems.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof note with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for a self-contained mathematical exposition of both theorems.

### 12-colour upper bound

Lowering the uniform bound from 24 (and 16 in v1.0.0) to 12 combines three elements:

1. **Three `M = 12` prime-product inequalities (`RadoBoundedness/PadicColoring.lean`):** Packing the `Fin 3` Cayley colour additively into a circular valuation block colouring `n ↦ ((3 * v_p(n)) / A + C₁(u_p(n))) mod M` raises the valuation tolerances in Lemmas 5 and 6 to `3 L ≤ (M - 3) d` and `(M - 3) L ≤ (M - 6) C`. At `M = 12`, failure at every prime `p` produces three exact integer product inequalities (`Q_sym`, `Q_S12`, `Q_hi23`) linking `|aᵢ|`, `|aᵢ + aⱼ|`, and `|a₁ + a₂ + a₃|`. As an unformalized heuristic remark within this linear prime-by-prime large-valuation framework, `M = 12` is the exact degree-balance cutoff: summing the six valuation-pattern constraints at palette size `M` forces `3 · deg(RHS) ≥ (12 / (M - 3) + (M - 3) / (M - 6)) · deg(LHS)`, which gives `17/6 < 3` at `M = 12` and `31/10 > 3` at `M = 11`.
2. **Two-base product and two-sided `k = 1` logarithmic 12-colourings (`RadoBoundedness/ArchimedeanColoring.lean`):** Factoring `12 = 3 × 4 = 4 × 3` gives independent logarithmic colourings `n ↦ (⌊log_{R₁} n⌋ mod M₁, ⌊log_{R₂} n⌋ mod M₂)` on two scales at once. Combined with single-base `logCol 12 R` at `k = 0` and two-sided `k = 1` (with no infinite covering loop), these eliminate every large-ratio mixed-sign regime.
3. **Algebraic contradictions on all surviving bounded-ratio bands (`RadoBoundedness/MainBound.lean`):** Exact integer inequalities, weighted AM-GM bounds, and finite monotone rational box partitions contradict `Q_sym`, `Q_S12`, or `Q_hi23` across all five sign and size configurations.

### 4-colour bound for coefficients up to 8

Any non-Rado triple with `0 < |aᵢ| ≤ 8` is either all-same-sign (trivially 1-colourable) or reduces by global negation, coordinate permutation, and division by the greatest common divisor to one of 187 coprime non-regular equations `a x + b y = c z` with `1 ≤ a ≤ b ≤ 8` and `1 ≤ c ≤ 8`. Four of these equations are coloured by digit counts `Nat.log R n mod M` (`R ∈ {2, 3, 7}`, `M ∈ {3, 4}`). The other 183 are coloured by finite tables on `p`-adic classes `(v_p(n) mod m, (n / p ^ v_p(n)) mod p ^ k)`. The soundness theorem `padicColour_not_monochromatic` proves that a table passing `padicCheck` admits no monochromatic positive solution, and Lean's kernel evaluates both `padicCheck` and `coverCheck` via `decide +kernel` without introducing compiler-trust axioms.

## Literature, prior art, and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/967c5904d87203cc43a0052314321df785a93127/TruthMines/RadoBoundedness) (commit `967c5904d87203cc43a0052314321df785a93127`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Jacob Fox and Daniel J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84-100 ([DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004)), proved `minColours a ≤ 24` (Theorem 2, for the positive integers and the nonzero rationals). Their Problem 1 (Section 6.3) concerns the general threshold `k(1, 3) ∈ [4, 36]` including inhomogeneous equations, whose upper bound `36` from Theorem 3(1) is unchanged here. The lower bound `minColours ![1, 2, -5] ≥ 4` (Guy, *Unsolved Problems in Number Theory*, 1994, E14, cited in Fox-Kleitman 2006, Section 1) is an external literature fact not formalized here.
- Yuan Chang, Jesús A. De Loera, and William J. Wesley, *Rado Numbers and SAT Computations* ([arXiv:2210.03262](https://arxiv.org/abs/2210.03262), October 2022), noted that it is not known whether 24 is best possible or whether any non-regular homogeneous three-variable equation is 4-regular, and proved that no non-regular equation with `1 ≤ a, b, c ≤ 5` is 4-regular.
- Ben Green's Open Problem 21 is formalized in `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`).
- Existing Lean 4 formalizations of Fox-Kleitman's 24-colour bound include `lefttosolve2/open-math-agents` and `yooeonwoo/green-open-problem-21-lean`.
- Review status: `agent-reviewed`. Independent cross-vendor AI audits were performed by Claude Code for the 12-colour upper bound and by Gemini for the 4-colour small-coefficient bound, in addition to standalone packaging and literature checks. No independent human mathematical peer review has been performed.

## Building and verifying

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
