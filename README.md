# Three-variable Rado boundedness (`minColours a ≤ 16`)

This repository contains a standalone Lean 4.35.0 formalization proving that every homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`) whose coefficients fail Rado's columns condition admits a **16-colouring** of the positive integers without monochromatic solutions (`minColours a ≤ 16`).

This sharpens the 2006 upper bound `minColours a ≤ 24` of Jacob Fox and Daniel J. Kleitman (*On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, [DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004), Theorem 2) by **8 colours**. Combined with the literature lower bound `minColours ![1, 2, -5] ≥ 4` (Guy, *Unsolved Problems in Number Theory*, 1994, E14, cited in Fox–Kleitman 2006, p. 2, an external literature fact not formalized in Lean here), this narrows the known range for the sharp homogeneous three-variable threshold (`max minColours a`, asked in Ben Green's Open Problem 21 / `Green21.green_21.variants.fox_kleitman_sharp`) from `[4, 24]` to `[4, 16]`, with no small-case enumeration or brute-force search. (Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including inhomogeneous equations, whose upper bound `36` is unchanged.)

## Main statements

The definitions `RadoCondition` and `minColours` match `Green21.RadoCondition` and `Green21.minColours` from `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`):

- `RadoCondition a`: `∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0`.
- `AvoidsColoring a r`: `∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0`.
- `minColours a`: `sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}`.

The two compared theorems in `comparator.json` are:

1. `RadoBoundedness.avoidsColoring_sixteen`: for every `a : Fin 3 → ℤ` with `¬ RadoCondition a`, `AvoidsColoring a 16` holds (directly exhibiting the witnessing `16`-colouring `col : ℕ → Fin 16` and eliminating any `sInf` vacuity doubt).
2. `RadoBoundedness.minColours_le_sixteen`: for every `a : Fin 3 → ℤ` with `¬ RadoCondition a`, `minColours a ≤ 16`.

`RadoBoundedness/MainBound.lean` also includes the immediate corollary `minColours_le_twentyFour` (`minColours a ≤ 24`).

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module (`RadoCondition`, `AvoidsColoring`, `minColours`, and the two compared theorems with `sorry`).
- `Solution.lean`: imports `RadoBoundedness` and supplies complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `RadoBoundedness/Defs.lean`: core definitions (`RadoCondition`, `AvoidsColoring`, `minColours`, `AvoidsThree`, `NonRadoThree`) and invariance lemmas under negation, nonzero scaling, and coordinate permutations.
- `RadoBoundedness/PadicColoring.lean`: Cayley 3-colouring, greedy 4-colouring of the 3-generator difference graph on `ℕ`, Fox–Kleitman Lemma 4 (`avoidsThree_of_distinct_vp`), 3-fold circular strengthenings of Fox–Kleitman Lemmas 5 and 6 (`avoidsThree_of_two_equal_vp`, `avoidsThree_of_one_pos_vp`), and prime-by-prime aggregation at `M = 16` (`three_inequalities_of_not_avoids_sixteen`).
- `RadoBoundedness/ArchimedeanColoring.lean`: multi-scale logarithmic 16-colourings `n ↦ ⌊log_R n⌋ mod 16` covering three wide coefficient-ratio regimes (`avoidsThree_arch_one_pos_two_neg`, `avoidsThree_arch_two_pos_large_neg`, `avoidsThree_arch_alternating_signs`).
- `RadoBoundedness/MainBound.lean`: normalization to coprime sorted triples with `0 < a₁`, exact integer contradictions against the three `p`-adic product inequalities across all remaining bounded-ratio regimes, and the top-level theorems `avoidsColoring_sixteen`, `minColours_le_sixteen`, and `minColours_le_twentyFour`.
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof note with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for a self-contained mathematical exposition of the complete proof. The improvement from `24` to `16` comes from two structural tightenings over Fox–Kleitman (2006):

1. **3-fold circular `p`-adic colourings (`RadoBoundedness/PadicColoring.lean`):** Instead of taking a direct product of a valuation colouring with a 3-colouring of `(ℤ / p^{e+1} ℤ)ˣ` (which multiplies the palette size by 3), we pack the `Fin 3` Cayley colour additively into a circular block colouring `n ↦ ((3 * v_p(n)) / A + C₁(u_p(n))) mod M`. This raises the valuation tolerance to `3 L ≤ (M - 3) d` (Lemma 5) and `(M - 3) L ≤ (M - 6) C` (Lemma 6). At `M = 16`, failure at every prime `p` yields three exact integer product inequalities linking `|aᵢ|`, `|aᵢ + aⱼ|`, and `|a₁ + a₂ + a₃|`.
2. **Multi-scale logarithmic 16-colourings (`RadoBoundedness/ArchimedeanColoring.lean`) and integer contradictions (`RadoBoundedness/MainBound.lean`):** Choosing the logarithmic base `R > 1` adaptively (including overlapping covering families with step `+16` in the exponent) eliminates all triples outside narrow bounded-ratio bands in the mixed-sign regimes. Every remaining band, together with the sub-additive two-positive regime, contradicts one of the three `p`-adic product inequalities by exact integer arithmetic.

## Literature, prior art, and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/22a9a8fc9668077dae2d45161481c759ca309def/TruthMines/RadoBoundedness) (commit `22a9a8fc9668077dae2d45161481c759ca309def`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Jacob Fox and Daniel J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100 ([DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004)), proved `minColours a ≤ 24` (Theorem 2, for the positive integers and even the nonzero rationals). Their Section 6.3 / Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including inhomogeneous equations (whose upper bound `36` from Theorem 3(1) is unchanged here). The lower bound `minColours ![1, 2, -5] ≥ 4` (Guy, *Unsolved Problems in Number Theory*, 1994, E14, cited in Fox–Kleitman 2006, p. 2) is an external literature fact not formalized here.
- Yuan Chang, Jesús A. De Loera, and William J. Wesley, *Rado Numbers and SAT Computations* ([arXiv:2210.03262](https://arxiv.org/abs/2210.03262), October 2022), noted in their introduction that *"it is not known if 24 is the best possible bound. There are no known examples of a nonregular linear homogeneous equation in three variables that is 4-regular."* All 27 OpenAlex citing works of Fox–Kleitman (2006) were checked with no prior improvement below 24 found (3 dissertations from 2009, 2013, and 2014 remain unread).
- Ben Green's Open Problem 21 is formalized in `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`).
- Existing Lean 4 formalizations of Fox–Kleitman's 24-colour bound include `lefttosolve2/open-math-agents` and `yooeonwoo/green-open-problem-21-lean`. This package proves the strictly stronger 16-colour upper bound (8 fewer colours).
- Review status: `agent-reviewed` (independent Claude Code build, statement-alignment, and axiom audit, plus Antigravity packaging and literature audit; no independent human mathematical peer review has been performed).

## Building and verifying

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
