module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Lattice.Nat

/-!
# Three-Variable Rado Boundedness (`minColours a ≤ 12`, and `≤ 4` for `|aᵢ| ≤ 8`)

A homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`)
satisfies **Rado's condition** (`RadoCondition a`) if some nonempty subset of its coefficients
sums to zero. By Richard Rado's 1933 regularity theorem, an equation with nonzero coefficients is
partition regular over the positive integers if and only if it satisfies `RadoCondition a`.

For every tuple `a : Fin k → ℤ` failing `RadoCondition a`, let `minColours a` denote the least
number of colours `r` such that `ℕ` can be `r`-coloured without a monochromatic positive solution
to `∑ i, a i * x i = 0`. Rado's boundedness conjecture asks whether `minColours a` is uniformly
bounded as a function of `k`. For `k = 3`, Jacob Fox and Daniel J. Kleitman (*On Rado's
boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, Theorem 2) proved
`minColours a ≤ 24` for the positive integers (and even the nonzero rationals); Ben Green's Open
Problem 21 (`green_21.variants.fox_kleitman_sharp`) asks for the sharp constant in the homogeneous
case, whereas Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]`
including inhomogeneous equations.

The definitions `RadoCondition` and `minColours` match `Green21.RadoCondition` and
`Green21.minColours` from `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/21.lean`).

This challenge states six theorems:
1. `avoidsColoring_twelve`: Every `a : Fin 3 → ℤ` failing `RadoCondition a` admits an explicit
   12-colouring of `ℕ` avoiding monochromatic positive solutions (`AvoidsColoring a 12`).
2. `minColours_le_twelve`: Every `a : Fin 3 → ℤ` failing `RadoCondition a` satisfies
   `minColours a ≤ 12`, halving Fox–Kleitman's 24-colour upper bound.
3. `avoidsColoring_sixteen`: Backward-compatible 16-colour witnessing theorem from v1.0.0.
4. `minColours_le_sixteen`: Backward-compatible 16-colour upper bound from v1.0.0.
5. `avoidsColoring_four_of_coeff_le_eight`: Every `a : Fin 3 → ℤ` with nonzero coefficients
   satisfying `|a i| ≤ 8` and failing `RadoCondition a` admits a 4-colouring of `ℕ` avoiding
   monochromatic positive solutions (`AvoidsColoring a 4`).
6. `minColours_le_four_of_coeff_le_eight`: Every such `a : Fin 3 → ℤ` satisfies
   `minColours a ≤ 4`, so no non-regular homogeneous three-variable equation with coefficients of
   absolute value at most 8 is 4-regular.
-/

@[expose] public section

namespace RadoBoundedness

open Finset

/-- The coefficients `a₁, …, aₖ` satisfy Rado's condition if some nonempty subset sums to zero. -/
def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

/-- There exists an `r`-colouring of `ℕ` avoiding monochromatic positive solutions to
`∑ i, a i * x i = 0`. -/
def AvoidsColoring {k : ℕ} (a : Fin k → ℤ) (r : ℕ) : Prop :=
  ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0

/-- The least number of colours required to colour `ℕ` without a monochromatic positive solution
to `∑ i, a i * x i = 0`. -/
noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}

/-- Every non-Rado homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0`
admits a 12-colouring of `ℕ` without monochromatic positive solutions. -/
theorem avoidsColoring_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    AvoidsColoring a 12 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0`
satisfies `minColours a ≤ 12`, halving Fox–Kleitman (2006)'s 24-colour upper bound. -/
theorem minColours_le_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 12 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0`
admits a 16-colouring of `ℕ` without monochromatic positive solutions (v1.0.0 compatibility). -/
theorem avoidsColoring_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    AvoidsColoring a 16 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0`
satisfies `minColours a ≤ 16` (v1.0.0 compatibility). -/
theorem minColours_le_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 16 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation with nonzero coefficients of absolute
value at most 8 admits a 4-colouring of `ℕ` without monochromatic positive solutions. -/
theorem avoidsColoring_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : AvoidsColoring a 4 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation with nonzero coefficients of absolute
value at most 8 satisfies `minColours a ≤ 4`. -/
theorem minColours_le_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : minColours a ≤ 4 := by
  sorry

end RadoBoundedness
