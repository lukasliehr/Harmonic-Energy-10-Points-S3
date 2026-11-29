module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The harmonic energy of ten points on the three-sphere: the statement

This file contains the statement of the theorem and nothing else. It uses the real numbers, finite sums, the
square root, the cosine and the orthogonal group of Mathlib, and no file of the library `CAP`.

**The two configurations.**

* `Pstar`, the *Petersen configuration*: the ten points that correspond to the two-element subsets of a set of
  five elements, in the order `01, 02, 03, 04, 12, 13, 14, 23, 24, 34`; they are the midpoints of the edges of a
  regular simplex of `ℝ⁴`, projected to the unit sphere. Two of them have the inner product `-2 / 3` if their
  subsets are disjoint, and `1 / 6` otherwise.
* `Qstar`, *two orthogonal pentagons*: the points `0, …, 4` are the vertices
  `(cos (2 π k / 5), sin (2 π k / 5), 0, 0)` of a regular pentagon on a great circle, and the points `5, …, 9`
  are the vertices `(0, 0, cos (2 π k / 5), sin (2 π k / 5))` of a regular pentagon on the great circle of the
  orthogonal plane.

**The theorem** (`Harmonic10`). Each of the two configurations consists of ten distinct points of the unit sphere
of `ℝ⁴` and has the harmonic energy `45 / 2`, and `Qstar` does not arise from `Pstar` by an orthogonal map and a
relabelling of the points. Every configuration `x` of ten distinct points of the unit sphere satisfies
`45 / 2 ≤ energy x`, and if equality holds, then `x` arises from `Pstar` or from `Qstar` by an orthogonal map and
a relabelling of the points. Here `energy x = ∑_{i < j} 1 / |x i - x j|²` is the harmonic energy.

The hypothesis that the points of `x` are distinct is needed in this form: for two equal points
Lean evaluates `1 / 0` to `0`, whereas the energy of such a configuration is infinite.
-/

@[expose] public section

namespace S3N10

open Finset

/-- The harmonic energy of `N` points of `ℝ⁴` that are given by their coordinates. -/
noncomputable def energy {N : ℕ} (x : Fin N → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ∑ k, (x i k - x j k) ^ 2

/-- All points lie on the unit sphere. -/
def OnSphere {N : ℕ} (x : Fin N → Fin 4 → ℝ) : Prop := ∀ i, ∑ k, x i k ^ 2 = 1

/-- The configuration `y` arises from `x` by an orthogonal map and a relabelling of the points. -/
def Congruent {N : ℕ} (x y : Fin N → Fin 4 → ℝ) : Prop :=
  ∃ U ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ σ : Equiv.Perm (Fin N), ∀ i, y i = U.mulVec (x (σ i))

/-- **The Petersen configuration.** With `α = √(5 / 6)` and `γ = √(1 / 6)`, the points are
`(±α, 0, 0, -γ)`, `(0, ±α, 0, -γ)`, `(0, 0, ±α, -γ)` and `(± α / 2, ± α / 2, ± α / 2, 3 γ / 2)` with an even number
of signs `-`. The point `n` belongs to the `n`-th two-element subset of `{0, 1, 2, 3, 4}` in the order
`01, 02, 03, 04, 12, 13, 14, 23, 24, 34`. -/
noncomputable def Pstar : Fin 10 → Fin 4 → ℝ :=
  ![![√(5 / 6), 0, 0, -√(1 / 6)],
    ![0, √(5 / 6), 0, -√(1 / 6)],
    ![0, 0, √(5 / 6), -√(1 / 6)],
    ![√(5 / 6) / 2, √(5 / 6) / 2, √(5 / 6) / 2, 3 * √(1 / 6) / 2],
    ![0, 0, -√(5 / 6), -√(1 / 6)],
    ![0, -√(5 / 6), 0, -√(1 / 6)],
    ![√(5 / 6) / 2, -√(5 / 6) / 2, -√(5 / 6) / 2, 3 * √(1 / 6) / 2],
    ![-√(5 / 6), 0, 0, -√(1 / 6)],
    ![-√(5 / 6) / 2, √(5 / 6) / 2, -√(5 / 6) / 2, 3 * √(1 / 6) / 2],
    ![-√(5 / 6) / 2, -√(5 / 6) / 2, √(5 / 6) / 2, 3 * √(1 / 6) / 2]]

/-- **Two orthogonal pentagons.** The points `0, …, 4` are the vertices of a regular pentagon in the plane of
the first two coordinates, the points `5, …, 9` the vertices of a regular pentagon in the plane of the last two
coordinates. -/
noncomputable def Qstar (n : Fin 10) : Fin 4 → ℝ :=
  if n.val < 5 then ![Real.cos (2 * Real.pi * n.val / 5), Real.sin (2 * Real.pi * n.val / 5), 0, 0]
  else ![0, 0, Real.cos (2 * Real.pi * (n.val - 5 : ℕ) / 5), Real.sin (2 * Real.pi * (n.val - 5 : ℕ) / 5)]

/-- **The theorem for ten points on the three-sphere**, as a proposition: the Petersen configuration and the two
orthogonal pentagons are, up to orthogonal maps and relabelling, the two minimizers of the harmonic energy of
ten points on the unit sphere of `ℝ⁴`, and the minimum is `45 / 2`. -/
def Harmonic10 : Prop :=
  (OnSphere Pstar ∧ Function.Injective Pstar ∧ energy Pstar = 45 / 2) ∧
  (OnSphere Qstar ∧ Function.Injective Qstar ∧ energy Qstar = 45 / 2) ∧
  ¬ Congruent Pstar Qstar ∧
    ∀ x : Fin 10 → Fin 4 → ℝ, OnSphere x → Function.Injective x →
      45 / 2 ≤ energy x ∧ (energy x = 45 / 2 → Congruent Pstar x ∨ Congruent Qstar x)

end S3N10
