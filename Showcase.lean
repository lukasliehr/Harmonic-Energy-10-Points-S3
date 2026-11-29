import Mathlib

/-!
# The minimal harmonic energy of 10 points on the sphere S³

The harmonic energy of a configuration of points on the unit sphere `S³` of `ℝ⁴` is the sum of
`1 / r²` over all pairs of points, where `r` is the distance of the two points of a pair. It is
the electrostatic energy of unit charges at these points: in `ℝ⁴` the potential of a point charge
is proportional to `1 / r²`.

This file states which configurations of 10 points on `S³` have the least harmonic energy. There
are two minimizers: the Petersen configuration, which has one point for each of the ten edges of
a regular simplex, and two regular pentagons on two orthogonal great circles. The minimal energy
is `45 / 2`, the two minimizers are not congruent, and every minimizer arises from one of them by
an orthogonal transformation and a relabelling of the points.

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
-/

noncomputable section
open Real

namespace Harmonic10S3

/-! ## Configurations and harmonic energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Ten distinct points on the unit sphere `S³` of `ℝ⁴`. -/
def IsConfiguration (Y : Fin 10 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The harmonic energy, summed over the 45 unordered pairs of points: a pair at the distance
`r` contributes `1 / r²`. Here `‖·‖` is the Euclidean norm, and `∑ j with i < j` is the sum over
all `j` with `i < j`.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 10 → Point) : ℝ :=
  ∑ i : Fin 10, ∑ j : Fin 10 with i < j, 1 / ‖Y i - Y j‖ ^ 2

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that is, of
the orthogonal transformations (rotations and reflections), and `Equiv.Perm (Fin 10)` is the type
of the permutations of the labels `0, …, 9`. -/
def Congruent (Y Z : Fin 10 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 10)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z₁` and `Z₂` are configurations with the same energy that are not congruent, they attain the
minimum of the energy among all configurations, and a configuration has this energy exactly when
it is a congruent copy of `Z₁` or of `Z₂`. -/
def AreTheMinimizers (Z₁ Z₂ : Fin 10 → Point) : Prop :=
  IsConfiguration Z₁ ∧ IsConfiguration Z₂ ∧ E Z₁ = E Z₂ ∧ ¬ Congruent Z₁ Z₂ ∧
    ∀ Y, IsConfiguration Y →
      E Z₁ ≤ E Y ∧ (E Y = E Z₁ ↔ Congruent Y Z₁ ∨ Congruent Y Z₂)

/-! ## The Petersen configuration -/

/-- The vertices of a regular simplex of `ℝ⁴` with centre `0`.
Here `!₂[x₁, x₂, x₃, x₄]` is the Euclidean vector with the coordinates `(x₁, x₂, x₃, x₄)`, and
`![x₀, …, x₄]` is the family with the entries `x₀, …, x₄`. -/
def simplexVertex : Fin 5 → Point :=
  ![!₂[1, 1, 1, -1 / √5], !₂[1, -1, -1, -1 / √5], !₂[-1, 1, -1, -1 / √5],
    !₂[-1, -1, 1, -1 / √5], !₂[0, 0, 0, 4 / √5]]

/-- The point of the unit sphere in the direction of the midpoint of the edge `i j` of the
simplex. -/
def edgePoint (i j : Fin 5) : Point :=
  (1 / ‖simplexVertex i + simplexVertex j‖) • (simplexVertex i + simplexVertex j)

/-- The Petersen configuration: one point for each of the ten edges of the simplex. Two edges
without a common vertex are joined in the Petersen graph, which gives the configuration its
name. -/
def P : Fin 10 → Point :=
  ![edgePoint 0 1, edgePoint 0 2, edgePoint 0 3, edgePoint 0 4, edgePoint 1 2, edgePoint 1 3,
    edgePoint 1 4, edgePoint 2 3, edgePoint 2 4, edgePoint 3 4]

/-! ## Two orthogonal pentagons -/

/-- Two regular pentagons on two orthogonal great circles: the points `0, …, 4` lie on the unit
circle of the plane of the first two coordinates and the points `5, …, 9` on the unit circle of
the plane of the last two coordinates, at the angles `2 π k / 5`. -/
def Q : Fin 10 → Point := fun k =>
  if (k : ℕ) < 5 then !₂[cos (2 * π * k / 5), sin (2 * π * k / 5), 0, 0]
  else !₂[0, 0, cos (2 * π * k / 5), sin (2 * π * k / 5)]

/-! ## The main theorem -/

/-- **The minimal harmonic energy of 10 points on `S³`.** Here `E` is the harmonic energy, the
sum of `1 / ‖Y i - Y j‖²` over the pairs of points, `P` is the Petersen configuration and `Q`
consists of the two orthogonal pentagons.

* `P` and `Q` are configurations of 10 distinct points on the unit sphere of `ℝ⁴` with the same
  energy, and `P` does not arise from `Q` by an orthogonal transformation and a relabelling of
  the points.
* Every configuration `Y` of 10 distinct points on the unit sphere of `ℝ⁴` satisfies
  `E(P) ≤ E(Y)`, and equality holds exactly when `Y` arises from `P` or from `Q` by an
  orthogonal transformation and a relabelling of the points.
* The minimal energy is `E(P) = E(Q) = 45 / 2`. -/
theorem harmonic_energy_10_points_S3 :
    AreTheMinimizers P Q ∧ E P = 45 / 2 := by
  sorry

end Harmonic10S3
