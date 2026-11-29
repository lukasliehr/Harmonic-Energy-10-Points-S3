import Mathlib
import Certificates.Theorem.Harmonic10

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

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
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

/-! ## Translation to the coordinates of the proof

The proof in `LeanCode` describes a configuration by its coordinates `Fin 10 → Fin 4 → ℝ` and an
orthogonal transformation by its matrix. The lemmas of this section translate its statements to
the definitions above. -/

/-- The coordinates of a configuration. -/
private def coords (Y : Fin 10 → Point) : Fin 10 → Fin 4 → ℝ := fun i => (Y i).ofLp

private theorem pt_coords (Y : Fin 10 → Point) : S3N10.pt (coords Y) = Y := rfl

private theorem isConfiguration_iff (Y : Fin 10 → Point) :
    IsConfiguration Y ↔ S3N10.OnSphere (coords Y) ∧ Function.Injective (coords Y) := by
  rw [S3N10.onSphere_iff, ← S3N10.injective_pt, pt_coords]
  rfl

private theorem E_eq (Y : Fin 10 → Point) : E Y = S3N10.energy (coords Y) := by
  rw [S3N10.energy_eq, pt_coords]
  rfl

/-! ### The Petersen configuration is the configuration `S3N10.Pstar` of the proof

The sum of two vertices of the simplex has the norm `√(24 / 5)`, and `1 / √(24 / 5) = √(5 / 6) / 2`.
With `α = √(5 / 6)` and `γ = √(1 / 6) = α / √5`, the coordinates of the ten points are those of
`S3N10.Pstar`. -/

/-- The coordinates of the vertices of the simplex, with `t` for `1 / √5`. -/
private def simplexT (t : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![1, 1, 1, -t], ![1, -1, -1, -t], ![-1, 1, -1, -t], ![-1, -1, 1, -t], ![0, 0, 0, 4 * t]]

private theorem simplexVertex_eq (a : Fin 5) :
    (simplexVertex a).ofLp = simplexT (1 / √5) a := by
  funext k
  fin_cases a <;> fin_cases k <;> simp [simplexVertex, simplexT] <;> ring

/-- The ten edges of the simplex, in the order of the points of `P`. -/
private def edgeOf : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private theorem P_eq (n : Fin 10) : P n = edgePoint (edgeOf n).1 (edgeOf n).2 := by
  fin_cases n <;> rfl

/-- The coordinates of `S3N10.Pstar`, with `α` for `√(5 / 6)` and `γ` for `√(1 / 6)`. -/
private def petersenT (α γ : ℝ) : Fin 10 → Fin 4 → ℝ :=
  ![![α, 0, 0, -γ], ![0, α, 0, -γ], ![0, 0, α, -γ], ![α / 2, α / 2, α / 2, 3 * γ / 2],
    ![0, 0, -α, -γ], ![0, -α, 0, -γ], ![α / 2, -α / 2, -α / 2, 3 * γ / 2], ![-α, 0, 0, -γ],
    ![-α / 2, α / 2, -α / 2, 3 * γ / 2], ![-α / 2, -α / 2, α / 2, 3 * γ / 2]]

private theorem Pstar_eq : S3N10.Pstar = petersenT √(5 / 6) √(1 / 6) := rfl

/-- The squared norm of the sum of the two vertices of an edge. -/
private theorem norm_edge_sq (t : ℝ) (ht : t ^ 2 = 1 / 5) (n : Fin 10) :
    ∑ k, (simplexT t (edgeOf n).1 k + simplexT t (edgeOf n).2 k) ^ 2 = 24 / 5 := by
  fin_cases n <;> simp [simplexT, edgeOf, Fin.sum_univ_four] <;> linarith

/-- The sum of the two vertices of an edge, multiplied by `α / 2`. -/
private theorem edge_coord (α t : ℝ) (n : Fin 10) (k : Fin 4) :
    α / 2 * (simplexT t (edgeOf n).1 k + simplexT t (edgeOf n).2 k)
      = petersenT α (α * t) n k := by
  fin_cases n <;> fin_cases k <;> simp [simplexT, edgeOf, petersenT] <;> ring

private theorem sqrt_mul_sqrt_edge : √(24 / 5 : ℝ) * √(5 / 6) = 2 := by
  rw [← Real.sqrt_mul (by norm_num), show (24 / 5 : ℝ) * (5 / 6) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The configuration `P` is the configuration `S3N10.Pstar` of the proof. -/
private theorem coords_P : coords P = S3N10.Pstar := by
  have ht : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h56 : (√(5 / 6) : ℝ) = √5 * √(1 / 6) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    norm_num
  have hγ : (√(1 / 6) : ℝ) = √(5 / 6) * (1 / √5) := by
    rw [h56]
    field_simp
  funext n k
  -- the norm of the sum of the two vertices of the edge
  have hsq : ‖simplexVertex (edgeOf n).1 + simplexVertex (edgeOf n).2‖ ^ 2 = 24 / 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← norm_edge_sq (1 / √5) ht n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← simplexVertex_eq, ← simplexVertex_eq]
    rfl
  have hn : ‖simplexVertex (edgeOf n).1 + simplexVertex (edgeOf n).2‖ = √(24 / 5) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hinv : 1 / ‖simplexVertex (edgeOf n).1 + simplexVertex (edgeOf n).2‖ = √(5 / 6) / 2 := by
    rw [hn, div_eq_iff (by positivity)]
    linear_combination (-1 / 2 : ℝ) * sqrt_mul_sqrt_edge
  -- the coordinates
  show (P n).ofLp k = S3N10.Pstar n k
  rw [P_eq, Pstar_eq, hγ, ← edge_coord, ← simplexVertex_eq, ← simplexVertex_eq]
  unfold edgePoint
  rw [hinv]
  rfl

/-! ### The two pentagons are the configuration `S3N10.Qstar` of the proof

For `k = 5, …, 9` the proof uses the angle `2 π (k - 5) / 5`, which differs from `2 π k / 5` by
`2 π`. -/

/-- The configuration `Q` is the configuration `S3N10.Qstar` of the proof. -/
private theorem coords_Q : coords Q = S3N10.Qstar := by
  funext n
  show (Q n).ofLp = S3N10.Qstar n
  unfold Q S3N10.Qstar
  by_cases h : (n : ℕ) < 5
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have hc : 2 * π * ((n : ℕ) : ℝ) / 5 = 2 * π * ((n.val - 5 : ℕ) : ℝ) / 5 + 2 * π := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc, cos_add_two_pi, sin_add_two_pi]

/-! ### Orthogonal transformations and orthogonal matrices -/

/-- An orthogonal matrix preserves the dot product. -/
private theorem dot_mulVec (U : Matrix (Fin 4) (Fin 4) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (v w : Fin 4 → ℝ) :
    ∑ c, U.mulVec v c * U.mulVec w c = ∑ c, v c * w c := by
  have h1 : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hU
  have h2 : dotProduct (U.mulVec v) (U.mulVec w) = dotProduct v w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h1,
      Matrix.one_mulVec]
  exact h2

/-- The orthogonal transformation with a given orthogonal matrix. -/
private def isometryOfMatrix (U : Matrix (Fin 4) (Fin 4) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨Matrix.toEuclideanLin U, fun v => by
      have h := dot_mulVec U hU v.ofLp v.ofLp
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simpa [sq] using h⟩ rfl

private theorem isometryOfMatrix_apply (U : Matrix (Fin 4) (Fin 4) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (v : Point) :
    isometryOfMatrix U hU v = WithLp.toLp 2 (U.mulVec v.ofLp) := rfl

/-- The matrix of an orthogonal transformation: its columns are the images of the vectors of the
standard basis. -/
private def matrixOfIsometry (U : Point ≃ₗᵢ[ℝ] Point) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun c j => (U (EuclideanSpace.single j 1)).ofLp c

/-- The matrix of an orthogonal transformation is orthogonal. -/
private theorem matrixOfIsometry_mem (U : Point ≃ₗᵢ[ℝ] Point) :
    matrixOfIsometry U ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext j l
  have h := U.inner_map_map (EuclideanSpace.single l (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  have h' : (starRingEnd ℝ) 1 * (EuclideanSpace.single j (1 : ℝ)).ofLp l
      = if j = l then 1 else 0 := by
    simp [eq_comm]
  rw [Matrix.mul_apply, Matrix.one_apply, ← h', ← h]
  exact Finset.sum_congr rfl fun c _ => by
    rw [RCLike.inner_apply, conj_trivial]
    rfl

private theorem matrixOfIsometry_mulVec (U : Point ≃ₗᵢ[ℝ] Point) (v : Point) :
    (matrixOfIsometry U).mulVec v.ofLp = (U v).ofLp := by
  have hv : v = ∑ j, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    simpa using h.symm
  funext c
  conv_rhs => rw [hv, map_sum]
  simp [matrixOfIsometry, Matrix.mulVec, dotProduct, mul_comm]

/-- From the congruence of the proof to the congruence of this file. -/
private theorem congruent_of_coords {Y Z : Fin 10 → Point}
    (h : S3N10.Congruent (coords Z) (coords Y)) : Congruent Y Z := by
  obtain ⟨U, hU, σ, hY⟩ := h
  refine ⟨isometryOfMatrix U hU, σ, fun i => ?_⟩
  rw [isometryOfMatrix_apply]
  exact congrArg (WithLp.toLp 2) (hY i)

/-- From the congruence of this file to the congruence of the proof. -/
private theorem coords_of_congruent {Y Z : Fin 10 → Point} (h : Congruent Y Z) :
    S3N10.Congruent (coords Z) (coords Y) := by
  obtain ⟨U, σ, hY⟩ := h
  refine ⟨matrixOfIsometry U, matrixOfIsometry_mem U, σ, fun i => ?_⟩
  show (Y i).ofLp = (matrixOfIsometry U).mulVec (Z (σ i)).ofLp
  rw [matrixOfIsometry_mulVec, ← hY i]

/-- Congruence is symmetric. -/
private theorem congruent_symm {Y Z : Fin 10 → Point} (h : Congruent Y Z) : Congruent Z Y := by
  obtain ⟨U, σ, hY⟩ := h
  refine ⟨U.symm, σ.symm, fun i => ?_⟩
  rw [hY (σ.symm i), Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Congruent configurations have the same energy. -/
private theorem E_eq_of_congruent {Y Z : Fin 10 → Point} (h : Congruent Y Z) : E Y = E Z := by
  obtain ⟨U, σ, hY⟩ := h
  have hd : ∀ i j, ‖Y i - Y j‖ = ‖Z (σ i) - Z (σ j)‖ := fun i j => by
    rw [hY i, hY j, ← map_sub, LinearIsometryEquiv.norm_map]
  have h1 : E Y = S3N10.energyE (Z ∘ σ) := by
    simp only [E, S3N10.energyE, hd, Function.comp_apply]
  rw [h1, S3N10.energyE_comp_perm]
  rfl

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
  -- The theorem in the coordinates of the proof (`Certificates/Theorem/Harmonic10.lean`), for the
  -- configurations `S3N10.Pstar` and `S3N10.Qstar` with coordinates `Fin 10 → Fin 4 → ℝ`.
  obtain ⟨⟨hPs, hPi, hPE⟩, ⟨hQs, hQi, hQE⟩, hPQ, hmin⟩ : S3N10.Harmonic10 := N10Cert.harmonic10
  have hEP : E P = 45 / 2 := by rw [E_eq, coords_P]; exact hPE
  have hEQ : E Q = 45 / 2 := by rw [E_eq, coords_Q]; exact hQE
  refine ⟨⟨?_, ?_, hEP.trans hEQ.symm, fun h => ?_, fun Y hY => ?_⟩, hEP⟩
  · -- the Petersen configuration is a configuration
    rw [isConfiguration_iff, coords_P]
    exact ⟨hPs, hPi⟩
  · -- the two pentagons are a configuration
    rw [isConfiguration_iff, coords_Q]
    exact ⟨hQs, hQi⟩
  · -- the two configurations are not congruent
    have h1 := coords_of_congruent (congruent_symm h)
    rw [coords_P, coords_Q] at h1
    exact hPQ h1
  · -- minimality and the case of equality
    obtain ⟨hYs, hYi⟩ := (isConfiguration_iff Y).mp hY
    obtain ⟨hle, heq⟩ := hmin (coords Y) hYs hYi
    rw [hEP, E_eq Y]
    refine ⟨hle, fun h => ?_, fun h => ?_⟩
    · rcases heq h with h1 | h1
      · exact Or.inl (congruent_of_coords (by rw [coords_P]; exact h1))
      · exact Or.inr (congruent_of_coords (by rw [coords_Q]; exact h1))
    · rw [← E_eq Y]
      rcases h with h1 | h1
      · rw [E_eq_of_congruent h1, hEP]
      · rw [E_eq_of_congruent h1, hEQ]

/-- info: 'Harmonic10S3.harmonic_energy_10_points_S3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harmonic_energy_10_points_S3

end Harmonic10S3
