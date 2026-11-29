module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing
public import S3N10.Basic
public import S3N10.Slack

/-!
# The local theorem for a tight configuration

Let `Gs` be the Gram matrix of a configuration of ten unit vectors of `ℝ⁴` that is a *tight frame*:
`Gs * Gs = (5 / 2) • Gs`. Then `P = (2 / 5) • Gs` and `Q = 1 - P` are complementary orthogonal projectors of
ranks four and six. Let `X` be the matrix of the coordinates of ten unit vectors, `G = X * Xᵀ` their Gram matrix
and `Δ = G - Gs`. With the potential `pot t = 1 / (2 - 2 t)` the energy is `∑ i < j, pot (G i j)`.

`local_matrix`: under the hypotheses `LData.Ok` on the data of `Gs`, and if the sum `fro Δ` of the squares of
the entries of `Δ` is at most `1 / 22500`, then

  `∑ i < j, pot (Gs i j) + (1 / 400) * fro Δ ≤ ∑ i < j, pot (G i j)`.

The proof has four steps.

1. *Taylor* (`taylor3`). `pot (t₀ + δ) ≥ pot t₀ + pot' t₀ δ + pot'' t₀ δ² / 2 - pot''' t₀ |δ|³ / 6`.
2. *The linear part.* The first derivatives have the form `pot' (Gs i j) = β Gs i j + a₁ w₁ i w₁ j + a₂ w₂ i w₂ j`
   with vectors `w` in the kernel of `Gs`. Hence the terms of the first order add up to
   `(a₁ |c₁|² + a₂ |c₂|²) / 2 - (5 β / 4) ζ`, where `c = ∑ i, w i • x i` and `ζ = trace (Q * G) ≥ 0`: they are of the
   second order.
3. *The frame.* The frame operator `S = Xᵀ * X` satisfies `‖S - 5 / 2‖² = fro Δ - 5 ζ` in the Frobenius norm
   (`fro_frame`). With `r² = fro Δ` this gives `5 ζ ≤ r²`, the bounds `(5 / 2 - r) ζ ≤ T_PQ + T_QQ` and
   `|Δ w|² ≤ (5 / 2 + r) |c|²` (`zeta_le`, `cent_ge`), where `T_MN = trace (Δ * M * Δ * N)`, and `T_QQ ≤ ζ²`.
4. *The quadratic form* (the hypothesis `LData.Ok.star`): for symmetric matrices `Δ` with zero diagonal
   `(μ / 2) fro Δ ≤ (a₁ / 5) |Δ w₁|² + (a₂ / 5) |Δ w₂|² - (β / 2) T_PQ + (1 / 4) ∑ pot'' Δ² + κ T_QQ`.
   This is the statement that a certificate provides (`S3N10.qform_nonneg`).

The terms that the steps 2 and 3 lose are of the third and fourth order in `r` (`scalar_final`).
-/

@[expose] public section

namespace S3N10

open Finset Matrix

/-! ## The Frobenius norm -/

/-- The sum of the squares of the entries of a matrix. -/
def fro {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem fro_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ fro A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem fro_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : fro A = trace (A * Aᵀ) := by
  simp only [fro, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem fro_eq_trace' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : fro A = trace (Aᵀ * A) := by
  rw [fro_eq_trace, Matrix.trace_mul_comm]

/-- The Cauchy–Schwarz inequality for the entries of two matrices. -/
theorem sum_mul_sq_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (∑ i, ∑ j, A i j * B i j) ^ 2 ≤ fro A * fro B := by
  have h := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun p : m × n => A p.1 p.2) (fun p => B p.1 p.2)
  rw [sum_product, sum_product, sum_product] at h
  exact h

/-- The Gram matrix of the columns: its Frobenius norm is at most the squared Frobenius norm. -/
theorem fro_gram_le {m n : Type*} [Fintype m] [Fintype n] (Y : Matrix m n ℝ) : fro (Yᵀ * Y) ≤ fro Y ^ 2 := by
  have h1 : ∀ a b : n, (Yᵀ * Y) a b ^ 2 ≤ (∑ i, Y i a ^ 2) * (∑ i, Y i b ^ 2) := by
    intro a b
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i : m => Y i a) (fun i => Y i b)
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  have h2 : fro (Yᵀ * Y) ≤ ∑ a : n, ∑ b : n, (∑ i, Y i a ^ 2) * (∑ i, Y i b ^ 2) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => h1 a b
  have h3 : ∑ a : n, ∑ b : n, (∑ i, Y i a ^ 2) * (∑ i, Y i b ^ 2) = fro Y ^ 2 := by
    have e : fro Y = ∑ a : n, ∑ i : m, Y i a ^ 2 := sum_comm
    rw [e, sq, sum_mul_sum]
  linarith

theorem fro_gram_le' {m n : Type*} [Fintype m] [Fintype n] (Y : Matrix m n ℝ) : fro (Y * Yᵀ) ≤ fro Y ^ 2 := by
  have h := fro_gram_le Yᵀ
  have e : fro Yᵀ = fro Y := by
    unfold fro
    exact sum_comm
  rw [Matrix.transpose_transpose, e] at h
  exact h

/-- `|trace (Y * A * Yᵀ)| ≤ r * fro Y` if the Frobenius norm of `A` is at most `r`. -/
theorem trace_conj_le {m n : Type*} [Fintype m] [Fintype n] (Y : Matrix m n ℝ) (A : Matrix n n ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hA : fro A ≤ r ^ 2) : |trace (Y * A * Yᵀ)| ≤ r * fro Y := by
  have e : trace (Y * A * Yᵀ) = ∑ a : n, ∑ b : n, A a b * (Yᵀ * Y) b a := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm, Matrix.trace]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.diag, Matrix.mul_apply]
  have e2 : ∑ a : n, ∑ b : n, A a b * (Yᵀ * Y) b a = ∑ a : n, ∑ b : n, A a b * (Yᵀ * Y)ᵀ a b := rfl
  have h1 := sum_mul_sq_le A (Yᵀ * Y)ᵀ
  have e3 : fro (Yᵀ * Y)ᵀ = fro (Yᵀ * Y) := by
    unfold fro
    exact sum_comm
  rw [e3] at h1
  have h2 := fro_gram_le Y
  have h3 : (trace (Y * A * Yᵀ)) ^ 2 ≤ (r * fro Y) ^ 2 := by
    rw [e, e2]
    calc (∑ a : n, ∑ b : n, A a b * (Yᵀ * Y)ᵀ a b) ^ 2 ≤ fro A * fro (Yᵀ * Y) := h1
      _ ≤ r ^ 2 * fro Y ^ 2 := mul_le_mul hA h2 (fro_nonneg _) (sq_nonneg r)
      _ = (r * fro Y) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h3 (mul_nonneg hr (fro_nonneg Y))

/-! ## The data of a tight configuration -/

/-- The data of the local theorem at a configuration with the Gram matrix `Gs`. -/
structure LData where
  /-- the Gram matrix of the configuration -/
  Gs : Matrix (Fin 10) (Fin 10) ℝ
  /-- the second derivatives of the potential at its entries -/
  F2 : Matrix (Fin 10) (Fin 10) ℝ
  /-- two vectors of the kernel of `Gs` -/
  w1 : Fin 10 → ℝ
  w2 : Fin 10 → ℝ
  /-- the first derivatives of the potential are `β Gs i j + a1 w1 i w1 j + a2 w2 i w2 j` -/
  a1 : ℝ
  a2 : ℝ
  β : ℝ
  /-- the constants of the quadratic form -/
  μ : ℝ
  κ : ℝ
  /-- a bound for the third derivatives of the potential -/
  φ3 : ℝ

/-- The projector onto the range of `Gs`. -/
noncomputable def LData.P (D : LData) : Matrix (Fin 10) (Fin 10) ℝ := (2 / 5 : ℝ) • D.Gs

/-- The projector onto the kernel of `Gs`. -/
noncomputable def LData.Q (D : LData) : Matrix (Fin 10) (Fin 10) ℝ := 1 - D.P

/-- The hypotheses of the local theorem. -/
structure LData.Ok (D : LData) : Prop where
  symm : D.Gsᵀ = D.Gs
  diag : ∀ i, D.Gs i i = 1
  sq : D.Gs * D.Gs = (5 / 2 : ℝ) • D.Gs
  ker1 : D.Gs *ᵥ D.w1 = 0
  ker2 : D.Gs *ᵥ D.w2 = 0
  nw1 : D.w1 ⬝ᵥ D.w1 ≤ 10
  nw2 : D.w2 ⬝ᵥ D.w2 ≤ 10
  ha1 : 0 ≤ D.a1
  ha2 : 0 ≤ D.a2
  hβ : 0 ≤ D.β
  hκ : 0 ≤ D.κ
  hφ : 0 ≤ D.φ3
  off : ∀ i j, i ≠ j → D.Gs i j ≤ 1 / 2
  d1 : ∀ i j, i ≠ j →
    1 / (2 * (1 - D.Gs i j) ^ 2) = D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j
  d2 : ∀ i j, i ≠ j → D.F2 i j = 1 / (1 - D.Gs i j) ^ 3
  d3 : ∀ i j, i ≠ j → 3 / (1 - D.Gs i j) ^ 4 ≤ D.φ3
  star : ∀ Δ : Matrix (Fin 10) (Fin 10) ℝ, Δᵀ = Δ → (∀ i, Δ i i = 0) →
    D.μ / 2 * fro Δ ≤ D.a1 / 5 * ((Δ *ᵥ D.w1) ⬝ᵥ (Δ *ᵥ D.w1)) + D.a2 / 5 * ((Δ *ᵥ D.w2) ⬝ᵥ (Δ *ᵥ D.w2))
      - D.β / 2 * trace (Δ * D.P * Δ * D.Q) + 1 / 4 * ∑ i, ∑ j, D.F2 i j * Δ i j ^ 2
      + D.κ * trace (Δ * D.Q * Δ * D.Q)
  num : (1 / 400 : ℝ) ≤ D.μ / 2 - (4 / 5 * (D.a1 + D.a2) + 2 * D.β / 5 + D.φ3 / 16) * (1 / 150)
    - (D.β / 2 * (1 + 4 / 750) + D.κ) * (1 / 150) ^ 2 / 25

namespace LData

variable {D : LData} (hD : D.Ok)

include hD

theorem P_symm : D.Pᵀ = D.P := by
  unfold LData.P
  rw [Matrix.transpose_smul, hD.symm]

theorem Q_symm : D.Qᵀ = D.Q := by
  unfold LData.Q
  rw [Matrix.transpose_sub, Matrix.transpose_one, P_symm hD]

theorem P_mul_P : D.P * D.P = D.P := by
  unfold LData.P
  rw [Matrix.smul_mul, Matrix.mul_smul, hD.sq, smul_smul, smul_smul]
  norm_num

theorem Q_mul_Q : D.Q * D.Q = D.Q := by
  unfold LData.Q
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    P_mul_P hD]
  abel

theorem P_mul_Q : D.P * D.Q = 0 := by
  unfold LData.Q
  rw [Matrix.mul_sub, Matrix.mul_one, P_mul_P hD, sub_self]

theorem Q_mul_P : D.Q * D.P = 0 := by
  unfold LData.Q
  rw [Matrix.sub_mul, Matrix.one_mul, P_mul_P hD, sub_self]

omit hD in
theorem Gs_eq : D.Gs = (5 / 2 : ℝ) • D.P := by
  unfold LData.P
  rw [smul_smul]
  norm_num

theorem Q_mul_Gs : D.Q * D.Gs = 0 := by
  rw [Gs_eq (D := D), Matrix.mul_smul, Q_mul_P hD, smul_zero]

theorem Gs_mul_Q : D.Gs * D.Q = 0 := by
  rw [Gs_eq (D := D), Matrix.smul_mul, P_mul_Q hD, smul_zero]

omit hD in
theorem P_add_Q : D.P + D.Q = 1 := by
  unfold LData.Q
  abel

theorem trace_Gs : trace D.Gs = 10 := by
  unfold Matrix.trace
  rw [sum_congr rfl fun i _ => (by rw [Matrix.diag, hD.diag] : D.Gs.diag i = 1)]
  simp

theorem trace_Gs_sq : trace (D.Gs * D.Gs) = 25 := by
  rw [hD.sq, Matrix.trace_smul, trace_Gs hD]
  norm_num

omit hD in
/-- `trace (Δ * M * Δ * N)` is the squared Frobenius norm of `N * Δ * M` for symmetric `Δ` and symmetric
idempotent `M`, `N`. -/
theorem tr4_eq_fro (Δ M N : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) (hM : Mᵀ = M) (hN : Nᵀ = N)
    (hMM : M * M = M) (hNN : N * N = N) : trace (Δ * M * Δ * N) = fro (N * Δ * M) := by
  rw [fro_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul, hΔ, hM, hN]
  have e : N * Δ * M * (M * (Δ * N)) = N * (Δ * (M * M) * Δ * N) := by noncomm_ring
  rw [e, hMM, Matrix.trace_mul_comm N (Δ * M * Δ * N)]
  have e2 : Δ * M * Δ * N * N = Δ * M * Δ * (N * N) := by noncomm_ring
  rw [e2, hNN]

omit hD in
/-- The Frobenius norm of a symmetric matrix. -/
theorem fro_symm (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) : fro Δ = trace (Δ * Δ) := by
  rw [fro_eq_trace, hΔ]

omit hD in
/-- The four parts of the Frobenius norm of a symmetric matrix. -/
theorem fro_split (D : LData) (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) :
    fro Δ = trace (Δ * D.P * Δ * D.P) + trace (Δ * D.P * Δ * D.Q) + trace (Δ * D.Q * Δ * D.P)
      + trace (Δ * D.Q * Δ * D.Q) := by
  rw [fro_symm Δ hΔ]
  have e : Δ * Δ = Δ * (D.P + D.Q) * Δ * (D.P + D.Q) := by
    rw [P_add_Q (D := D), Matrix.mul_one, Matrix.mul_one]
  rw [e]
  have e2 : Δ * (D.P + D.Q) * Δ * (D.P + D.Q)
      = Δ * D.P * Δ * D.P + Δ * D.P * Δ * D.Q + Δ * D.Q * Δ * D.P + Δ * D.Q * Δ * D.Q := by noncomm_ring
  rw [e2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]

theorem tPQ_nonneg (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) : 0 ≤ trace (Δ * D.P * Δ * D.Q) := by
  rw [tr4_eq_fro Δ D.P D.Q hΔ (P_symm hD) (Q_symm hD) (P_mul_P hD) (Q_mul_Q hD)]
  exact fro_nonneg _

theorem tQQ_nonneg (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) : 0 ≤ trace (Δ * D.Q * Δ * D.Q) := by
  rw [tr4_eq_fro Δ D.Q D.Q hΔ (Q_symm hD) (Q_symm hD) (Q_mul_Q hD) (Q_mul_Q hD)]
  exact fro_nonneg _

theorem tPQ_le (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) : trace (Δ * D.P * Δ * D.Q) ≤ fro Δ := by
  rw [fro_split D Δ hΔ]
  have h1 : 0 ≤ trace (Δ * D.P * Δ * D.P) := by
    rw [tr4_eq_fro Δ D.P D.P hΔ (P_symm hD) (P_symm hD) (P_mul_P hD) (P_mul_P hD)]
    exact fro_nonneg _
  have h2 : 0 ≤ trace (Δ * D.Q * Δ * D.P) := by
    rw [tr4_eq_fro Δ D.Q D.P hΔ (Q_symm hD) (P_symm hD) (Q_mul_Q hD) (P_mul_P hD)]
    exact fro_nonneg _
  have h3 := tQQ_nonneg hD Δ hΔ
  linarith

end LData

/-! ## The potential -/

/-- **Taylor's formula of the third order for the potential**, as an inequality. -/
theorem taylor3 {t0 δ : ℝ} (h0 : t0 < 1) (h1 : t0 + δ < 1) :
    pot t0 + δ / (2 * (1 - t0) ^ 2) + δ ^ 2 / (2 * (1 - t0) ^ 3) - |δ| ^ 3 / (2 * (1 - t0) ^ 4) ≤ pot (t0 + δ) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - t0 := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; linarith
  have hb : 0 < a - δ := by rw [ha]; linarith
  have e0 : pot t0 = 1 / (2 * a) := by
    unfold pot
    rw [ha]
    congr 1
    ring
  have e1 : pot (t0 + δ) = 1 / (2 * (a - δ)) := by
    unfold pot
    rw [ha]
    congr 1
    ring
  rw [e0, e1, ← ha]
  have key : 1 / (2 * (a - δ)) - (1 / (2 * a) + δ / (2 * a ^ 2) + δ ^ 2 / (2 * a ^ 3))
      = δ ^ 3 / (2 * a ^ 3 * (a - δ)) := by
    field_simp
    ring
  have hrem : -(|δ| ^ 3 / (2 * a ^ 4)) ≤ δ ^ 3 / (2 * a ^ 3 * (a - δ)) := by
    by_cases hδ : 0 ≤ δ
    · have h2 : 0 ≤ δ ^ 3 / (2 * a ^ 3 * (a - δ)) := by positivity
      have h3 : 0 ≤ |δ| ^ 3 / (2 * a ^ 4) := by positivity
      linarith
    · have hneg : δ < 0 := not_le.mp hδ
      have habs : |δ| = -δ := abs_of_neg hneg
      rw [habs]
      have e2 : δ ^ 3 / (2 * a ^ 3 * (a - δ)) = -((-δ) ^ 3 / (2 * a ^ 3 * (a - δ))) := by ring
      rw [e2, neg_le_neg_iff]
      have hnum : 0 ≤ (-δ) ^ 3 := by
        have : 0 ≤ -δ := by linarith
        positivity
      have hden : 2 * a ^ 4 ≤ 2 * a ^ 3 * (a - δ) := by
        have h4 : 0 ≤ a ^ 3 * (-δ) := mul_nonneg (by positivity) (by linarith)
        linarith
      exact div_le_div_of_nonneg_left hnum (by positivity) hden
  linarith

/-! ## The final inequality between numbers -/

/-- The inequality that remains after the four steps. -/
theorem scalar_final {a1 a2 β μ κ φ3 r ζ γ1 γ2 T1 T2 TPQ TQQ Fq cub L : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hφ : 0 ≤ φ3)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 150)
    (hζ0 : 0 ≤ ζ) (hζ : 5 * ζ ≤ r ^ 2)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (hT1' : T1 ≤ 10 * r ^ 2) (hT2' : T2 ≤ 10 * r ^ 2)
    (hg1 : T1 ≤ (5 / 2 + r) * γ1) (hg2 : T2 ≤ (5 / 2 + r) * γ2)
    (hPQ0 : 0 ≤ TPQ) (hPQ : TPQ ≤ r ^ 2) (hQQ0 : 0 ≤ TQQ) (hQQ : TQQ ≤ ζ ^ 2)
    (hz : (5 / 2 - r) * ζ ≤ TPQ + TQQ)
    (hcub : cub ≤ 3 / 8 * r ^ 3)
    (hL : L = (a1 * γ1 + a2 * γ2) / 2 - 5 * β / 4 * ζ)
    (hstar : μ / 2 * r ^ 2 ≤ a1 / 5 * T1 + a2 / 5 * T2 - β / 2 * TPQ + Fq + κ * TQQ)
    (hnum : (1 / 400 : ℝ) ≤ μ / 2 - (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * (1 / 150)
      - (β / 2 * (1 + 4 / 750) + κ) * (1 / 150) ^ 2 / 25) :
    1 / 400 * r ^ 2 ≤ L + Fq - φ3 / 6 * cub := by
  -- the centroids
  have hpos : (0 : ℝ) < 5 / 2 + r := by linarith
  have c1 : 2 / 5 * (1 - 2 / 5 * r) * T1 ≤ γ1 := by
    have h : (5 / 2 + r) * (2 / 5 * (1 - 2 / 5 * r) * T1) ≤ (5 / 2 + r) * γ1 := by
      have e : (5 / 2 + r) * (2 / 5 * (1 - 2 / 5 * r) * T1) = T1 - 4 / 25 * r ^ 2 * T1 := by ring
      rw [e]
      have : 0 ≤ 4 / 25 * r ^ 2 * T1 := by positivity
      linarith
    exact le_of_mul_le_mul_left h hpos
  have c2 : 2 / 5 * (1 - 2 / 5 * r) * T2 ≤ γ2 := by
    have h : (5 / 2 + r) * (2 / 5 * (1 - 2 / 5 * r) * T2) ≤ (5 / 2 + r) * γ2 := by
      have e : (5 / 2 + r) * (2 / 5 * (1 - 2 / 5 * r) * T2) = T2 - 4 / 25 * r ^ 2 * T2 := by ring
      rw [e]
      have : 0 ≤ 4 / 25 * r ^ 2 * T2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h hpos
  -- the part of the kernel
  have hpos2 : (0 : ℝ) < 5 / 2 - r := by linarith
  have cz : ζ ≤ 2 / 5 * (1 + 4 / 5 * r) * (TPQ + TQQ) := by
    have h : (5 / 2 - r) * ζ ≤ (5 / 2 - r) * (2 / 5 * (1 + 4 / 5 * r) * (TPQ + TQQ)) := by
      have e : (5 / 2 - r) * (2 / 5 * (1 + 4 / 5 * r) * (TPQ + TQQ))
          = (TPQ + TQQ) + (2 / 5 * r - 8 / 25 * r ^ 2) * (TPQ + TQQ) := by ring
      rw [e]
      have h1 : 0 ≤ 2 / 5 * r - 8 / 25 * r ^ 2 := by
        have := mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 2 / 5 - 8 / 25 * r)
        linarith
      have : 0 ≤ (2 / 5 * r - 8 / 25 * r ^ 2) * (TPQ + TQQ) := mul_nonneg h1 (by linarith)
      linarith
    exact le_of_mul_le_mul_left h hpos2
  have hQQ' : TQQ ≤ r ^ 4 / 25 := by
    have h1 : ζ ≤ r ^ 2 / 5 := by linarith
    have h2 : ζ ^ 2 ≤ (r ^ 2 / 5) ^ 2 := pow_le_pow_left₀ hζ0 h1 2
    have e : (r ^ 2 / 5) ^ 2 = r ^ 4 / 25 := by ring
    linarith
  -- the lower bound for the linear part
  have hL1 : a1 / 5 * (1 - 2 / 5 * r) * T1 + a2 / 5 * (1 - 2 / 5 * r) * T2
      - β / 2 * (1 + 4 / 5 * r) * (TPQ + TQQ) ≤ L := by
    rw [hL]
    have i1 := mul_le_mul_of_nonneg_left c1 ha1
    have i2 := mul_le_mul_of_nonneg_left c2 ha2
    have i3 := mul_le_mul_of_nonneg_left cz hβ
    linarith
  -- the errors
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have e1 : a1 / 5 * (2 / 5 * r) * T1 ≤ 4 / 5 * a1 * r * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hT1' (by positivity : (0 : ℝ) ≤ a1 / 5 * (2 / 5 * r))
    linarith
  have e2 : a2 / 5 * (2 / 5 * r) * T2 ≤ 4 / 5 * a2 * r * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hT2' (by positivity : (0 : ℝ) ≤ a2 / 5 * (2 / 5 * r))
    linarith
  have e3 : β / 2 * (4 / 5 * r) * TPQ ≤ 2 * β / 5 * r * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ β / 2 * (4 / 5 * r))
    linarith
  have e4 : (β / 2 * (1 + 4 / 5 * r) + κ) * TQQ ≤ (β / 2 * (1 + 4 / 750) + κ) * (r ^ 4 / 25) := by
    have h1 : β / 2 * (1 + 4 / 5 * r) + κ ≤ β / 2 * (1 + 4 / 750) + κ := by
      have := mul_le_mul_of_nonneg_left hr1 hβ
      linarith
    have h2 : 0 ≤ β / 2 * (1 + 4 / 5 * r) + κ := by positivity
    calc (β / 2 * (1 + 4 / 5 * r) + κ) * TQQ ≤ (β / 2 * (1 + 4 / 5 * r) + κ) * (r ^ 4 / 25) :=
          mul_le_mul_of_nonneg_left hQQ' h2
      _ ≤ (β / 2 * (1 + 4 / 750) + κ) * (r ^ 4 / 25) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have e5 : φ3 / 6 * cub ≤ φ3 / 16 * r * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcub (by positivity : (0 : ℝ) ≤ φ3 / 6)
    linarith
  -- the sum
  have hsum : (μ / 2 - (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * r
      - (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25) * r ^ 2 ≤ L + Fq - φ3 / 6 * cub := by
    have e6 : (β / 2 * (1 + 4 / 750) + κ) * (r ^ 4 / 25) = (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25 * r ^ 2 := by
      ring
    have e7 : (μ / 2 - (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * r
        - (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25) * r ^ 2
        = μ / 2 * r ^ 2 - 4 / 5 * a1 * r * r ^ 2 - 4 / 5 * a2 * r * r ^ 2 - 2 * β / 5 * r * r ^ 2
          - φ3 / 16 * r * r ^ 2 - (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25 * r ^ 2 := by ring
    have e8 : a1 / 5 * (1 - 2 / 5 * r) * T1 + a2 / 5 * (1 - 2 / 5 * r) * T2
        - β / 2 * (1 + 4 / 5 * r) * (TPQ + TQQ)
        = a1 / 5 * T1 + a2 / 5 * T2 - β / 2 * TPQ - a1 / 5 * (2 / 5 * r) * T1 - a2 / 5 * (2 / 5 * r) * T2
          - β / 2 * (4 / 5 * r) * TPQ - (β / 2 * (1 + 4 / 5 * r) + κ) * TQQ + κ * TQQ := by ring
    rw [e7, ← e6]
    rw [e8] at hL1
    linarith
  have hbr : (1 / 400 : ℝ) ≤ μ / 2 - (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * r
      - (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25 := by
    have h1 : (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * r
        ≤ (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * (1 / 150) :=
      mul_le_mul_of_nonneg_left hr1 (by positivity)
    have h2 : r ^ 2 ≤ (1 / 150) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
    have h3 : (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25 ≤ (β / 2 * (1 + 4 / 750) + κ) * (1 / 150) ^ 2 / 25 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ β / 2 * (1 + 4 / 750) + κ)
      linarith
    linarith
  calc 1 / 400 * r ^ 2 ≤ (μ / 2 - (4 / 5 * (a1 + a2) + 2 * β / 5 + φ3 / 16) * r
        - (β / 2 * (1 + 4 / 750) + κ) * r ^ 2 / 25) * r ^ 2 := mul_le_mul_of_nonneg_right hbr hr2
    _ ≤ L + Fq - φ3 / 6 * cub := hsum


/-! ## The frame of a configuration -/

namespace LData

variable {D : LData} (hD : D.Ok) (X : Matrix (Fin 10) (Fin 4) ℝ)

/-- `trace (Q * G)`, the squared Frobenius norm of the part of the configuration in the kernel of `Gs`. -/
noncomputable def zeta (D : LData) (X : Matrix (Fin 10) (Fin 4) ℝ) : ℝ := trace (D.Q * (X * Xᵀ))

theorem P_eq (D : LData) : D.P = 1 - D.Q := by
  unfold LData.Q
  abel

include hD in
theorem zeta_eq_fro : zeta D X = fro (D.Q * X) := by
  rw [fro_eq_trace, Matrix.transpose_mul, Q_symm hD]
  unfold zeta
  have e : D.Q * X * (Xᵀ * D.Q) = D.Q * (X * Xᵀ) * D.Q := by simp only [Matrix.mul_assoc]
  have e' : trace (D.Q * (X * Xᵀ) * D.Q) = trace (D.Q * (X * Xᵀ)) := by
    rw [Matrix.trace_mul_comm (D.Q * (X * Xᵀ)) D.Q]
    have a : D.Q * (D.Q * (X * Xᵀ)) = D.Q * D.Q * (X * Xᵀ) := by rw [Matrix.mul_assoc]
    rw [a, Q_mul_Q hD]
  rw [e, e']

include hD in
theorem zeta_nonneg : 0 ≤ zeta D X := by
  rw [zeta_eq_fro hD]
  exact fro_nonneg _

theorem diag_G (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (i : Fin 10) : (X * Xᵀ) i i = 1 := by
  rw [Matrix.mul_apply, ← hX i]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply]
  ring

theorem trace_G (hX : ∀ i, ∑ k, X i k ^ 2 = 1) : trace (X * Xᵀ) = 10 := by
  unfold Matrix.trace
  rw [sum_congr rfl fun i _ => (by rw [Matrix.diag, diag_G X hX] : (X * Xᵀ).diag i = 1)]
  simp

theorem trace_Gs_G (D : LData) (hX : ∀ i, ∑ k, X i k ^ 2 = 1) : trace (D.Gs * (X * Xᵀ)) = 5 / 2 * (10 - zeta D X) := by
  rw [Gs_eq (D := D), P_eq D, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, trace_G X hX]
  rfl

include hD in
theorem delta_symm : (X * Xᵀ - D.Gs)ᵀ = X * Xᵀ - D.Gs := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hD.symm]

include hD in
theorem delta_diag (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (i : Fin 10) : (X * Xᵀ - D.Gs) i i = 0 := by
  rw [Matrix.sub_apply, diag_G X hX, hD.diag, sub_self]

include hD in
/-- `trace (Gs * Δ) = -(5 / 2) ζ`. -/
theorem trace_Gs_delta (hX : ∀ i, ∑ k, X i k ^ 2 = 1) :
    trace (D.Gs * (X * Xᵀ - D.Gs)) = -(5 / 2) * zeta D X := by
  rw [Matrix.mul_sub, Matrix.trace_sub, trace_Gs_G X D hX, trace_Gs_sq hD]
  ring

include hD in
theorem fro_delta (hX : ∀ i, ∑ k, X i k ^ 2 = 1) :
    fro (X * Xᵀ - D.Gs) = trace (X * Xᵀ * (X * Xᵀ)) - 25 + 5 * zeta D X := by
  rw [fro_symm _ (delta_symm hD X)]
  have e : (X * Xᵀ - D.Gs) * (X * Xᵀ - D.Gs)
      = X * Xᵀ * (X * Xᵀ) - X * Xᵀ * D.Gs - D.Gs * (X * Xᵀ) + D.Gs * D.Gs := by noncomm_ring
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (X * Xᵀ) D.Gs,
    trace_Gs_G X D hX, trace_Gs_sq hD]
  ring

include hD in
/-- **The frame operator.** The squared Frobenius norm of `Xᵀ * X - 5 / 2` is `fro Δ - 5 ζ`. -/
theorem fro_frame (hX : ∀ i, ∑ k, X i k ^ 2 = 1) :
    fro (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = fro (X * Xᵀ - D.Gs) - 5 * zeta D X := by
  have hsymm : (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ = Xᵀ * X - (5 / 2 : ℝ) • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_one]
  have e1 : trace (Xᵀ * X) = 10 := by
    rw [Matrix.trace_mul_comm]
    exact trace_G X hX
  have e2 : trace (Xᵀ * X * (Xᵀ * X)) = trace (X * Xᵀ * (X * Xᵀ)) := by
    have a1 : Xᵀ * X * (Xᵀ * X) = Xᵀ * (X * Xᵀ * X) := by simp only [Matrix.mul_assoc]
    have a2 : X * Xᵀ * X * Xᵀ = X * Xᵀ * (X * Xᵀ) := by simp only [Matrix.mul_assoc]
    rw [a1, Matrix.trace_mul_comm, a2]
  rw [fro_eq_trace, hsymm, fro_delta hD X hX]
  have e3 : (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * (Xᵀ * X - (5 / 2 : ℝ) • 1)
      = Xᵀ * X * (Xᵀ * X) - (5 : ℝ) • (Xᵀ * X) + (25 / 4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, smul_smul]
    have e4 : (5 : ℝ) • (Xᵀ * X) = (5 / 2 : ℝ) • (Xᵀ * X) + (5 / 2 : ℝ) • (Xᵀ * X) := by
      rw [← add_smul]
      norm_num
    rw [e4]
    norm_num
    abel
  rw [e3, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, e1, e2]
  simp
  ring

/-- The quadratic form of a matrix whose Frobenius norm is at most `r`. -/
theorem quad_le {n : Type*} [Fintype n] (A : Matrix n n ℝ) (c : n → ℝ) (r : ℝ) (hr : 0 ≤ r) (hA : fro A ≤ r ^ 2) :
    |c ⬝ᵥ (A *ᵥ c)| ≤ r * (c ⬝ᵥ c) := by
  have e : c ⬝ᵥ (A *ᵥ c) = ∑ a : n, ∑ b : n, A a b * (c a * c b) := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  have h1 := sum_mul_sq_le A (Matrix.of fun a b => c a * c b)
  have e2 : fro (Matrix.of fun a b : n => c a * c b) = (c ⬝ᵥ c) ^ 2 := by
    unfold fro
    simp only [Matrix.of_apply, dotProduct]
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  have hcc : 0 ≤ c ⬝ᵥ c := by
    simp only [dotProduct]
    exact sum_nonneg fun a _ => mul_self_nonneg _
  have h3 : (c ⬝ᵥ (A *ᵥ c)) ^ 2 ≤ (r * (c ⬝ᵥ c)) ^ 2 := by
    rw [e]
    simp only [Matrix.of_apply] at h1
    calc (∑ a : n, ∑ b : n, A a b * (c a * c b)) ^ 2 ≤ fro A * fro (Matrix.of fun a b : n => c a * c b) := h1
      _ ≤ r ^ 2 * (c ⬝ᵥ c) ^ 2 := by
        rw [e2]
        exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = (r * (c ⬝ᵥ c)) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h3 (mul_nonneg hr hcc)

include hD in
/-- **The part of the kernel.** `(5 / 2 - r) ζ ≤ T_PQ + T_QQ`. -/
theorem zeta_le (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (r : ℝ) (hr : 0 ≤ r) (hr2 : fro (X * Xᵀ - D.Gs) ≤ r ^ 2) :
    (5 / 2 - r) * zeta D X ≤ trace ((X * Xᵀ - D.Gs) * D.P * (X * Xᵀ - D.Gs) * D.Q)
      + trace ((X * Xᵀ - D.Gs) * D.Q * (X * Xᵀ - D.Gs) * D.Q) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (Fin 10) (Fin 10) ℝ, Δ = X * Xᵀ - D.Gs := ⟨_, rfl⟩
  have hG : X * Xᵀ = Δ + D.Gs := by rw [hΔ]; abel
  rw [← hΔ]
  have hA : fro (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ≤ r ^ 2 := by
    rw [fro_frame hD X hX]
    have := zeta_nonneg hD X
    linarith
  have h1 := trace_conj_le (D.Q * X) (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) r hr hA
  rw [← zeta_eq_fro hD X] at h1
  -- the conjugate of the frame operator
  have e1 : D.Q * X * (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * (D.Q * X)ᵀ
      = D.Q * X * (Xᵀ * X) * (D.Q * X)ᵀ - (5 / 2 : ℝ) • (D.Q * X * (D.Q * X)ᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have e2 : trace (D.Q * X * (D.Q * X)ᵀ) = zeta D X := by
    rw [← fro_eq_trace, zeta_eq_fro hD X]
  have e3 : D.Q * X * (Xᵀ * X) * (D.Q * X)ᵀ = D.Q * (X * Xᵀ) * ((X * Xᵀ) * D.Q) := by
    rw [Matrix.transpose_mul, Q_symm hD]
    simp only [Matrix.mul_assoc]
  have hQG : D.Q * (X * Xᵀ) = D.Q * Δ := by rw [hG, Matrix.mul_add, Q_mul_Gs hD, add_zero]
  have hGQ : X * Xᵀ * D.Q = Δ * D.Q := by rw [hG, Matrix.add_mul, Gs_mul_Q hD, add_zero]
  have e4 : D.Q * Δ * (Δ * D.Q) = D.Q * (Δ * D.P * Δ * D.Q) + D.Q * (Δ * D.Q * Δ * D.Q) := by
    have a1 : D.Q * Δ * (Δ * D.Q) = D.Q * Δ * (D.P + D.Q) * (Δ * D.Q) := by
      rw [P_add_Q (D := D), Matrix.mul_one]
    rw [a1]
    noncomm_ring
  have e5 : trace (D.Q * (Δ * D.P * Δ * D.Q)) = trace (Δ * D.P * Δ * D.Q) := by
    rw [Matrix.trace_mul_comm]
    have a2 : Δ * D.P * Δ * D.Q * D.Q = Δ * D.P * Δ * (D.Q * D.Q) := by noncomm_ring
    rw [a2, Q_mul_Q hD]
  have e6 : trace (D.Q * (Δ * D.Q * Δ * D.Q)) = trace (Δ * D.Q * Δ * D.Q) := by
    rw [Matrix.trace_mul_comm]
    have a2 : Δ * D.Q * Δ * D.Q * D.Q = Δ * D.Q * Δ * (D.Q * D.Q) := by noncomm_ring
    rw [a2, Q_mul_Q hD]
  rw [e1, Matrix.trace_sub, Matrix.trace_smul, e2, e3, hQG, hGQ, e4, Matrix.trace_add, e5, e6] at h1
  have h2 := (abs_le.mp h1).1
  simp only [smul_eq_mul] at h2
  linarith

include hD in
/-- `T_QQ ≤ ζ²`. -/
theorem tQQ_le :
    trace ((X * Xᵀ - D.Gs) * D.Q * (X * Xᵀ - D.Gs) * D.Q) ≤ zeta D X ^ 2 := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (Fin 10) (Fin 10) ℝ, Δ = X * Xᵀ - D.Gs := ⟨_, rfl⟩
  have hG : X * Xᵀ = Δ + D.Gs := by rw [hΔ]; abel
  have hΔs : Δᵀ = Δ := by rw [hΔ]; exact delta_symm hD X
  rw [← hΔ, tr4_eq_fro Δ D.Q D.Q hΔs (Q_symm hD) (Q_symm hD) (Q_mul_Q hD) (Q_mul_Q hD)]
  have hQG : D.Q * Δ = D.Q * (X * Xᵀ) := by rw [hG, Matrix.mul_add, Q_mul_Gs hD, add_zero]
  have e : D.Q * Δ * D.Q = D.Q * X * (D.Q * X)ᵀ := by
    rw [hQG, Matrix.transpose_mul, Q_symm hD]
    simp only [Matrix.mul_assoc]
  rw [e, zeta_eq_fro hD X]
  exact fro_gram_le' _

/-- **The centroid of a vector of the kernel.** `|Δ w|² ≤ (5 / 2 + r) wᵀ Δ w`. -/
theorem cent_ge (hD : D.Ok) (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (w : Fin 10 → ℝ) (hw : D.Gs *ᵥ w = 0) (r : ℝ)
    (hr : 0 ≤ r) (hr2 : fro (X * Xᵀ - D.Gs) ≤ r ^ 2) :
    ((X * Xᵀ - D.Gs) *ᵥ w) ⬝ᵥ ((X * Xᵀ - D.Gs) *ᵥ w) ≤ (5 / 2 + r) * (w ⬝ᵥ ((X * Xᵀ - D.Gs) *ᵥ w)) := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, c = Xᵀ *ᵥ w := ⟨_, rfl⟩
  have hA : fro (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ≤ r ^ 2 := by
    rw [fro_frame hD X hX]
    have := zeta_nonneg hD X
    linarith
  have h1 := quad_le (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) c r hr hA
  have eΔ : (X * Xᵀ - D.Gs) *ᵥ w = X *ᵥ c := by
    rw [Matrix.sub_mulVec, hw, sub_zero, hc, Matrix.mulVec_mulVec]
  have e1 : (X *ᵥ c) ⬝ᵥ (X *ᵥ c) = c ⬝ᵥ ((Xᵀ * X) *ᵥ c) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  have e2 : w ⬝ᵥ (X *ᵥ c) = c ⬝ᵥ c := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hc]
  have e3 : c ⬝ᵥ ((Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ c)
      = c ⬝ᵥ ((Xᵀ * X) *ᵥ c) - 5 / 2 * (c ⬝ᵥ c) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [eΔ, e1, e2]
  rw [e3] at h1
  have h2 := (abs_le.mp h1).2
  linarith

end LData

/-! ## The local theorem -/

/-- The sum over the pairs `i < j` of a symmetric function is half of the sum over all pairs of different
indices. -/
theorem sum_lt_eq_half (F : Fin 10 → Fin 10 → ℝ) (hsym : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j = 1 / 2 * ∑ i, ∑ j, F i j := by
  rw [sum_all_eq F hsym hd]
  ring

/-- **The local theorem for a tight configuration.** -/
theorem local_matrix (D : LData) (hD : D.Ok) (X : Matrix (Fin 10) (Fin 4) ℝ) (hX : ∀ i, ∑ k, X i k ^ 2 = 1)
    (hsmall : fro (X * Xᵀ - D.Gs) ≤ 1 / 22500) :
    ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (D.Gs i j) + 1 / 400 * fro (X * Xᵀ - D.Gs)
      ≤ ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot ((X * Xᵀ) i j) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (Fin 10) (Fin 10) ℝ, Δ = X * Xᵀ - D.Gs := ⟨_, rfl⟩
  have hG : ∀ i j, (X * Xᵀ) i j = D.Gs i j + Δ i j := by
    intro i j
    rw [hΔ, Matrix.sub_apply]
    ring
  have hΔs : Δᵀ = Δ := by rw [hΔ]; exact LData.delta_symm hD X
  have hΔd : ∀ i, Δ i i = 0 := by intro i; rw [hΔ]; exact LData.delta_diag hD X hX i
  have hΔij : ∀ i j, Δ i j = Δ j i := fun i j => by
    have := congrFun (congrFun hΔs j) i
    rw [Matrix.transpose_apply] at this
    exact this
  have hGs : ∀ i j, D.Gs i j = D.Gs j i := fun i j => by
    have := congrFun (congrFun hD.symm j) i
    rw [Matrix.transpose_apply] at this
    exact this
  -- the radius
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (fro Δ) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrsq : r ^ 2 = fro Δ := by rw [hr]; exact Real.sq_sqrt (fro_nonneg _)
  have hr1 : r ≤ 1 / 150 := by
    rw [hr, Real.sqrt_le_left (by norm_num)]
    rw [← hΔ] at hsmall
    calc fro Δ ≤ 1 / 22500 := hsmall
      _ = (1 / 150) ^ 2 := by norm_num
  have hfro : fro (X * Xᵀ - D.Gs) ≤ r ^ 2 := by rw [← hΔ, hrsq]
  -- the entries of `Δ`
  have hent : ∀ i j, i ≠ j → |Δ i j| ≤ 3 / 4 * r := by
    intro i j hij
    have h1 : Δ i j ^ 2 + Δ j i ^ 2 ≤ fro Δ := by
      unfold fro
      have a1 : Δ i j ^ 2 + Δ j i ^ 2 ≤ ∑ k, Δ i k ^ 2 + ∑ k, Δ j k ^ 2 := by
        have b1 := single_le_sum (fun k _ => sq_nonneg (Δ i k)) (mem_univ j)
        have b2 := single_le_sum (fun k _ => sq_nonneg (Δ j k)) (mem_univ i)
        linarith
      have a2 : ∑ k, Δ i k ^ 2 + ∑ k, Δ j k ^ 2 ≤ ∑ l, ∑ k, Δ l k ^ 2 := by
        have b3 := add_sum_erase univ (fun l => ∑ k, Δ l k ^ 2) (mem_univ i)
        have b4 := single_le_sum (f := fun l : Fin 10 => ∑ k : Fin 10, Δ l k ^ 2) (s := univ.erase i)
          (fun l _ => sum_nonneg fun k _ => sq_nonneg (Δ l k)) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
        linarith
      linarith
    rw [← hΔij i j, ← hrsq] at h1
    have h2 : Δ i j ^ 2 ≤ (3 / 4 * r) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq h2 (by positivity)
  have hlt1 : ∀ i j, i ≠ j → D.Gs i j + Δ i j < 1 := by
    intro i j hij
    have h1 := hD.off i j hij
    have h2 := (abs_le.mp (hent i j hij)).2
    linarith
  -- Taylor's formula for every pair
  have htay : ∀ i j, i ≠ j →
      pot (D.Gs i j) + (D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j) * Δ i j
        + 1 / 2 * (D.F2 i j * Δ i j ^ 2) - D.φ3 / 6 * |Δ i j| ^ 3 ≤ pot ((X * Xᵀ) i j) := by
    intro i j hij
    have h0 : D.Gs i j < 1 := by linarith [hD.off i j hij]
    have h1 := taylor3 h0 (hlt1 i j hij)
    rw [hG i j]
    have hpos : 0 < 1 - D.Gs i j := by linarith
    have e1 : Δ i j / (2 * (1 - D.Gs i j) ^ 2)
        = (D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j) * Δ i j := by
      rw [← hD.d1 i j hij]
      ring
    have e2 : Δ i j ^ 2 / (2 * (1 - D.Gs i j) ^ 3) = 1 / 2 * (D.F2 i j * Δ i j ^ 2) := by
      rw [hD.d2 i j hij]
      field_simp
    have e3 : |Δ i j| ^ 3 / (2 * (1 - D.Gs i j) ^ 4) ≤ D.φ3 / 6 * |Δ i j| ^ 3 := by
      have h3 := hD.d3 i j hij
      have h4 : 0 ≤ |Δ i j| ^ 3 := by positivity
      have e4 : |Δ i j| ^ 3 / (2 * (1 - D.Gs i j) ^ 4) = 3 / (1 - D.Gs i j) ^ 4 / 6 * |Δ i j| ^ 3 := by
        field_simp
        ring
      rw [e4]
      exact mul_le_mul_of_nonneg_right (by linarith) h4
    rw [e1, e2] at h1
    linarith
  -- the sum over the pairs
  have hsum : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
        (pot (D.Gs i j) + (D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j) * Δ i j
          + 1 / 2 * (D.F2 i j * Δ i j ^ 2) - D.φ3 / 6 * |Δ i j| ^ 3)
      ≤ ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot ((X * Xᵀ) i j) :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => htay i j (ne_of_lt (mem_filter.mp hj).2)
  simp only [sum_sub_distrib, sum_add_distrib] at hsum
  -- the linear part
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j) * Δ i j := ⟨_, rfl⟩
  have hL : L = (D.a1 * (D.w1 ⬝ᵥ (Δ *ᵥ D.w1)) + D.a2 * (D.w2 ⬝ᵥ (Δ *ᵥ D.w2))) / 2
      - 5 * D.β / 4 * LData.zeta D X := by
    rw [hLdef, sum_lt_eq_half (fun i j => (D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j) * Δ i j)
      (fun i j => by rw [hGs i j, hΔij i j]; ring) (fun i => by rw [hΔd i, mul_zero])]
    have e1 : ∑ i : Fin 10, ∑ j : Fin 10, D.Gs i j * Δ i j = trace (D.Gs * Δ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hΔij i j]
    have e2 : ∀ w : Fin 10 → ℝ, ∑ i : Fin 10, ∑ j : Fin 10, w i * w j * Δ i j = w ⬝ᵥ (Δ *ᵥ w) := by
      intro w
      simp only [dotProduct, mulVec, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    have e3 : ∑ i : Fin 10, ∑ j : Fin 10,
          (D.β * D.Gs i j + D.a1 * D.w1 i * D.w1 j + D.a2 * D.w2 i * D.w2 j) * Δ i j
        = D.β * (∑ i : Fin 10, ∑ j : Fin 10, D.Gs i j * Δ i j)
          + D.a1 * (∑ i : Fin 10, ∑ j : Fin 10, D.w1 i * D.w1 j * Δ i j)
          + D.a2 * (∑ i : Fin 10, ∑ j : Fin 10, D.w2 i * D.w2 j * Δ i j) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [e3, e1, e2, e2, hΔ, LData.trace_Gs_delta hD X hX]
    ring
  -- the quadratic part
  obtain ⟨Fq, hFqdef⟩ : ∃ Fq : ℝ, Fq = 1 / 4 * ∑ i : Fin 10, ∑ j : Fin 10, D.F2 i j * Δ i j ^ 2 := ⟨_, rfl⟩
  have hFq : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), 1 / 2 * (D.F2 i j * Δ i j ^ 2) = Fq := by
    have hF2 : ∀ i j, i ≠ j → D.F2 i j = D.F2 j i := by
      intro i j hij
      rw [hD.d2 i j hij, hD.d2 j i (Ne.symm hij), hGs i j]
    rw [sum_lt_eq_half (fun i j => 1 / 2 * (D.F2 i j * Δ i j ^ 2))
      (fun i j => by
        by_cases hij : i = j
        · rw [hij]
        · rw [hF2 i j hij, hΔij i j])
      (fun i => by rw [hΔd i]; ring), hFqdef]
    simp only [← mul_sum]
    ring
  -- the cubic part
  obtain ⟨cub, hcubdef⟩ : ∃ cub : ℝ, cub = ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), |Δ i j| ^ 3 :=
    ⟨_, rfl⟩
  have hsq2 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), Δ i j ^ 2 = 1 / 2 * r ^ 2 := by
    rw [sum_lt_eq_half (fun i j => Δ i j ^ 2) (fun i j => by rw [hΔij i j]) (fun i => by rw [hΔd i]; ring), hrsq]
    rfl
  have hcub : cub ≤ 3 / 8 * r ^ 3 := by
    have h1 : cub ≤ ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), 3 / 4 * r * Δ i j ^ 2 := by
      rw [hcubdef]
      refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
      have h2 := hent i j (ne_of_lt (mem_filter.mp hj).2)
      have e : |Δ i j| ^ 3 = |Δ i j| * Δ i j ^ 2 := by
        rw [← sq_abs (Δ i j)]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    simp only [← mul_sum] at h1
    rw [hsq2] at h1
    linarith [h1]
  have hcubsum : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), D.φ3 / 6 * |Δ i j| ^ 3 = D.φ3 / 6 * cub := by
    rw [hcubdef]
    simp only [← mul_sum]
  -- the hypotheses of `scalar_final`
  have hT : ∀ w : Fin 10 → ℝ, w ⬝ᵥ w ≤ 10 → (Δ *ᵥ w) ⬝ᵥ (Δ *ᵥ w) ≤ 10 * r ^ 2 := by
    intro w hw
    have h1 : (Δ *ᵥ w) ⬝ᵥ (Δ *ᵥ w) ≤ fro Δ * (w ⬝ᵥ w) := by
      simp only [dotProduct, mulVec, fro]
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      have h := sum_mul_sq_le_sq_mul_sq univ (fun j => Δ i j) (fun j => w j)
      have e : (∑ j, Δ i j * w j) * (∑ j, Δ i j * w j) = (∑ j, Δ i j * w j) ^ 2 := by ring
      have e2 : ∑ j, w j * w j = ∑ j, w j ^ 2 := sum_congr rfl fun j _ => by ring
      rw [e, e2]
      exact h
    rw [hrsq]
    have h2 : fro Δ * (w ⬝ᵥ w) ≤ fro Δ * 10 := mul_le_mul_of_nonneg_left hw (fro_nonneg _)
    linarith
  have hTn : ∀ w : Fin 10 → ℝ, 0 ≤ (Δ *ᵥ w) ⬝ᵥ (Δ *ᵥ w) := by
    intro w
    simp only [dotProduct]
    exact sum_nonneg fun a _ => mul_self_nonneg _
  have hg1 := LData.cent_ge X hD hX D.w1 hD.ker1 r hr0 hfro
  have hg2 := LData.cent_ge X hD hX D.w2 hD.ker2 r hr0 hfro
  have hz := LData.zeta_le hD X hX r hr0 hfro
  have hqq := LData.tQQ_le hD X
  rw [← hΔ] at hg1 hg2 hz hqq
  have hstar := hD.star Δ hΔs hΔd
  rw [← hrsq, ← hFqdef] at hstar
  have hζ5 : 5 * LData.zeta D X ≤ r ^ 2 := by
    have h1 := fro_nonneg (Xᵀ * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    rw [LData.fro_frame hD X hX, ← hΔ, ← hrsq] at h1
    linarith
  have hPQle : trace (Δ * D.P * Δ * D.Q) ≤ r ^ 2 := by
    rw [hrsq]
    exact LData.tPQ_le hD Δ hΔs
  have key := scalar_final hD.ha1 hD.ha2 hD.hβ hD.hκ hD.hφ hr0 hr1 (LData.zeta_nonneg hD X) hζ5
    (hTn D.w1) (hTn D.w2) (hT D.w1 hD.nw1) (hT D.w2 hD.nw2) hg1 hg2 (LData.tPQ_nonneg hD Δ hΔs) hPQle
    (LData.tQQ_nonneg hD Δ hΔs) hqq hz hcub hL hstar hD.num
  rw [← hLdef, hFq, hcubsum] at hsum
  rw [← hΔ, ← hrsq]
  linarith

/-- info: 'S3N10.local_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_matrix

end S3N10
