module

public import S3N10.LocalP

/-!
# The local theorem at the two orthogonal pentagons

`local_Q`: let `x` be ten unit vectors of `ℝ⁴` whose inner products differ from the inner products `gQc i j` of the
two orthogonal pentagons by so little that the sum of the squares of the differences over the pairs `i < j` is at
most `1 / 45000`. Then

  `45 / 2 + (1 / 200) * ∑ i < j, (⟪x i, x j⟫ - gQc i j)² ≤ energyE x`.

The proof applies `S3N10.local_matrix` to the data `dataQ`. The inner products lie in `ℚ(√5)`: with the integer
tables `T₀ = tabQ 0` and `T₁ = tabQ 1` they are `(T₀ + √5 T₁) / 4`. All identities reduce to identities between
integers and to `√5 * √5 = 5`. The inequality between quadratic forms is a polynomial of degree one in `√5` after
this reduction, so it follows from the positivity of the two rational forms `formQ 2236` and `formQ 2237`, since
`2236 / 1000 ≤ √5 ≤ 2237 / 1000`.
-/

@[expose] public section

namespace S3N10

open Finset Matrix

/-! ## The integer tables -/

/-- The signs of the two sets. -/
def sgnQ (a : Nat) : Int := if Nat.blt a 5 then 1 else -1

theorem tabQ0_symm : ∀ i j : Fin 10, tabQ 0 i j = tabQ 0 j i := by decide +kernel

theorem tabQ1_symm : ∀ i j : Fin 10, tabQ 1 i j = tabQ 1 j i := by decide +kernel

theorem tabQ_diag : ∀ i : Fin 10, tabQ 0 i i = 4 ∧ tabQ 1 i i = 0 := by decide +kernel

theorem tabQ_sqA : ∀ i j : Fin 10,
    ∑ k : Fin 10, (tabQ 0 i k * tabQ 0 k j + 5 * (tabQ 1 i k * tabQ 1 k j)) = 10 * tabQ 0 i j := by decide +kernel

theorem tabQ_sqB : ∀ i j : Fin 10,
    ∑ k : Fin 10, (tabQ 0 i k * tabQ 1 k j + tabQ 1 i k * tabQ 0 k j) = 10 * tabQ 1 i j := by decide +kernel

theorem tabQ_row0 : ∀ i : Fin 10, ∑ j : Fin 10, tabQ 0 i j = 0 := by decide +kernel

theorem tabQ_row1 : ∀ i : Fin 10, ∑ j : Fin 10, tabQ 1 i j = 0 := by decide +kernel

theorem tabQ_sgn0 : ∀ i : Fin 10, ∑ j : Fin 10, tabQ 0 i j * sgnQ j = 0 := by decide +kernel

theorem tabQ_sgn1 : ∀ i : Fin 10, ∑ j : Fin 10, tabQ 1 i j * sgnQ j = 0 := by decide +kernel

/-- The three kinds of pairs: neighbours on a pentagram, the other pairs of one set, two points of different
sets. -/
theorem tabQ_cases : ∀ i j : Fin 10, i ≠ j →
    (tabQ 0 i j = -1 ∧ tabQ 1 i j = -1 ∧ sgnQ i * sgnQ j = 1) ∨
    (tabQ 0 i j = -1 ∧ tabQ 1 i j = 1 ∧ sgnQ i * sgnQ j = 1) ∨
    (tabQ 0 i j = 0 ∧ tabQ 1 i j = 0 ∧ sgnQ i * sgnQ j = -1) := by decide +kernel

theorem tabQ2 : ∀ a b : Fin 10, tabQ 2 a b = (if a = b then 10 else 0) - tabQ 0 a b := by decide +kernel

theorem tabQ3 : ∀ a b : Fin 10, tabQ 3 a b = 1 := by decide +kernel

theorem tabQ4 : ∀ a b : Fin 10, tabQ 4 a b = sgnQ a * sgnQ b := by decide +kernel

theorem tabQ5 : ∀ a b : Fin 10, tabQ 5 a b = if a = b then 1 else 0 := by decide +kernel

theorem tabQ1_upper : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), tabQ 1 i j = 0 := by decide +kernel

theorem pairs_count : ∑ i : Fin 10, ∑ _j ∈ univ.filter (fun j => i < j), (1 : ℤ) = 45 := by decide +kernel

theorem sgnQ_sq : ∑ a : Fin 10, sgnQ a * sgnQ a = 10 := by decide +kernel

/-! ## The square root of five -/

theorem sqrt5_sq : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem sqrt5_lo : (2236 : ℝ) / 1000 ≤ √5 := by
  nlinarith [Real.sqrt_nonneg (5 : ℝ), sqrt5_sq]

theorem sqrt5_hi : √5 ≤ (2237 : ℝ) / 1000 := by
  nlinarith [Real.sqrt_nonneg (5 : ℝ), sqrt5_sq]

/-! ## The inner products -/

/-- The inner products of the two pentagons in terms of the two integer tables. -/
theorem gQc_tab (i j : Fin 10) :
    gQc i j = ((tabQ 0 i j : ℤ) : ℝ) / 4 + √5 * ((tabQ 1 i j : ℤ) : ℝ) / 4 := by
  unfold gQc
  simp only [tabQ]
  split_ifs <;> push_cast <;> ring

/-- The three kinds of pairs of distinct points. -/
theorem gQc_class (i j : Fin 10) (hij : i ≠ j) :
    (gQc i j = -(√5 + 1) / 4 ∧ tabQ 0 i j = -1 ∧ tabQ 1 i j = -1
        ∧ ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ) = 1) ∨
    (gQc i j = (√5 - 1) / 4 ∧ tabQ 0 i j = -1 ∧ tabQ 1 i j = 1
        ∧ ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ) = 1) ∨
    (gQc i j = 0 ∧ tabQ 0 i j = 0 ∧ tabQ 1 i j = 0 ∧ ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ) = -1) := by
  rcases tabQ_cases i j hij with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine Or.inl ⟨?_, h0, h1, ?_⟩
    · rw [gQc_tab, h0, h1]
      push_cast
      ring
    · rw [← Int.cast_mul, h2]
      norm_num
  · refine Or.inr (Or.inl ⟨?_, h0, h1, ?_⟩)
    · rw [gQc_tab, h0, h1]
      push_cast
      ring
    · rw [← Int.cast_mul, h2]
      norm_num
  · refine Or.inr (Or.inr ⟨?_, h0, h1, ?_⟩)
    · rw [gQc_tab, h0, h1]
      push_cast
      ring
    · rw [← Int.cast_mul, h2]
      norm_num

/-! ## The data of the two pentagons -/

/-- The data of the local theorem at the two orthogonal pentagons. -/
noncomputable def dataQ : LData where
  Gs := Matrix.of gQc
  F2 := Matrix.of fun i j => 1 - 3 / 5 * ((tabQ 0 i j : ℤ) : ℝ) + 16 / 25 * √5 * ((tabQ 1 i j : ℤ) : ℝ)
  w1 := fun _ => 1
  w2 := fun a => ((sgnQ a : ℤ) : ℝ)
  a1 := 13 / 20
  a2 := 3 / 20
  β := 4 / 5
  μ := 1 / 20
  κ := 2
  φ3 := 66 / 5

/-- The matrices of the form `formQ ξ`. -/
noncomputable def mQ (k : ℕ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun a b => ((tabQ k a b : ℤ) : ℝ)

theorem formQ_mat (ξ : ℤ) (k : ℕ) : (formQ ξ).mat k = mQ k := rfl

theorem dataQ_P : dataQ.P = (1 / 10 : ℝ) • mQ 0 + (√5 / 10) • mQ 1 := by
  ext a b
  show 2 / 5 * gQc a b = 1 / 10 * ((tabQ 0 a b : ℤ) : ℝ) + √5 / 10 * ((tabQ 1 a b : ℤ) : ℝ)
  rw [gQc_tab]
  ring

theorem dataQ_Q : dataQ.Q = (1 / 10 : ℝ) • mQ 2 - (√5 / 10) • mQ 1 := by
  ext a b
  show (1 : Matrix (Fin 10) (Fin 10) ℝ) a b - 2 / 5 * gQc a b
    = 1 / 10 * ((tabQ 2 a b : ℤ) : ℝ) - √5 / 10 * ((tabQ 1 a b : ℤ) : ℝ)
  rw [gQc_tab, tabQ2]
  by_cases hab : a = b
  · rw [if_pos hab, hab, Matrix.one_apply_eq]
    push_cast
    ring
  · rw [if_neg hab, Matrix.one_apply_ne hab]
    push_cast
    ring

theorem mQ3 : mQ 3 = Matrix.of fun a b : Fin 10 => dataQ.w1 a * dataQ.w1 b := by
  ext a b
  show ((tabQ 3 a b : ℤ) : ℝ) = 1 * 1
  rw [tabQ3]
  norm_num

theorem mQ4 : mQ 4 = Matrix.of fun a b : Fin 10 => dataQ.w2 a * dataQ.w2 b := by
  ext a b
  show ((tabQ 4 a b : ℤ) : ℝ) = ((sgnQ a : ℤ) : ℝ) * ((sgnQ b : ℤ) : ℝ)
  rw [tabQ4]
  exact Int.cast_mul _ _

theorem mQ5 : mQ 5 = 1 := by
  ext a b
  show ((tabQ 5 a b : ℤ) : ℝ) = (1 : Matrix (Fin 10) (Fin 10) ℝ) a b
  rw [tabQ5]
  by_cases hab : a = b
  · rw [if_pos hab, hab, Matrix.one_apply_eq]
    norm_num
  · rw [if_neg hab, Matrix.one_apply_ne hab]
    norm_num

/-! ## The traces in terms of the integer matrices -/

theorem trQ_PQ (Δ : Matrix (Fin 10) (Fin 10) ℝ) :
    trace (Δ * dataQ.P * Δ * dataQ.Q)
      = (trace (Δ * mQ 0 * Δ * mQ 2) - √5 * trace (Δ * mQ 0 * Δ * mQ 1) + √5 * trace (Δ * mQ 1 * Δ * mQ 2)
          - 5 * trace (Δ * mQ 1 * Δ * mQ 1)) / 100 := by
  rw [dataQ_P, dataQ_Q]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  linear_combination (-(trace (Δ * mQ 1 * Δ * mQ 1)) / 100) * sqrt5_sq

theorem trQ_QQ (Δ : Matrix (Fin 10) (Fin 10) ℝ) :
    trace (Δ * dataQ.Q * Δ * dataQ.Q)
      = (trace (Δ * mQ 2 * Δ * mQ 2) - √5 * trace (Δ * mQ 2 * Δ * mQ 1) - √5 * trace (Δ * mQ 1 * Δ * mQ 2)
          + 5 * trace (Δ * mQ 1 * Δ * mQ 1)) / 100 := by
  rw [dataQ_Q]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  linear_combination (trace (Δ * mQ 1 * Δ * mQ 1) / 100) * sqrt5_sq

/-- A sum of squares of the entries with weights which are combinations of two tables. -/
theorem sum_lin (Δ : Matrix (Fin 10) (Fin 10) ℝ) (c0 c1 c2 : ℝ) (A B : Fin 10 → Fin 10 → ℝ) :
    ∑ a : Fin 10, ∑ b : Fin 10, (c0 + c1 * A a b + c2 * B a b) * Δ a b ^ 2
      = c0 * fro Δ + c1 * ∑ a : Fin 10, ∑ b : Fin 10, A a b * Δ a b ^ 2
        + c2 * ∑ a : Fin 10, ∑ b : Fin 10, B a b * Δ a b ^ 2 := by
  unfold fro
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  ring

/-! ## The value of the form -/

/-- The part of `formQ ξ` without `ξ`, at a symmetric matrix with zero diagonal. -/
noncomputable def evA (Δ : Matrix (Fin 10) (Fin 10) ℝ) : ℝ :=
  65000 * trace (Δ * mQ 5 * Δ * mQ 3) + 15000 * trace (Δ * mQ 5 * Δ * mQ 4)
    - 2000 * trace (Δ * mQ 0 * Δ * mQ 2) + 60000 * trace (Δ * mQ 1 * Δ * mQ 1)
    + 10000 * trace (Δ * mQ 2 * Δ * mQ 2)
    + (112500 * fro Δ - 75000 * ∑ a : Fin 10, ∑ b : Fin 10, ((tabQ 0 a b : ℤ) : ℝ) * Δ a b ^ 2)

/-- The coefficient of `ξ` in `formQ ξ`, at a symmetric matrix with zero diagonal. -/
noncomputable def evB (Δ : Matrix (Fin 10) (Fin 10) ℝ) : ℝ :=
  2 * trace (Δ * mQ 0 * Δ * mQ 1) - 12 * trace (Δ * mQ 1 * Δ * mQ 2) - 10 * trace (Δ * mQ 2 * Δ * mQ 1)
    + 80 * ∑ a : Fin 10, ∑ b : Fin 10, ((tabQ 1 a b : ℤ) : ℝ) * Δ a b ^ 2

/-- The value of `formQ ξ` at a symmetric matrix with zero diagonal is a polynomial of degree one in `ξ`. -/
theorem formQ_eval (ξ : ℤ) (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hs : Δᵀ = Δ) (hd : ∀ i, Δ i i = 0) :
    (formQ ξ).eval Δ = evA Δ + (ξ : ℝ) * evB Δ := by
  have hsym : ∀ a b, Δ a b = Δ b a := fun a b => by
    have := congrFun (congrFun hs b) a
    rw [Matrix.transpose_apply] at this
    exact this
  have a4 : ∑ a : Fin 10, ∑ b : Fin 10, (Δ a b - Δ b a) ^ 2 = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [hsym a b]; ring
  have e : ∀ a b : Fin 10, (((formQ ξ).dg a b : ℤ) : ℝ) * Δ a b ^ 2
      = (112500 + (-75000) * ((tabQ 0 a b : ℤ) : ℝ) + 80 * (ξ : ℝ) * ((tabQ 1 a b : ℤ) : ℝ)) * Δ a b ^ 2 := by
    intro a b
    show ((dgQ ξ a b : ℤ) : ℝ) * Δ a b ^ 2 = _
    unfold dgQ
    by_cases hab : a = b
    · rw [hab, hd b]
      ring
    · have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
      rw [if_neg hab']
      push_cast
      ring
  have a5 : ∑ a : Fin 10, ∑ b : Fin 10, (((formQ ξ).dg a b : ℤ) : ℝ) * Δ a b ^ 2
      = 112500 * fro Δ + (-75000) * ∑ a : Fin 10, ∑ b : Fin 10, ((tabQ 0 a b : ℤ) : ℝ) * Δ a b ^ 2
        + 80 * (ξ : ℝ) * ∑ a : Fin 10, ∑ b : Fin 10, ((tabQ 1 a b : ℤ) : ℝ) * Δ a b ^ 2 := by
    rw [← sum_lin]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => e a b
  have t1 : (formQ ξ).terms = [(65000, 5, 3), (15000, 5, 4), (-2000, 0, 2), (-2 * ξ, 1, 2), (2 * ξ, 0, 1),
      (10000, 1, 1), (10000, 2, 2), (-10 * ξ, 2, 1), (-10 * ξ, 1, 2), (50000, 1, 1)] := rfl
  have t2 : (formQ ξ).anti = 10000000 := rfl
  unfold QForm.eval evA evB
  rw [t1, t2, a4, a5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, formQ_mat]
  push_cast
  ring

/-! ## Reciprocals -/

theorem inv_sq_eq (u A : ℝ) (hu : 0 < u) (h : A * (2 * u ^ 2) = 1) : 1 / (2 * u ^ 2) = A := by
  rw [div_eq_iff (by positivity)]
  linarith

theorem inv_cube_eq (u A : ℝ) (hu : 0 < u) (h : A * u ^ 3 = 1) : 1 / u ^ 3 = A := by
  rw [div_eq_iff (by positivity)]
  linarith

theorem inv_four_le (u c : ℝ) (hu : 0 < u) (h : 3 ≤ c * u ^ 4) : 3 / u ^ 4 ≤ c := by
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## The hypotheses of the local theorem -/

/-- **The data of the two pentagons satisfy the hypotheses of the local theorem**, given the positivity of the
forms `formQ 2236` and `formQ 2237`. -/
theorem dataQ_ok (hlo : QuadNonneg (formQ 2236)) (hhi : QuadNonneg (formQ 2237)) : dataQ.Ok where
  symm := by
    ext i j
    show gQc j i = gQc i j
    rw [gQc_tab j i, gQc_tab i j, tabQ0_symm j i, tabQ1_symm j i]
  diag := by
    intro i
    show gQc i i = 1
    rw [gQc_tab, (tabQ_diag i).1, (tabQ_diag i).2]
    norm_num
  sq := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    show ∑ k : Fin 10, gQc i k * gQc k j = 5 / 2 * gQc i j
    have e : ∑ k : Fin 10, gQc i k * gQc k j
        = ((∑ k : Fin 10, (tabQ 0 i k * tabQ 0 k j + 5 * (tabQ 1 i k * tabQ 1 k j)) : ℤ) : ℝ) / 16
          + √5 * ((∑ k : Fin 10, (tabQ 0 i k * tabQ 1 k j + tabQ 1 i k * tabQ 0 k j) : ℤ) : ℝ) / 16 := by
      push_cast
      rw [sum_div, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [gQc_tab, gQc_tab]
      linear_combination (((tabQ 1 i k : ℤ) : ℝ) * ((tabQ 1 k j : ℤ) : ℝ) / 16) * sqrt5_sq
    rw [e, tabQ_sqA, tabQ_sqB, gQc_tab]
    push_cast
    ring
  ker1 := by
    funext i
    show ∑ j : Fin 10, gQc i j * 1 = 0
    have e : ∑ j : Fin 10, gQc i j * 1
        = ((∑ j : Fin 10, tabQ 0 i j : ℤ) : ℝ) / 4 + √5 * ((∑ j : Fin 10, tabQ 1 i j : ℤ) : ℝ) / 4 := by
      push_cast
      rw [sum_div, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [gQc_tab]
      ring
    rw [e, tabQ_row0, tabQ_row1]
    norm_num
  ker2 := by
    funext i
    show ∑ j : Fin 10, gQc i j * ((sgnQ j : ℤ) : ℝ) = 0
    have e : ∑ j : Fin 10, gQc i j * ((sgnQ j : ℤ) : ℝ)
        = ((∑ j : Fin 10, tabQ 0 i j * sgnQ j : ℤ) : ℝ) / 4
          + √5 * ((∑ j : Fin 10, tabQ 1 i j * sgnQ j : ℤ) : ℝ) / 4 := by
      push_cast
      rw [sum_div, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [gQc_tab]
      ring
    rw [e, tabQ_sgn0, tabQ_sgn1]
    norm_num
  nw1 := by
    show (fun _ : Fin 10 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 10 => (1 : ℝ)) ≤ 10
    simp [dotProduct]
  nw2 := by
    show ∑ a : Fin 10, ((sgnQ a : ℤ) : ℝ) * ((sgnQ a : ℤ) : ℝ) ≤ 10
    have e : ∑ a : Fin 10, ((sgnQ a : ℤ) : ℝ) * ((sgnQ a : ℤ) : ℝ) = ((∑ a : Fin 10, sgnQ a * sgnQ a : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact sum_congr rfl fun a _ => (Int.cast_mul _ _).symm
    rw [e, sgnQ_sq]
    norm_num
  ha1 := by show (0 : ℝ) ≤ 13 / 20; norm_num
  ha2 := by show (0 : ℝ) ≤ 3 / 20; norm_num
  hβ := by show (0 : ℝ) ≤ 4 / 5; norm_num
  hκ := by show (0 : ℝ) ≤ 2; norm_num
  hφ := by show (0 : ℝ) ≤ 66 / 5; norm_num
  off := by
    intro i j hij
    show gQc i j ≤ 1 / 2
    rcases gQc_class i j hij with ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ <;> rw [hg] <;> linarith [sqrt5_lo, sqrt5_hi]
  d1 := by
    intro i j hij
    show 1 / (2 * (1 - gQc i j) ^ 2)
      = 4 / 5 * gQc i j + 13 / 20 * 1 * 1 + 3 / 20 * ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ)
    rcases gQc_class i j hij with ⟨hg, _, _, hσ⟩ | ⟨hg, _, _, hσ⟩ | ⟨hg, _, _, hσ⟩
    · have hu : 1 - gQc i j = (5 + √5) / 4 := by rw [hg]; ring
      have hσ' : (3 : ℝ) / 20 * ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ) = 3 / 20 := by rw [mul_assoc, hσ, mul_one]
      rw [hu, hσ', hg]
      refine inv_sq_eq _ _ (by positivity) ?_
      linear_combination (-(√5 + 7) / 40) * sqrt5_sq
    · have hu : 1 - gQc i j = (5 - √5) / 4 := by rw [hg]; ring
      have hσ' : (3 : ℝ) / 20 * ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ) = 3 / 20 := by rw [mul_assoc, hσ, mul_one]
      rw [hu, hσ', hg]
      refine inv_sq_eq _ _ (by linarith [sqrt5_hi]) ?_
      linear_combination ((√5 - 7) / 40) * sqrt5_sq
    · have hσ' : (3 : ℝ) / 20 * ((sgnQ i : ℤ) : ℝ) * ((sgnQ j : ℤ) : ℝ) = -(3 / 20) := by
        rw [mul_assoc, hσ]
        ring
      rw [hσ', hg]
      norm_num
  d2 := by
    intro i j hij
    show 1 - 3 / 5 * ((tabQ 0 i j : ℤ) : ℝ) + 16 / 25 * √5 * ((tabQ 1 i j : ℤ) : ℝ) = 1 / (1 - gQc i j) ^ 3
    rcases gQc_class i j hij with ⟨hg, h0, h1, _⟩ | ⟨hg, h0, h1, _⟩ | ⟨hg, h0, h1, _⟩
    · have hu : 1 - gQc i j = (5 + √5) / 4 := by rw [hg]; ring
      rw [hu, h0, h1]
      symm
      refine inv_cube_eq _ _ (by positivity) ?_
      push_cast
      linear_combination (-(2 * √5 ^ 2 + 25 * √5 + 85) / 200) * sqrt5_sq
    · have hu : 1 - gQc i j = (5 - √5) / 4 := by rw [hg]; ring
      rw [hu, h0, h1]
      symm
      refine inv_cube_eq _ _ (by linarith [sqrt5_hi]) ?_
      push_cast
      linear_combination (-(2 * √5 ^ 2 - 25 * √5 + 85) / 200) * sqrt5_sq
    · rw [hg, h0, h1]
      norm_num
  d3 := by
    intro i j hij
    show 3 / (1 - gQc i j) ^ 4 ≤ 66 / 5
    rcases gQc_class i j hij with ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
    · have hu : 1 - gQc i j = (5 + √5) / 4 := by rw [hg]; ring
      rw [hu]
      refine inv_four_le _ _ (by positivity) ?_
      have h1 : (1 : ℝ) ≤ (5 + √5) / 4 := by linarith [sqrt5_lo]
      have h4 : (1 : ℝ) ≤ ((5 + √5) / 4) ^ 4 := one_le_pow₀ h1
      linarith
    · have hu : 1 - gQc i j = (5 - √5) / 4 := by rw [hg]; ring
      rw [hu]
      refine inv_four_le _ _ (by linarith [sqrt5_hi]) ?_
      have h1 : (69075 : ℝ) / 100000 ≤ (5 - √5) / 4 := by linarith [sqrt5_hi]
      have h4 : ((69075 : ℝ) / 100000) ^ 4 ≤ ((5 - √5) / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      have h5 : (3 : ℝ) ≤ 66 / 5 * ((69075 : ℝ) / 100000) ^ 4 := by norm_num
      linarith
    · rw [hg]
      norm_num
  star := by
    intro Δ hs hd
    have h1 := hlo Δ
    have h2 := hhi Δ
    rw [formQ_eval 2236 Δ hs hd] at h1
    rw [formQ_eval 2237 Δ hs hd] at h2
    push_cast at h1 h2
    have t0 : 0 ≤ 1000 * √5 - 2236 := by linarith [sqrt5_lo]
    have t1 : 0 ≤ 2237 - 1000 * √5 := by linarith [sqrt5_hi]
    have h3 : 0 ≤ evA Δ + 1000 * √5 * evB Δ := by
      have p1 := mul_nonneg t0 h2
      have p2 := mul_nonneg t1 h1
      linarith
    unfold evA evB at h3
    have s1 : (Δ *ᵥ dataQ.w1) ⬝ᵥ (Δ *ᵥ dataQ.w1) = trace (Δ * mQ 5 * Δ * mQ 3) := by
      rw [mQ5, Matrix.mul_one, mQ3]
      exact (trace_sq_weight Δ hs dataQ.w1).symm
    have s2 : (Δ *ᵥ dataQ.w2) ⬝ᵥ (Δ *ᵥ dataQ.w2) = trace (Δ * mQ 5 * Δ * mQ 4) := by
      rw [mQ5, Matrix.mul_one, mQ4]
      exact (trace_sq_weight Δ hs dataQ.w2).symm
    have s3 : ∑ i : Fin 10, ∑ j : Fin 10, dataQ.F2 i j * Δ i j ^ 2
        = 1 * fro Δ + (-(3 / 5)) * ∑ a : Fin 10, ∑ b : Fin 10, ((tabQ 0 a b : ℤ) : ℝ) * Δ a b ^ 2
          + 16 / 25 * √5 * ∑ a : Fin 10, ∑ b : Fin 10, ((tabQ 1 a b : ℤ) : ℝ) * Δ a b ^ 2 := by
      rw [← sum_lin]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      show (1 - 3 / 5 * ((tabQ 0 a b : ℤ) : ℝ) + 16 / 25 * √5 * ((tabQ 1 a b : ℤ) : ℝ)) * Δ a b ^ 2 = _
      ring
    show 1 / 20 / 2 * fro Δ ≤ 13 / 20 / 5 * ((Δ *ᵥ dataQ.w1) ⬝ᵥ (Δ *ᵥ dataQ.w1))
      + 3 / 20 / 5 * ((Δ *ᵥ dataQ.w2) ⬝ᵥ (Δ *ᵥ dataQ.w2)) - 4 / 5 / 2 * trace (Δ * dataQ.P * Δ * dataQ.Q)
      + 1 / 4 * ∑ i, ∑ j, dataQ.F2 i j * Δ i j ^ 2 + 2 * trace (Δ * dataQ.Q * Δ * dataQ.Q)
    rw [s1, s2, s3, trQ_PQ, trQ_QQ]
    linarith
  num := by
    show (1 / 400 : ℝ) ≤ 1 / 20 / 2 - (4 / 5 * (13 / 20 + 3 / 20) + 2 * (4 / 5) / 5 + 66 / 5 / 16) * (1 / 150)
      - (4 / 5 / 2 * (1 + 4 / 750) + 2) * (1 / 150) ^ 2 / 25
    norm_num

/-- The energy of the two pentagons, from their inner products. -/
theorem sum_pot_gQc : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (gQc i j) = 45 / 2 := by
  have h : ∀ i j : Fin 10, i ≠ j → pot (gQc i j) = 1 / 2 + √5 / 10 * ((tabQ 1 i j : ℤ) : ℝ) := by
    intro i j hij
    unfold pot
    rcases gQc_class i j hij with ⟨hg, _, h1, _⟩ | ⟨hg, _, h1, _⟩ | ⟨hg, _, h1, _⟩
    · rw [hg, h1, div_eq_iff (ne_of_gt (by linarith [sqrt5_lo]))]
      push_cast
      linear_combination (1 / 20 : ℝ) * sqrt5_sq
    · rw [hg, h1, div_eq_iff (ne_of_gt (by linarith [sqrt5_hi]))]
      push_cast
      linear_combination (1 / 20 : ℝ) * sqrt5_sq
    · rw [hg, h1]
      norm_num
  have e1 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (gQc i j)
      = ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (1 / 2 + √5 / 10 * ((tabQ 1 i j : ℤ) : ℝ)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j (ne_of_lt (mem_filter.mp hj).2)
  have e2 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (1 / 2 + √5 / 10 * ((tabQ 1 i j : ℤ) : ℝ))
      = ((∑ i : Fin 10, ∑ _j ∈ univ.filter (fun j => i < j), (1 : ℤ) : ℤ) : ℝ) / 2
        + √5 / 10 * ((∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), tabQ 1 i j : ℤ) : ℝ) := by
    rw [Int.cast_sum, Int.cast_sum, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum, Int.cast_sum, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e1, e2, pairs_count, tabQ1_upper]
  norm_num

/-- **The local theorem at the two orthogonal pentagons.** -/
theorem local_Q (hlo : QuadNonneg (formQ 2236)) (hhi : QuadNonneg (formQ 2237)) (x : Fin 10 → E4)
    (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - gQc i j) ^ 2 ≤ 1 / 45000) :
    45 / 2 + 1 / 200 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - gQc i j) ^ 2
      ≤ energyE x := by
  have key := local_points dataQ (dataQ_ok hlo hhi) gQc rfl x hx hs
  rw [sum_pot_gQc] at key
  exact key

/-- info: 'S3N10.local_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_Q

end S3N10
