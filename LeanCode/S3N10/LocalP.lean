module

public import S3N10.LocalMatrix
public import S3N10.QuadSound
public import S3N10.LocalForms
public import S3N10.Tables
public import S3N10.Spec

/-!
# The local theorem at the Petersen configuration

`local_P`: let `x` be ten unit vectors of `ℝ⁴` whose inner products `⟪x i, x j⟫` differ from the inner products
`gP i j` of the Petersen configuration by so little that the sum of the squares of the differences over the pairs
`i < j` is at most `1 / 45000`. Then

  `45 / 2 + (1 / 200) * ∑ i < j, (⟪x i, x j⟫ - gP i j)² ≤ energyE x`.

The proof applies `S3N10.local_matrix` to the data `dataP`. Its hypotheses are identities and inequalities between
rational numbers, and the inequality between quadratic forms, which follows from the positivity of the structured
form `formP` (`QuadNonneg formP` of `S3N10/QuadSound.lean`, the statement of a certificate).

The file also contains the bridge from ten points of Euclidean space to the matrix of their coordinates
(`coordM`), which the local theorem at the two pentagons uses as well.
-/

@[expose] public section

namespace S3N10

open Finset Matrix

/-! ## Ten points and the matrix of their coordinates -/

/-- The matrix of the coordinates of ten points. -/
noncomputable def coordM (x : Fin 10 → E4) : Matrix (Fin 10) (Fin 4) ℝ := Matrix.of fun i k => x i k

theorem coordM_gram (x : Fin 10 → E4) (i j : Fin 10) : (coordM x * (coordM x)ᵀ) i j = inner ℝ (x i) (x j) := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  simp [coordM, mul_comm]

theorem coordM_unit (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (i : Fin 10) : ∑ k, coordM x i k ^ 2 = 1 := by
  have h := coordM_gram x i i
  rw [real_inner_self_eq_norm_sq, hx i, one_pow, Matrix.mul_apply] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply]
  ring

/-- The squared Frobenius norm of the difference of the Gram matrix and of a symmetric table with unit
diagonal. -/
theorem fro_gram_sub (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (g : Fin 10 → Fin 10 → ℝ) (hg : ∀ i j, g i j = g j i)
    (hg1 : ∀ i, g i i = 1) :
    fro (coordM x * (coordM x)ᵀ - Matrix.of g)
      = 2 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - g i j) ^ 2 := by
  unfold fro
  rw [← sum_all_eq (fun i j => (inner ℝ (x i) (x j) - g i j) ^ 2)
    (fun i j => by rw [real_inner_comm, hg i j])
    (fun i => by rw [real_inner_self_eq_norm_sq, hx i, hg1 i]; norm_num)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, coordM_gram, Matrix.of_apply]

/-- **The local theorem in terms of ten points.** -/
theorem local_points (D : LData) (hD : D.Ok) (g : Fin 10 → Fin 10 → ℝ) (hDg : D.Gs = Matrix.of g)
    (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - g i j) ^ 2 ≤ 1 / 45000) :
    ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (g i j)
        + 1 / 200 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - g i j) ^ 2
      ≤ energyE x := by
  have hg : ∀ i j, g i j = g j i := by
    intro i j
    have h := congrFun (congrFun hD.symm j) i
    rw [Matrix.transpose_apply, hDg, Matrix.of_apply, Matrix.of_apply] at h
    exact h
  have hg1 : ∀ i, g i i = 1 := by
    intro i
    have h := hD.diag i
    rw [hDg, Matrix.of_apply] at h
    exact h
  have hfro := fro_gram_sub x hx g hg hg1
  have key := local_matrix D hD (coordM x) (coordM_unit x hx) (by
    rw [hDg, hfro]
    linarith)
  rw [hDg, hfro] at key
  rw [energyE_eq_pot x hx]
  have e1 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot ((coordM x * (coordM x)ᵀ) i j)
      = ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (inner ℝ (x i) (x j)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [coordM_gram]
  have e2 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (Matrix.of g i j)
      = ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot (g i j) := rfl
  rw [e1, e2] at key
  linarith

/-! ## The data of the Petersen configuration -/

/-- The inner products of the Petersen configuration, times six. -/
def gP6 (i j : Nat) : Int := if i = j then 6 else if gadj petersenCode i j then -4 else 1

theorem gP6_symm : ∀ i j : Fin 10, gP6 i j = gP6 j i := by decide +kernel

theorem gP6_sq : ∀ i j : Fin 10, ∑ k : Fin 10, gP6 i k * gP6 k j = 15 * gP6 i j := by decide +kernel

theorem gP6_row : ∀ i : Fin 10, ∑ j : Fin 10, gP6 i j = 0 := by decide +kernel

theorem gP_eq (i j : Fin 10) : ((gP i j : ℚ) : ℝ) = ((gP6 i j : ℤ) : ℝ) / 6 := by
  unfold gP gP6
  by_cases hij : i = j
  · have hij' : (i : ℕ) = j := congrArg Fin.val hij
    rw [if_pos hij, if_pos hij']
    norm_num
  · have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    rw [if_neg hij, if_neg hij']
    split_ifs <;> push_cast <;> norm_num

theorem gP_off (i j : Fin 10) (hij : i ≠ j) :
    ((gP i j : ℚ) : ℝ) = if gadj petersenCode i j = true then -2 / 3 else 1 / 6 := by
  unfold gP
  rw [if_neg hij]
  split_ifs <;> push_cast <;> norm_num

/-- The data of the local theorem at the Petersen configuration. -/
noncomputable def dataP : LData where
  Gs := Matrix.of fun i j => ((gP i j : ℚ) : ℝ)
  F2 := Matrix.of fun i j => if i = j then 0 else if gadj petersenCode i j = true then 27 / 125 else 216 / 125
  w1 := fun _ => 1
  w2 := fun _ => 0
  a1 := 153 / 250
  a2 := 0
  β := 81 / 125
  μ := 27 / 1000
  κ := 20
  φ3 := 3888 / 625

/-! ## The matrices of the form -/

theorem formP_mat0 : formP.mat 0 = (15 : ℝ) • dataP.P := by
  ext a b
  show ((tabP 0 a b : ℤ) : ℝ) = 15 * (2 / 5 * ((gP a b : ℚ) : ℝ))
  rw [gP_eq]
  show ((gP6 a b : ℤ) : ℝ) = _
  ring

theorem formP_mat1 : formP.mat 1 = (15 : ℝ) • dataP.Q := by
  ext a b
  show ((tabP 1 a b : ℤ) : ℝ) = 15 * ((1 : Matrix (Fin 10) (Fin 10) ℝ) a b - 2 / 5 * ((gP a b : ℚ) : ℝ))
  rw [gP_eq]
  show (((if (a : ℕ) = b then 9 else if gadj petersenCode a b then 4 else -1 : ℤ) : ℤ) : ℝ) = _
  unfold gP6
  by_cases hab : a = b
  · have hab' : (a : ℕ) = b := congrArg Fin.val hab
    rw [if_pos hab', if_pos hab', hab, Matrix.one_apply_eq]
    push_cast
    norm_num
  · have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    rw [if_neg hab', if_neg hab', Matrix.one_apply_ne hab]
    split_ifs <;> push_cast <;> norm_num

theorem formP_mat2 : formP.mat 2 = Matrix.of fun _ _ : Fin 10 => (1 : ℝ) := by
  ext a b
  show ((tabP 2 a b : ℤ) : ℝ) = 1
  show (((1 : ℤ) : ℤ) : ℝ) = 1
  norm_num

theorem formP_mat3 : formP.mat 3 = (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  ext a b
  show (((if (a : ℕ) = b then 1 else 0 : ℤ) : ℤ) : ℝ) = (1 : Matrix (Fin 10) (Fin 10) ℝ) a b
  by_cases hab : a = b
  · have hab' : (a : ℕ) = b := congrArg Fin.val hab
    rw [if_pos hab', hab, Matrix.one_apply_eq]
    norm_num
  · have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    rw [if_neg hab', Matrix.one_apply_ne hab]
    norm_num

/-- `trace (Δ * Δ * W) = |Δ w|²` for a symmetric matrix `Δ` and the matrix `W` of the products `w a * w b`. -/
theorem trace_sq_weight (Δ : Matrix (Fin 10) (Fin 10) ℝ) (hΔ : Δᵀ = Δ) (w : Fin 10 → ℝ) :
    trace (Δ * Δ * Matrix.of fun a b => w a * w b) = (Δ *ᵥ w) ⬝ᵥ (Δ *ᵥ w) := by
  have hs : ∀ a b, Δ a b = Δ b a := fun a b => by
    have := congrFun (congrFun hΔ b) a
    rw [Matrix.transpose_apply] at this
    exact this
  have e1 : trace (Δ * Δ * Matrix.of fun a b => w a * w b)
      = ∑ d : Fin 10, ∑ x : Fin 10, ∑ b : Fin 10, Δ b d * w d * (Δ b x * w x) := by
    unfold Matrix.trace
    refine sum_congr rfl fun d _ => ?_
    show (Δ * Δ * Matrix.of fun a b => w a * w b) d d = _
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun x _ => ?_
    show (Δ * Δ) d x * (w x * w d) = _
    rw [Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [hs d b]
    ring
  have e2 : (Δ *ᵥ w) ⬝ᵥ (Δ *ᵥ w)
      = ∑ b : Fin 10, ∑ d : Fin 10, ∑ x : Fin 10, Δ b d * w d * (Δ b x * w x) := by
    unfold dotProduct
    refine sum_congr rfl fun b _ => ?_
    show (∑ d : Fin 10, Δ b d * w d) * (∑ x : Fin 10, Δ b x * w x) = _
    rw [sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
  rw [e1, e2]
  calc ∑ d : Fin 10, ∑ x : Fin 10, ∑ b : Fin 10, Δ b d * w d * (Δ b x * w x)
      = ∑ d : Fin 10, ∑ b : Fin 10, ∑ x : Fin 10, Δ b d * w d * (Δ b x * w x) :=
        sum_congr rfl fun d _ => sum_comm
    _ = ∑ b : Fin 10, ∑ d : Fin 10, ∑ x : Fin 10, Δ b d * w d * (Δ b x * w x) := sum_comm

/-! ## The hypotheses of the local theorem -/

/-- **The data of the Petersen configuration satisfy the hypotheses of the local theorem**, given the positivity
of the form `formP`. -/
theorem dataP_ok (h : QuadNonneg formP) : dataP.Ok where
  symm := by
    ext i j
    show ((gP j i : ℚ) : ℝ) = ((gP i j : ℚ) : ℝ)
    rw [gP_eq, gP_eq, gP6_symm]
  diag := by
    intro i
    show ((gP i i : ℚ) : ℝ) = 1
    unfold gP
    rw [if_pos rfl]
    norm_num
  sq := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    show ∑ k : Fin 10, ((gP i k : ℚ) : ℝ) * ((gP k j : ℚ) : ℝ) = 5 / 2 * ((gP i j : ℚ) : ℝ)
    have e : ∑ k : Fin 10, ((gP i k : ℚ) : ℝ) * ((gP k j : ℚ) : ℝ)
        = ((∑ k : Fin 10, gP6 i k * gP6 k j : ℤ) : ℝ) / 36 := by
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [gP_eq, gP_eq]
      ring
    rw [e, gP6_sq, gP_eq]
    push_cast
    ring
  ker1 := by
    funext i
    show ∑ j : Fin 10, ((gP i j : ℚ) : ℝ) * 1 = 0
    have e : ∑ j : Fin 10, ((gP i j : ℚ) : ℝ) * 1 = ((∑ j : Fin 10, gP6 i j : ℤ) : ℝ) / 6 := by
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [gP_eq]
      ring
    rw [e, gP6_row]
    norm_num
  ker2 := by
    show (Matrix.of fun i j => ((gP i j : ℚ) : ℝ)) *ᵥ (fun _ => (0 : ℝ)) = 0
    exact Matrix.mulVec_zero _
  nw1 := by
    show (fun _ : Fin 10 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 10 => (1 : ℝ)) ≤ 10
    simp [dotProduct]
  nw2 := by
    show (fun _ : Fin 10 => (0 : ℝ)) ⬝ᵥ (fun _ : Fin 10 => (0 : ℝ)) ≤ 10
    simp [dotProduct]
  ha1 := by show (0 : ℝ) ≤ 153 / 250; norm_num
  ha2 := by show (0 : ℝ) ≤ 0; norm_num
  hβ := by show (0 : ℝ) ≤ 81 / 125; norm_num
  hκ := by show (0 : ℝ) ≤ 20; norm_num
  hφ := by show (0 : ℝ) ≤ 3888 / 625; norm_num
  off := by
    intro i j hij
    show ((gP i j : ℚ) : ℝ) ≤ 1 / 2
    rw [gP_off i j hij]
    split_ifs <;> norm_num
  d1 := by
    intro i j hij
    show 1 / (2 * (1 - ((gP i j : ℚ) : ℝ)) ^ 2) = 81 / 125 * ((gP i j : ℚ) : ℝ) + 153 / 250 * 1 * 1 + 0 * 0 * 0
    rw [gP_off i j hij]
    split_ifs <;> norm_num
  d2 := by
    intro i j hij
    show (if i = j then (0 : ℝ) else if gadj petersenCode i j = true then 27 / 125 else 216 / 125)
      = 1 / (1 - ((gP i j : ℚ) : ℝ)) ^ 3
    rw [if_neg hij, gP_off i j hij]
    split_ifs <;> norm_num
  d3 := by
    intro i j hij
    show 3 / (1 - ((gP i j : ℚ) : ℝ)) ^ 4 ≤ 3888 / 625
    rw [gP_off i j hij]
    split_ifs <;> norm_num
  star := by
    intro Δ hs hd
    have hnn := h Δ
    have hsym : ∀ a b, Δ a b = Δ b a := fun a b => by
      have := congrFun (congrFun hs b) a
      rw [Matrix.transpose_apply] at this
      exact this
    -- the value of the form
    have e : formP.eval Δ = 450000 * (153 / 1250 * ((Δ *ᵥ dataP.w1) ⬝ᵥ (Δ *ᵥ dataP.w1))
        - 81 / 250 * trace (Δ * dataP.P * Δ * dataP.Q) + 20 * trace (Δ * dataP.Q * Δ * dataP.Q)
        + 1 / 4 * ∑ i, ∑ j, dataP.F2 i j * Δ i j ^ 2 - 27 / 2000 * fro Δ) := by
      unfold QForm.eval
      have t1 : formP.terms = [(55080, 3, 2), (-648, 0, 1), (40000, 1, 1)] := rfl
      have t2 : formP.anti = 10000000 := rfl
      rw [t1, t2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [formP_mat0, formP_mat1, formP_mat2, formP_mat3]
      have a1 : trace (Δ * 1 * Δ * Matrix.of fun _ _ : Fin 10 => (1 : ℝ)) = (Δ *ᵥ dataP.w1) ⬝ᵥ (Δ *ᵥ dataP.w1) := by
        rw [Matrix.mul_one]
        have := trace_sq_weight Δ hs (fun _ => (1 : ℝ))
        simp only [mul_one] at this
        exact this
      have a2 : trace (Δ * (15 : ℝ) • dataP.P * Δ * (15 : ℝ) • dataP.Q) = 225 * trace (Δ * dataP.P * Δ * dataP.Q) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        ring
      have a3 : trace (Δ * (15 : ℝ) • dataP.Q * Δ * (15 : ℝ) • dataP.Q) = 225 * trace (Δ * dataP.Q * Δ * dataP.Q) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        ring
      have a4 : ∑ a : Fin 10, ∑ b : Fin 10, (Δ a b - Δ b a) ^ 2 = 0 :=
        sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [hsym a b]; ring
      have a5 : ∑ a : Fin 10, ∑ b : Fin 10, ((formP.dg a b : ℤ) : ℝ) * Δ a b ^ 2
          = 450000 * (1 / 4 * ∑ i, ∑ j, dataP.F2 i j * Δ i j ^ 2 - 27 / 2000 * fro Δ) := by
        have e : ∀ a b : Fin 10, ((formP.dg a b : ℤ) : ℝ) * Δ a b ^ 2
            = 112500 * (dataP.F2 a b * Δ a b ^ 2) - 6075 * Δ a b ^ 2 := by
          intro a b
          show ((dgP a b : ℤ) : ℝ) * Δ a b ^ 2
            = 112500 * ((if a = b then (0 : ℝ) else if gadj petersenCode a b = true then 27 / 125
                else 216 / 125) * Δ a b ^ 2) - 6075 * Δ a b ^ 2
          unfold dgP
          by_cases hab : a = b
          · rw [hab, hd b]
            ring
          · have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
            rw [if_neg hab, if_neg hab']
            split_ifs <;> push_cast <;> ring
        have e' : ∑ a : Fin 10, ∑ b : Fin 10, ((formP.dg a b : ℤ) : ℝ) * Δ a b ^ 2
            = 112500 * (∑ a : Fin 10, ∑ b : Fin 10, dataP.F2 a b * Δ a b ^ 2)
              - 6075 * ∑ a : Fin 10, ∑ b : Fin 10, Δ a b ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun b _ => e a b
        rw [e']
        unfold fro
        ring
      rw [a1, a2, a3, a4, a5]
      push_cast
      ring
    rw [e] at hnn
    show 27 / 1000 / 2 * fro Δ ≤ 153 / 250 / 5 * ((Δ *ᵥ dataP.w1) ⬝ᵥ (Δ *ᵥ dataP.w1))
      + 0 / 5 * ((Δ *ᵥ dataP.w2) ⬝ᵥ (Δ *ᵥ dataP.w2)) - 81 / 125 / 2 * trace (Δ * dataP.P * Δ * dataP.Q)
      + 1 / 4 * ∑ i, ∑ j, dataP.F2 i j * Δ i j ^ 2 + 20 * trace (Δ * dataP.Q * Δ * dataP.Q)
    linarith
  num := by
    show (1 / 400 : ℝ) ≤ 27 / 1000 / 2 - (4 / 5 * (153 / 250 + 0) + 2 * (81 / 125) / 5 + 3888 / 625 / 16) * (1 / 150)
      - (81 / 125 / 2 * (1 + 4 / 750) + 20) * (1 / 150) ^ 2 / 25
    norm_num

/-- The energy of the Petersen configuration, from its inner products. -/
theorem sum_pot_gP : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot ((gP i j : ℚ) : ℝ) = 45 / 2 := by
  have h6 : ∀ i j : Fin 10, i ≠ j → pot ((gP i j : ℚ) : ℝ) = (3 / 5 : ℝ) - 3 / 50 * (1 - ((gP6 i j : ℤ) : ℝ)) := by
    intro i j hij
    have e := gP_eq i j
    rw [gP_off i j hij] at e
    unfold pot
    by_cases hg : gadj petersenCode i j = true
    · rw [if_pos hg] at e
      rw [gP_off i j hij, if_pos hg]
      have : ((gP6 i j : ℤ) : ℝ) = -4 := by linarith
      rw [this]
      norm_num
    · rw [if_neg hg] at e
      rw [gP_off i j hij, if_neg hg]
      have : ((gP6 i j : ℤ) : ℝ) = 1 := by linarith
      rw [this]
      norm_num
  have e1 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), pot ((gP i j : ℚ) : ℝ)
      = ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), ((3 / 5 : ℝ) - 3 / 50 * (1 - ((gP6 i j : ℤ) : ℝ))) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => h6 i j (ne_of_lt (mem_filter.mp hj).2)
  have e2 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), ((3 / 5 : ℝ) - 3 / 50 * (1 - ((gP6 i j : ℤ) : ℝ)))
      = ((∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (27 + 3 * gP6 i j) : ℤ) : ℝ) / 50 := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  have e3 : (∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (27 + 3 * gP6 i j) : ℤ) = 1125 := by decide +kernel
  rw [e1, e2, e3]
  norm_num

/-- **The local theorem at the Petersen configuration.** -/
theorem local_P (h : QuadNonneg formP) (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - ((gP i j : ℚ) : ℝ)) ^ 2
      ≤ 1 / 45000) :
    45 / 2 + 1 / 200 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (inner ℝ (x i) (x j) - ((gP i j : ℚ) : ℝ)) ^ 2 ≤ energyE x := by
  have key := local_points dataP (dataP_ok h) (fun i j => ((gP i j : ℚ) : ℝ)) rfl x hx hs
  rw [sum_pot_gP] at key
  exact key

/-- info: 'S3N10.local_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_P

end S3N10
