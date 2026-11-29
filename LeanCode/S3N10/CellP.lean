module

public import S3N10.Spec
public import S3N10.Tables
public import S3N10.Graphs

/-!
# The cell `P`: a configuration with energy at most `45 / 2` is close to the Petersen configuration

`cellP_close`: let `x` be ten unit vectors of `ℝ⁴` in the cell `P` (all inner products of distinct points lie
in `[-39 / 50, 57 / 100]`) with energy at most `45 / 2`, and let the statement `CoreP` of the certificate of the
cell hold. Then there is a relabelling `σ` of the points such that

  `∑ i < j, (⟪x (σ i), x (σ j)⟫ - gP i j)² ≤ 1 / 45000`,

where `gP i j` is the inner product of the points `i` and `j` of the Petersen configuration: `-2 / 3` for the
edges of the Petersen graph and `1 / 6` for the other pairs.

Write `t i j = ⟪x i, x j⟫`, `a = -2 / 3` and `b = 1 / 6`. The proof has the following steps. The steps 1 to 5
use only properties of the matrix `t` and are collected in `gram_core`; `edge_graph` is their conclusion for a
configuration, and `close_of_relabel` is step 6 for a given relabelling.

1. *One pair* (`qP_edge`, `qP_nonedge`). The certificate and the bound on the energy give
   `∑ i < j, qP (t i j) ≤ 1 / 82000` with `qP t = (t - a)² (t - b)²`. A pair of distinct labels with
   `t i j < -1 / 4` is called an *edge*; this defines the relation `R` (`edgeR`). For an edge
   `(67 / 100) (t - a)² ≤ qP t`, for the other pairs `(67 / 100) (t - b)² ≤ qP t`. With the nearest value
   `tst R i j` (`a` for an edge, `b` for another pair, `1` on the diagonal) and `d i j = t i j - tst R i j`
   this gives `∑ i < j, d i j² ≤ 1 / 54940`, and `|d i j| ≤ 427 / 100000` for all `i`, `j`.
2. *Fifteen edges* (`sumsq_le`). The tangents of the potential at `a` and `b` (`pot_tangent_a`,
   `pot_tangent_b`) bound the energy from below by `27 - (3 / 10) K + (18 / 25) S - (27 / 50) Sₑ`, where `K` is
   the number of edges, `S = ∑ i < j, d i j` and `Sₑ` is the sum of `d i j` over the edges; and
   `0 ≤ |∑ i, x i|² = 25 - (5 / 3) K + 2 S`. Since `|S|, |Sₑ| ≤ 45 * 427 / 100000`, the natural number `K`
   satisfies `14 < K < 16`.
3. With `K = 15` the two inequalities read `0 ≤ S` and `(4 / 3) S ≤ Sₑ`, and therefore
   `∑ i < j, t i j² = 15 / 2 + (1 / 3) S - (5 / 3) Sₑ + ∑ i < j, d i j² ≤ 15 / 2 + ∑ i < j, d i j²`.
4. *The frame bound* (`frame_bound`). For all `i`, `j`,
   `(∑ k, t i k * t k j - (5 / 2) t i j)² ≤ ∑ k l, t k l² - 25`. In coordinates, with the `10 × 4` matrix `X`
   of the points and `A = Xᵀ X - (5 / 2) 1`, the left-hand side is the square of
   `∑ a b, x i a * A a b * x j b`, which is at most `∑ a b, A a b²` by the Cauchy–Schwarz inequality, and
   `∑ a b, A a b² = tr (A A) = ∑ k l, t k l² - 5 * 10 + 25`. By step 3 the right-hand side of the frame bound
   is at most `2 / 54940`, hence `|∑ k, t i k * t k j - (5 / 2) t i j| ≤ 604 / 100000`.
5. *The graph* (`graph_of_frame`). Replacing `t` by `tst R` changes `∑ k, t i k * t k j - (5 / 2) t i j` by
   at most `10 (2 r + r²) + (5 / 2) r` with `r = 427 / 100000`, and for `tst R` the expression equals
   `5 / 36 - (5 / 36) (e i + e j) + (25 / 36) (c i j + [R i j] - 2 [i = j])`, where `e i` is the number of
   neighbours of `i` and `c i j` the number of common neighbours of `i` and `j` (`tst_mul_sum`). So the absolute
   value of this number is at most `11 / 100`. For `i = j` it is `(5 / 12) (e i - 3)`, because `c i i = e i`,
   so `e i = 3`. For `i ≠ j` it is then `(25 / 36) (c i j + [R i j] - 1)`: two neighbours have no common
   neighbour, and two distinct points that are not neighbours have exactly one.
6. *The relabelling.* By step 5 the theorem `petersen_classify` of `S3N10/Graphs.lean` gives a relabelling `σ`
   with `R (σ i) (σ j) = gadj petersenCode i j`. Then `tst R (σ i) (σ j) = gP i j` for `i ≠ j`, and the sum of
   `d (σ i) (σ j)²` over the pairs `i < j` is the sum of `d i j²` over the pairs (`pairSum_perm`), which is at
   most `1 / 54940 ≤ 1 / 45000`.
-/

@[expose] public section

namespace S3N10

open Finset

namespace CellP

/-! ## Sums over the pairs of labels -/

/-- The sum of a function of two labels over the pairs `i < j`. -/
noncomputable def pairSum (F : Fin 10 → Fin 10 → ℝ) : ℝ :=
  ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), F i j

theorem pairSum_congr {F G : Fin 10 → Fin 10 → ℝ} (h : ∀ i j, i < j → F i j = G i j) :
    pairSum F = pairSum G :=
  sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j (mem_filter.1 hj).2

theorem pairSum_le {F G : Fin 10 → Fin 10 → ℝ} (h : ∀ i j, i < j → F i j ≤ G i j) :
    pairSum F ≤ pairSum G :=
  sum_le_sum fun i _ => sum_le_sum fun j hj => h i j (mem_filter.1 hj).2

theorem pairSum_add (F G : Fin 10 → Fin 10 → ℝ) :
    pairSum (fun i j => F i j + G i j) = pairSum F + pairSum G := by
  unfold pairSum
  simp only [sum_add_distrib]

theorem pairSum_sub (F G : Fin 10 → Fin 10 → ℝ) :
    pairSum (fun i j => F i j - G i j) = pairSum F - pairSum G := by
  unfold pairSum
  simp only [sum_sub_distrib]

theorem pairSum_mul_left (c : ℝ) (F : Fin 10 → Fin 10 → ℝ) :
    pairSum (fun i j => c * F i j) = c * pairSum F := by
  unfold pairSum
  simp only [mul_sum]

/-- There are `45` pairs. -/
theorem pairSum_const (c : ℝ) : pairSum (fun _ _ => c) = 45 * c := by
  unfold pairSum
  simp only [sum_const, nsmul_eq_mul]
  rw [← sum_mul]
  have h : ∑ i : Fin 10, ((univ.filter (fun j => i < j)).card : ℝ) = 45 := by
    exact_mod_cast (by decide : ∑ i : Fin 10, (univ.filter (fun j => i < j)).card = 45)
  rw [h]

theorem pairSum_single_le {F : Fin 10 → Fin 10 → ℝ} (hF : ∀ i j, i < j → 0 ≤ F i j) {i j : Fin 10}
    (hij : i < j) : F i j ≤ pairSum F := by
  unfold pairSum
  calc F i j ≤ ∑ j' ∈ univ.filter (fun j' => i < j'), F i j' :=
        single_le_sum (f := fun j' => F i j') (fun j' hj' => hF i j' (mem_filter.1 hj').2)
          (mem_filter.2 ⟨mem_univ j, hij⟩)
    _ ≤ ∑ i' : Fin 10, ∑ j' ∈ univ.filter (fun j' => i' < j'), F i' j' :=
        single_le_sum (f := fun i' => ∑ j' ∈ univ.filter (fun j' => i' < j'), F i' j')
          (fun i' _ => sum_nonneg fun j' hj' => hF i' j' (mem_filter.1 hj').2) (mem_univ i)

theorem abs_pairSum_le {F : Fin 10 → Fin 10 → ℝ} {c : ℝ} (h : ∀ i j, i < j → |F i j| ≤ c) :
    |pairSum F| ≤ 45 * c := by
  have h1 : pairSum F ≤ pairSum (fun _ _ => c) := pairSum_le fun i j hij => (abs_le.1 (h i j hij)).2
  have h2 : pairSum (fun _ _ => -c) ≤ pairSum F := pairSum_le fun i j hij => (abs_le.1 (h i j hij)).1
  rw [pairSum_const] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- The sum of a symmetric function over all ordered pairs. -/
theorem sum_all_eq_diag (F : Fin 10 → Fin 10 → ℝ) (hsym : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + 2 * pairSum F := by
  have h := sum_all_eq (fun i j => if i = j then 0 else F i j)
    (fun i j => by
      by_cases hij : i = j
      · subst hij
        rfl
      · rw [if_neg hij, if_neg (Ne.symm hij), hsym])
    (fun i => if_pos rfl)
  have h1 : ∀ i, ∑ j, F i j = F i i + ∑ j, (if i = j then 0 else F i j) := by
    intro i
    have e : ∀ j, F i j = (if i = j then F i j else 0) + (if i = j then 0 else F i j) := by
      intro j
      by_cases hij : i = j <;> simp [hij]
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq]
    simp
  have h2 : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (if i = j then 0 else F i j) = pairSum F :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => if_neg (ne_of_lt (mem_filter.1 hj).2)
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, h, h2]

/-- The sum of a symmetric function over the pairs does not depend on the labelling. -/
theorem pairSum_perm (F : Fin 10 → Fin 10 → ℝ) (hsym : ∀ i j, F i j = F j i) (σ : Equiv.Perm (Fin 10)) :
    pairSum (fun i j => F (σ i) (σ j)) = pairSum F := by
  have h1 : ∑ i, ∑ j, F (σ i) (σ j) = ∑ i, F (σ i) (σ i) + 2 * pairSum (fun i j => F (σ i) (σ j)) :=
    sum_all_eq_diag (fun i j => F (σ i) (σ j)) (fun i j => hsym _ _)
  have h2 := sum_all_eq_diag F hsym
  have e1 : ∑ i, ∑ j, F (σ i) (σ j) = ∑ i, ∑ j, F i j :=
    calc ∑ i, ∑ j, F (σ i) (σ j) = ∑ i, ∑ j, F (σ i) j :=
          sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => F (σ i) j)
      _ = ∑ i, ∑ j, F i j := Equiv.sum_comp σ (fun i => ∑ j, F i j)
  have e2 : ∑ i, F (σ i) (σ i) = ∑ i, F i i := Equiv.sum_comp σ (fun i => F i i)
  linarith

/-! ## One pair -/

theorem qP_nonneg (t : ℝ) : 0 ≤ qP t := by
  unfold qP
  positivity

theorem small_factor {A B : ℝ} (hA : 0 ≤ A) (hB : 25 / 144 ≤ B) (h : A * B ≤ 1 / 82000) :
    A ≤ 1 / 10000 := by
  nlinarith

/-- A pair with an inner product below `-1 / 4` and a small penalty is close to `-2 / 3`. -/
theorem qP_edge {t : ℝ} (h : qP t ≤ 1 / 82000) (ht : t < -1 / 4) : 67 / 100 * (t + 2 / 3) ^ 2 ≤ qP t := by
  unfold qP at h ⊢
  have hA0 : 0 ≤ (t + 2 / 3) ^ 2 := sq_nonneg _
  have hB : 25 / 144 ≤ (t - 1 / 6) ^ 2 := by nlinarith
  have hA : (t + 2 / 3) ^ 2 ≤ 1 / 10000 := small_factor hA0 hB h
  have h1 : t + 2 / 3 ≤ 1 / 100 := by nlinarith [sq_nonneg (t + 2 / 3 - 1 / 100)]
  have hB' : 67 / 100 ≤ (t - 1 / 6) ^ 2 := by nlinarith [sq_nonneg (t - 1 / 6 + 247 / 300)]
  nlinarith [mul_le_mul_of_nonneg_left hB' hA0]

/-- A pair with an inner product of at least `-1 / 4` and a small penalty is close to `1 / 6`. -/
theorem qP_nonedge {t : ℝ} (h : qP t ≤ 1 / 82000) (ht : -1 / 4 ≤ t) : 67 / 100 * (t - 1 / 6) ^ 2 ≤ qP t := by
  unfold qP at h ⊢
  have hA0 : 0 ≤ (t - 1 / 6) ^ 2 := sq_nonneg _
  have hB : 25 / 144 ≤ (t + 2 / 3) ^ 2 := by nlinarith
  have hA : (t - 1 / 6) ^ 2 ≤ 1 / 10000 := small_factor hA0 hB (by rw [mul_comm]; exact h)
  have h1 : -(1 / 100) ≤ t - 1 / 6 := by nlinarith [sq_nonneg (t - 1 / 6 + 1 / 100)]
  have hB' : 67 / 100 ≤ (t + 2 / 3) ^ 2 := by nlinarith [sq_nonneg (t + 2 / 3 - 247 / 300)]
  nlinarith [mul_le_mul_of_nonneg_left hB' hA0]

/-- The tangent of the potential at `-2 / 3`. -/
theorem pot_tangent_a {t : ℝ} (ht : t < 1) : 3 / 10 + 9 / 50 * (t + 2 / 3) ≤ pot t := by
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (t + 2 / 3)]

/-- The tangent of the potential at `1 / 6`. -/
theorem pot_tangent_b {t : ℝ} (ht : t < 1) : 3 / 5 + 18 / 25 * (t - 1 / 6) ≤ pot t := by
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (t - 1 / 6)]

/-! ## The nearest values -/

/-- The indicator of the relation `R`. -/
noncomputable def ind (R : Fin 10 → Fin 10 → Bool) (i j : Fin 10) : ℝ := if R i j = true then 1 else 0

/-- The indicator of the diagonal. -/
noncomputable def dl (i j : Fin 10) : ℝ := if i = j then 1 else 0

/-- The nearest value: `1` on the diagonal, `-2 / 3` for a pair of the relation `R`, `1 / 6` for the other
pairs. -/
noncomputable def tst (R : Fin 10 → Fin 10 → Bool) (i j : Fin 10) : ℝ := 1 / 6 + 5 / 6 * (dl i j - ind R i j)

theorem ind_true {R : Fin 10 → Fin 10 → Bool} {i j : Fin 10} (h : R i j = true) : ind R i j = 1 := if_pos h

theorem ind_false {R : Fin 10 → Fin 10 → Bool} {i j : Fin 10} (h : ¬ R i j = true) : ind R i j = 0 := if_neg h

theorem dl_ne {i j : Fin 10} (h : i ≠ j) : dl i j = 0 := if_neg h

theorem dl_self (i : Fin 10) : dl i i = 1 := if_pos rfl

theorem ind_mul_self (R : Fin 10 → Fin 10 → Bool) (i j : Fin 10) : ind R i j * ind R i j = ind R i j := by
  by_cases h : R i j = true
  · rw [ind_true h, mul_one]
  · rw [ind_false h, mul_zero]

theorem abs_tst_le (R : Fin 10 → Fin 10 → Bool) (i j : Fin 10) : |tst R i j| ≤ 1 := by
  unfold tst dl ind
  rw [abs_le]
  constructor <;> split_ifs <;> norm_num

theorem abs_ind_mul_le (R : Fin 10 → Fin 10 → Bool) (i j : Fin 10) {u r : ℝ} (hu : |u| ≤ r) :
    |ind R i j * u| ≤ r := by
  by_cases h : R i j = true
  · rw [ind_true h, one_mul]
    exact hu
  · rw [ind_false h, zero_mul, abs_zero]
    exact (abs_nonneg u).trans hu

theorem tst_symm {R : Fin 10 → Fin 10 → Bool} (hsymm : ∀ i j, R i j = R j i) (i j : Fin 10) :
    tst R i j = tst R j i := by
  unfold tst dl ind
  rw [hsymm i j]
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]

/-! ## Fifteen edges -/

/-- Steps 2 and 3: the lower bound for the energy and the centre of mass give fifteen pairs of the relation, and
then the sum of the squares of the inner products is at most `15 / 2` plus the sum of the squares of the
deviations. -/
theorem sumsq_le (R : Fin 10 → Fin 10 → Bool) (t d : Fin 10 → Fin 10 → ℝ)
    (ht : ∀ i j, i < j → t i j = 1 / 6 - 5 / 6 * ind R i j + d i j)
    (hd : ∀ i j, i < j → |d i j| ≤ 427 / 100000)
    (hE : pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j + (18 / 25 - 27 / 50 * ind R i j) * d i j) ≤ 45 / 2)
    (hZ : 0 ≤ 10 + 2 * pairSum t) :
    pairSum (fun i j => t i j ^ 2) ≤ 15 / 2 + pairSum (fun i j => d i j ^ 2) := by
  -- the number of pairs of the relation
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = pairSum (ind R) := by
    refine ⟨∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), if R i j = true then 1 else 0, ?_⟩
    push_cast
    rfl
  have i1 : pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j + (18 / 25 - 27 / 50 * ind R i j) * d i j)
      = 27 - 3 / 10 * K + 18 / 25 * pairSum d - 27 / 50 * pairSum (fun i j => ind R i j * d i j) := by
    have e : pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j + (18 / 25 - 27 / 50 * ind R i j) * d i j)
        = pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j
            + (18 / 25 * d i j - 27 / 50 * (ind R i j * d i j))) :=
      pairSum_congr fun i j _ => by ring
    rw [e]
    simp only [pairSum_add, pairSum_sub, pairSum_mul_left, pairSum_const]
    rw [hK]
    ring
  have i2 : pairSum t = 15 / 2 - 5 / 6 * K + pairSum d := by
    have e : pairSum t = pairSum (fun i j => 1 / 6 - 5 / 6 * ind R i j + d i j) := pairSum_congr ht
    rw [e]
    simp only [pairSum_add, pairSum_sub, pairSum_mul_left, pairSum_const]
    rw [hK]
    ring
  have i3 : pairSum (fun i j => t i j ^ 2)
      = 5 / 4 + 5 / 12 * K + 1 / 3 * pairSum d - 5 / 3 * pairSum (fun i j => ind R i j * d i j)
        + pairSum (fun i j => d i j ^ 2) := by
    have e : pairSum (fun i j => t i j ^ 2)
        = pairSum (fun i j => 1 / 36 + 15 / 36 * ind R i j
            + (1 / 3 * d i j - 5 / 3 * (ind R i j * d i j)) + d i j ^ 2) :=
      pairSum_congr fun i j hij => by
        rw [ht i j hij]
        have h2 := ind_mul_self R i j
        linear_combination (25 / 36 : ℝ) * h2
    rw [e]
    simp only [pairSum_add, pairSum_sub, pairSum_mul_left, pairSum_const]
    rw [hK]
    ring
  have hS := abs_le.1 (abs_pairSum_le hd)
  have hSe := abs_le.1 (abs_pairSum_le (F := fun i j => ind R i j * d i j)
    (fun i j hij => abs_ind_mul_le R i j (hd i j hij)))
  rw [i1] at hE
  rw [i2] at hZ
  have h14 : (14 : ℝ) < K := by linarith [hS.1, hSe.2]
  have h16 : (K : ℝ) < 16 := by linarith [hS.2]
  have hK15 : K = 15 := by
    have a : 14 < K := by exact_mod_cast h14
    have b : K < 16 := by exact_mod_cast h16
    omega
  have hKr : (K : ℝ) = 15 := by
    rw [hK15]
    norm_num
  rw [i3]
  rw [hKr] at hE hZ
  linarith

/-! ## The frame bound -/

theorem inner_eq_coord (u v : E4) : inner ℝ u v = ∑ a, u a * v a := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- **The frame bound.** For ten unit vectors of `ℝ⁴` with the inner products `t`, every entry of
`t * t - (5 / 2) t` is bounded by the square root of `∑ k l, t k l² - 25`. -/
theorem frame_bound (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (i j : Fin 10) :
    (∑ k, inner ℝ (x i) (x k) * inner ℝ (x k) (x j) - 5 / 2 * inner ℝ (x i) (x j)) ^ 2
      ≤ ∑ k, ∑ l, inner ℝ (x k) (x l) ^ 2 - 25 := by
  let X : Matrix (Fin 10) (Fin 4) ℝ := Matrix.of fun k a => x k a
  let T : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun k l => inner ℝ (x k) (x l)
  let A : Matrix (Fin 4) (Fin 4) ℝ := X.transpose * X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hT : T = X * X.transpose := by
    ext k l
    simp only [T, X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, inner_eq_coord]
  have hnorm : ∀ k, ∑ a, X k a ^ 2 = 1 := by
    intro k
    have h := EuclideanSpace.real_norm_sq_eq (x k)
    rw [hx k] at h
    simp only [X, Matrix.of_apply]
    rw [← h]
    norm_num
  -- the entry of `t * t - (5 / 2) t` as a sum over the pairs of coordinates
  have key : T * T - (5 / 2 : ℝ) • T = X * A * X.transpose := by
    rw [hT]
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have entry : ∑ k, inner ℝ (x i) (x k) * inner ℝ (x k) (x j) - 5 / 2 * inner ℝ (x i) (x j)
      = ∑ p : Fin 4 × Fin 4, (X i p.1 * X j p.2) * A p.1 p.2 := by
    have h1 : ∑ k, inner ℝ (x i) (x k) * inner ℝ (x k) (x j) - 5 / 2 * inner ℝ (x i) (x j)
        = (T * T - (5 / 2 : ℝ) • T) i j := by
      simp only [T, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [h1, key, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hXX : ∑ p : Fin 4 × Fin 4, (X i p.1 * X j p.2) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have e : ∀ a, ∑ b, (X i a * X j b) ^ 2 = X i a ^ 2 * ∑ b, X j b ^ 2 := by
      intro a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [e, hnorm, mul_one]
  -- the sum of the squares of the entries of `A` is the trace of `A * A`
  have hAt : A.transpose = A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  have hAs : ∀ a b, A a b = A b a := fun a b => congrFun (congrFun hAt b) a
  have hfrob : ∑ p : Fin 4 × Fin 4, A p.1 p.2 ^ 2 = (A * A).trace := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hAs b a, sq]
  have htr1 : (X.transpose * X).trace = 10 := by
    rw [Matrix.trace_mul_comm, ← hT]
    simp only [T, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, real_inner_self_eq_norm_sq, hx]
    norm_num
  have htr2 : (X.transpose * X * (X.transpose * X)).trace = ∑ k, ∑ l, inner ℝ (x k) (x l) ^ 2 := by
    have e1 : X.transpose * X * (X.transpose * X) = X.transpose * (X * X.transpose * X) := by
      simp only [Matrix.mul_assoc]
    have e2 : X * X.transpose * X * X.transpose = T * T := by
      rw [hT]
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, e2]
    simp only [T, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (x k) (x l), sq]
  have htrA : (A * A).trace = ∑ k, ∑ l, inner ℝ (x k) (x l) ^ 2 - 25 := by
    have e : A * A = X.transpose * X * (X.transpose * X) - (5 / 2 : ℝ) • (X.transpose * X)
        - ((5 / 2 : ℝ) • (X.transpose * X) - (5 / 2 : ℝ) • ((5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) := by
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub]
    rw [e]
    simp only [Matrix.trace_sub, Matrix.trace_smul, htr1, htr2, Matrix.trace_one, smul_eq_mul,
      Fintype.card_fin]
    push_cast
    ring
  calc (∑ k, inner ℝ (x i) (x k) * inner ℝ (x k) (x j) - 5 / 2 * inner ℝ (x i) (x j)) ^ 2
      = (∑ p : Fin 4 × Fin 4, (X i p.1 * X j p.2) * A p.1 p.2) ^ 2 := by rw [entry]
    _ ≤ (∑ p : Fin 4 × Fin 4, (X i p.1 * X j p.2) ^ 2) * ∑ p : Fin 4 × Fin 4, A p.1 p.2 ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ k, ∑ l, inner ℝ (x k) (x l) ^ 2 - 25 := by rw [hXX, one_mul, hfrob, htrA]

/-! ## The graph -/

/-- The expression of the frame bound for the nearest values, in terms of the numbers of neighbours and of
common neighbours. -/
theorem tst_mul_sum (R : Fin 10 → Fin 10 → Bool) (hsymm : ∀ i j, R i j = R j i) (i j : Fin 10) :
    ∑ k, tst R i k * tst R k j - 5 / 2 * tst R i j
      = 5 / 36 - 5 / 36 * (∑ k, ind R i k + ∑ k, ind R j k)
        + 25 / 36 * (∑ k, ind R i k * ind R k j + ind R i j - 2 * dl i j) := by
  have s1 : ∑ k, dl i k = 1 := by simp [dl]
  have s2 : ∑ k, dl k j = 1 := by simp [dl]
  have s3 : ∑ k, dl i k * dl k j = dl i j := by simp [dl]
  have s4 : ∑ k, dl i k * ind R k j = ind R i j := by simp [dl]
  have s5 : ∑ k, ind R i k * dl k j = ind R i j := by simp [dl]
  have s6 : ∑ k, ind R k j = ∑ k, ind R j k := sum_congr rfl fun k _ => by
    unfold ind
    rw [hsymm]
  have expand : ∀ k, tst R i k * tst R k j
      = 1 / 36 + 5 / 36 * dl k j - 5 / 36 * ind R k j + 5 / 36 * dl i k - 5 / 36 * ind R i k
        + 25 / 36 * (dl i k * dl k j) - 25 / 36 * (dl i k * ind R k j) - 25 / 36 * (ind R i k * dl k j)
        + 25 / 36 * (ind R i k * ind R k j) := by
    intro k
    unfold tst
    ring
  rw [sum_congr rfl fun k _ => expand k]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [s1, s2, s3, s4, s5, s6]
  unfold tst
  push_cast
  ring

theorem abs_err_le {a b u v r : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hu : |u| ≤ r) (hv : |v| ≤ r) :
    |a * v + u * b + u * v| ≤ 2 * r + r ^ 2 := by
  have hr : 0 ≤ r := (abs_nonneg u).trans hu
  have h1 : |a * v| ≤ r := by
    rw [abs_mul]
    calc |a| * |v| ≤ 1 * r := mul_le_mul ha hv (abs_nonneg _) zero_le_one
      _ = r := one_mul r
  have h2 : |u * b| ≤ r := by
    rw [abs_mul]
    calc |u| * |b| ≤ r * 1 := mul_le_mul hu hb (abs_nonneg _) hr
      _ = r := mul_one r
  have h3 : |u * v| ≤ r ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hu hv (abs_nonneg _) hr
  calc |a * v + u * b + u * v| ≤ |a * v| + |u * b| + |u * v| := abs_add_three _ _ _
    _ ≤ 2 * r + r ^ 2 := by linarith

/-- Step 5: the frame bound and the bound on the deviations determine the numbers of neighbours and of common
neighbours in the graph of the relation. -/
theorem graph_of_frame (R : Fin 10 → Fin 10 → Bool) (hsymm : ∀ i j, R i j = R j i)
    (hirr : ∀ i, R i i = false) (t d : Fin 10 → Fin 10 → ℝ) (ht : ∀ i j, t i j = tst R i j + d i j)
    (hd : ∀ i j, |d i j| ≤ 427 / 100000)
    (hf : ∀ i j, |∑ k, t i k * t k j - 5 / 2 * t i j| ≤ 604 / 100000) :
    (∀ i, (univ.filter (fun k => R i k = true)).card = 3) ∧
    (∀ i j, R i j = true → ∀ k, ¬ (R i k = true ∧ R j k = true)) ∧
    (∀ i j, i ≠ j → R i j = false →
      (univ.filter (fun k => R i k = true ∧ R j k = true)).card = 1) := by
  -- the numbers of neighbours and of common neighbours as sums of indicators
  have hdeg : ∀ i, ((univ.filter (fun k => R i k = true)).card : ℝ) = ∑ k, ind R i k :=
    fun i => Finset.natCast_card_filter _ _
  have hcom : ∀ i j, ((univ.filter (fun k => R i k = true ∧ R j k = true)).card : ℝ)
      = ∑ k, ind R i k * ind R k j := by
    intro i j
    rw [Finset.natCast_card_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold ind
    rw [hsymm k j]
    by_cases h1 : R i k = true <;> by_cases h2 : R j k = true <;> simp [h1, h2]
  -- the expression of the frame bound for the nearest values is small
  have hG : ∀ i j, |5 / 36 - 5 / 36 * (∑ k, ind R i k + ∑ k, ind R j k)
      + 25 / 36 * (∑ k, ind R i k * ind R k j + ind R i j - 2 * dl i j)| ≤ 11 / 100 := by
    intro i j
    rw [← tst_mul_sum R hsymm i j]
    have e : ∑ k, tst R i k * tst R k j - 5 / 2 * tst R i j
        = (∑ k, t i k * t k j - 5 / 2 * t i j)
          - ∑ k, (tst R i k * d k j + d i k * tst R k j + d i k * d k j) + 5 / 2 * d i j := by
      have e1 : ∑ k, t i k * t k j = ∑ k, (tst R i k * tst R k j
          + (tst R i k * d k j + d i k * tst R k j + d i k * d k j)) :=
        sum_congr rfl fun k _ => by
          rw [ht i k, ht k j]
          ring
      rw [e1, sum_add_distrib, ht i j]
      ring
    have b1 : |∑ k, (tst R i k * d k j + d i k * tst R k j + d i k * d k j)|
        ≤ 10 * (2 * (427 / 100000) + (427 / 100000) ^ 2) := by
      calc |∑ k, (tst R i k * d k j + d i k * tst R k j + d i k * d k j)|
          ≤ ∑ k, |tst R i k * d k j + d i k * tst R k j + d i k * d k j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 10, (2 * (427 / 100000) + (427 / 100000) ^ 2) :=
            sum_le_sum fun k _ => abs_err_le (abs_tst_le R i k) (abs_tst_le R k j) (hd i k) (hd k j)
        _ = 10 * (2 * (427 / 100000) + (427 / 100000) ^ 2) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    have b2 := abs_le.1 (hd i j)
    have b3 := abs_le.1 (hf i j)
    have b4 := abs_le.1 b1
    rw [e, abs_le]
    constructor <;> linarith [b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  -- every label has three neighbours
  have hreg : ∀ i, (univ.filter (fun k => R i k = true)).card = 3 := by
    intro i
    have h := abs_le.1 (hG i i)
    have e : ∑ k, ind R i k * ind R k i = ∑ k, ind R i k :=
      sum_congr rfl fun k _ => by
        have : ind R k i = ind R i k := by
          unfold ind
          rw [hsymm]
        rw [this, ind_mul_self]
    rw [e, ind_false (by rw [hirr i]; simp), dl_self, ← hdeg i] at h
    have a : (2 : ℝ) < (univ.filter (fun k => R i k = true)).card := by linarith [h.1]
    have b : ((univ.filter (fun k => R i k = true)).card : ℝ) < 4 := by linarith [h.2]
    have a' : 2 < (univ.filter (fun k => R i k = true)).card := by exact_mod_cast a
    have b' : (univ.filter (fun k => R i k = true)).card < 4 := by exact_mod_cast b
    omega
  have hreg' : ∀ i, ∑ k, ind R i k = 3 := by
    intro i
    rw [← hdeg i, hreg i]
    norm_num
  refine ⟨hreg, ?_, ?_⟩
  · -- two neighbours have no common neighbour
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      rw [hirr i] at hij
      exact Bool.false_ne_true hij
    have h := abs_le.1 (hG i j)
    rw [hreg' i, hreg' j, ind_true hij, dl_ne hne, ← hcom i j] at h
    have b : ((univ.filter (fun k => R i k = true ∧ R j k = true)).card : ℝ) < 1 := by linarith [h.2]
    have b' : (univ.filter (fun k => R i k = true ∧ R j k = true)).card < 1 := by exact_mod_cast b
    have hc : (univ.filter (fun k => R i k = true ∧ R j k = true)).card = 0 := by omega
    intro k hk
    have hmem : k ∈ univ.filter (fun k => R i k = true ∧ R j k = true) := mem_filter.2 ⟨mem_univ k, hk⟩
    rw [Finset.card_eq_zero.1 hc] at hmem
    exact absurd hmem (Finset.notMem_empty k)
  · -- two distinct labels that are not neighbours have exactly one common neighbour
    intro i j hne hij
    have h := abs_le.1 (hG i j)
    rw [hreg' i, hreg' j, ind_false (by rw [hij]; simp), dl_ne hne, ← hcom i j] at h
    have a : (0 : ℝ) < (univ.filter (fun k => R i k = true ∧ R j k = true)).card := by linarith [h.1]
    have b : ((univ.filter (fun k => R i k = true ∧ R j k = true)).card : ℝ) < 2 := by linarith [h.2]
    have a' : 0 < (univ.filter (fun k => R i k = true ∧ R j k = true)).card := by exact_mod_cast a
    have b' : (univ.filter (fun k => R i k = true ∧ R j k = true)).card < 2 := by exact_mod_cast b
    omega

/-! ## The matrix of the inner products -/

/-- Steps 1 to 5 for a symmetric matrix `t` with the diagonal `1` that has the properties of the matrix of the
inner products of a configuration of the cell `P` with energy at most `45 / 2`. -/
theorem gram_core (t : Fin 10 → Fin 10 → ℝ) (R : Fin 10 → Fin 10 → Bool)
    (htsym : ∀ i j, t i j = t j i) (htt : ∀ i, t i i = 1)
    (hR : ∀ i j, R i j = true ↔ i ≠ j ∧ t i j < -1 / 4)
    (hlt : ∀ i j, i ≠ j → t i j < 1)
    (hq : pairSum (fun i j => qP (t i j)) ≤ 1 / 82000)
    (hE : pairSum (fun i j => pot (t i j)) ≤ 45 / 2)
    (hZ : 0 ≤ ∑ i, ∑ j, t i j)
    (hF : ∀ i j, (∑ k, t i k * t k j - 5 / 2 * t i j) ^ 2 ≤ ∑ k, ∑ l, t k l ^ 2 - 25) :
    pairSum (fun i j => (t i j - tst R i j) ^ 2) ≤ 1 / 54940 ∧
    (∀ i j, R i j = R j i) ∧ (∀ i, R i i = false) ∧
    (∀ i, (univ.filter (fun k => R i k = true)).card = 3) ∧
    (∀ i j, R i j = true → ∀ k, ¬ (R i k = true ∧ R j k = true)) ∧
    (∀ i j, i ≠ j → R i j = false →
      (univ.filter (fun k => R i k = true ∧ R j k = true)).card = 1) := by
  have hsymm : ∀ i j, R i j = R j i := fun i j =>
    Bool.eq_iff_iff.2 (by
      rw [hR, hR, htsym i j]
      exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩)
  have hirr : ∀ i, R i i = false := fun i => Bool.eq_false_iff.2 fun h => ((hR i i).1 h).1 rfl
  -- the nearest values of a pair of distinct labels
  have htst : ∀ i j, i ≠ j → tst R i j = 1 / 6 - 5 / 6 * ind R i j := by
    intro i j hij
    unfold tst
    rw [dl_ne hij]
    ring
  have htst1 : ∀ i j, i ≠ j → R i j = true → tst R i j = -2 / 3 := by
    intro i j hij h
    rw [htst i j hij, ind_true h]
    norm_num
  have htst0 : ∀ i j, i ≠ j → ¬ R i j = true → tst R i j = 1 / 6 := by
    intro i j hij h
    rw [htst i j hij, ind_false h]
    norm_num
  -- step 1: every pair is close to its nearest value
  have hq1 : ∀ i j, i < j → qP (t i j) ≤ 1 / 82000 := fun i j hij =>
    (pairSum_single_le (F := fun i j => qP (t i j)) (fun i j _ => qP_nonneg _) hij).trans hq
  have hpair : ∀ i j, i < j → 67 / 100 * (t i j - tst R i j) ^ 2 ≤ qP (t i j) := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    by_cases h : R i j = true
    · have h1 := qP_edge (hq1 i j hij) ((hR i j).1 h).2
      rw [htst1 i j hne h]
      have e : t i j - -2 / 3 = t i j + 2 / 3 := by ring
      rw [e]
      exact h1
    · have h0 : -1 / 4 ≤ t i j := by
        by_contra hc
        exact h ((hR i j).2 ⟨hne, not_le.1 hc⟩)
      have h1 := qP_nonedge (hq1 i j hij) h0
      rw [htst0 i j hne h]
      exact h1
  have hD : pairSum (fun i j => (t i j - tst R i j) ^ 2) ≤ 1 / 54940 := by
    have h1 : pairSum (fun i j => 67 / 100 * (t i j - tst R i j) ^ 2) ≤ pairSum (fun i j => qP (t i j)) :=
      pairSum_le hpair
    rw [pairSum_mul_left] at h1
    linarith
  have hdlt : ∀ i j, i < j → |t i j - tst R i j| ≤ 427 / 100000 := by
    intro i j hij
    have h1 := hpair i j hij
    have h2 := hq1 i j hij
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have : (1 : ℝ) / 54940 ≤ (427 / 100000) ^ 2 := by norm_num
    linarith
  have hdsym : ∀ i j, t i j - tst R i j = t j i - tst R j i := by
    intro i j
    rw [tst_symm hsymm i j, htsym i j]
  have hdd : ∀ i, t i i - tst R i i = 0 := by
    intro i
    unfold tst
    rw [htt i, dl_self, ind_false (by rw [hirr i]; simp)]
    norm_num
  have hdall : ∀ i j, |t i j - tst R i j| ≤ 427 / 100000 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hdlt i j h
    · subst h
      rw [hdd i, abs_zero]
      norm_num
    · rw [hdsym i j]
      exact hdlt j i h
  -- steps 2 and 3
  have hEn : pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j
      + (18 / 25 - 27 / 50 * ind R i j) * (t i j - tst R i j)) ≤ 45 / 2 := by
    refine le_trans (pairSum_le fun i j hij => ?_) hE
    have hne : i ≠ j := ne_of_lt hij
    by_cases h : R i j = true
    · rw [htst1 i j hne h, ind_true h]
      have h1 := pot_tangent_a (hlt i j hne)
      linarith
    · rw [htst0 i j hne h, ind_false h]
      have h1 := pot_tangent_b (hlt i j hne)
      linarith
  have hZ' : 0 ≤ 10 + 2 * pairSum t := by
    have h1 := sum_all_eq_diag t htsym
    have h2 : ∑ i, t i i = 10 := by simp [htt]
    linarith
  have hsq := sumsq_le R t (fun i j => t i j - tst R i j)
    (fun i j hij => by
      rw [htst i j (ne_of_lt hij)]
      ring)
    hdlt hEn hZ'
  -- step 4: the frame bound
  have hall : ∑ k, ∑ l, t k l ^ 2 = 10 + 2 * pairSum (fun i j => t i j ^ 2) := by
    have h1 := sum_all_eq_diag (fun i j => t i j ^ 2) (fun i j => by rw [htsym i j])
    have h2 : ∑ i, t i i ^ 2 = 10 := by simp [htt]
    linarith
  have hf : ∀ i j, |∑ k, t i k * t k j - 5 / 2 * t i j| ≤ 604 / 100000 := by
    intro i j
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h1 := hF i j
    have : (2 : ℝ) / 54940 ≤ (604 / 100000) ^ 2 := by norm_num
    linarith
  -- step 5
  obtain ⟨hreg, hadj, hnon⟩ := graph_of_frame R hsymm hirr t (fun i j => t i j - tst R i j)
    (fun i j => by ring) hdall hf
  exact ⟨hD, hsymm, hirr, hreg, hadj, hnon⟩

/-! ## The theorem -/

/-- The edges of a configuration: the pairs of distinct labels with an inner product below `-1 / 4`. -/
noncomputable def edgeR (x : Fin 10 → E4) (i j : Fin 10) : Bool :=
  decide (i ≠ j ∧ inner ℝ (x i) (x j) < -1 / 4)

/-- Steps 1 to 5 for a configuration of the cell `P` with energy at most `45 / 2`: the sum of the squares of the
deviations from the nearest values is small, and the graph of the edges has the properties that characterize the
Petersen graph (the hypotheses of `petersen_classify`). -/
theorem edge_graph (hcore : CoreP) (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hin : InCell 100 ivP x)
    (hE : energyE x ≤ 45 / 2) :
    pairSum (fun i j => (inner ℝ (x i) (x j) - tst (edgeR x) i j) ^ 2) ≤ 1 / 54940 ∧
    (∀ i j, edgeR x i j = edgeR x j i) ∧ (∀ i, edgeR x i i = false) ∧
    (∀ i, (univ.filter (fun k => edgeR x i k = true)).card = 3) ∧
    (∀ i j, edgeR x i j = true → ∀ k, ¬ (edgeR x i k = true ∧ edgeR x j k = true)) ∧
    (∀ i j, i ≠ j → edgeR x i j = false →
      (univ.filter (fun k => edgeR x i k = true ∧ edgeR x j k = true)).card = 1) := by
  have hlt : ∀ i j : Fin 10, i ≠ j → inner ℝ (x i) (x j) < 1 := by
    intro i j hij
    have h := (hin i j hij).2
    have e : (((ivP i j).2 : ℤ) : ℝ) = 57 := by simp [ivP]
    rw [e] at h
    push_cast at h
    linarith
  have hq : pairSum (fun i j => qP (inner ℝ (x i) (x j))) ≤ 1 / 82000 := by
    have h : pairSum (fun i j => qP (inner ℝ (x i) (x j))) ≤ 100 * (energyE x - 45 / 2) + 1 / 82000 :=
      hcore x hx hin
    linarith
  have hEn : pairSum (fun i j => pot (inner ℝ (x i) (x j))) ≤ 45 / 2 := by
    have h : energyE x = pairSum (fun i j => pot (inner ℝ (x i) (x j))) := energyE_eq_pot x hx
    rw [← h]
    exact hE
  have hZ : 0 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) := by
    have h : 0 ≤ inner ℝ (∑ i, x i) (∑ i, x i) := real_inner_self_nonneg
    rw [sum_inner] at h
    simp only [inner_sum] at h
    exact h
  exact gram_core (fun i j => inner ℝ (x i) (x j)) (edgeR x)
    (fun i j => real_inner_comm _ _)
    (fun i => by rw [real_inner_self_eq_norm_sq, hx i]; norm_num)
    (fun i j => decide_eq_true_iff) hlt hq hEn hZ (frame_bound x hx)

/-- Step 6: a relabelling that maps the Petersen graph to the graph of the edges maps the inner products of the
Petersen configuration to the nearest values, and the sum of the squares of the deviations does not depend on
the labelling. -/
theorem close_of_relabel (x : Fin 10 → E4) (hsymm : ∀ i j, edgeR x i j = edgeR x j i)
    (hD : pairSum (fun i j => (inner ℝ (x i) (x j) - tst (edgeR x) i j) ^ 2) ≤ 1 / 54940)
    (σ : Equiv.Perm (Fin 10)) (hσ : ∀ i j : Fin 10, edgeR x (σ i) (σ j) = gadj petersenCode i j) :
    ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (inner ℝ (x (σ i)) (x (σ j)) - ((gP i j : ℚ) : ℝ)) ^ 2 ≤ 1 / 45000 := by
  have hterm : pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - ((gP i j : ℚ) : ℝ)) ^ 2)
      = pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - tst (edgeR x) (σ i) (σ j)) ^ 2) := by
    refine pairSum_congr fun i j hij => ?_
    have hne : i ≠ j := ne_of_lt hij
    have hne' : σ i ≠ σ j := fun h => hne (σ.injective h)
    have e : ((gP i j : ℚ) : ℝ) = tst (edgeR x) (σ i) (σ j) := by
      unfold tst gP ind
      rw [dl_ne hne', if_neg hne, hσ i j]
      by_cases hg : gadj petersenCode i j = true
      · rw [if_pos hg, if_pos hg]
        norm_num
      · rw [if_neg hg, if_neg hg]
        norm_num
    rw [e]
  have hperm : pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - tst (edgeR x) (σ i) (σ j)) ^ 2)
      = pairSum (fun i j => (inner ℝ (x i) (x j) - tst (edgeR x) i j) ^ 2) :=
    pairSum_perm (fun i j => (inner ℝ (x i) (x j) - tst (edgeR x) i j) ^ 2)
      (fun i j => by rw [tst_symm hsymm i j, real_inner_comm (x i) (x j)]) σ
  have hfin : pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - ((gP i j : ℚ) : ℝ)) ^ 2) ≤ 1 / 45000 := by
    rw [hterm, hperm]
    have : (1 : ℝ) / 54940 ≤ 1 / 45000 := by norm_num
    linarith
  exact hfin

/-- **A configuration of the cell `P` with energy at most `45 / 2` is close to the Petersen configuration**,
after a relabelling of its points. -/
theorem _root_.S3N10.cellP_close (hcore : CoreP) (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hin : InCell 100 ivP x)
    (hE : energyE x ≤ 45 / 2) :
    ∃ σ : Equiv.Perm (Fin 10),
      ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
        (inner ℝ (x (σ i)) (x (σ j)) - ((gP i j : ℚ) : ℝ)) ^ 2 ≤ 1 / 45000 := by
  obtain ⟨hD, hsymm, hirr, hreg, hadj, hnon⟩ := edge_graph hcore x hx hin hE
  obtain ⟨σ, hσ⟩ := petersen_classify (edgeR x) hsymm hirr hreg hadj hnon
  exact ⟨σ, close_of_relabel x hsymm hD σ hσ⟩

/-! `cellP_close` is `edge_graph`, the classification `petersen_classify` of `S3N10/Graphs.lean` and
`close_of_relabel`. -/

/-- info: 'S3N10.CellP.edge_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edge_graph

/-- info: 'S3N10.CellP.close_of_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms close_of_relabel

/-- info: 'S3N10.cellP_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellP_close

end CellP

end S3N10
