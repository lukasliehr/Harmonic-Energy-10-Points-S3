module

public import S3N10.Spec
public import S3N10.Tables

/-!
# The cell `Q`: a configuration with energy at most `45 / 2` is close to the two pentagons

`cellQ_close`: let `x` be ten unit vectors of `ℝ⁴` in the cell `Q`. The labels `0, …, 4` and `5, …, 9` are the
two sets of this cell; the inner products of two points of one set lie in `[-1, 57 / 100]`, those of two points
of different sets in `[-17 / 50, 57 / 100]`. Let the deep pairs of `x`, the pairs with an inner product of at
most `-39 / 50`, be the edges of the two cycles `codeC5C5`, let the energy of `x` be at most `45 / 2`, and let
the statement `CoreQ` of the certificate of the cell hold. Then

  `∑ i < j, (⟪x i, x j⟫ - gQc i j)² ≤ 1 / 45000`,

where `gQc i j` is the inner product of the points `i` and `j` of the two orthogonal pentagons, numbered along
the pentagrams: `c₂ = -(√5 + 1) / 4` for the edges of the two cycles, `c₁ = (√5 - 1) / 4` for the other pairs
of one set, and `0` for two points of different sets.

The proof has the following steps, with `t = ⟪x i, x j⟫` for a pair `i < j`.

1. The certificate and the bound on the energy give `∑ i < j, penQ i j t ≤ 3 / 25000000`, where the penalty
   `penQ i j t` is `(4 t² + 2 t - 1)² / 2000` for two points of one set and `t² / 100` for two points of
   different sets. All penalties are nonnegative, so each of them is at most `3 / 25000000`.
2. `4 t² + 2 t - 1 = 4 (t - c₁) (t - c₂)` (`quad_factor`), and `2236 / 1000 < √5 < 22361 / 10000`.
3. For a deep pair, `t ≤ -39 / 50`, we have `(t - c₁)² ≥ 1` and hence
   `15 (t - c₂)² ≤ (4 t² + 2 t - 1)²` (`pen_deep`).
4. For a pair of one set that is not deep, `-39 / 50 < t`, the bound `(4 t² + 2 t - 1)² ≤ 6 / 25000` of step 1
   and `t - c₂ > 29 / 1000` give `|t - c₁| ≤ 134 / 1000`, hence `t - c₂ ≥ 984 / 1000` and
   `15 (t - c₁)² ≤ (4 t² + 2 t - 1)²` (`pen_shallow`).
5. The edges of `codeC5C5` are the pairs of one set whose labels differ by `±1` modulo `5` (`c5c5_adj`, decided
   by the kernel), and these are the pairs with `gQc i j = c₂`. So `(3 / 400) (t - gQc i j)² ≤ penQ i j t` for
   every pair (`pen_pair`); for two points of different sets this holds because `3 / 400 ≤ 1 / 100`.
6. Summation: `(3 / 400) ∑ i < j, (t - gQc i j)² ≤ 3 / 25000000`, which is the claim with `1 / 62500` in place
   of `1 / 45000`.
-/

@[expose] public section

namespace S3N10

open Finset

namespace CellQ

/-! ## The two roots of `4 t² + 2 t - 1` -/

theorem sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_gt : (2236 : ℝ) / 1000 < √5 := by
  have h0 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  have h2 := sqrt5_sq
  nlinarith

theorem sqrt5_lt : (√5 : ℝ) < 22361 / 10000 := by
  have h0 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  have h2 := sqrt5_sq
  nlinarith

/-- `4 t² + 2 t - 1 = 4 (t - c₁) (t - c₂)` with `c₁ = (√5 - 1) / 4` and `c₂ = -(√5 + 1) / 4`. -/
theorem quad_factor (t : ℝ) :
    4 * t ^ 2 + 2 * t - 1 = 4 * (t - (√5 - 1) / 4) * (t - -(√5 + 1) / 4) := by
  linear_combination (1 / 4 : ℝ) * sqrt5_sq

/-- A deep pair is close to `-(√5 + 1) / 4`. -/
theorem pen_deep {t : ℝ} (ht : t ≤ -39 / 50) :
    15 * (t - -(√5 + 1) / 4) ^ 2 ≤ (4 * t ^ 2 + 2 * t - 1) ^ 2 := by
  have h1 := sqrt5_gt
  have hp : 1 ≤ (t - (√5 - 1) / 4) ^ 2 := by nlinarith
  have hw : 0 ≤ (t - -(√5 + 1) / 4) ^ 2 := sq_nonneg _
  have e : (4 * t ^ 2 + 2 * t - 1) ^ 2 = 16 * ((t - (√5 - 1) / 4) ^ 2 * (t - -(√5 + 1) / 4) ^ 2) := by
    rw [quad_factor t]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hp hw]

/-- A pair of one set that is not deep and has a small penalty is close to `(√5 - 1) / 4`. -/
theorem pen_shallow {t : ℝ} (ht : -39 / 50 < t) (hu : (4 * t ^ 2 + 2 * t - 1) ^ 2 ≤ 6 / 25000) :
    15 * (t - (√5 - 1) / 4) ^ 2 ≤ (4 * t ^ 2 + 2 * t - 1) ^ 2 := by
  have h1 := sqrt5_gt
  have h2 := sqrt5_lt
  have e : (4 * t ^ 2 + 2 * t - 1) ^ 2 = 16 * ((t - (√5 - 1) / 4) ^ 2 * (t - -(√5 + 1) / 4) ^ 2) := by
    rw [quad_factor t]
    ring
  rw [e] at hu ⊢
  have hp0 : 0 ≤ (t - (√5 - 1) / 4) ^ 2 := sq_nonneg _
  have hw : 29 / 1000 < t - -(√5 + 1) / 4 := by linarith
  have hw2 : (29 / 1000 : ℝ) ^ 2 ≤ (t - -(√5 + 1) / 4) ^ 2 := by nlinarith
  have hp2 : (t - (√5 - 1) / 4) ^ 2 ≤ (134 / 1000) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw2 hp0]
  have hp := abs_le_of_sq_le_sq' hp2 (by norm_num)
  have hw' : 984 / 1000 ≤ t - -(√5 + 1) / 4 := by linarith [hp.1]
  have hw2' : (15 / 16 : ℝ) ≤ (t - -(√5 + 1) / 4) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hw2' hp0]

/-! ## The two cycles -/

/-- The edges of the two cycles are the pairs of one set whose labels differ by `±1` modulo `5`. -/
theorem c5c5_adj : ∀ i j : Fin 10, gadj codeC5C5 i j = true ↔
    (Nat.blt i 5 = Nat.blt j 5 ∧ ((i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4)) := by
  decide

/-- Two distinct labels of one set do not differ by a multiple of `5`. -/
theorem c5c5_ne : ∀ i j : Fin 10, i ≠ j → Nat.blt i 5 = Nat.blt j 5 → (i.val + 10 - j.val) % 5 ≠ 0 := by
  decide

/-! ## One pair -/

theorem penQ_nonneg (i j : Fin 10) (t : ℝ) : 0 ≤ penQ i j t := by
  unfold penQ
  split_ifs <;> positivity

/-- The penalty of a pair bounds the square of the distance of its inner product from that of the two
pentagons. -/
theorem pen_pair {i j : Fin 10} (hij : i ≠ j) {t : ℝ} (hdeep : t ≤ -39 / 50 ↔ gadj codeC5C5 i j = true)
    (hpen : penQ i j t ≤ 3 / 25000000) : 3 / 400 * (t - gQc i j) ^ 2 ≤ penQ i j t := by
  unfold penQ at hpen ⊢
  unfold gQc
  by_cases hs : Nat.blt i 5 = Nat.blt j 5
  · rw [if_pos hs] at hpen ⊢
    rw [if_pos hs, if_neg (c5c5_ne i j hij hs)]
    by_cases hm : (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4
    · rw [if_pos hm]
      have h := pen_deep (hdeep.2 ((c5c5_adj i j).2 ⟨hs, hm⟩))
      linarith
    · rw [if_neg hm]
      have hnd : -39 / 50 < t := by
        by_contra hc
        exact hm ((c5c5_adj i j).1 (hdeep.1 (not_lt.1 hc))).2
      have h := pen_shallow hnd (by linarith)
      linarith
  · rw [if_neg hs] at hpen ⊢
    rw [if_neg hs]
    nlinarith [sq_nonneg t]

/-! ## The theorem -/

/-- **A configuration of the cell `Q` with energy at most `45 / 2` whose deep pairs are the edges of the two
cycles is close to the two orthogonal pentagons**, numbered along the pentagrams. -/
theorem _root_.S3N10.cellQ_close (hcore : CoreQ) (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hin : InCell 100 ivQ x)
    (hdeep : DeepIs codeC5C5 x) (hE : energyE x ≤ 45 / 2) :
    ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - gQc i j) ^ 2 ≤ 1 / 45000 := by
  have hsum : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), penQ i j (inner ℝ (x i) (x j))
      ≤ 3 / 25000000 := by
    have h := hcore x hx hin
    linarith
  -- every penalty is small
  have hone : ∀ i j : Fin 10, i < j → penQ i j (inner ℝ (x i) (x j)) ≤ 3 / 25000000 := by
    intro i j hij
    calc penQ i j (inner ℝ (x i) (x j))
        ≤ ∑ j' ∈ univ.filter (fun j' => i < j'), penQ i j' (inner ℝ (x i) (x j')) :=
          single_le_sum (f := fun j' => penQ i j' (inner ℝ (x i) (x j')))
            (fun j' _ => penQ_nonneg i j' _) (mem_filter.2 ⟨mem_univ j, hij⟩)
      _ ≤ ∑ i' : Fin 10, ∑ j' ∈ univ.filter (fun j' => i' < j'), penQ i' j' (inner ℝ (x i') (x j')) :=
          single_le_sum (f := fun i' => ∑ j' ∈ univ.filter (fun j' => i' < j'),
              penQ i' j' (inner ℝ (x i') (x j')))
            (fun i' _ => sum_nonneg fun j' _ => penQ_nonneg i' j' _) (mem_univ i)
      _ ≤ 3 / 25000000 := hsum
  -- the penalties bound the squares of the distances
  have hle : 3 / 400 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j) - gQc i j) ^ 2
      ≤ ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), penQ i j (inner ℝ (x i) (x j)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hij : i < j := (mem_filter.1 hj).2
    exact pen_pair (ne_of_lt hij) (hdeep i j (ne_of_lt hij)) (hone i j hij)
  linarith

/-- info: 'S3N10.cellQ_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellQ_close

end CellQ

end S3N10
