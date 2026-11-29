module

public import S3N10.Cell
public import S3N10.Basic
public import S3N10.GraphCode

/-!
# The cells and the statements of their certificates

A cell consists of an interval for the inner product of every pair of labels (`InCell`, with the intervals in
units of `1 / q`). The cells of the proof are given by the functions of `S3N10/GraphCode.lean`: the three slabs,
the cell `K` of a point with three deep neighbours, the cells `ivE g` of the graphs of deep pairs, the cell `X`,
and the cells `P` and `Q`, which contain the two minimizers.

* `Excl q iv`: every configuration of the cell has an energy above `45 / 2`. `excl_of_cert` derives it from the
  bound of a certificate (`CellBound`) whose intervals contain those of the cell pair by pair, which has no
  penalty, and whose constants add up to more than `45 / 2`; these comparisons are decided by the kernel
  (`fitsExcl`).
* `CoreP`: in the cell `P` the sum of the penalties `qP ⟪x i, x j⟫ = (t + 2 / 3)² (t - 1 / 6)²` is at most
  `100 (energy - 45 / 2) + 1 / 82000`. `coreP_of_cert` derives it from the certificate with this penalty.
* `CoreQ`: in the cell `Q` the sum of the penalties `(4 t² + 2 t - 1)² / 2000` (two points of one set) and
  `t² / 100` (two points of different sets) is at most `energy - 45 / 2 + 3 / 25000000`.
-/

@[expose] public section

namespace S3N10

open Finset

/-- The labelled configuration `x` lies in the cell with the intervals `iv`, in units of `1 / q`. -/
def InCell (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) (x : Fin 10 → E4) : Prop :=
  ∀ i j : Fin 10, i ≠ j →
    ((iv i j).1 : ℝ) ≤ q * inner ℝ (x i) (x j) ∧ (q : ℝ) * inner ℝ (x i) (x j) ≤ ((iv i j).2 : ℝ)

/-- The deep pairs of the labelled configuration `x`, the pairs with an inner product of at most `-39 / 50`, are
the edges of the graph `g`. -/
def DeepIs (g : ℕ) (x : Fin 10 → E4) : Prop :=
  ∀ i j : Fin 10, i ≠ j → (inner ℝ (x i) (x j) ≤ -39 / 50 ↔ gadj g i j = true)

/-- Every configuration of the cell has an energy above `45 / 2`. -/
def Excl (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) : Prop :=
  ∀ x : Fin 10 → E4, (∀ i, ‖x i‖ = 1) → InCell q iv x → 45 / 2 < energyE x

/-! ## The potential and the energy -/

theorem pot_inner {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : pot (inner ℝ x y) = 1 / ‖x - y‖ ^ 2 := by
  unfold pot
  rw [norm_sub_sq_real, hx, hy]
  congr 1
  ring

theorem energyE_eq_pot (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) :
    energyE x = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pot (inner ℝ (x i) (x j)) := by
  unfold energyE
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pot_inner (hx i) (hx j)]

/-! ## The intervals of a certificate and of a cell -/

/-- The interval of the certificate for the pair `(i, j)` contains the interval of the cell. -/
def pairFit (C : Cert) (L : Lab) (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) (i j : ℕ) : Bool :=
  decide ((C.iv (L.tyc i j)).1 * (q : ℤ) ≤ (iv i j).1 * (C.q0 : ℤ)) &&
  decide ((iv i j).2 * (C.q0 : ℤ) ≤ ((C.iv (L.tyc i j)).1 + ((C.iv (L.tyc i j)).2 : ℤ)) * (q : ℤ))

/-- The intervals of the certificate contain those of the cell, pair by pair. -/
def fitsIv (C : Cert) (L : Lab) (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) : Bool :=
  Nat.ble 1 q && Nat.ble 1 C.q0 &&
    allTo (fun i => allTo (fun j => Nat.beq i j || pairFit C L q iv i j) 10) 10

theorem inIv_of_inCell (C : Cert) (L : Lab) (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) (hf : fitsIv C L q iv = true)
    (x : Fin 10 → E4) (h : InCell q iv x) (i j : Fin 10) (hij : i ≠ j) :
    InIv C (L.tyc i j) (inner ℝ (x i) (x j)) := by
  unfold fitsIv at hf
  rw [Bool.and_eq_true, Bool.and_eq_true] at hf
  obtain ⟨⟨hq, hq0⟩, hall⟩ := hf
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.le_of_ble_eq_true hq
  have hq0' : (0 : ℝ) < C.q0 := by exact_mod_cast Nat.le_of_ble_eq_true hq0
  have h1 := allTo_spec _ 10 (allTo_spec _ 10 hall i i.isLt) j j.isLt
  rw [Bool.or_eq_true] at h1
  rcases h1 with a | a
  · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true a)) hij
  · unfold pairFit at a
    rw [Bool.and_eq_true] at a
    have a1 : (((C.iv (L.tyc i j)).1 * (q : ℤ) : ℤ) : ℝ) ≤ (((iv i j).1 * (C.q0 : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast of_decide_eq_true a.1
    have a2 : (((iv i j).2 * (C.q0 : ℤ) : ℤ) : ℝ)
        ≤ ((((C.iv (L.tyc i j)).1 + ((C.iv (L.tyc i j)).2 : ℤ)) * (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast of_decide_eq_true a.2
    push_cast at a1 a2
    obtain ⟨b1, b2⟩ := h i j hij
    constructor
    · have e : ((C.iv (L.tyc i j)).1 : ℝ) * q ≤ (C.q0 * inner ℝ (x i) (x j)) * q := by
        have := mul_le_mul_of_nonneg_right b1 hq0'.le
        nlinarith
      exact le_of_mul_le_mul_right e hq'
    · have e : (C.q0 * inner ℝ (x i) (x j)) * q
          ≤ (((C.iv (L.tyc i j)).1 : ℝ) + ((C.iv (L.tyc i j)).2 : ℝ)) * q := by
        have := mul_le_mul_of_nonneg_right b2 hq0'.le
        nlinarith
      exact le_of_mul_le_mul_right e hq'

/-! ## Certificates without a penalty -/

/-- The comparisons between a certificate and a cell: the intervals of the certificate contain those of the cell,
there is no penalty, and the sum of the constants of the certificate exceeds `45 / 2`. -/
def fitsExcl (C : Cert) (L : Lab) (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) : Bool :=
  fitsIv C L q iv && decide (C.pen = []) && decide (45 * 6 * 2 ^ 40 < 2 * tripZ C L)

theorem penR_zero (C : Cert) (hp : C.pen = []) (t : ℕ) (w : ℝ) : penR C t w = 0 := by
  have e : C.penc t = [] := by
    unfold Cert.penc
    rw [hp]
    rfl
  unfold penR penA
  rw [e]
  show ((0 : ℕ) : ℝ) / _ = 0
  simp

/-- **A certificate without a penalty excludes its cell.** -/
theorem excl_of_cert (C : Cert) (L : Lab) (q : ℕ) (iv : ℕ → ℕ → ℤ × ℤ) (hb : CellBound C L)
    (hf : fitsExcl C L q iv = true) : Excl q iv := by
  unfold fitsExcl at hf
  rw [Bool.and_eq_true, Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  have hp := of_decide_eq_true h2
  have hn := of_decide_eq_true h3
  intro x hx hin
  have key := hb x hx (inIv_of_inCell C L q iv h1 x hin)
  have e : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j))) = energyE x := by
    rw [energyE_eq_pot x hx]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [penR_zero C hp, sub_zero]
  rw [e] at key
  have hn' : ((45 * 6 * 2 ^ 40 : ℤ) : ℝ) < ((2 * tripZ C L : ℤ) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ h40] at key
  nlinarith

/-! ## The cell `P` -/

/-- The penalty of the cell `P`, times `100`. -/
noncomputable def qP (t : ℝ) : ℝ := (t + 2 / 3) ^ 2 * (t - 1 / 6) ^ 2

/-- The statement of the certificate of the cell `P`. -/
def CoreP : Prop :=
  ∀ x : Fin 10 → E4, (∀ i, ‖x i‖ = 1) → InCell 100 ivP x →
    ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), qP (inner ℝ (x i) (x j))
      ≤ 100 * (energyE x - 45 / 2) + 1 / 82000

/-- The comparisons between the certificate with a penalty and the cell `P`. -/
def fitsCoreP (C : Cert) (L : Lab) : Bool :=
  fitsIv C L 100 ivP && decide (C.q0 = 100) && decide (C.dq = 32400) && decide (C.dp = 4) &&
    decide (C.pen = [[4, -36, 9, 324, 324]]) &&
    allTo (fun i => allTo (fun j => Nat.beq (L.tyc i j) 0) 10) 10 &&
    decide (82000 * 100 * (45 * 6 * 2 ^ 40 - 2 * tripZ C L) ≤ 12 * 2 ^ 40)

theorem penR_P (C : Cert) (hq : C.q0 = 100) (hdq : C.dq = 32400) (hdp : C.dp = 4)
    (hp : C.pen = [[4, -36, 9, 324, 324]]) (w : ℝ) : penR C 0 w = qP w / 100 := by
  have hc3 : (C.c3 : ℝ) = 3240000000000 := by
    show ((C.dq * C.q0 ^ C.dp : ℕ) : ℝ) = _
    rw [hdq, hq, hdp]
    norm_num
  have e : C.penc 0 = [4, -36, 9, 324, 324] := by
    unfold Cert.penc
    rw [hp]
    rfl
  unfold penR penA qP
  rw [e, hc3, hq, hdp]
  simp only [penGo, algR_add, algR_mul, algR_nat, algR_int]
  norm_num
  ring

/-- **The certificate of the cell `P` bounds the penalty.** -/
theorem coreP_of_cert (C : Cert) (L : Lab) (hb : CellBound C L) (hf : fitsCoreP C L = true) : CoreP := by
  unfold fitsCoreP at hf
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hf
  have hq := of_decide_eq_true h2
  have hdq := of_decide_eq_true h3
  have hdp := of_decide_eq_true h4
  have hp := of_decide_eq_true h5
  have hn := of_decide_eq_true h7
  have hty : ∀ i j : Fin 10, L.tyc i j = 0 := fun i j =>
    Nat.eq_of_beq_eq_true (allTo_spec _ 10 (allTo_spec _ 10 h6 i i.isLt) j j.isLt)
  intro x hx hin
  have key := hb x hx (inIv_of_inCell C L 100 ivP h1 x hin)
  have e : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)))
        = energyE x - (∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), qP (inner ℝ (x i) (x j))) / 100 := by
    rw [energyE_eq_pot x hx, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hty i j, penR_P C hq hdq hdp hp]
  rw [e] at key
  have hn' : ((82000 * 100 * (45 * 6 * 2 ^ 40 - 2 * tripZ C L) : ℤ) : ℝ) ≤ ((12 * 2 ^ 40 : ℤ) : ℝ) := by
    exact_mod_cast hn
  push_cast at hn'
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ h40] at key
  nlinarith

/-! ## The cell `Q` -/

/-- The penalty of a pair of points in the cell `Q`: the points `0, …, 4` and `5, …, 9` are its two sets. -/
noncomputable def penQ (i j : Fin 10) (t : ℝ) : ℝ :=
  if Nat.blt i 5 = Nat.blt j 5 then (4 * t ^ 2 + 2 * t - 1) ^ 2 / 2000 else t ^ 2 / 100

/-- The statement of the certificate of the cell `Q`. -/
def CoreQ : Prop :=
  ∀ x : Fin 10 → E4, (∀ i, ‖x i‖ = 1) → InCell 100 ivQ x →
    ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), penQ i j (inner ℝ (x i) (x j))
      ≤ energyE x - 45 / 2 + 3 / 25000000

/-- The comparisons between the certificate with penalties and the cell `Q`. -/
def fitsCoreQ (C : Cert) (L : Lab) : Bool :=
  fitsIv C L 100 ivQ && decide (C.q0 = 100) && decide (C.dq = 2000) && decide (C.dp = 4) &&
    decide (C.pen = [[1, -4, -4, 16, 16], [0, 0, 20]]) &&
    allTo (fun i => allTo (fun j =>
      Nat.beq (L.tyc i j) (if Nat.blt i 5 = Nat.blt j 5 then 0 else 1)) 10) 10 &&
    decide (25000000 * (45 * 6 * 2 ^ 40 - 2 * tripZ C L) ≤ 36 * 2 ^ 40)

theorem penR_Q (C : Cert) (hq : C.q0 = 100) (hdq : C.dq = 2000) (hdp : C.dp = 4)
    (hp : C.pen = [[1, -4, -4, 16, 16], [0, 0, 20]]) (w : ℝ) :
    penR C 0 w = (4 * w ^ 2 + 2 * w - 1) ^ 2 / 2000 ∧ penR C 1 w = w ^ 2 / 100 := by
  have hc3 : (C.c3 : ℝ) = 200000000000 := by
    show ((C.dq * C.q0 ^ C.dp : ℕ) : ℝ) = _
    rw [hdq, hq, hdp]
    norm_num
  have e0 : C.penc 0 = [1, -4, -4, 16, 16] := by
    unfold Cert.penc
    rw [hp]
    rfl
  have e1 : C.penc 1 = [0, 0, 20] := by
    unfold Cert.penc
    rw [hp]
    rfl
  constructor
  · unfold penR penA
    rw [e0, hc3, hq, hdp]
    simp only [penGo, algR_add, algR_mul, algR_nat, algR_int]
    norm_num
    ring
  · unfold penR penA
    rw [e1, hc3, hq, hdp]
    simp only [penGo, algR_add, algR_mul, algR_nat, algR_int]
    norm_num
    ring

/-- **The certificate of the cell `Q` bounds the penalties.** -/
theorem coreQ_of_cert (C : Cert) (L : Lab) (hb : CellBound C L) (hf : fitsCoreQ C L = true) : CoreQ := by
  unfold fitsCoreQ at hf
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hf
  have hq := of_decide_eq_true h2
  have hdq := of_decide_eq_true h3
  have hdp := of_decide_eq_true h4
  have hp := of_decide_eq_true h5
  have hn := of_decide_eq_true h7
  have hty : ∀ i j : Fin 10, L.tyc i j = (if Nat.blt i 5 = Nat.blt j 5 then 0 else 1) := fun i j =>
    Nat.eq_of_beq_eq_true (allTo_spec _ 10 (allTo_spec _ 10 h6 i i.isLt) j j.isLt)
  intro x hx hin
  have key := hb x hx (inIv_of_inCell C L 100 ivQ h1 x hin)
  have e : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)))
        = energyE x - ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), penQ i j (inner ℝ (x i) (x j)) := by
    rw [energyE_eq_pot x hx, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hty i j]
    unfold penQ
    by_cases hb5 : Nat.blt i 5 = Nat.blt j 5
    · rw [if_pos hb5, if_pos hb5, (penR_Q C hq hdq hdp hp _).1]
    · rw [if_neg hb5, if_neg hb5, (penR_Q C hq hdq hdp hp _).2]
  rw [e] at key
  have hn' : ((25000000 * (45 * 6 * 2 ^ 40 - 2 * tripZ C L) : ℤ) : ℝ) ≤ ((36 * 2 ^ 40 : ℤ) : ℝ) := by
    exact_mod_cast hn
  push_cast at hn'
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ h40] at key
  nlinarith

/-- info: 'S3N10.excl_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms excl_of_cert

/-- info: 'S3N10.coreP_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coreP_of_cert

/-- info: 'S3N10.coreQ_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coreQ_of_cert

end S3N10
