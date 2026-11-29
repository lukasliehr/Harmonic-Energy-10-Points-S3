module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import S3N10.DeepCodes
public import S3N10.Tables
public import S3N10.GraphKernel
public import S3N10.GraphData

/-!
# Two classifications of graphs on ten labels

A graph on the labels `0, …, 9` is a symmetric relation `R : Fin 10 → Fin 10 → Bool` without loops, or a number
`g` with `gadj g i j` (`S3N10/GraphCode.lean`).

* `deep_classify`: a graph in which every label has at most two neighbours and which has no triangle is, after a
  relabelling, one of the 77 graphs `deepCode c`.
* `petersen_classify`: a graph in which every label has exactly three neighbours, two neighbours have no common
  neighbour and two different labels that are not neighbours have exactly one common neighbour is, after a
  relabelling, the Petersen graph `petersenCode`.

**The proof** is the same for both statements (`Classify.classify_of_steps`). A *class* `C` of graphs is closed
under the removal of edges and under relabelling; a *list* `code c`, `c < n`, of graphs contains the graph without
edges. The edges of a graph `R` of the class are added one after the other, in a fixed order of the pairs of
labels (`Classify.cut R k` contains the edges of `R` among the first `k` pairs). By induction on `k`, the graph
`cut R k` is a relabelling of a graph of the list: if `cut R (k + 1)` has one more edge, it is a relabelling of a
graph `code c` with an additional edge `{a, b}`; this larger graph is in the class, so the entry of the pair
`(a, b)` in the table of `code c` is not a witness against it, and it is a permutation that maps a graph of the
list to the larger graph. The tables are checked by the kernel (`S3N10/GraphData.lean`, with the functions of
`S3N10/GraphKernel.lean`); this file proves that the checks mean what they should: `Classify.entryOK_sound` for
the permutations, `Classify.badDeep_sound` and `Classify.badGirth_sound` for the witnesses.

The class of the first statement is `Classify.Deep`, with the list `deepCode`. The class of the second statement
is `Classify.Girth`: every label has at most three neighbours, and there is no triangle and no cycle with four
points; its list has 461 graphs, and the Petersen graph is the only one of them in which every label has three
neighbours.
-/

@[expose] public section

namespace S3N10

namespace Classify

/-! ## Edges as bits -/

theorem gadj_eq_gbit (g i j : ℕ) : gadj g i j = (gbit g i j != 0) := rfl

theorem nadj_eq (g i j : ℕ) : nadj g i j = gadj g i j := by
  rw [gadj_eq_gbit]
  unfold nadj
  have h : gbit g i j ≤ 1 := by
    show 1 &&& (g >>> (10 * i + j)) ≤ 1
    exact Nat.and_le_left
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- The edges of a graph with an additional edge. -/
theorem gadj_addE (g a b i j : ℕ) :
    gadj (addE g a b) i j =
      (gadj g i j || (decide (10 * a + b = 10 * i + j) || decide (10 * b + a = 10 * i + j))) := by
  have e : addE g a b = g ||| (2 ^ (10 * a + b) ||| 2 ^ (10 * b + a)) := by
    show g ||| (1 <<< (10 * a + b) ||| 1 <<< (10 * b + a)) = _
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  show Nat.testBit (addE g a b) (10 * i + j) = (Nat.testBit g (10 * i + j) || _)
  rw [e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]

theorem gadj_addE_of (g a b i j : ℕ) (h : gadj g i j = true) : gadj (addE g a b) i j = true := by
  rw [gadj_addE, h]
  rfl

theorem gadj_addE_left (g a b : ℕ) : gadj (addE g a b) a b = true := by
  rw [gadj_addE]
  simp

theorem gadj_addE_right (g a b : ℕ) : gadj (addE g a b) b a = true := by
  rw [gadj_addE]
  simp

theorem gadj_addE_lt (g a b i j : ℕ) (ha : a < 10) (hb : b < 10) (hj : j < 10) :
    gadj (addE g a b) i j = (gadj g i j || decide ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) := by
  rw [gadj_addE]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem addE_comm (g a b : ℕ) : addE g a b = addE g b a := by
  show g ||| (1 <<< (10 * a + b) ||| 1 <<< (10 * b + a)) = g ||| (1 <<< (10 * b + a) ||| 1 <<< (10 * a + b))
  rw [Nat.or_comm (1 <<< (10 * a + b))]

/-! ## The relabelling of a graph -/

theorem dig_lt (e i : ℕ) : dig e i < 10 := Nat.mod_lt _ (by decide)

theorem testBit_or10 (f : ℕ → ℕ) (k : ℕ) :
    (or10 f).testBit k = true ↔ ∃ i, i < 10 ∧ (f i).testBit k = true := by
  have e : or10 f =
      f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| (f 4 ||| (f 5 ||| (f 6 ||| (f 7 ||| (f 8 ||| f 9)))))))) := rfl
  rw [e]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩, ⟨2, by decide, h⟩, ⟨3, by decide, h⟩, ⟨4, by decide, h⟩,
      ⟨5, by decide, h⟩, ⟨6, by decide, h⟩, ⟨7, by decide, h⟩, ⟨8, by decide, h⟩, ⟨9, by decide, h⟩]
  · rintro ⟨i, hi, h⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]

theorem testBit_1023 (m : ℕ) : Nat.testBit 1023 m = decide (m < 10) := by
  have e : (1023 : ℕ) = 2 ^ 10 - 1 := by decide
  rw [e, Nat.testBit_two_pow_sub_one]

theorem testBit_colMask (m : ℕ) : colMask.testBit m = decide (m % 10 = 0 ∧ m < 100) := by
  by_cases hm : m < 100
  · have key : ∀ m, m < 100 → colMask.testBit m = decide (m % 10 = 0 ∧ m < 100) := by decide +kernel
    exact key m hm
  · have h1 : colMask < 2 ^ m :=
      lt_of_lt_of_le (by decide +kernel : colMask < 2 ^ 100) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1]
    simp [hm]

/-- The row `i` of `rowPerm h e` is the row `dig e i` of `h`. -/
theorem testBit_rowPerm (h e i j : ℕ) (hi : i < 10) (hj : j < 10) :
    (rowPerm h e).testBit (10 * i + j) = h.testBit (10 * dig e i + j) := by
  apply Bool.eq_iff_iff.mpr
  have e1 : rowPerm h e = or10 (fun i' => ((h >>> (10 * dig e i')) &&& 1023) <<< (10 * i')) := rfl
  rw [e1, testBit_or10]
  constructor
  · rintro ⟨i', -, h'⟩
    replace h' : (((h >>> (10 * dig e i')) &&& 1023) <<< (10 * i')).testBit (10 * i + j) = true := h'
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_1023, Nat.testBit_shiftRight] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    have hii : i' = i := by omega
    subst hii
    have e2 : 10 * i' + j - 10 * i' = j := by omega
    rw [e2] at h2
    exact h2
  · intro h'
    refine ⟨i, hi, ?_⟩
    show (((h >>> (10 * dig e i)) &&& 1023) <<< (10 * i)).testBit (10 * i + j) = true
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_1023, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have e2 : 10 * i + j - 10 * i = j := by omega
    rw [e2]
    exact ⟨by omega, h', hj⟩

/-- The column `j` of `colPerm m e` is the column `dig e j` of `m`. -/
theorem testBit_colPerm (m e i j : ℕ) (hi : i < 10) (hj : j < 10) :
    (colPerm m e).testBit (10 * i + j) = m.testBit (10 * i + dig e j) := by
  apply Bool.eq_iff_iff.mpr
  have e1 : colPerm m e = or10 (fun j' => ((m >>> dig e j') &&& colMask) <<< j') := rfl
  rw [e1, testBit_or10]
  constructor
  · rintro ⟨j', hj', h'⟩
    replace h' : (((m >>> dig e j') &&& colMask) <<< j').testBit (10 * i + j) = true := h'
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_colMask, Nat.testBit_shiftRight] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    have hjj : j' = j := by omega
    subst hjj
    have e2 : dig e j' + (10 * i + j' - j') = 10 * i + dig e j' := by omega
    rw [e2] at h2
    exact h2
  · intro h'
    refine ⟨j, hj, ?_⟩
    show (((m >>> dig e j) &&& colMask) <<< j).testBit (10 * i + j) = true
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_colMask, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have e2 : dig e j + (10 * i + j - j) = 10 * i + dig e j := by omega
    rw [e2]
    exact ⟨by omega, h', by omega, by omega⟩

/-- The pair `(i, j)` is an edge of `relabel h e` exactly if `(dig e i, dig e j)` is an edge of `h`. -/
theorem testBit_relabel (h e i j : ℕ) (hi : i < 10) (hj : j < 10) :
    (relabel h e).testBit (10 * i + j) = h.testBit (10 * dig e i + dig e j) := by
  unfold relabel
  rw [testBit_colPerm _ _ _ _ hi hj, testBit_rowPerm _ _ _ _ hi (dig_lt e j)]

/-- If `permOK e`, every label is one of the digits `0, …, 9` of `e`. -/
theorem permOK_surj (e : ℕ) (h : permOK e = true) (k : ℕ) (hk : k < 10) : ∃ i, i < 10 ∧ dig e i = k := by
  have h1 : or10 (fun i => 1 <<< dig e i) = 1023 := Nat.eq_of_beq_eq_true h
  have h2 : (or10 (fun i => 1 <<< dig e i)).testBit k = true := by
    rw [h1, testBit_1023]
    exact decide_eq_true hk
  obtain ⟨i, hi, h3⟩ := (testBit_or10 _ _).mp h2
  replace h3 : (1 <<< dig e i).testBit k = true := h3
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h3
  exact ⟨i, hi, of_decide_eq_true h3⟩

/-- An entry that the checker accepts is an isomorphism of a graph of the list and the larger graph. -/
theorem entryOK_sound (code : ℕ → ℕ) (n g a b e : ℕ) (h : entryOK code n g a b e = true) :
    ∃ τ : Equiv.Perm (Fin 10), ∃ c, c < n ∧
      ∀ i j : Fin 10, gadj (addE g a b) (τ i) (τ j) = gadj (code c) i j := by
  unfold entryOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hc : Nat.div e 100000000000 < n := Nat.blt_eq.mp h1
  have h4 : relabel (addE g a b) e = code (Nat.div e 100000000000) := Nat.eq_of_beq_eq_true h3
  have hp : Function.Surjective (fun i : Fin 10 => (⟨dig e i, dig_lt e i⟩ : Fin 10)) := by
    intro k
    obtain ⟨i, hi, hik⟩ := permOK_surj e h2 k k.isLt
    exact ⟨⟨i, hi⟩, Fin.ext hik⟩
  refine ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp hp), Nat.div e 100000000000, hc,
    fun i j => ?_⟩
  show gadj (addE g a b) (dig e i) (dig e j) = gadj (code (Nat.div e 100000000000)) i j
  rw [← h4]
  exact (testBit_relabel _ e i j i.isLt j.isLt).symm

/-! ## The induction on the number of pairs -/

/-- The index of an unordered pair of labels. -/
def idx (i j : Fin 10) : ℕ := 10 * max i.val j.val + min i.val j.val

/-- The graph `R`, restricted to the pairs with an index below `k`. -/
def cut (R : Fin 10 → Fin 10 → Bool) (k : ℕ) (i j : Fin 10) : Bool := R i j && decide (idx i j < k)

theorem cut_le (R : Fin 10 → Fin 10 → Bool) (k : ℕ) (i j : Fin 10) (h : cut R k i j = true) :
    R i j = true := by
  unfold cut at h
  rw [Bool.and_eq_true] at h
  exact h.1

/-- One step: a graph of the class that is a relabelling of a graph of the list with an additional edge is a
relabelling of a graph of the list. -/
theorem step_aux {C : (Fin 10 → Fin 10 → Bool) → Prop}
    (hperm : ∀ (R : Fin 10 → Fin 10 → Bool) (σ : Equiv.Perm (Fin 10)), C R → C (fun i j => R (σ i) (σ j)))
    {code : ℕ → ℕ} {n : ℕ} {bad : ℕ → ℕ → ℕ → ℕ → Bool}
    (hbad : ∀ g a b e, a < 10 → b < 10 → gadj g a b = false → gadj g b a = false → bad g a b e = true →
      ¬ C (fun i j : Fin 10 => gadj (addE g a b) i j))
    (hstep : StepsTo code n bad n)
    (R : Fin 10 → Fin 10 → Bool) (hC : C R) (σ : Equiv.Perm (Fin 10)) (c : ℕ) (hc : c < n)
    (a b : Fin 10) (hab : a < b) (h1 : gadj (code c) a b = false) (h2 : gadj (code c) b a = false)
    (hR : ∀ i j, R (σ i) (σ j) = gadj (addE (code c) a b) i j) :
    ∃ σ' : Equiv.Perm (Fin 10), ∃ c', c' < n ∧ ∀ i j : Fin 10, R (σ' i) (σ' j) = gadj (code c') i j := by
  obtain ⟨T, hT⟩ := hstep c hc
  have hC' : C (fun i j : Fin 10 => gadj (addE (code c) a b) i j) := by
    have h := hperm R σ hC
    have e : (fun i j : Fin 10 => R (σ i) (σ j)) = (fun i j : Fin 10 => gadj (addE (code c) a b) i j) := by
      funext i j
      exact hR i j
    rwa [e] at h
  have hs : (nadj (code c) a b || cond (Nat.beq (dig (ent T a b) 10) 0)
      (entryOK code n (code c) a b (ent T a b)) (bad (code c) a b (ent T a b))) = true :=
    (allTo_iff _ b).mp ((allTo_iff _ 10).mp hT b b.isLt) a (Fin.lt_def.mp hab)
  rw [nadj_eq, h1, Bool.false_or] at hs
  -- the entry is not a witness, because the larger graph is in the class
  have hent : entryOK code n (code c) a b (ent T a b) = true := by
    cases hk : Nat.beq (dig (ent T a b) 10) 0
    · rw [hk, cond_false] at hs
      exact absurd hC' (hbad _ _ _ _ a.isLt b.isLt h1 h2 hs)
    · rw [hk, cond_true] at hs
      exact hs
  obtain ⟨τ, c', hc', hτ⟩ := entryOK_sound code n (code c) a b _ hent
  refine ⟨τ.trans σ, c', hc', fun i j => ?_⟩
  rw [← hτ i j]
  exact hR (τ i) (τ j)

/-- **The classification of a class of graphs by a list with correct tables.** -/
theorem classify_of_steps {C : (Fin 10 → Fin 10 → Bool) → Prop}
    (hcut : ∀ (R : Fin 10 → Fin 10 → Bool) (k : ℕ), C R → C (cut R k))
    (hperm : ∀ (R : Fin 10 → Fin 10 → Bool) (σ : Equiv.Perm (Fin 10)), C R → C (fun i j => R (σ i) (σ j)))
    {code : ℕ → ℕ} {n : ℕ} {bad : ℕ → ℕ → ℕ → ℕ → Bool}
    (hbad : ∀ g a b e, a < 10 → b < 10 → gadj g a b = false → gadj g b a = false → bad g a b e = true →
      ¬ C (fun i j : Fin 10 => gadj (addE g a b) i j))
    (hn : 0 < n) (h0 : code 0 = 0) (hstep : StepsTo code n bad n)
    (R : Fin 10 → Fin 10 → Bool) (hsymm : ∀ i j, R i j = R j i) (hirr : ∀ i, R i i = false) (hC : C R) :
    ∃ σ : Equiv.Perm (Fin 10), ∃ c, c < n ∧ ∀ i j : Fin 10, R (σ i) (σ j) = gadj (code c) i j := by
  have key : ∀ k, ∃ σ : Equiv.Perm (Fin 10), ∃ c, c < n ∧
      ∀ i j : Fin 10, cut R k (σ i) (σ j) = gadj (code c) i j := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, 0, hn, fun i j => ?_⟩
      rw [h0]
      simp [cut, gadj]
    | succ k ih =>
      obtain ⟨σ, c, hc, hσ⟩ := ih
      by_cases hex : ∃ i j : Fin 10, idx i j = k ∧ R i j = true
      · -- the pair with the index `k` is an edge `{i0, j0}` of `R`
        obtain ⟨i0, j0, hk, hR0⟩ := hex
        have hne : i0 ≠ j0 := by
          rintro rfl
          rw [hirr] at hR0
          exact Bool.false_ne_true hR0
        have hpair : ∀ i j : Fin 10, idx i j = k ↔ (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) := by
          intro i j
          rw [← hk]
          simp only [idx, Fin.ext_iff]
          omega
        have hcut' : ∀ i j : Fin 10,
            cut R (k + 1) i j = (cut R k i j || decide ((i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0))) := by
          intro i j
          by_cases hp : (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0)
          · have hRij : R i j = true := by
              rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩
              · rw [hi, hj]; exact hR0
              · rw [hi, hj, hsymm]; exact hR0
            have hi : idx i j = k := (hpair i j).mpr hp
            unfold cut
            rw [hRij, decide_eq_true hp, Bool.or_true, Bool.true_and]
            exact decide_eq_true (by omega)
          · have hi : idx i j ≠ k := fun h => hp ((hpair i j).mp h)
            have hlt : (idx i j < k + 1) ↔ (idx i j < k) := by omega
            unfold cut
            rw [decide_eq_false hp, Bool.or_false, decide_eq_decide.mpr hlt]
        have hCk : C (cut R (k + 1)) := hcut R (k + 1) hC
        have hσ' : ∀ i j : Fin 10, cut R (k + 1) (σ i) (σ j) =
            gadj (addE (code c) (σ.symm i0) (σ.symm j0)) i j := by
          intro i j
          rw [hcut', hσ, gadj_addE_lt _ _ _ _ _ (σ.symm i0).isLt (σ.symm j0).isLt j.isLt]
          congr 1
          rw [decide_eq_decide]
          simp only [← Equiv.eq_symm_apply, Fin.ext_iff]
        have hg1 : gadj (code c) (σ.symm i0) (σ.symm j0) = false := by
          rw [← hσ]
          simp [cut, hk]
        have hg2 : gadj (code c) (σ.symm j0) (σ.symm i0) = false := by
          rw [← hσ]
          have hk' : idx j0 i0 = k := (hpair j0 i0).mpr (Or.inr ⟨rfl, rfl⟩)
          simp [cut, hk']
        have hab : σ.symm i0 ≠ σ.symm j0 := fun h => hne (σ.symm.injective h)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact step_aux hperm hbad hstep (cut R (k + 1)) hCk σ c hc _ _ hlt hg1 hg2 hσ'
        · refine step_aux hperm hbad hstep (cut R (k + 1)) hCk σ c hc _ _ hgt hg2 hg1 (fun i j => ?_)
          rw [hσ', addE_comm]
      · -- the pair with the index `k` is not an edge of `R`
        refine ⟨σ, c, hc, fun i j => ?_⟩
        rw [← hσ]
        unfold cut
        cases hR : R (σ i) (σ j)
        · rfl
        · have hi : idx (σ i) (σ j) ≠ k := fun h => hex ⟨_, _, h, hR⟩
          have hlt : (idx (σ i) (σ j) < k + 1) ↔ (idx (σ i) (σ j) < k) := by omega
          rw [decide_eq_decide.mpr hlt]
  obtain ⟨σ, c, hc, hσ⟩ := key 100
  refine ⟨σ, c, hc, fun i j => ?_⟩
  rw [← hσ]
  unfold cut
  have hlt : idx (σ i) (σ j) < 100 := by
    unfold idx
    omega
  rw [decide_eq_true hlt, Bool.and_true]

/-! ## The witnesses -/

theorem ne_of_not_beq {x y : ℕ} (h : (!Nat.beq x y) = true) : x ≠ y := by
  intro hxy
  rw [hxy, Nat.beq_refl] at h
  exact Bool.false_ne_true h

theorem two_sound (g a e : ℕ) (h : two g a e = true) :
    gadj g a (dig e 0) = true ∧ gadj g a (dig e 1) = true ∧ dig e 0 ≠ dig e 1 := by
  unfold two at h
  simp only [Bool.and_eq_true, nadj_eq] at h
  exact ⟨h.1.1, h.1.2, ne_of_not_beq h.2⟩

theorem three_sound (g a e : ℕ) (h : three g a e = true) :
    gadj g a (dig e 0) = true ∧ gadj g a (dig e 1) = true ∧ gadj g a (dig e 2) = true ∧
      dig e 0 ≠ dig e 1 ∧ dig e 0 ≠ dig e 2 ∧ dig e 1 ≠ dig e 2 := by
  unfold three at h
  simp only [Bool.and_eq_true, nadj_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, ne_of_not_beq h.1.1.2, ne_of_not_beq h.1.2, ne_of_not_beq h.2⟩

theorem tri_sound (g a b e : ℕ) (h : tri g a b e = true) :
    gadj g a (dig e 0) = true ∧ gadj g (dig e 0) b = true := by
  unfold tri at h
  simp only [Bool.and_eq_true, nadj_eq] at h
  exact h

theorem quad_sound (g a b e : ℕ) (h : quad g a b e = true) :
    gadj g a (dig e 0) = true ∧ gadj g (dig e 0) (dig e 1) = true ∧ gadj g (dig e 1) b = true := by
  unfold quad at h
  simp only [Bool.and_eq_true, nadj_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The first class: at most two neighbours, no triangle -/

/-- Every label has at most two neighbours, and there is no triangle. -/
def Deep (R : Fin 10 → Fin 10 → Bool) : Prop :=
  (∀ i a b c, R i a = true → R i b = true → R i c = true → a = b ∨ a = c ∨ b = c) ∧
    ∀ i j k, R i j = true → R j k = true → R i k = true → False

theorem deep_cut (R : Fin 10 → Fin 10 → Bool) (k : ℕ) (h : Deep R) : Deep (cut R k) :=
  ⟨fun i a b c ha hb hc => h.1 i a b c (cut_le R k _ _ ha) (cut_le R k _ _ hb) (cut_le R k _ _ hc),
    fun i j l h1 h2 h3 => h.2 i j l (cut_le R k _ _ h1) (cut_le R k _ _ h2) (cut_le R k _ _ h3)⟩

theorem deep_perm (R : Fin 10 → Fin 10 → Bool) (σ : Equiv.Perm (Fin 10)) (h : Deep R) :
    Deep (fun i j => R (σ i) (σ j)) :=
  ⟨fun i a b c ha hb hc => by
      rcases h.1 (σ i) (σ a) (σ b) (σ c) ha hb hc with h' | h' | h'
      · exact Or.inl (σ.injective h')
      · exact Or.inr (Or.inl (σ.injective h'))
      · exact Or.inr (Or.inr (σ.injective h')),
    fun i j k h1 h2 h3 => h.2 (σ i) (σ j) (σ k) h1 h2 h3⟩

/-- A witness of `badDeep` shows that the larger graph is not in the class. -/
theorem badDeep_sound (g a b e : ℕ) (ha : a < 10) (hb : b < 10) (h1 : gadj g a b = false)
    (h2 : gadj g b a = false) (h : badDeep g a b e = true) :
    ¬ Deep (fun i j : Fin 10 => gadj (addE g a b) i j) := by
  rintro ⟨hdeg, htri⟩
  have hab : gadj (addE g a b) a b = true := gadj_addE_left g a b
  have hba : gadj (addE g a b) b a = true := gadj_addE_right g a b
  have hold : ∀ i j, gadj g i j = true → gadj (addE g a b) i j = true :=
    fun i j h => gadj_addE_of g a b i j h
  unfold badDeep at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩
  · obtain ⟨hx, hy, hxy⟩ := two_sound g a e h
    have h3 := hdeg ⟨a, ha⟩ ⟨b, hb⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨dig e 1, dig_lt e 1⟩ hab (hold _ _ hx) (hold _ _ hy)
    simp only [Fin.mk.injEq] at h3
    rcases h3 with h' | h' | h'
    · rw [← h', h1] at hx
      exact Bool.false_ne_true hx
    · rw [← h', h1] at hy
      exact Bool.false_ne_true hy
    · exact hxy h'
  · obtain ⟨hx, hy, hxy⟩ := two_sound g b e h
    have h3 := hdeg ⟨b, hb⟩ ⟨a, ha⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨dig e 1, dig_lt e 1⟩ hba (hold _ _ hx) (hold _ _ hy)
    simp only [Fin.mk.injEq] at h3
    rcases h3 with h' | h' | h'
    · rw [← h', h2] at hx
      exact Bool.false_ne_true hx
    · rw [← h', h2] at hy
      exact Bool.false_ne_true hy
    · exact hxy h'
  · obtain ⟨hx, hy⟩ := tri_sound g a b e h
    exact htri ⟨a, ha⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨b, hb⟩ (hold _ _ hx) (hold _ _ hy) hab

/-! ## The second class: at most three neighbours, no triangle, no cycle with four points -/

/-- Every label has at most three neighbours, and there is no triangle and no cycle with four points. -/
def Girth (R : Fin 10 → Fin 10 → Bool) : Prop :=
  (∀ i a b c d, R i a = true → R i b = true → R i c = true → R i d = true →
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ∧
  (∀ i j k, R i j = true → R j k = true → R i k = true → False) ∧
    ∀ i j k l, R i j = true → R j k = true → R k l = true → R l i = true → i = k ∨ j = l

theorem girth_cut (R : Fin 10 → Fin 10 → Bool) (k : ℕ) (h : Girth R) : Girth (cut R k) :=
  ⟨fun i a b c d ha hb hc hd =>
      h.1 i a b c d (cut_le R k _ _ ha) (cut_le R k _ _ hb) (cut_le R k _ _ hc) (cut_le R k _ _ hd),
    fun i j l h1 h2 h3 => h.2.1 i j l (cut_le R k _ _ h1) (cut_le R k _ _ h2) (cut_le R k _ _ h3),
    fun i j l m h1 h2 h3 h4 =>
      h.2.2 i j l m (cut_le R k _ _ h1) (cut_le R k _ _ h2) (cut_le R k _ _ h3) (cut_le R k _ _ h4)⟩

theorem girth_perm (R : Fin 10 → Fin 10 → Bool) (σ : Equiv.Perm (Fin 10)) (h : Girth R) :
    Girth (fun i j => R (σ i) (σ j)) :=
  ⟨fun i a b c d ha hb hc hd => by
      rcases h.1 (σ i) (σ a) (σ b) (σ c) (σ d) ha hb hc hd with h' | h' | h' | h' | h' | h'
      · exact Or.inl (σ.injective h')
      · exact Or.inr (Or.inl (σ.injective h'))
      · exact Or.inr (Or.inr (Or.inl (σ.injective h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (σ.injective h'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (σ.injective h')))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (σ.injective h'))))),
    fun i j k h1 h2 h3 => h.2.1 (σ i) (σ j) (σ k) h1 h2 h3,
    fun i j k l h1 h2 h3 h4 => by
      rcases h.2.2 (σ i) (σ j) (σ k) (σ l) h1 h2 h3 h4 with h' | h'
      · exact Or.inl (σ.injective h')
      · exact Or.inr (σ.injective h')⟩

/-- A witness of `badGirth` shows that the larger graph is not in the class. -/
theorem badGirth_sound (g a b e : ℕ) (ha : a < 10) (hb : b < 10) (h1 : gadj g a b = false)
    (h2 : gadj g b a = false) (h : badGirth g a b e = true) :
    ¬ Girth (fun i j : Fin 10 => gadj (addE g a b) i j) := by
  rintro ⟨hdeg, htri, hquad⟩
  have hab : gadj (addE g a b) a b = true := gadj_addE_left g a b
  have hba : gadj (addE g a b) b a = true := gadj_addE_right g a b
  have hold : ∀ i j, gadj g i j = true → gadj (addE g a b) i j = true :=
    fun i j h => gadj_addE_of g a b i j h
  unfold badGirth at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩
  · obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := three_sound g a e h
    have h3 := hdeg ⟨a, ha⟩ ⟨b, hb⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨dig e 1, dig_lt e 1⟩ ⟨dig e 2, dig_lt e 2⟩ hab
      (hold _ _ hx) (hold _ _ hy) (hold _ _ hz)
    simp only [Fin.mk.injEq] at h3
    rcases h3 with h' | h' | h' | h' | h' | h'
    · rw [← h', h1] at hx
      exact Bool.false_ne_true hx
    · rw [← h', h1] at hy
      exact Bool.false_ne_true hy
    · rw [← h', h1] at hz
      exact Bool.false_ne_true hz
    · exact hxy h'
    · exact hxz h'
    · exact hyz h'
  · obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := three_sound g b e h
    have h3 := hdeg ⟨b, hb⟩ ⟨a, ha⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨dig e 1, dig_lt e 1⟩ ⟨dig e 2, dig_lt e 2⟩ hba
      (hold _ _ hx) (hold _ _ hy) (hold _ _ hz)
    simp only [Fin.mk.injEq] at h3
    rcases h3 with h' | h' | h' | h' | h' | h'
    · rw [← h', h2] at hx
      exact Bool.false_ne_true hx
    · rw [← h', h2] at hy
      exact Bool.false_ne_true hy
    · rw [← h', h2] at hz
      exact Bool.false_ne_true hz
    · exact hxy h'
    · exact hxz h'
    · exact hyz h'
  · obtain ⟨hx, hy⟩ := tri_sound g a b e h
    exact htri ⟨a, ha⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨b, hb⟩ (hold _ _ hx) (hold _ _ hy) hab
  · obtain ⟨hx, hxy, hy⟩ := quad_sound g a b e h
    have h3 := hquad ⟨a, ha⟩ ⟨dig e 0, dig_lt e 0⟩ ⟨dig e 1, dig_lt e 1⟩ ⟨b, hb⟩ (hold _ _ hx) (hold _ _ hxy)
      (hold _ _ hy) hba
    simp only [Fin.mk.injEq] at h3
    rcases h3 with h' | h'
    · rw [← h', h1] at hy
      exact Bool.false_ne_true hy
    · rw [h', h1] at hx
      exact Bool.false_ne_true hx

/-! ## The number of the neighbours -/

theorem countTo_eq_card (f : ℕ → Bool) :
    ∀ n, countTo f n = (Finset.univ.filter (fun k : Fin n => f k = true)).card
  | 0 => by simp [countTo]
  | n + 1 => by
    have e : countTo f (n + 1) = (if f n = true then 1 else 0) + countTo f n := by
      show Nat.add (cond (f n) 1 0) (countTo f n) = _
      cases f n <;> rfl
    rw [e, countTo_eq_card f n, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact Nat.add_comm _ _

theorem ndeg_eq_card (g i : ℕ) :
    ndeg g i = (Finset.univ.filter (fun k : Fin 10 => gadj g i k = true)).card := by
  unfold ndeg
  rw [countTo_eq_card]
  simp only [nadj_eq]

end Classify

/-! ## The two classifications -/

/-- A graph on ten labels in which every label has at most two neighbours and which has no triangle is, after a
relabelling, one of the 77 graphs `deepCode c`. -/
theorem deep_classify (R : Fin 10 → Fin 10 → Bool) (hsymm : ∀ i j, R i j = R j i) (hirr : ∀ i, R i i = false)
    (hdeg : ∀ i a b c, R i a = true → R i b = true → R i c = true → a = b ∨ a = c ∨ b = c)
    (htri : ∀ i j k, R i j = true → R j k = true → R i k = true → False) :
    ∃ σ : Equiv.Perm (Fin 10), ∃ c, c < 77 ∧ ∀ i j : Fin 10, R (σ i) (σ j) = gadj (deepCode c) i j :=
  Classify.classify_of_steps (C := Classify.Deep) (code := deepCode) (n := 77) (bad := Classify.badDeep)
    Classify.deep_cut Classify.deep_perm Classify.badDeep_sound (by decide) (by rfl) Classify.deepSteps_ok
    R hsymm hirr ⟨hdeg, htri⟩

/-- A graph on ten labels in which every label has exactly three neighbours, two neighbours have no common
neighbour and two different labels that are not neighbours have exactly one common neighbour is, after a
relabelling, the Petersen graph `petersenCode`. -/
theorem petersen_classify (R : Fin 10 → Fin 10 → Bool) (hsymm : ∀ i j, R i j = R j i) (hirr : ∀ i, R i i = false)
    (hreg : ∀ i, (Finset.univ.filter (fun k => R i k = true)).card = 3)
    (hadj : ∀ i j, R i j = true → ∀ k, ¬ (R i k = true ∧ R j k = true))
    (hnon : ∀ i j, i ≠ j → R i j = false →
      (Finset.univ.filter (fun k => R i k = true ∧ R j k = true)).card = 1) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, R (σ i) (σ j) = gadj petersenCode i j := by
  -- the graph is in the class `Girth`
  have hG : Classify.Girth R := by
    refine ⟨?_, ?_, ?_⟩
    · intro i a b c d ha hb hc hd
      by_contra hne
      simp only [not_or] at hne
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
      have hsub : ({a, b, c, d} : Finset (Fin 10)) ⊆ Finset.univ.filter (fun k => R i k = true) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨Finset.mem_univ _, ha⟩
        · exact ⟨Finset.mem_univ _, hb⟩
        · exact ⟨Finset.mem_univ _, hc⟩
        · exact ⟨Finset.mem_univ _, hd⟩
      have h1 : a ∉ ({b, c, d} : Finset (Fin 10)) := by simp [hab, hac, had]
      have h2 : b ∉ ({c, d} : Finset (Fin 10)) := by simp [hbc, hbd]
      have h3 : c ∉ ({d} : Finset (Fin 10)) := by simp [hcd]
      have e1 := Finset.card_insert_of_notMem h1
      have e2 := Finset.card_insert_of_notMem h2
      have e3 := Finset.card_insert_of_notMem h3
      have e4 : ({d} : Finset (Fin 10)).card = 1 := Finset.card_singleton d
      have hle := Finset.card_le_card hsub
      rw [hreg i] at hle
      omega
    · intro i j k hij hjk hik
      exact hadj i j hij k ⟨hik, hjk⟩
    · intro i j k l hij hjk hkl hli
      by_contra hne
      simp only [not_or] at hne
      obtain ⟨hik, hjl⟩ := hne
      have hRik : R i k = false := by
        cases h : R i k
        · rfl
        · exact absurd ⟨hij, by rw [hsymm]; exact hjk⟩ (hadj i k h j)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hnon i k hik hRik)
      have hj : j ∈ Finset.univ.filter (fun m => R i m = true ∧ R k m = true) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hij, by rw [hsymm]; exact hjk⟩
      have hl : l ∈ Finset.univ.filter (fun m => R i m = true ∧ R k m = true) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hsymm]; exact hli, hkl⟩
      rw [hx, Finset.mem_singleton] at hj hl
      exact hjl (hj.trans hl.symm)
  -- it is a relabelling of a graph of the list
  obtain ⟨σ, c, hc, hσ⟩ := Classify.classify_of_steps (C := Classify.Girth) (code := Classify.girthCode)
    (n := 461) (bad := Classify.badGirth) Classify.girth_cut Classify.girth_perm Classify.badGirth_sound
    (by decide) Classify.girthCode_zero Classify.girthSteps_ok R hsymm hirr hG
  -- every label of this graph has three neighbours, so it is the Petersen graph
  have hreg3 : Classify.reg3 (Classify.girthCode c) = true := by
    unfold Classify.reg3
    rw [Classify.allTo_iff]
    intro i hi
    show Nat.beq (Classify.ndeg (Classify.girthCode c) i) 3 = true
    rw [Nat.beq_eq, Classify.ndeg_eq_card]
    refine Eq.trans (Finset.card_equiv σ (fun k => ?_)) (hreg (σ ⟨i, hi⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hσ]
  have hpet : (!Classify.reg3 (Classify.girthCode c) || Nat.beq (Classify.girthCode c) petersenCode) = true :=
    (Classify.allTo_iff _ 461).mp Classify.girthReg_ok c hc
  rw [hreg3] at hpet
  have hcode : Classify.girthCode c = petersenCode := Nat.eq_of_beq_eq_true hpet
  exact ⟨σ, fun i j => by rw [hσ, hcode]⟩

/-- info: 'S3N10.deep_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deep_classify

/-- info: 'S3N10.petersen_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms petersen_classify

end S3N10
