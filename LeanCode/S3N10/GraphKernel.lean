module

public import S3N10.GraphCode

/-!
# The checker of the tables of the classifications of graphs on ten labels (`Init` only)

A graph on the labels `0, …, 9` is a natural number `g` (`S3N10.gadj`). This file contains the functions that the
kernel evaluates for the two classifications of `S3N10/Graphs.lean`. They use structural recursion and the
primitive operations of natural numbers. The time of the kernel is roughly proportional to the number of its
reduction steps; in our measurements a step of a loop takes about as long as fifteen operations on numbers.
Therefore the relabelling of a graph is computed with a few operations on the whole number (`relabel`) and not bit
by bit.

**The setting.** A *class* of graphs is closed under the removal of an edge and under relabelling. A *list* of the
class is a function `code` with a bound `n`: the graphs `code c` for `c < n` contain one graph of every
isomorphism class.

**The table of a graph** `g` of the list is a number `T` with a field of 48 bits for every pair `a < b` of labels
(`ent T a b`). If `{a, b}` is not an edge of `g`, the number `e` of the field must be one of the following; the
digit `10` of `e` in base ten says which one.

* A *witness* that the graph `g` with the additional edge `{a, b}` is not in the class (`badDeep`, `badGirth`).
  The digits `0, 1, 2` of `e` are labels that show this: two (three) neighbours of `a` (digit `10` is `1`) or of
  `b` (`2`), a common neighbour of `a` and `b` (`3`), or a path with three edges from `a` to `b` (`4`).
* An *isomorphism* of a graph of the list and the graph `g` with the additional edge (`entryOK`): the digits
  `0, …, 9` of `e` are a permutation `p` of the labels (`permOK`), `e / 10 ^ 11` is an index `c < n`, and the
  graph `code c` is the larger graph relabelled by `p`: `{i, j}` is an edge of `code c` exactly if `{p i, p j}`
  is an edge of the larger graph.

`stepOK` is the check of the table of one graph, `listOK` the check of a list of `k` tables for the graphs with
the indices `lo, …, lo + k - 1`. `StepsTo code n bad m` states that every graph with an index below `m` has a
correct table.

**The two classes.** *Deep*: every label has at most two neighbours, and there is no triangle. *Girth*: every
label has at most three neighbours, and there is no triangle and no cycle with four points. `regOK` checks that a
given graph is the only graph of a list in which every label has exactly three neighbours.
-/

@[expose] public section

namespace S3N10.Classify

/-! ## Loops -/

/-- `f 0 && ⋯ && f (n - 1)` -/
def allTo (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allTo f n

/-- The number of the `k < n` with `f k`. -/
def countTo (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (cond (f n) 1 0) (countTo f n)

/-- `f 0 ||| ⋯ ||| f 9` -/
def or10 (f : Nat → Nat) : Nat :=
  Nat.lor (f 0) (Nat.lor (f 1) (Nat.lor (f 2) (Nat.lor (f 3) (Nat.lor (f 4) (Nat.lor (f 5) (Nat.lor (f 6)
    (Nat.lor (f 7) (Nat.lor (f 8) (f 9)))))))))

/-! ## Graphs -/

/-- Bit `10 * i + j` of the number `g`. -/
def gbit (g i j : Nat) : Nat := Nat.land 1 (Nat.shiftRight g (Nat.add (Nat.mul 10 i) j))

/-- The pair `(i, j)` is an edge of the graph `g`: the same as `gadj g i j`, with primitive operations. -/
def nadj (g i j : Nat) : Bool := Nat.beq (gbit g i j) 1

/-- The number of the neighbours of the label `i`. -/
def ndeg (g i : Nat) : Nat := countTo (fun k => nadj g i k) 10

/-- The graph `g` with the additional edge `{a, b}`. -/
def addE (g a b : Nat) : Nat :=
  Nat.lor g (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 10 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 10 b) a)))

/-! ## Relabelling -/

/-- The digit `i` of the number `e` in base ten. -/
def dig (e i : Nat) : Nat := Nat.mod (Nat.div e (Nat.pow 10 i)) 10

/-- The digits `0, …, 9` of `e` are a permutation of the labels: every label occurs. -/
def permOK (e : Nat) : Bool := Nat.beq (or10 (fun i => Nat.shiftLeft 1 (dig e i))) 1023

/-- The rows of the matrix `h`, permuted: the row `i` of the result is the row `p i` of `h`, where `p i` is the
digit `i` of `e`. -/
def rowPerm (h e : Nat) : Nat :=
  or10 (fun i => Nat.shiftLeft (Nat.land (Nat.shiftRight h (Nat.mul 10 (dig e i))) 1023) (Nat.mul 10 i))

/-- The bits `0, 10, …, 90`: the first column of a matrix. -/
def colMask : Nat := 0x40100401004010040100401

/-- The columns of the matrix `m`, permuted: the column `j` of the result is the column `p j` of `m`. -/
def colPerm (m e : Nat) : Nat :=
  or10 (fun j => Nat.shiftLeft (Nat.land (Nat.shiftRight m (dig e j)) colMask) j)

/-- The graph `h`, relabelled: `(i, j)` is an edge of the result exactly if `(p i, p j)` is an edge of `h`. -/
def relabel (h e : Nat) : Nat := colPerm (rowPerm h e) e

/-! ## Tables -/

/-- The field of the pair `a < b` in the table `T`. -/
def ent (T a b : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.mul 48 (Nat.add (Nat.div (Nat.mul b (Nat.sub b 1)) 2) a))) 0xffffffffffff

/-- The entry `e` describes an isomorphism of a graph of the list and the graph `g` with the additional edge
`{a, b}`. -/
def entryOK (code : Nat → Nat) (n g a b e : Nat) : Bool :=
  Nat.blt (Nat.div e 100000000000) n && permOK e &&
    Nat.beq (relabel (addE g a b) e) (code (Nat.div e 100000000000))

/-- The digits `0` and `1` of `e` are two different neighbours of the label `a`. -/
def two (g a e : Nat) : Bool :=
  nadj g a (dig e 0) && nadj g a (dig e 1) && !Nat.beq (dig e 0) (dig e 1)

/-- The digits `0`, `1`, `2` of `e` are three different neighbours of the label `a`. -/
def three (g a e : Nat) : Bool :=
  nadj g a (dig e 0) && nadj g a (dig e 1) && nadj g a (dig e 2) &&
    !Nat.beq (dig e 0) (dig e 1) && !Nat.beq (dig e 0) (dig e 2) && !Nat.beq (dig e 1) (dig e 2)

/-- The digit `0` of `e` is a common neighbour of `a` and `b`. -/
def tri (g a b e : Nat) : Bool := nadj g a (dig e 0) && nadj g (dig e 0) b

/-- The digits `0` and `1` of `e` are labels `x`, `y` with the edges `{a, x}`, `{x, y}`, `{y, b}`. -/
def quad (g a b e : Nat) : Bool := nadj g a (dig e 0) && nadj g (dig e 0) (dig e 1) && nadj g (dig e 1) b

/-- A witness: with the additional edge `{a, b}`, a label of the graph `g` has three neighbours or there is a
triangle (if `{a, b}` is not an edge of `g`). -/
def badDeep (g a b e : Nat) : Bool :=
  (Nat.beq (dig e 10) 1 && two g a e) || (Nat.beq (dig e 10) 2 && two g b e) ||
    (Nat.beq (dig e 10) 3 && tri g a b e)

/-- A witness: with the additional edge `{a, b}`, a label of the graph `g` has four neighbours or there is a
triangle or a cycle with four points (if `{a, b}` is not an edge of `g`). -/
def badGirth (g a b e : Nat) : Bool :=
  (Nat.beq (dig e 10) 1 && three g a e) || (Nat.beq (dig e 10) 2 && three g b e) ||
    (Nat.beq (dig e 10) 3 && tri g a b e) || (Nat.beq (dig e 10) 4 && quad g a b e)

/-- The check of the table `T` of the graph `g`: for every pair `a < b` that is not an edge, the entry is an
isomorphism if its digit `10` is `0`, and a witness otherwise. -/
def stepOK (code : Nat → Nat) (n : Nat) (bad : Nat → Nat → Nat → Nat → Bool) (g T : Nat) : Bool :=
  allTo (fun b => allTo (fun a =>
    nadj g a b || cond (Nat.beq (dig (ent T a b) 10) 0)
      (entryOK code n g a b (ent T a b)) (bad g a b (ent T a b))) b) 10

/-- The first entry of a list of numbers, or `0`. -/
def hd : List Nat → Nat
  | [] => 0
  | x :: _ => x

/-- A list without its first entry. -/
def tl : List Nat → List Nat
  | [] => []
  | _ :: xs => xs

/-- The check of the first `k` tables of the list `L`, for the graphs with the indices `lo, …, lo + k - 1`.

The table is passed to `stepOK` as the term `hd L`, and the rest of the list as `tl L`; the list is not taken
apart by a pattern. With a pattern the numerals of the tables become parts of the terms that the kernel reduces,
and the check took 2.5 times as long in our measurements. The kernel keeps the results of its reductions in a
hash table of terms, and terms that only differ in large numerals with the same lowest 64 bits are apparently
found slowly there; the lowest field of most tables is zero, because `{0, 1}` is an edge of most graphs. -/
def listOK (code : Nat → Nat) (n : Nat) (bad : Nat → Nat → Nat → Nat → Bool) : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, L, lo => stepOK code n bad (code lo) (hd L) && listOK code n bad k (tl L) (Nat.succ lo)

/-- The field `c` of a number with fields of 100 bits. -/
def unpack (P c : Nat) : Nat :=
  Nat.land (Nat.shiftRight P (Nat.mul 100 c)) 0xfffffffffffffffffffffffff

/-- Every label of the graph `g` has exactly three neighbours. -/
def reg3 (g : Nat) : Bool := allTo (fun i => Nat.beq (ndeg g i) 3) 10

/-- The graph `pet` is the only graph of the list in which every label has exactly three neighbours. -/
def regOK (code : Nat → Nat) (pet n : Nat) : Bool :=
  allTo (fun c => !reg3 (code c) || Nat.beq (code c) pet) n

/-! ## The loops as statements -/

theorem allTo_iff (f : Nat → Bool) : ∀ n, allTo f n = true ↔ ∀ k, k < n → f k = true
  | 0 => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | n + 1 => by
    have ih := allTo_iff f n
    have e : allTo f (n + 1) = (f n && allTo f n) := rfl
    rw [e, Bool.and_eq_true, ih]
    constructor
    · intro h k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact h.2 k hlt
      · rw [heq]; exact h.1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- Every graph of the list with an index below `m` has a correct table. -/
def StepsTo (code : Nat → Nat) (n : Nat) (bad : Nat → Nat → Nat → Nat → Bool) (m : Nat) : Prop :=
  ∀ c, c < m → ∃ T, stepOK code n bad (code c) T = true

theorem stepsTo_zero (code : Nat → Nat) (n : Nat) (bad : Nat → Nat → Nat → Nat → Bool) :
    StepsTo code n bad 0 :=
  fun c hc => absurd hc (Nat.not_lt_zero c)

/-- The check of the tables of the next `k` graphs. -/
theorem stepsTo_list (code : Nat → Nat) (n : Nat) (bad : Nat → Nat → Nat → Nat → Bool) :
    ∀ (k : Nat) (L : List Nat) (m : Nat), StepsTo code n bad m → listOK code n bad k L m = true →
      StepsTo code n bad (m + k)
  | 0, _, _, h1, _ => h1
  | k + 1, L, m, h1, h2 => by
    have e : listOK code n bad (k + 1) L m =
        (stepOK code n bad (code m) (hd L) && listOK code n bad k (tl L) (Nat.succ m)) := rfl
    rw [e, Bool.and_eq_true] at h2
    have h3 : StepsTo code n bad (Nat.succ m) := by
      intro c hc
      by_cases hcm : c < m
      · exact h1 c hcm
      · have hcm' : c = m := by omega
        rw [hcm']
        exact ⟨_, h2.1⟩
    have h4 := stepsTo_list code n bad k (tl L) (Nat.succ m) h3 h2.2
    have e2 : m + (k + 1) = Nat.succ m + k := by omega
    rw [e2]
    exact h4

end S3N10.Classify
