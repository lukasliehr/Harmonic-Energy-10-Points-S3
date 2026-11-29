module

/-!
# Graphs on ten labels as numbers (`Init` only)

A graph on the labels `0, …, 9` is a natural number `g`: the pair `(i, j)` is an edge if bit `10 * i + j` of `g`
is set (`gadj`). The numbers that occur have both bits `10 * i + j` and `10 * j + i` for every edge.

`ivE g`, `ivK`, `ivX`: the intervals, in units of `1 / 100`, of the cells of the cover that are given by a graph
of *deep* pairs. A pair of points with an inner product of at most `-39 / 50` is deep.
-/

@[expose] public section

namespace S3N10

/-- The pair `(i, j)` is an edge of the graph with the number `g`. -/
def gadj (g i j : Nat) : Bool := Nat.testBit g (10 * i + j)

/-- `f 0 || ⋯ || f (n - 1)` -/
def anyTo (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => f n || anyTo f n

/-- The labels `i` and `j` have a common neighbour in the graph `g`. -/
def gcommon (g i j : Nat) : Bool := anyTo (fun k => gadj g i k && gadj g k j) 10

/-- The intervals of the cell of the graph `g`: `[-43 / 50, -39 / 50]` for an edge (a deep pair),
`[21 / 100, 57 / 100]` for two points with a common neighbour, and `[-39 / 50, 57 / 100]` for all other pairs. -/
def ivE (g i j : Nat) : Int × Int :=
  if gadj g i j then (-86, -78) else if gcommon g i j then (21, 57) else (-78, 57)

/-- The graph with the edges `01`, `02`, `03`. -/
def codeK : Nat := 0x4010040e

/-- The intervals of the cell of a point with three deep neighbours: as for the graph `codeK`, but
`[-43 / 50, 57 / 100]` for the pairs that are not deep and have no common neighbour. -/
def ivK (i j : Nat) : Int × Int :=
  if gadj codeK i j then (-86, -78) else if gcommon codeK i j then (21, 57) else (-86, 57)

/-- Two cycles with five points: `0 1 2 3 4` and `5 6 7 8 9`. -/
def codeC5C5 : Nat := 0x48280500a0900090500a01412

/-- The intervals of the cell `X`: as for the two cycles, but `[-39 / 50, -17 / 50]` for the pair `(0, 5)`. -/
def ivX (i j : Nat) : Int × Int :=
  if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) then (-78, -34) else ivE codeC5C5 i j

/-- The intervals of the cell `P`: `[-39 / 50, 57 / 100]` for all pairs. -/
def ivP (_ _ : Nat) : Int × Int := (-78, 57)

/-- The intervals of the cell `Q`: `[-1, 57 / 100]` for two points of the same set of five points, and
`[-17 / 50, 57 / 100]` for two points of different sets. -/
def ivQ (i j : Nat) : Int × Int :=
  if Nat.blt i 5 = Nat.blt j 5 then (-100, 57) else (-34, 57)

/-- The intervals of a slab, a cell in which the pair `(0, 1)` has the smallest inner product: `p` for this
pair, `r` for a pair with one of its points, `o` for the other pairs. -/
def ivS (p r o : Int × Int) (i j : Nat) : Int × Int :=
  if Nat.blt i 2 && Nat.blt j 2 then p else if Nat.blt i 2 || Nat.blt j 2 then r else o

/-- The Petersen graph on the two-element subsets `01, 02, 03, 04, 12, 13, 14, 23, 24, 34` of a set of five
elements: two subsets are joined if they are disjoint. -/
def petersenCode : Nat := 0x4c251248642a0c2c15098380

end S3N10
