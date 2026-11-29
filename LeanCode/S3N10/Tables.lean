module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import S3N10.GraphCode

/-!
# The inner products of the two minimizers

* `gP i j`: the inner product of the points `i` and `j` of the Petersen configuration: `-2 / 3` if the two points
  are joined in the Petersen graph `petersenCode` of `S3N10/GraphCode.lean` (their two-element subsets are
  disjoint), `1 / 6` otherwise.
* `gQ i j`: the inner product of the points `i` and `j` of the two orthogonal pentagons, whose points are numbered
  along each pentagon: `cos 72° = (√5 - 1) / 4` for neighbours, `cos 144° = -(√5 + 1) / 4` for the other pairs of
  one pentagon, and `0` for two points of different pentagons.
* `gQc i j`: the same for the numbering along the two pentagrams, in which the pairs `(i, i + 1)` of one set have
  the inner product `cos 144°`. This is the numbering of the cell `Q` of the cover.
-/

@[expose] public section

namespace S3N10

/-- The inner products of the Petersen configuration. -/
def gP (i j : Fin 10) : ℚ :=
  if i = j then 1 else if gadj petersenCode i j then -2 / 3 else 1 / 6

/-- The inner products of the two orthogonal pentagons, numbered along the pentagons. -/
noncomputable def gQ (i j : Fin 10) : ℝ :=
  if Nat.blt i 5 = Nat.blt j 5 then
    (if (i.val + 10 - j.val) % 5 = 0 then 1
      else if (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4 then (√5 - 1) / 4
      else -(√5 + 1) / 4)
  else 0

/-- The inner products of the two orthogonal pentagons, numbered along the pentagrams. -/
noncomputable def gQc (i j : Fin 10) : ℝ :=
  if Nat.blt i 5 = Nat.blt j 5 then
    (if (i.val + 10 - j.val) % 5 = 0 then 1
      else if (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4 then -(√5 + 1) / 4
      else (√5 - 1) / 4)
  else 0

end S3N10
