module

public import S3N10.Typed

/-!
# The bound of a certificate for labelled configurations of ten points

`CellBound C L`: for ten unit vectors of `ℝ⁴` whose inner products lie in the intervals of the types that the
labels `L` give to their pairs,

  `tripZ C L / 2 ^ 40 ≤ 6 * ∑ i < j, (pot ⟪x i, x j⟫ - penalty)`.

The number `tripZ C L` is the sum of the constants of the patterns over the triples of distinct labels; the
kernel computes it. `cellBound_of` derives the statement from the general tests of the certificate, the tests of
the labels and the inequalities of the patterns (`S3N10.cell_bound`).
-/

@[expose] public section

namespace S3N10

open Finset

/-- The bound of a certificate for the labelled configurations of its cell. -/
def CellBound (C : Cert) (L : Lab) : Prop :=
  ∀ x : Fin 10 → E4, (∀ i, ‖x i‖ = 1) →
    (∀ i j : Fin 10, i ≠ j → InIv C (L.tyc i j) (inner ℝ (x i) (x j))) →
    (tripZ C L : ℝ) / 2 ^ 40 ≤ 6 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)))

theorem cellBound_of (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (hS : ∀ q, q < C.pats.length → SlackHolds C (C.pat q)) : CellBound C L := by
  intro x hx hI
  rw [← tripZ_eq C L]
  exact cell_bound C L hC hL hS x hx hI

/-- info: 'S3N10.cellBound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellBound_of

end S3N10
