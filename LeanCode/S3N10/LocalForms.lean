module

public import S3N10.GraphCode
public import S3N10.QuadKernel

/-!
# The quadratic forms of the local theorem (`Init` only)

The local theorem at a minimizer needs one inequality between quadratic forms in the inner products
(`S3N10.LData.Ok.star`). Multiplied by a common denominator it is the positivity of a structured form
(`S3N10.QForm`) with integer data:

* `formP`, for the Petersen configuration: `450000` times
  `(153 / 1250) |Δ 1|² - (81 / 250) tr (Δ P Δ Q) + 20 tr (Δ Q Δ Q) + (1 / 4) ∑ F2 Δ² - (27 / 2000) ∑ Δ²`,
  where `P = (2 / 5) G` is the projector onto the range of the Gram matrix `G` and `Q = 1 - P`;
* `formQ ξ`, for the two orthogonal pentagons, with the rational number `ξ / 1000` in the place of `√5`:
  `500000` times the corresponding form. The form with `√5` is a convex combination of `formQ 2236` and
  `formQ 2237`.

Both forms contain two penalties, for the diagonal entries and for the antisymmetric part of `Δ`, which vanish for
the symmetric matrices with zero diagonal of the local theorem.
-/

@[expose] public section

namespace S3N10

/-- The matrices of `formP`: `15 P`, `15 Q`, the matrix of ones, the unit matrix. -/
def tabP : Nat → Nat → Nat → Int
  | 0, a, b => if a = b then 6 else if gadj petersenCode a b then -4 else 1
  | 1, a, b => if a = b then 9 else if gadj petersenCode a b then 4 else -1
  | 2, _, _ => 1
  | _, a, b => if a = b then 1 else 0

/-- The coefficients of the squares of the entries in `formP`. -/
def dgP (a b : Nat) : Int :=
  if a = b then 10000000 else if gadj petersenCode a b then 18225 else 188325

/-- The quadratic form of the Petersen configuration. -/
def formP : QForm := ⟨tabP, [(55080, 3, 2), (-648, 0, 1), (40000, 1, 1)], dgP, 10000000⟩

/-- The matrices of `formQ`: `10 P₀`, `10 P₁`, `10 Q₀` for `P = P₀ + √5 P₁` and `Q = Q₀ - √5 P₁`, the matrix of
ones, the matrix of the signs of the two sets, the unit matrix. -/
def tabQ : Nat → Nat → Nat → Int
  | 0, a, b => if Nat.blt a 5 = Nat.blt b 5 then (if (a + 10 - b) % 5 = 0 then 4 else -1) else 0
  | 1, a, b =>
    if Nat.blt a 5 = Nat.blt b 5 then
      (if (a + 10 - b) % 5 = 0 then 0 else if (a + 10 - b) % 5 = 1 ∨ (a + 10 - b) % 5 = 4 then -1 else 1)
    else 0
  | 2, a, b => if Nat.blt a 5 = Nat.blt b 5 then (if (a + 10 - b) % 5 = 0 then 6 else 1) else 0
  | 3, _, _ => 1
  | 4, a, b => if Nat.blt a 5 = Nat.blt b 5 then 1 else -1
  | _, a, b => if a = b then 1 else 0

/-- The coefficients of the squares of the entries in `formQ ξ`: `187500 - 80 ξ` and `187500 + 80 ξ` for the two
kinds of pairs of one set, `112500` for two points of different sets. -/
def dgQ (ξ : Int) (a b : Nat) : Int :=
  if a = b then 10000000 else 112500 - 75000 * tabQ 0 a b + 80 * ξ * tabQ 1 a b

/-- The quadratic form of the two orthogonal pentagons, with `ξ / 1000` in the place of `√5`. -/
def formQ (ξ : Int) : QForm :=
  ⟨tabQ, [(65000, 5, 3), (15000, 5, 4), (-2000, 0, 2), (-2 * ξ, 1, 2), (2 * ξ, 0, 1), (10000, 1, 1), (10000, 2, 2),
    (-10 * ξ, 2, 1), (-10 * ξ, 1, 2), (50000, 1, 1)], dgQ ξ, 10000000⟩

end S3N10
