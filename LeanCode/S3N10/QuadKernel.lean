module

public import CAP.PSD.Kernel

/-!
# Quadratic forms in the entries of a matrix of order ten: the data and the link to a test (`Init` only)

A *structured form* (`QForm`) is a quadratic form in the hundred entries of a matrix `Δ` of order ten,

  `∑ terms, c * trace (Δ * M * Δ * N) + ∑ a b, dg a b * Δ a b ^ 2 + anti * ∑ a b, (Δ a b - Δ b a) ^ 2`,

with integers `c`, `dg a b`, `anti` and integer matrices `M`, `N` of a table. `QForm.cf a b c d` is the
coefficient of `Δ a b * Δ c d`, and `QForm.G I J`, for `I = 10 a + b` and `J = 10 c + d`, is the entry of the
symmetric matrix `G` of order hundred with `2 * form = vᵀ G v`.

`linkOk`: the data `rows` of the checker of positive definiteness `CAP.PSD.check` hold this matrix `G`. With an
accepted check of `CAP.PSD.check` the form is positive (`S3N10.qform_nonneg`).
-/

@[expose] public section

namespace S3N10

open CAP

/-- A quadratic form in the entries of a matrix of order ten. -/
structure QForm where
  /-- the integer matrices: `tab m a b` is the entry `(a, b)` of the matrix `m` -/
  tab : Nat → Nat → Nat → Int
  /-- the terms `(c, m, n)`: `c * trace (Δ * tab m * Δ * tab n)` -/
  terms : List (Int × Nat × Nat)
  /-- the coefficient of `Δ a b ^ 2` -/
  dg : Nat → Nat → Int
  /-- the coefficient of `(Δ a b - Δ b a) ^ 2` -/
  anti : Int

/-- The coefficient of `Δ a b * Δ c d` in the terms of a list. -/
def QForm.tsum (F : QForm) (a b c d : Nat) : List (Int × Nat × Nat) → Int
  | [] => 0
  | t :: ts => t.1 * F.tab t.2.1 b c * F.tab t.2.2 d a + QForm.tsum F a b c d ts

/-- The coefficient of `Δ a b * Δ c d`. -/
def QForm.cf (F : QForm) (a b c d : Nat) : Int :=
  F.tsum a b c d F.terms + (if a = c ∧ b = d then F.dg a b + 2 * F.anti else 0)
    - (if a = d ∧ b = c then 2 * F.anti else 0)

/-- The entry `(I, J)` of the symmetric matrix of the form, for `I = 10 * a + b` and `J = 10 * c + d`. -/
def QForm.G (F : QForm) (I J : Nat) : Int :=
  F.cf (I / 10) (I % 10) (J / 10) (J % 10) + F.cf (J / 10) (J % 10) (I / 10) (I % 10)

/-- The entry `(I, J)`, `I ≤ J`, of the data of `CAP.PSD.check`: the diagonal entries are halved. -/
def QForm.X (F : QForm) (I J : Nat) : Int :=
  if I = J then F.cf (I / 10) (I % 10) (I / 10) (I % 10) else F.G I J

/-- The slots `off, …, off + cnt - 1` hold the entries `X I I, …, X I (I + cnt - 1)`, plus `2 ^ (a - 1)`. -/
def linkRow (F : QForm) (w a rows I off : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 =>
    decide (Int.ofNat (slot w rows (off + cnt)) = F.X I (I + cnt) + Int.ofNat (Nat.shiftLeft 1 (a - 1))) &&
      linkRow F w a rows I off cnt

/-- The rows `I, …, I + k - 1` of the triangular array, which begin at the slot `off`. -/
def linkGo (F : QForm) (w a n rows : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, I, off => linkRow F w a rows I off (n - I) && linkGo F w a n rows k (I + 1) (off + (n - I))

/-- The data `rows` of `CAP.PSD.check` hold the matrix of the form. -/
def linkOk (F : QForm) (P : CAP.PSD.Params) (rows : Nat) : Bool := linkGo F P.w P.a P.n rows P.n 0 0

end S3N10
