# The minimal harmonic energy of 10 points on S³

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution to the minimization problem of the harmonic energy of
$N=10$ points on the sphere $S^3$. The main theorem says that the harmonic energy has exactly two
minimizers, up to orthogonal transformations and relabelling of the points: the Petersen
configuration, and two regular pentagons on two orthogonal great circles. The minimal energy is
$\frac{45}{2}$.

![The Petersen configuration of 10 points on the three-sphere in a stereographic projection: an octahedron around a tetrahedron, joined by the arcs between nearest neighbours, which rotates about an axis.](Visualization/petersen-configuration.svg)

![The two orthogonal pentagons of 10 points on the three-sphere in a stereographic projection: two linked circles with five points each, which rotate about their axis.](Visualization/two-orthogonal-pentagons.svg)

## Preliminaries

The *harmonic energy* of a configuration $Y=(y_1,\ldots,y_{10})$ of ten distinct points on the unit
sphere $S^3\subset\mathbb{R}^4$ is

```math
E(Y)=\sum_{1\le i\lt j\le 10}\frac{1}{\lVert y_i-y_j\rVert^{2}}.
```

It is the electrostatic energy of unit charges at the points of $Y$: the potential of a point
charge in $\mathbb{R}^4$ is proportional to $1/r^2$.

In what follows, $P$ and $Q$ are the following two configurations.

**The Petersen configuration $P$.** Let $v_0,\ldots,v_4$ be the vertices of a regular simplex in
$\mathbb{R}^4$ with centre $0$. The configuration $P$ consists of the ten points

```math
\frac{v_i+v_j}{\lVert v_i+v_j\rVert},\qquad 0\le i\lt j\le 4,
```

one point in the direction of the midpoint of every edge of the simplex. Two points of $P$ have
the inner product $-\frac23$ if their edges have no common vertex, and $\frac16$ otherwise. The
15 pairs with the inner product $-\frac23$ are the edges of the Petersen graph.

**Two orthogonal pentagons $Q$.** The configuration $Q$ consists of the ten points

```math
\Bigl(\cos\tfrac{2\pi k}{5},\ \sin\tfrac{2\pi k}{5},\ 0,\ 0\Bigr)\quad\text{and}\quad
\Bigl(0,\ 0,\ \cos\tfrac{2\pi k}{5},\ \sin\tfrac{2\pi k}{5}\Bigr),\qquad k=0,\ldots,4:
```

a regular pentagon on a great circle, and a regular pentagon on the great circle of the
orthogonal plane.

## Formalized theorem

**Theorem.** The configurations $P$ and $Q$ from above have the following properties:

1. $P$ and $Q$ consist of 10 distinct points of $S^3$ and have the same energy, and $P$ does not
   arise from $Q$ by an orthogonal transformation and a relabelling of the points.
2. Every configuration $Y$ of 10 distinct points on $S^3$ satisfies $E(Y)\ge E(P)$, with equality
   if and only if $Y$ arises from $P$ or from $Q$ by an orthogonal transformation and a relabelling
   of the points.
3. The minimal energy is $E(P)=E(Q)=\frac{45}{2}$.

`harmonic_energy_10_points_S3` is the Lean formulation of this theorem. The following declaration
is from [Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and
imports only Mathlib.

```lean
theorem harmonic_energy_10_points_S3 :
    AreTheMinimizers P Q ∧ E P = 45 / 2
```

<table><tr><td>

**Dependencies:** The proof of `harmonic_energy_10_points_S3` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/S3N10/Statement.lean](LeanCode/S3N10/Statement.lean): the theorem in the coordinates of
  the proof, `S3N10.Harmonic10`.
- [Certificates/CellS0/Bound.lean](Certificates/CellS0/Bound.lean) and the modules `Bound` of the
  81 other cells: the statements that the proof takes from the certificates of the cells,
  `N10Cert.S0.excl`, …, `N10Cert.Q.core`.
- [Certificates/Local/Bound.lean](Certificates/Local/Bound.lean): the positivity of the three
  quadratic forms of the local theorem, `N10Cert.nonnegP`, `nonnegQlo`, `nonnegQhi`.
- [Certificates/Theorem/Harmonic10.lean](Certificates/Theorem/Harmonic10.lean): the theorem
  `N10Cert.harmonic10 : S3N10.Harmonic10`.
- [LeanCode/S3N10/Equality.lean](LeanCode/S3N10/Equality.lean): the analytic part,
  `S3N10.harmonic10_of`.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 2,006 Lean modules with exact data, the kernel checks and the statements that follow from them. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the analytic arguments. |
| [LeanCode](LeanCode) | The Lean code of the verification: statement, checkers, soundness theorems, analytic part. |
| [Visualization](Visualization) | The two animations above, SVG files of 92 kB and 70 kB, and the program that writes them. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, run

```sh
lake exe cache get
lake build
```

`Showcase.lean` produces one expected `sorry` warning. A complete build compiles the 2,072 modules
of this repository on top of Mathlib. It takes about 48 minutes of CPU time, the largest module
needs 7 GB of memory, and the `.lake` directory needs about 8 GB of disk space.
