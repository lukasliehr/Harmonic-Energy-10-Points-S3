# Certificates

The computational part of the proof consists of four statements, (C1) to (C4); they are stated in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), Section 2.
The statements (C2), (C3) and (C4) are established by certificates: exact data on which the Lean
kernel evaluates a checker. The checkers and the theorems that derive a mathematical statement from
an accepted check are in [LeanCode](../LeanCode). This folder holds the data: 2,006 Lean modules
with 154 MB of source.

| Folders | Cells | Classes of points | Patterns | Nodes of the trees | Modules | Bound $-\,45/2$ | Main theorems |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| [CellS0](CellS0), [CellS1](CellS1), [CellS2](CellS2) | the three slabs: the smallest inner product is at most $-43/50$ | 2, 8 | 9 | 8,761 | 40 | $2.9\cdot10^{-4}$ to $1.2\cdot10^{-2}$ | `N10Cert.S0.excl`, `S1.excl`, `S2.excl` |
| [CellK13](CellK13) | K: a point with three deep neighbours | 1, 3, 6 | 7 | 1,921 | 9 | $6.4\cdot10^{-2}$ | `N10Cert.K13.excl` |
| `CellE…`, 75 folders | one cell for each graph of deep pairs, except the graph without edges and the two cycles with five points | 1 to 6 classes | 1,592 | 557,620 | 1,893 | $4.5\cdot10^{-4}$ to $1.29$ | `N10Cert.EP2.excl`, …, `N10Cert.EC6C4.excl` |
| [CellX](CellX) | X: two cycles of deep pairs with five points each, and a pair of points of different cycles with an inner product of at most $-17/50$ | 2, 4, 4 | 24 | 6,398 | 26 | $2.0\cdot10^{-3}$ | `N10Cert.X.excl` |
| [CellP](CellP) | P: no deep pair; with a penalty | 10 | 1 | 4,355 | 23 | $-1.2\cdot10^{-7}$ | `N10Cert.P.core` |
| [CellQ](CellQ) | Q: two sets of five points, with inner products of at least $-17/50$ between the sets; with a penalty | 10 | 2 | 6,920 | 10 | $-1.2\cdot10^{-7}$ | `N10Cert.Q.core` |
| [Local](Local) | the three quadratic forms of the local theorem, statement (C4) | | | | 4 | | `N10Cert.nonnegP`, `nonnegQlo`, `nonnegQhi` |
| [Theorem](Theorem) | the statements (C2) to (C4), and the theorem in coordinates | | | | 1 | | `N10Cert.harmonic10` |

A pair of points with an inner product of at most $-39/50$ is *deep*. In a configuration with an
energy of at most $45/2$ all inner products are below $57/100$ (statement (C1)). If no inner
product is below $-43/50$ and no point has three deep neighbours, the deep pairs form a graph in
which every point has at most two neighbours and which has no triangle; up to a relabelling it is
one of 77 graphs, whose components are paths and cycles with at least four points. The name of a
folder `CellE…` lists the components: `CellEC5P3P2` belongs to the graph with a cycle of five
points, a path of three points and a path of two points. The cells with their intervals are the
functions `ivS`, `ivK`, `ivE`, `ivX`, `ivP`, `ivQ` of
[LeanCode/S3N10/GraphCode.lean](../LeanCode/S3N10/GraphCode.lean).

The bound of a certificate is the sum of its constants over the 120 triples of points. For 80 cells
it exceeds $45/2$, which excludes the cell. The cells P and Q contain the two minimizers. Their
certificates bound the energy minus a penalty, a polynomial in the inner products that vanishes at
the minimizer; these bounds are the hypotheses of the analytic part, which shows that a
configuration of the cell with an energy of at most $45/2$ is close to the minimizer.

The certificate of the statement (C1) consists of a few numbers: a polynomial of degree 6 with five
coefficients, a constant, and the Bernstein coefficients of two polynomials on the intervals of a
subdivision. It is contained, with its proof, in the library file
[LeanCode/S3N10/Separation.lean](../LeanCode/S3N10/Separation.lean).

## The modules of a cell

The points of a cell are divided into *classes*, and the pairs of points into *pair types*: a pair
type consists of the classes of the two points and of an interval for their inner product. A
certificate has 1 to 25 pair types. A
*pattern* is a triple of classes together with the pair types of its three pairs, such that three
points of the cell with this pattern exist. The patterns of a certificate are numbered; the modules
of the pattern `i` carry this number in their names.

| Module | Contents |
| --- | --- |
| `Cert` | The certificate as a term of `S3N10.Cert`: the numbers of classes and pair types, the degree `K`, the intervals and the penalties of the pair types, the integer factors of the positive semidefinite blocks, the coefficients of the shares and the constants of the patterns. The data of the ten labels, `lab : S3N10.Lab`: their classes, the pair types of the 45 pairs and the patterns of the 120 triples. The general tests of the certificate and of the labels (`cert_ok`, `lab_ok`). |
| `R<i>` | The parameters of the check of the pattern (`Q<i>`), the arrays of its polynomial and of its constraint on the box `[0, 1]³` (`X<i>`, `Y<i>`), the test of the slot widths (`fit<i>`), and the check that the two arrays are those that the checker computes from the certificate (`root<i>`). If the subdivision tree of the pattern is small, the module also contains the tree. |
| `T<i>_<g>` | Up to six parts of the subdivision tree of the pattern. A part is a tree of bisections with multipliers as one natural number, with the theorem that the checker accepts it for the arrays of a node of the tree (`p<i>_n…`). The node is given by the path of bisections that leads to it from the root. |
| `Bound` | The statement module of the cell. For every pattern it combines the parts to the tree of the root (`g<i>_n…`) and derives the inequality of the pattern (`slack<i>`). Then the bound of the certificate, `bound : S3N10.CellBound cert lab`, and the statement about the cell that the proof uses: `excl` (every configuration of the cell has an energy above $45/2$) or `core` (the bound for the penalty). |

The modules `Cert`, `R<i>` and `T<i>_<g>` are **data modules**: natural numbers in hexadecimal
notation (`hex% "…"`), a few definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating the checker on
the data. A data module imports the checker and the reader of the numerals only, and no file of
Mathlib. The modules `Bound`, [Local/Bound.lean](Local/Bound.lean) and
[Theorem/Harmonic10.lean](Theorem/Harmonic10.lean) are **statement modules**: they apply the
soundness theorems of the library to the checks of the data modules. Comparisons of small data,
such as the intervals of a cell with those of its certificate, are evaluated by the kernel there as
well. The folder contains 9,117 evaluations by the kernel.

[Theorem/Harmonic10.lean](Theorem/Harmonic10.lean) is the file to read. It collects the statements
of the certificates: the 80 statements `excl`, with the theorem `N10Cert.exclE` that assigns to
every graph of the list its cell; `N10Cert.P.core` and `N10Cert.Q.core`; and the positivity of the
three quadratic forms. Then it applies the analytic part: `N10Cert.harmonic10 : S3N10.Harmonic10`.
The statement modules end with a test of the axioms of their theorems
(`#guard_msgs in #print axioms`), which fails the build if a theorem depends on anything but
`propext`, `Classical.choice` and `Quot.sound`.

## What the kernel evaluates for a pattern

The inequality of a pattern says that a function $\lambda$ of three inner products is at least a
constant $c$ on a box, at the points where the Gram determinant is nonnegative. After a change of
variables to the cube $[0,1]^3$ and a multiplication by a positive polynomial, $\lambda - c$
becomes a polynomial $H$ with integer coefficients of degree at most 9, 13 or 17 in each variable,
and the Gram condition becomes a polynomial inequality $\Gamma \le 0$.

* `root<i>` computes the coefficients of $H$ and of $\Gamma$ from the data of the certificate.
  The checker contains one program for this, which it runs with numbers that stand for polynomials
  (one natural number with a slot of 184 to 336 bits for every coefficient), with bounds for the
  sizes of the coefficients, and with bounds for the degrees. From the coefficients it forms the
  arrays of the Bernstein coefficients on the cube and compares them with `X<i>` and `Y<i>`.
* `p<i>_n…` checks a part of the tree. At a bisection the checker passes from the arrays of a box
  to those of its two halves. At a leaf it tests one of three conditions: the Bernstein
  coefficients of $H$ are nonnegative; those of $H + \mu\,\Gamma$ are nonnegative for a multiplier
  $\mu \ge 0$ of the certificate; or those of $\Gamma$ are positive, so that the box contains no
  point of the domain.

All arithmetic is exact arithmetic with natural numbers, and every rounding is a rounding down of a
lower bound. The kernel keeps all intermediate arrays of an evaluation, so a tree is cut into parts
of at most a few hundred nodes. The trees of the 1,635 patterns have 585,975 nodes in 2,325 parts;
293,805 of the nodes are leaves, 34,953 of them with a multiplier and 7,370 outside the domain.

## The quadratic forms of the local theorem

Near a minimizer the proof needs one inequality between quadratic forms in the differences of the
inner products. Multiplied by a common denominator, it says that a quadratic form with integer
coefficients in the hundred entries of a matrix of order ten is nonnegative: `S3N10.formP` for the
Petersen configuration, and `S3N10.formQ 2236` and `S3N10.formQ 2237` for the two pentagons, with
$2236/1000$ and $2237/1000$ in the place of $\sqrt5$
([LeanCode/S3N10/LocalForms.lean](../LeanCode/S3N10/LocalForms.lean)).

| Module | Contents |
| --- | --- |
| `Local/QuadP`, `Local/QuadQlo`, `Local/QuadQhi` | Data modules. The upper triangle of the symmetric integer matrix `G` of order 100 of the form (`rows`) and an integer lower triangular matrix `L` (`cols`). The kernel verifies that `2^p G - L Lᵀ` is strictly diagonally dominant with a positive diagonal, so that `G` is positive definite (`check_ok`), and that `rows` holds the matrix that the form defines (`link_ok`). |
| `Local/Bound` | The statement module: `N10Cert.nonnegP`, `nonnegQlo`, `nonnegQhi`. |

## How the modules were generated

The certificates of the cells are those of a computer-assisted proof of the theorem. That proof
checks the inequality of a pattern by a subdivision in floating-point arithmetic with outward
rounding, and its certificates contain no trees: its checker searches while it verifies. Programs
of the development read those certificates, compute the arrays of the roots with the integer
arithmetic of the Lean checker, search the trees and the multipliers in the same arithmetic, replay
every part, and write the modules; the header of a module names the program. The matrices `L` of
the quadratic forms are rounded Cholesky factors. Nothing of this conversion is trusted: the Lean
kernel checks every module as it is, and the identity between the arrays of a pattern and the data
of its certificate is one of the kernel checks. The programs are not part of this repository.

Every definition of data is marked `noncomputable`, so that Lean generates no code for it. The
mark does not change the definitions or the proofs.

## Tables

| File | Contents |
| --- | --- |
| [cells.tsv](cells.tsv) | One line for each of the 82 cells: its folder and kind, for a graph cell the number of the graph in the list `S3N10.deepCodes` and its components, the sizes of the classes, the numbers of pair types, patterns, nodes, parts and modules, the degree `K`, the sum of the constants over the triples of points (as a multiple of $2^{-40}$), and this bound minus $45/2$. |
| [patterns.tsv](patterns.tsv) | One line for each of the 1,635 patterns: its cell and folder, its number, its classes and pair types, the number of triples of points with this pattern, its constant (as a multiple of $2^{-40}$ and as a decimal number), the degree of its polynomial, the widths of the slots, the units in which the coefficients are rounded down (in bits), and the numbers of nodes, of leaves of the three kinds and of parts of its tree, with its depth. |

The tables are not read by Lean.
