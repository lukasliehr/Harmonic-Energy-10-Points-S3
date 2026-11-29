# LeanCode

The Lean code of the verification: the statement, the checkers with their soundness theorems, and
the analytic part of the proof. The certificates on which the checkers run are the Lean modules of
[Certificates](../Certificates). The folder is the source directory of four Lake libraries; the
module `S3N10.Statement` is the file `S3N10/Statement.lean`.

| Path | Files | Lines | Contents |
| --- | ---: | ---: | --- |
| [S3N10](S3N10), [S3N10.lean](S3N10.lean) | 29 | 10,066 | The theorem for ten points on the three-sphere: statement, separation, the checker of the cells with its soundness, the classifications of graphs, analytic part. |
| [CAP](CAP) | 29 | 7,581 | Checkers for the Lean kernel with their soundness theorems (general library). |
| [N14](N14) | 4 | 1,769 | Trees of bisections of a box with multipliers of constraints: the checker and its soundness. |
| [CAPNumeral](CAPNumeral), [CAPNumeral.lean](CAPNumeral.lean) | 2 | 78 | The notation `hex% "…"` for large natural numbers. |

## How a computational statement is verified

A *checker* is a function with values in `Bool` that computes with natural numbers. Its
*soundness theorem* states what follows mathematically if the checker returns `true`. A module of
[Certificates](../Certificates) contains data and the theorem `checker data = true`, which the
Lean kernel proves by evaluating the checker (`decide +kernel`).

The checkers are the files [S3N10/Kernel.lean](S3N10/Kernel.lean),
[S3N10/QuadKernel.lean](S3N10/QuadKernel.lean), [S3N10/GraphKernel.lean](S3N10/GraphKernel.lean),
[N14/Box/Kernel.lean](N14/Box/Kernel.lean),
[CAP/Subdivision/BernKernel.lean](CAP/Subdivision/BernKernel.lean),
[CAP/PSD/Kernel.lean](CAP/PSD/Kernel.lean), [CAP/Wsos/Kernel.lean](CAP/Wsos/Kernel.lean),
[CAP/UniPos/Kernel.lean](CAP/UniPos/Kernel.lean) and [CAP/Core/Packed.lean](CAP/Core/Packed.lean).
They import no file of Mathlib, so that a module with data loads in a fraction of a second.

No file uses `native_decide`, `sorry` or an additional axiom. Most files of the folder `S3N10` test
during the build that their main theorems depend on the axioms `propext`, `Classical.choice` and
`Quot.sound` only (`#guard_msgs in #print axioms …`).

## The folder S3N10

The labels (C1) to (C4) and (A1) to (A10) are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

| File | Contents |
| --- | --- |
| [Statement.lean](S3N10/Statement.lean) | The theorem as a proposition, `S3N10.Harmonic10`, in coordinates `Fin 10 → Fin 4 → ℝ`. It imports three files of Mathlib only. |
| [Separation.lean](S3N10/Separation.lean) | (C1): the certificate of the linear programming bound and the theorem `S3N10.separation`. |
| [Kernel.lean](S3N10/Kernel.lean) | The checker of the cells. A certificate (`Cert`) and the data of the ten labels (`Lab`); one program that computes the polynomial of a pattern over a type with sums, differences, products and natural constants (`slackA`), and the constraint (`gramA`); the check of the arrays of a pattern (`rootChk`), of a part of a tree (`partOk`), of a certificate (`certOk`) and of the labels (`labOk`); the sum of the constants (`tripZ`). |
| [Hom.lean](S3N10/Hom.lean), [Reading.lean](S3N10/Reading.lean) | Soundness, first part: a relation that is compatible with the four operations is compatible with the program; the number that the kernel computes holds the coefficients of the polynomial. |
| [Tree.lean](S3N10/Tree.lean) | Soundness, second part: the parts of a tree (`part_good`, `split_walk`), and the statement of an accepted tree for the polynomial and its constraint (`patHolds_of`). |
| [Slack.lean](S3N10/Slack.lean) | The slack of a pattern as a function of three inner products (`lam`); the polynomial of the checker is `2 S D (λ - c)`; the inequality of a pattern (`SlackHolds`, `slackHolds_of`). |
| [Typed.lean](S3N10/Typed.lean), [Cell.lean](S3N10/Cell.lean) | The typed three-point bound with pair types of a certificate (`cell_bound`), from the positivity of the rooted forms and the equation of the shares; the bound for labelled configurations of ten points (`CellBound`, `cellBound_of`). |
| [GraphCode.lean](S3N10/GraphCode.lean), [DeepCodes.lean](S3N10/DeepCodes.lean) | Graphs on ten labels as numbers; the intervals of the cells (`ivS`, `ivK`, `ivE`, `ivX`, `ivP`, `ivQ`); the list of the 77 graphs of deep pairs (`deepCodes`). |
| [Spec.lean](S3N10/Spec.lean) | The cells (`InCell`) and the statements (C2), (C3) about them (`Excl`, `CoreP`, `CoreQ`); (A5): from the bound of a certificate to these statements (`excl_of_cert`, `coreP_of_cert`, `coreQ_of_cert`). |
| [Basic.lean](S3N10/Basic.lean) | Configurations in coordinates and in Euclidean space; the energy does not depend on the labelling; separated configurations. |
| [GraphKernel.lean](S3N10/GraphKernel.lean), [GraphData.lean](S3N10/GraphData.lean), [Graphs.lean](S3N10/Graphs.lean) | (A3): the two classifications of graphs on ten labels up to relabelling: the graphs without triangles in which every label has at most two neighbours (`deep_classify`), and the Petersen graph (`petersen_classify`). The edges of a graph are added one after the other, and tables that the kernel checks say which graph of a list arises. |
| [Cover.lean](S3N10/Cover.lean) | (A2), (A4): three unit vectors and the cap bound; a separated configuration lies, after a relabelling, in one of the cells (`cover`). |
| [CellP.lean](S3N10/CellP.lean), [CellQ.lean](S3N10/CellQ.lean) | (A6), (A7): from the statements (C3) to the minimizers: a configuration of the cell P or Q with an energy of at most $45/2$ is close to the Petersen configuration or to the two pentagons (`cellP_close`, `cellQ_close`). |
| [QuadKernel.lean](S3N10/QuadKernel.lean), [QuadSound.lean](S3N10/QuadSound.lean), [LocalForms.lean](S3N10/LocalForms.lean) | (C4): quadratic forms in the entries of a matrix of order ten that are given by integer data (`QForm`), the test that a matrix of order hundred is the matrix of such a form (`linkOk`), and its soundness with the checker of positive definiteness (`qform_nonneg`); the three forms `formP`, `formQ 2236`, `formQ 2237`. |
| [LocalMatrix.lean](S3N10/LocalMatrix.lean) | (A8): the local theorem at a tight frame (`local_matrix`): the energy near a configuration whose Gram matrix is a multiple of a projector, from an inequality between quadratic forms. |
| [LocalP.lean](S3N10/LocalP.lean), [LocalQ.lean](S3N10/LocalQ.lean) | (A8): the local theorem at the Petersen configuration and at the two pentagons (`local_P`, `local_Q`). |
| [Tables.lean](S3N10/Tables.lean), [Config.lean](S3N10/Config.lean) | (A1): the inner products of the two minimizers; the two configurations, their energy $45/2$ and their frames, and they are not congruent. (A10): rigidity (`congruent_of_gram`). |
| [Equality.lean](S3N10/Equality.lean) | The statements of the certificates (`Certified`); (A9): the lower bound, with the inner products of a minimizer in the case of equality (`minimum_cases`); (A10): `S3N10.harmonic10_of`, the theorem from the statements that the certificates provide. |

## The folders CAP and N14

| Path | Contents |
| --- | --- |
| [CAP/Core](CAP/Core) | Vectors and polynomials as packed natural numbers; the upper triangle of a matrix as one number. |
| [CAP/Subdivision](CAP/Subdivision) | The sign of a polynomial in three variables on a box: arrays of Bernstein coefficients as packed numbers, the bisection of a box, and their soundness. |
| [N14/Box](N14/Box) | A polynomial inequality on the part of a box where constraints hold: trees of bisections whose leaves use multipliers of the constraints or lie outside the domain (`go`, `go_sound`). |
| [CAP/Wsos](CAP/Wsos) | The parts of the typed three-point bound on the three-sphere that the proof uses: numbers that stand for polynomials (`Rep`), the kernels of the rooted forms and their positivity (`Legendre.lean`, `Rooted.lean`, `RootedSum.lean`), a frame of the orthogonal complement of a point (`Sphere3.lean`), and the summation over pairs and triples of points (`TypedSum.lean`). |
| [CAP/PSD](CAP/PSD) | Positive definiteness of an integer matrix: the checker (an integer factor `L` such that `2^p G - L Lᵀ` is strictly diagonally dominant) and its soundness (`check_sound`). |
| [CAP/UniPos](CAP/UniPos) | Lemmas on packed polynomials in one variable, which the files above import. |
| [CAP/Schema/LP](CAP/Schema/LP) | The linear programming bound on the three-sphere with a marked pair, `lp_marked`; its kernels as sums of squares. |
| [CAP/Schema/ThreePoint](CAP/Schema/ThreePoint) | A lemma on sums over pairs and triples of points. |
| [CAP/Transport](CAP/Transport) | The name under which the certificate modules import `hex%`. |

`hex% "1f"` denotes the same natural number as `0x1f` and is read in time that is linear in its
length up to a logarithmic factor. The reader is an elaborator, which Lake compiles to native
code; it only produces a numeral, and the kernel checks every theorem about that numeral.

## Names in the comments

The files of the folders `CAP`, `N14` and `CAPNumeral` were developed in a repository that contains
the verification of several theorems, and their comments use its names.

| Name | Meaning |
| --- | --- |
| `T7`; a run, a slack, cuts, table entries | The theorem for 14 points on the two-sphere, for which the checker of `N14/Box` was written, and the notions of its certificates. The proof for ten points uses this checker with one constraint, the Gram determinant, and without cuts and table entries. |
| `T8` | The theorem for nine points on the three-sphere, for which the files of `CAP/Wsos` were written. |
| `E2`, `E3`, `E11`, `E14`, …; the schemas `S1` to `S4` | Kinds of checkers of the library, for example `E2` for positive definiteness and `E11` for the sign of a polynomial in three variables on a box, and kinds of certificates: `S1` the linear programming bound, `S3` the typed three-point bound. |
| `certgen/…`, `N14/py/…`, the write-up | Documents and programs of the development, which are not part of this repository. |

## Differences from the development repository

The folders `CAP`, `N14` and `CAPNumeral` contain the files of the development repository that the
proof imports, without changes. The folder `S3N10` was written for this theorem.
