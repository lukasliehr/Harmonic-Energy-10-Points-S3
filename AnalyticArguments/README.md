# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the analytic arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has a computational part and an analytic part.

* Section 2 states the four statements (C1) to (C4) of the computational part: the separation of
  the points, the 80 cells whose configurations have an energy above $45/2$, the bounds for the
  penalties in the cells P and Q of the two minimizers, and the positivity of three quadratic
  forms. It states the typed three-point bound with pair types behind the certificates as a
  theorem about points of the three-sphere and describes what the Lean kernel checks: the
  polynomial of a pattern, its arrays of Bernstein coefficients, the trees of bisections with
  multipliers of the Gram determinant, and, for the quadratic forms, a witness of positive
  definiteness. The certificates are those of [Certificates](../Certificates).
* Section 3 contains the analytic arguments, the statements (A1) to (A10): the two minimizers,
  their energies and their tight frames; the cap bound and the bound for two deep neighbours; the
  two classifications of graphs on ten labels; the cover by the 82 cells; the arguments in the
  cells P and Q, which show that a configuration with an energy of at most $45/2$ is close to a
  minimizer; the local theorem at a tight frame, with its two instances; the lower bound; the
  case of equality. The Lean files are those of [LeanCode/S3N10](../LeanCode/S3N10).
* Section 4 lists the parts of the proof in Lean.
