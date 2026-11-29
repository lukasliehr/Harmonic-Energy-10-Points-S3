module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CAP.Wsos.Legendre
public import CAP.Wsos.Sphere3
public import CAP.Wsos.TypedSum
public import S3N10.Slack

/-!
# The typed three-point bound of a certificate

`cell_bound`: let `C` be a certificate whose general tests are accepted (`certOk`), let `L` be the data of the ten
labels, accepted by `labOk`, and let the inequality of every pattern of the certificate hold (`SlackHolds`). Then
every family `x` of ten unit vectors of `ℝ⁴` whose inner products lie in the intervals of the types of their pairs
satisfies

  `∑ triples of distinct labels, c ≤ 6 * ∑ i < j, (pot ⟪x i, x j⟫ - penalty)`,

where `c` is the constant of the pattern of the triple. The left-hand side is the number `tripZ C L / 2 ^ 40`,
which the kernel computes (`tripZ_eq`).

The proof is the theorem `CAP.Wsos.typed_sum` on indices. Its three hypotheses are: the sums of the rooted forms
of a root are nonnegative (`sform_sum_nonneg`, from the sums of squares of the kernels,
`CAP.Wsos.qV_quad_nonneg`, in a frame at the root); the equation of the shares (`share_eq`, which holds by the
definition of the residual share, with `sum_third` for the number of the third points with a given share); and the
inequalities of the patterns, for the ordering of a triple that has the data of its pattern (`ordChk`).
-/

@[expose] public section

namespace S3N10

open Finset CAP.Wsos CAP.ThreePoint

/-- Four-dimensional Euclidean space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ## The kernels -/

theorem qGo_nth (Ah Wh : ℝ) : ∀ (n k j : ℕ), j < n →
    nthD (0 : ℝ) (qGo (algR ℝ) Ah Wh n (k + 1) (qV Ah Wh k) (qV Ah Wh (k + 1))) j = qV Ah Wh (k + 1 + j) := by
  intro n
  induction n with
  | zero => intro k j hj; omega
  | succ n ih =>
    intro k j hj
    have hnext : (algR ℝ).sub ((algR ℝ).mul ((algR ℝ).nat (2 * (k + 1) + 1)) ((algR ℝ).mul Ah (qV Ah Wh (k + 1))))
        ((algR ℝ).mul ((algR ℝ).nat ((k + 1) * (k + 1))) ((algR ℝ).mul Wh (qV Ah Wh k))) = qV Ah Wh (k + 1 + 1) := by
      show ((2 * (k + 1) + 1 : ℕ) : ℝ) * (Ah * qV Ah Wh (k + 1)) - (((k + 1) * (k + 1) : ℕ) : ℝ) * (Wh * qV Ah Wh k)
        = ((2 * (k + 1) + 1 : ℕ) : ℝ) * Ah * qV Ah Wh (k + 1) - (((k + 1) * (k + 1) : ℕ) : ℝ) * Wh * qV Ah Wh k
      ring
    cases j with
    | zero => rfl
    | succ j =>
      show nthD (0 : ℝ) (qGo (algR ℝ) Ah Wh n (k + 1 + 1) (qV Ah Wh (k + 1))
        ((algR ℝ).sub ((algR ℝ).mul ((algR ℝ).nat (2 * (k + 1) + 1)) ((algR ℝ).mul Ah (qV Ah Wh (k + 1))))
          ((algR ℝ).mul ((algR ℝ).nat ((k + 1) * (k + 1))) ((algR ℝ).mul Wh (qV Ah Wh k))))) j = _
      rw [hnext, ih (k + 1) j (by omega)]
      congr 1
      omega

/-- The kernels of the generic program over the real numbers are the kernels `qV` of the library. -/
theorem qlist_nth (q0 : ℕ) (p q w : ℝ) (K m : ℕ) (hm : m ≤ K) :
    nthD (0 : ℝ) (qlist (algR ℝ) q0 p q w K) m
      = qV ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) m := by
  have h0 : qV ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) 0 = 1 := rfl
  have h1 : qV ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) 1
      = (q0 : ℝ) * w - p * q := by
    simp [qV, qPair]
  cases m with
  | zero =>
    show ((1 : ℕ) : ℝ) = _
    rw [h0, Nat.cast_one]
  | succ j =>
    show nthD (0 : ℝ) (qGo (algR ℝ) ((q0 : ℝ) * w - p * q)
        ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) K 1 ((1 : ℕ) : ℝ) ((q0 : ℝ) * w - p * q)) j = _
    have := qGo_nth ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) K 0 j
      (by omega)
    rw [h0, h1, Nat.zero_add] at this
    rw [Nat.cast_one, this]
    congr 1
    omega

theorem qlist_comm (q0 : ℕ) (p q w : ℝ) (K : ℕ) : qlist (algR ℝ) q0 p q w K = qlist (algR ℝ) q0 q p w K := by
  have e1 : (q0 : ℝ) * w - p * q = (q0 : ℝ) * w - q * p := by ring
  have e2 : (((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)
      = (((q0 * q0 : ℕ) : ℝ) - q * q) * (((q0 * q0 : ℕ) : ℝ) - p * p) := by ring
  show ((1 : ℕ) : ℝ) :: qGo (algR ℝ) ((q0 : ℝ) * w - p * q)
      ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) K 1 ((1 : ℕ) : ℝ) ((q0 : ℝ) * w - p * q)
    = ((1 : ℕ) : ℝ) :: qGo (algR ℝ) ((q0 : ℝ) * w - q * p)
      ((((q0 * q0 : ℕ) : ℝ) - q * q) * (((q0 * q0 : ℕ) : ℝ) - p * p)) K 1 ((1 : ℕ) : ℝ) ((q0 : ℝ) * w - q * p)
  rw [e1, e2]

theorem bil_comm (b g : ℕ) (Tp Tq : List ℝ) : ∀ cols : List (List (List ℤ)),
    bil (algR ℝ) b g Tp Tq cols = bil (algR ℝ) g b Tq Tp cols
  | [] => rfl
  | col :: cols => by
    show lincomb (algR ℝ) (nthD [] col b) Tp * lincomb (algR ℝ) (nthD [] col g) Tq + bil (algR ℝ) b g Tp Tq cols
      = lincomb (algR ℝ) (nthD [] col g) Tq * lincomb (algR ℝ) (nthD [] col b) Tp + bil (algR ℝ) g b Tq Tp cols
    rw [bil_comm b g Tp Tq cols]
    ring

theorem rootedGo_comm (C : Cert) (b g : ℕ) (Tp Tq Rs : List ℝ) : ∀ (blks : List (List (List (List ℤ)))) (k : ℕ),
    rootedGo (algR ℝ) C b g Tp Tq Rs blks k = rootedGo (algR ℝ) C g b Tq Tp Rs blks k
  | [], _ => rfl
  | blk :: blks, k => by
    show ((C.fk k : ℕ) : ℝ) * nthD ((0 : ℕ) : ℝ) Rs k * bil (algR ℝ) b g Tp Tq blk
        + rootedGo (algR ℝ) C b g Tp Tq Rs blks (k + 1)
      = ((C.fk k : ℕ) : ℝ) * nthD ((0 : ℕ) : ℝ) Rs k * bil (algR ℝ) g b Tq Tp blk
        + rootedGo (algR ℝ) C g b Tq Tp Rs blks (k + 1)
    rw [bil_comm, rootedGo_comm C b g Tp Tq Rs blks (k + 1)]

/-- The rooted form is symmetric in its two points. -/
theorem sform_comm (C : Cert) (r b g : ℕ) (p q w : ℝ) : sform C r b g p q w = sform C r g b q p w := by
  unfold sform
  show rootedGo (algR ℝ) C b g (varR C b p).T (varR C g q).T
      (qlist (algR ℝ) C.q0 (varR C b p).P (varR C g q).P (C.q0 * w) C.K) (nthD [] C.blocks r) 0 / C.c2
    = rootedGo (algR ℝ) C g b (varR C g q).T (varR C b p).T
      (qlist (algR ℝ) C.q0 (varR C g q).P (varR C b p).P (C.q0 * w) C.K) (nthD [] C.blocks r) 0 / C.c2
  rw [rootedGo_comm, qlist_comm]

/-! ## The sums of the rooted forms of a root -/

section Rooted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bil_sum_nonneg (i : ι) (β : ι → ℕ) (T : ι → List ℝ) (a b c : ι → ℝ) (m : ℕ) (hm : m ≤ 8) :
    ∀ cols : List (List (List ℤ)),
      0 ≤ ∑ j, ∑ k, (if j = i ∨ k = i then (0 : ℝ) else
        qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
          * bil (algR ℝ) (β j) (β k) (T j) (T k) cols)
  | [] => by
    refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
    split_ifs
    · exact le_rfl
    · show (0 : ℝ) ≤ _ * ((0 : ℕ) : ℝ)
      simp
  | col :: cols => by
    have ih := bil_sum_nonneg i β T a b c m hm cols
    have key := qV_quad_nonneg m hm (fun j => if j = i then 0 else lincomb (algR ℝ) (nthD [] col (β j)) (T j)) a b c
    have e : ∀ j k, (if j = i ∨ k = i then (0 : ℝ) else
          qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
            * bil (algR ℝ) (β j) (β k) (T j) (T k) (col :: cols))
        = (if j = i then 0 else lincomb (algR ℝ) (nthD [] col (β j)) (T j))
            * (if k = i then 0 else lincomb (algR ℝ) (nthD [] col (β k)) (T k))
            * qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
          + (if j = i ∨ k = i then (0 : ℝ) else
            qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
              * bil (algR ℝ) (β j) (β k) (T j) (T k) cols) := by
      intro j k
      show (if j = i ∨ k = i then (0 : ℝ) else
          qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
            * (lincomb (algR ℝ) (nthD [] col (β j)) (T j) * lincomb (algR ℝ) (nthD [] col (β k)) (T k)
              + bil (algR ℝ) (β j) (β k) (T j) (T k) cols)) = _
      by_cases hj : j = i
      · rw [if_pos (Or.inl hj), if_pos hj, if_pos (Or.inl hj)]
        ring
      · by_cases hk : k = i
        · rw [if_pos (Or.inr hk), if_pos hk, if_pos (Or.inr hk)]
          ring
        · rw [if_neg (not_or.mpr ⟨hj, hk⟩), if_neg hj, if_neg hk, if_neg (not_or.mpr ⟨hj, hk⟩)]
          ring
    simp only [e, sum_add_distrib]
    exact add_nonneg key ih

theorem rootedGo_sum_nonneg (C : Cert) (i : ι) (β : ι → ℕ) (T : ι → List ℝ) (R : ι → ι → List ℝ) (a b c : ι → ℝ)
    (K : ℕ) (hK : K ≤ 8)
    (hR : ∀ j k, j ≠ i → k ≠ i → ∀ m, m ≤ K → nthD (0 : ℝ) (R j k) m
      = qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m) :
    ∀ (blks : List (List (List (List ℤ)))) (m : ℕ), m + blks.length ≤ K + 1 →
      0 ≤ ∑ j, ∑ k, (if j = i ∨ k = i then (0 : ℝ) else
        rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) blks m)
  | [], m, _ => by
    refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
    split_ifs
    · exact le_rfl
    · show (0 : ℝ) ≤ ((0 : ℕ) : ℝ)
      simp
  | blk :: blks, m, hlen => by
    have hlen' : m + 1 + blks.length ≤ K + 1 := by
      rw [List.length_cons] at hlen
      omega
    have ih := rootedGo_sum_nonneg C i β T R a b c K hK hR blks (m + 1) hlen'
    have hmK : m ≤ K := by
      rw [List.length_cons] at hlen
      omega
    have hb := bil_sum_nonneg i β T a b c m (by omega) blk
    have e : ∀ j k, (if j = i ∨ k = i then (0 : ℝ) else
          rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) (blk :: blks) m)
        = (C.fk m : ℝ) * (if j = i ∨ k = i then (0 : ℝ) else
            qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
              * bil (algR ℝ) (β j) (β k) (T j) (T k) blk)
          + (if j = i ∨ k = i then (0 : ℝ) else
            rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) blks (m + 1)) := by
      intro j k
      show (if j = i ∨ k = i then (0 : ℝ) else
          ((C.fk m : ℕ) : ℝ) * nthD ((0 : ℕ) : ℝ) (R j k) m * bil (algR ℝ) (β j) (β k) (T j) (T k) blk
            + rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) blks (m + 1)) = _
      by_cases h : j = i ∨ k = i
      · rw [if_pos h, if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h, if_neg h]
        obtain ⟨hj, hk⟩ := not_or.mp h
        rw [Nat.cast_zero, hR j k hj hk m hmK]
        ring
    simp only [e, sum_add_distrib, ← mul_sum]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) ih

end Rooted

theorem lensOk_spec {α : Type} (n : ℕ) : ∀ (l : List (List α)), lensOk n l = true → ∀ r, (nthD [] l r).length ≤ n
  | [], _, _ => Nat.zero_le n
  | b :: bs, h, r => by
    have h' : (Nat.ble b.length n && lensOk n bs) = true := h
    rw [Bool.and_eq_true] at h'
    cases r with
    | zero => exact Nat.le_of_ble_eq_true h'.1
    | succ r => exact lensOk_spec n bs h'.2 r

/-- **The sum of the rooted forms of a root over the pairs of the other points is nonnegative.** Here `r` is the
class of the root `i`, and `β j` is the type of the pair of the root and the point `j`. -/
theorem sform_sum_nonneg (C : Cert) (hK : C.K ≤ 8)
    (hlen : ∀ r, (nthD [] C.blocks r).length ≤ C.K + 1) {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) (β : ι → ℕ)
    (x : ι → E4) (hx : ∀ j, ‖x j‖ = 1) (i : ι) (hwid : ∀ j, j ≠ i → 1 ≤ (C.iv (β j)).2) :
    0 ≤ ∑ j, ∑ k, (if j = i ∨ k = i then (0 : ℝ) else
      sform C r (β j) (β k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k))) := by
  obtain ⟨p, q, s, hfr⟩ := frame_coords4 (x i) (hx i)
  have hsq : ∀ j, p (x j) ^ 2 + q (x j) ^ 2 + s (x j) ^ 2 = 1 - inner ℝ (x i) (x j) ^ 2 := by
    intro j
    have e := hfr (x j) (x j)
    rw [real_inner_self_eq_norm_sq, hx j, one_pow] at e
    linarith
  have hR : ∀ j k, j ≠ i → k ≠ i → ∀ m, m ≤ C.K →
      nthD (0 : ℝ) (qlist (algR ℝ) C.q0 (varR C (β j) (inner ℝ (x i) (x j))).P
          (varR C (β k) (inner ℝ (x i) (x k))).P (C.q0 * inner ℝ (x j) (x k)) C.K) m
        = qV ((C.q0 * p (x j)) * (C.q0 * p (x k)) + (C.q0 * q (x j)) * (C.q0 * q (x k))
              + (C.q0 * s (x j)) * (C.q0 * s (x k)))
            (((C.q0 * p (x j)) ^ 2 + (C.q0 * q (x j)) ^ 2 + (C.q0 * s (x j)) ^ 2)
              * ((C.q0 * p (x k)) ^ 2 + (C.q0 * q (x k)) ^ 2 + (C.q0 * s (x k)) ^ 2)) m := by
    intro j k hj hk m hm
    rw [qlist_nth _ _ _ _ _ _ hm, varR_P C _ _ (hwid j hj), varR_P C _ _ (hwid k hk)]
    have eA : (C.q0 : ℝ) * (C.q0 * inner ℝ (x j) (x k)) - C.q0 * inner ℝ (x i) (x j) * (C.q0 * inner ℝ (x i) (x k))
        = (C.q0 * p (x j)) * (C.q0 * p (x k)) + (C.q0 * q (x j)) * (C.q0 * q (x k))
          + (C.q0 * s (x j)) * (C.q0 * s (x k)) := by
      rw [hfr (x j) (x k)]
      ring
    have eW : ∀ l, ((C.q0 * C.q0 : ℕ) : ℝ) - C.q0 * inner ℝ (x i) (x l) * (C.q0 * inner ℝ (x i) (x l))
        = (C.q0 * p (x l)) ^ 2 + (C.q0 * q (x l)) ^ 2 + (C.q0 * s (x l)) ^ 2 := by
      intro l
      push_cast
      linear_combination (-(C.q0 : ℝ) ^ 2) * hsq l
    rw [eA, eW j, eW k]
  have key := rootedGo_sum_nonneg C i β (fun j => (varR C (β j) (inner ℝ (x i) (x j))).T)
    (fun j k => qlist (algR ℝ) C.q0 (varR C (β j) (inner ℝ (x i) (x j))).P
      (varR C (β k) (inner ℝ (x i) (x k))).P (C.q0 * inner ℝ (x j) (x k)) C.K)
    (fun j => C.q0 * p (x j)) (fun j => C.q0 * q (x j)) (fun j => C.q0 * s (x j)) C.K hK hR
    (nthD [] C.blocks r) 0 (by have := hlen r; omega)
  have hc2 : (0 : ℝ) ≤ (C.c2 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have e : ∀ j k, (if j = i ∨ k = i then (0 : ℝ) else
        sform C r (β j) (β k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)))
      = (if j = i ∨ k = i then (0 : ℝ) else
        rootedGo (algR ℝ) C (β j) (β k) (varR C (β j) (inner ℝ (x i) (x j))).T
          (varR C (β k) (inner ℝ (x i) (x k))).T
          (qlist (algR ℝ) C.q0 (varR C (β j) (inner ℝ (x i) (x j))).P
            (varR C (β k) (inner ℝ (x i) (x k))).P (C.q0 * inner ℝ (x j) (x k)) C.K)
          (nthD [] C.blocks r) 0) * (C.c2 : ℝ)⁻¹ := by
    intro j k
    split_ifs
    · ring
    · rw [← div_eq_mul_inv]
      rfl
  simp only [e, ← sum_mul]
  exact mul_nonneg key hc2

/-! ## The equation of the shares -/

/-- **The equation of the shares.** -/
theorem share_eq (C : Cert) (t : ℕ) (w : ℝ) (hns : 0 < C.ns) (hm : 1 ≤ C.mult t 0) :
    ∑ s ∈ range C.ns, (C.mult t s : ℝ) * psi C t s w
      = pot w - penR C t w - sform C (C.tc t).1 t t w w 1 - sform C (C.tc t).2 t t w w 1 := by
  have hmr : (C.mult t 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : ∀ s, (C.mult t s : ℝ) * psi C t s w
      = (if s = 0 then (C.mult t 0 : ℝ) * psi C t 0 w else 0)
        + (if s = 0 then 0 else (C.mult t s : ℝ) * freeR C t s w) := by
    intro s
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos hs, hs]
      ring
    · rw [if_neg hs, if_neg hs, zero_add]
      unfold psi
      rw [if_neg hs]
  rw [sum_congr rfl (fun s _ => e s), sum_add_distrib, sum_ite_eq' (range C.ns) 0,
    if_pos (mem_range.mpr hns)]
  have hp : (C.mult t 0 : ℝ) * psi C t 0 w
      = pot w - penR C t w - sform C (C.tc t).1 t t w w 1 - sform C (C.tc t).2 t t w w 1
        - ∑ s' ∈ range C.ns, (if s' = 0 then 0 else (C.mult t s' : ℝ) * freeR C t s' w) := by
    unfold psi
    rw [if_pos rfl]
    field_simp
  rw [hp]
  ring

/-- The sum of a function of the shares of a pair over its third points, share by share. -/
theorem sum_third (C : Cert) (t : ℕ) (sd : Fin 10 → ℕ) (i j : Fin 10)
    (hlt : ∀ k, k ≠ i → k ≠ j → sd k < C.ns)
    (hcnt : ∀ s, s < C.ns → (univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ sd k = s)).card = C.mult t s)
    (φ : ℕ → ℝ) :
    ∑ k, (if i ≠ k ∧ j ≠ k then φ (sd k) else 0) = ∑ s ∈ range C.ns, (C.mult t s : ℝ) * φ s := by
  have e1 : ∑ k, (if i ≠ k ∧ j ≠ k then φ (sd k) else 0)
      = ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), φ (sd k) := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩,
      fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩⟩ rfl rfl
  have e2 : ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), φ (sd k)
      = ∑ s ∈ range C.ns, ∑ k ∈ (univ.filter (fun k => k ≠ i ∧ k ≠ j)).filter (fun k => sd k = s), φ (sd k) :=
    (sum_fiberwise_of_maps_to (s := univ.filter (fun k => k ≠ i ∧ k ≠ j)) (t := range C.ns) (g := sd)
      (fun k hk => mem_range.mpr (hlt k (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2)) (fun k => φ (sd k))).symm
  rw [e1, e2]
  refine sum_congr rfl fun s hs => ?_
  rw [← hcnt s (mem_range.mp hs)]
  have e3 : (univ.filter (fun k => k ≠ i ∧ k ≠ j)).filter (fun k => sd k = s)
      = univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ sd k = s) := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [e3, sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2.2.2] :
      ∀ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ sd k = s), φ (sd k) = φ s), sum_const, nsmul_eq_mul]

/-! ## The loops of the checker -/

theorem allTo_spec (f : ℕ → Bool) : ∀ n, allTo f n = true → ∀ k, k < n → f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' : (f n && allTo f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact allTo_spec f n h'.2 k hlt
    · exact h'.1

theorem cntTo_eq (f : ℕ → Bool) : ∀ n, cntTo f n = ((range n).filter (fun k => f k = true)).card
  | 0 => rfl
  | n + 1 => by
    have ih := cntTo_eq f n
    show cntTo f n + (if f n = true then 1 else 0) = _
    rw [range_add_one, filter_insert, ih]
    by_cases h : f n = true
    · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, Nat.add_zero]

/-- The number of the labels with a property that the checker counts. -/
theorem cnt_fin (f : ℕ → Bool) (n : ℕ) :
    (univ.filter (fun k : Fin n => f k.val = true)).card = cntTo f n := by
  rw [cntTo_eq, card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if f k = true then 1 else 0) n

/-- The test of the checker for a third point with a given share. -/
theorem third_iff (i j k a s : ℕ) :
    (!Nat.beq k i && !Nat.beq k j && Nat.beq a s) = true ↔ k ≠ i ∧ k ≠ j ∧ a = s := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun h => ?_, fun h => ?_, Nat.eq_of_beq_eq_true h3⟩
    · rw [h, Nat.beq_refl] at h1
      exact Bool.noConfusion h1
    · rw [h, Nat.beq_refl] at h2
      exact Bool.noConfusion h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, by rw [h3]; exact Nat.beq_refl s⟩
    · cases h : Nat.beq k i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h1
    · cases h : Nat.beq k j
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h2

/-! ## The general tests of a certificate -/

theorem typesAll_spec (C : Cert) : ∀ n, typesAll C n = true → ∀ t, t < n → typeOk C t = true
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, h, t, ht => by
    have h' : (typeOk C n && typesAll C n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact typesAll_spec C n h'.2 t hlt
    · exact h'.1

theorem certOk_eq (C : Cert) (h : certOk C = true) :
    C.K ≤ 8 ∧ 1 ≤ C.q0 ∧ 1 ≤ C.dq ∧ 1 ≤ C.ns ∧ typesAll C C.nt = true ∧ lensOk (C.K + 1) C.blocks = true := by
  unfold certOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, h5,
    h6⟩

/-! ## The tests of the labels -/

theorem pairChk_eq (C : Cert) (L : Lab) (i j : ℕ) (h : pairChk C L i j = true) :
    L.tyc j i = L.tyc i j ∧ L.tyc i j < C.nt ∧
    ((L.cl i = (C.tc (L.tyc i j)).1 ∧ L.cl j = (C.tc (L.tyc i j)).2) ∨
      (L.cl j = (C.tc (L.tyc i j)).1 ∧ L.cl i = (C.tc (L.tyc i j)).2)) ∧
    (∀ k, k < 10 → k ≠ i → k ≠ j → L.sdc i j k < C.ns ∧ L.sdc j i k = L.sdc i j k) ∧
    (∀ s, s < C.ns → cntTo (fun k => !Nat.beq k i && !Nat.beq k j && Nat.beq (L.sdc i j k) s) 10
      = C.mult (L.tyc i j) s) := by
  unfold pairChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, ?_, ?_, ?_⟩
  · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h3
    rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b⟩
    · exact Or.inr ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b⟩
  · intro k hk hki hkj
    have hh := allTo_spec _ 10 h4 k hk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hh
    rcases hh with (a | a) | ⟨a, b⟩
    · exact absurd (Nat.eq_of_beq_eq_true a) hki
    · exact absurd (Nat.eq_of_beq_eq_true a) hkj
    · exact ⟨Nat.le_of_ble_eq_true a, Nat.eq_of_beq_eq_true b⟩
  · intro s hs
    exact Nat.eq_of_beq_eq_true (allTo_spec _ C.ns h5 s hs)

theorem ordChk_eq (L : Lab) (p : Pat) (x y z : ℕ) (h : ordChk L p x y z = true) :
    L.cl x = p.a ∧ L.cl y = p.b ∧ L.cl z = p.c ∧ L.tyc x y = p.t1 ∧ L.tyc x z = p.t2 ∧ L.tyc y z = p.t3 ∧
      L.sdc x y z = p.s1 ∧ L.sdc x z y = p.s2 ∧ L.sdc y z x = p.s3 := by
  unfold ordChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8,
    Nat.eq_of_beq_eq_true h9⟩

theorem triChk_eq (C : Cert) (L : Lab) (i j k : ℕ) (h : triChk C L i j k = true) :
    L.ptc i j k < C.pats.length ∧
    (L.ptc i k j = L.ptc i j k ∧ L.ptc j i k = L.ptc i j k ∧ L.ptc j k i = L.ptc i j k ∧
      L.ptc k i j = L.ptc i j k ∧ L.ptc k j i = L.ptc i j k) ∧
    (ordChk L (C.pat (L.ptc i j k)) i j k = true ∨ ordChk L (C.pat (L.ptc i j k)) i k j = true ∨
      ordChk L (C.pat (L.ptc i j k)) j i k = true ∨ ordChk L (C.pat (L.ptc i j k)) j k i = true ∨
      ordChk L (C.pat (L.ptc i j k)) k i j = true ∨ ordChk L (C.pat (L.ptc i j k)) k j i = true) := by
  unfold triChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h0, ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
    Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩, ?_⟩
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h6
  rcases h6 with ((((a | a) | a) | a) | a) | a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr a))))

theorem labOk_pair (C : Cert) (L : Lab) (h : labOk C L = true) (i j : Fin 10) (hij : i ≠ j) :
    pairChk C L i j = true := by
  unfold labOk at h
  rw [Bool.and_eq_true] at h
  have h1 := allTo_spec _ 10 (allTo_spec _ 10 h.1 i i.isLt) j j.isLt
  rw [Bool.or_eq_true] at h1
  rcases h1 with a | a
  · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true a)) hij
  · exact a

theorem labOk_tri (C : Cert) (L : Lab) (h : labOk C L = true) (i j k : Fin 10) (hij : i < j) (hjk : j < k) :
    triChk C L i j k = true := by
  unfold labOk at h
  rw [Bool.and_eq_true] at h
  have h1 := allTo_spec _ 10 (allTo_spec _ 10 (allTo_spec _ 10 h.2 i i.isLt) j j.isLt) k k.isLt
  rw [Bool.or_eq_true] at h1
  rcases h1 with a | a
  · have a1 : Nat.blt (i : ℕ) j = true := Nat.ble_eq_true_of_le hij
    have a2 : Nat.blt (j : ℕ) k = true := Nat.ble_eq_true_of_le hjk
    rw [a1, a2] at a
    exact absurd a (by decide)
  · exact a

/-- A symmetric inequality for triples of distinct labels follows from the inequality for increasing triples. -/
theorem sym_le {N : ℕ} (F c : Fin N → Fin N → Fin N → ℝ) (hF12 : ∀ i j k, F j i k = F i j k)
    (hF23 : ∀ i j k, F i k j = F i j k) (hc12 : ∀ i j k, c j i k = c i j k) (hc23 : ∀ i j k, c i k j = c i j k)
    (h : ∀ i j k, i < j → j < k → c i j k ≤ F i j k) : ∀ i j k, Distinct3 i j k → c i j k ≤ F i j k := by
  intro i j k ⟨hij, hik, hjk⟩
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact h i j k h1 h2
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · rw [hF23 i k j, hc23 i k j]
        exact h i k j h3 h2
      · rw [hF23 i k j, hc23 i k j, hF12 k i j, hc12 k i j]
        exact h k i j h3 h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · rw [hF12 j i k, hc12 j i k]
        exact h j i k h1 h3
      · rw [hF12 j i k, hc12 j i k, hF23 j k i, hc23 j k i]
        exact h j k i h2 h3
    · rw [hF12 j i k, hc12 j i k, hF23 j k i, hc23 j k i, hF12 k j i, hc12 k j i]
      exact h k j i h2 h1

/-- The Gram determinant of three unit vectors is nonnegative. -/
theorem gram3_nonneg {x y z : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * inner ℝ x y * inner ℝ x z * inner ℝ y z - inner ℝ x y ^ 2 - inner ℝ x z ^ 2 - inner ℝ y z ^ 2 := by
  obtain ⟨p, q, s, hfr⟩ := frame_coords4 x hx
  have h1 : 1 - inner ℝ x y ^ 2 = p y ^ 2 + q y ^ 2 + s y ^ 2 := by
    have e := hfr y y
    rw [real_inner_self_eq_norm_sq, hy, one_pow] at e
    linarith
  have h2 : 1 - inner ℝ x z ^ 2 = p z ^ 2 + q z ^ 2 + s z ^ 2 := by
    have e := hfr z z
    rw [real_inner_self_eq_norm_sq, hz, one_pow] at e
    linarith
  have h3 : inner ℝ y z - inner ℝ x y * inner ℝ x z = p y * p z + q y * q z + s y * s z := by
    rw [hfr y z]
    ring
  calc (0 : ℝ) ≤ (p y * q z - q y * p z) ^ 2 + (p y * s z - s y * p z) ^ 2 + (q y * s z - s y * q z) ^ 2 := by
        positivity
    _ = (p y ^ 2 + q y ^ 2 + s y ^ 2) * (p z ^ 2 + q z ^ 2 + s z ^ 2) - (p y * p z + q y * q z + s y * s z) ^ 2 := by
        ring
    _ = (1 - inner ℝ x y ^ 2) * (1 - inner ℝ x z ^ 2) - (inner ℝ y z - inner ℝ x y * inner ℝ x z) ^ 2 := by
        rw [h1, h2, h3]
    _ = _ := by ring

/-- A statement on triples of distinct labels follows from the statement for the six orderings of every
increasing triple. -/
theorem tri_cases {P : Fin 10 → Fin 10 → Fin 10 → Prop}
    (h : ∀ a b c, a < b → b < c → P a b c ∧ P a c b ∧ P b a c ∧ P b c a ∧ P c a b ∧ P c b a) :
    ∀ i j k, Distinct3 i j k → P i j k := by
  intro i j k ⟨hij, hik, hjk⟩
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact (h i j k h1 h2).1
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · exact (h i k j h3 h2).2.1
      · exact (h k i j h3 h1).2.2.2.1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · exact (h j i k h1 h3).2.2.1
      · exact (h j k i h2 h3).2.2.2.2.1
    · exact (h k j i h2 h1).2.2.2.2.2

/-! ## The bound of a certificate -/

/-- **The typed three-point bound of a certificate.** -/
theorem cell_bound (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (hS : ∀ q, q < C.pats.length → SlackHolds C (C.pat q))
    (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1)
    (hI : ∀ i j : Fin 10, i ≠ j → InIv C (L.tyc i j) (inner ℝ (x i) (x j))) :
    dsum3 (fun i j k : Fin 10 => ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40)
      ≤ 6 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
        (pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j))) := by
  obtain ⟨hK, hq0, hdq, hns, htypes, hlens⟩ := certOk_eq C hC
  have hlen := lensOk_spec (C.K + 1) C.blocks hlens
  have hpair : ∀ i j : Fin 10, i ≠ j → pairChk C L i j = true := labOk_pair C L hL
  have htri : ∀ i j k : Fin 10, i < j → j < k → triChk C L i j k = true := labOk_tri C L hL
  have hty : ∀ i j : Fin 10, i ≠ j → L.tyc j i = L.tyc i j := fun i j hij =>
    (pairChk_eq C L i j (hpair i j hij)).1
  have htok : ∀ i j : Fin 10, i ≠ j → typeOk C (L.tyc i j) = true := fun i j hij =>
    typesAll_spec C C.nt htypes _ (pairChk_eq C L i j (hpair i j hij)).2.1
  have hsymm : ∀ i j : Fin 10, inner ℝ (x j) (x i) = inner ℝ (x i) (x j) := fun i j => real_inner_comm _ _
  have hself : ∀ i : Fin 10, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  -- the patterns of the triples
  have hpt : ∀ i j k : Fin 10, Distinct3 i j k →
      L.ptc j i k = L.ptc i j k ∧ L.ptc i k j = L.ptc i j k := by
    refine tri_cases (P := fun i j k => L.ptc j i k = L.ptc i j k ∧ L.ptc i k j = L.ptc i j k) ?_
    intro a b c hab hbc
    obtain ⟨-, ⟨e1, e2, e3, e4, e5⟩, -⟩ := triChk_eq C L a b c (htri a b c hab hbc)
    exact ⟨⟨e2, e1⟩, ⟨e4.trans e1.symm, e1.symm⟩, ⟨e2.symm, e3.trans e2.symm⟩,
      ⟨e5.trans e3.symm, e2.trans e3.symm⟩, ⟨e1.trans e4.symm, e5.trans e4.symm⟩,
      ⟨e3.trans e5.symm, e4.trans e5.symm⟩⟩
  -- the three families of `typed_sum`
  obtain ⟨S, hSdef⟩ : ∃ S : Fin 10 → Fin 10 → Fin 10 → ℝ, S = fun (i j k : Fin 10) =>
      if j = i ∨ k = i then 0 else
        sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k))
          (inner ℝ (x j) (x k)) := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : Fin 10 → Fin 10 → Fin 10 → ℝ, Pp = fun (i j k : Fin 10) =>
      psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Fin 10 → Fin 10 → ℝ, H = fun (i j : Fin 10) =>
      pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  have hS0 : ∀ i j k, (j = i ∨ k = i) → S i j k = 0 := by
    intro i j k h
    rw [hSdef]
    exact if_pos h
  have hS1 : ∀ i j k, j ≠ i → k ≠ i → S i j k
      = sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k))
        (inner ℝ (x j) (x k)) := by
    intro i j k hj hk
    rw [hSdef]
    exact if_neg (not_or.mpr ⟨hj, hk⟩)
  have hSsym : ∀ i j k, S i k j = S i j k := by
    intro i j k
    by_cases h : j = i ∨ k = i
    · rw [hS0 i j k h, hS0 i k j h.symm]
    · obtain ⟨hj, hk⟩ := not_or.mp h
      rw [hS1 i j k hj hk, hS1 i k j hk hj, sform_comm, hsymm j k]
  have hP1 : ∀ i j k, Pp i j k = psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j)) := by
    intro i j k
    rw [hPdef]
  have hPsym : ∀ i j k, Distinct3 i j k → Pp j i k = Pp i j k := by
    intro i j k ⟨hij, hik, hjk⟩
    rw [hP1, hP1, hty i j hij,
      ((pairChk_eq C L i j (hpair i j hij)).2.2.2.1 k k.isLt (fun h => hik (Fin.ext h.symm))
        (fun h => hjk (Fin.ext h.symm))).2, hsymm]
  -- positivity
  have hpos : ∀ i, 0 ≤ ∑ j, ∑ k, S i j k := by
    intro i
    rw [hSdef]
    exact sform_sum_nonneg C hK hlen (L.cl i) (fun j : Fin 10 => L.tyc i j) x hx i
      (fun j hj => (typeOk_eq C _ (htok i j (Ne.symm hj))).1)
  -- the equation of the shares
  have hshare : ∀ i j, i ≠ j → (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      = H i j - (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i) := by
    intro i j hij
    obtain ⟨-, -, hcl, hsd, hcn⟩ := pairChk_eq C L i j (hpair i j hij)
    obtain ⟨-, -, hm, -⟩ := typeOk_eq C _ (htok i j hij)
    have hH : H i j = pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)) := by
      rw [hHdef]
    rw [hS0 i i j (Or.inl rfl), hS0 i j i (Or.inr rfl), hS0 j j i (Or.inl rfl), hS0 j i j (Or.inr rfl),
      hS1 i j j (Ne.symm hij) (Ne.symm hij), hS1 j i i hij hij, hself, hself, hsymm i j, hty i j hij, hH]
    have e : ∀ k, (if i ≠ k ∧ j ≠ k then Pp i j k else 0)
        = (if i ≠ k ∧ j ≠ k then (fun s => psi C (L.tyc i j) s (inner ℝ (x i) (x j))) (L.sdc i j k) else 0) := by
      intro k
      rw [hP1]
    rw [sum_congr rfl (fun k _ => e k),
      sum_third C (L.tyc i j) (fun k : Fin 10 => L.sdc i j k) i j
        (fun k hki hkj => (hsd k k.isLt (fun h => hki (Fin.ext h)) (fun h => hkj (Fin.ext h))).1)
        (fun s hs => by
          rw [← hcn s hs, ← cnt_fin]
          congr 1
          ext k
          rw [mem_filter, mem_filter]
          constructor
          · rintro ⟨hu, h1, h2, h3⟩
            exact ⟨hu, (third_iff i j k (L.sdc i j k) s).mpr
              ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), h3⟩⟩
          · rintro ⟨hu, h⟩
            obtain ⟨h1, h2, h3⟩ := (third_iff i j k (L.sdc i j k) s).mp h
            exact ⟨hu, fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h), h3⟩)
        (fun s => psi C (L.tyc i j) s (inner ℝ (x i) (x j))),
      share_eq C _ _ hns hm]
    rcases hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      ring
    · rw [h1, h2]
      ring
  -- the inequalities of the patterns
  have hlam : ∀ i j k : Fin 10, Distinct3 i j k → ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40
      ≤ Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) := by
    obtain ⟨F, hFdef⟩ : ∃ F : Fin 10 → Fin 10 → Fin 10 → ℝ, F = fun i j k =>
        if Distinct3 i j k then Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) else 0 :=
      ⟨_, rfl⟩
    obtain ⟨c, hcdef⟩ : ∃ c : Fin 10 → Fin 10 → Fin 10 → ℝ, c = fun (i j k : Fin 10) =>
        if Distinct3 i j k then ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40 else 0 := ⟨_, rfl⟩
    have hF1 : ∀ i j k, Distinct3 i j k →
        F i j k = Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) := by
      intro i j k hd
      rw [hFdef]
      exact if_pos hd
    have hF0 : ∀ i j k, ¬ Distinct3 i j k → F i j k = 0 := by
      intro i j k hd
      rw [hFdef]
      exact if_neg hd
    have hc1 : ∀ i j k, Distinct3 i j k → c i j k = ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40 := by
      intro i j k hd
      rw [hcdef]
      exact if_pos hd
    have hc0 : ∀ i j k, ¬ Distinct3 i j k → c i j k = 0 := by
      intro i j k hd
      rw [hcdef]
      exact if_neg hd
    have hF12 : ∀ i j k, F j i k = F i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hF1 i j k hd, hF1 j i k ((distinct3_swap12 i j k).mpr hd), hPsym i j k hd, hSsym k i j]
        ring
      · rw [hF0 i j k hd, hF0 j i k (fun h => hd ((distinct3_swap12 i j k).mp h))]
    have hF23 : ∀ i j k, F i k j = F i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hF1 i j k hd, hF1 i k j ((distinct3_swap23 i j k).mpr hd),
          hPsym j k i ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩, hSsym i j k]
        ring
      · rw [hF0 i j k hd, hF0 i k j (fun h => hd ((distinct3_swap23 i j k).mp h))]
    have hc12 : ∀ i j k, c j i k = c i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hc1 i j k hd, hc1 j i k ((distinct3_swap12 i j k).mpr hd), (hpt i j k hd).1]
      · rw [hc0 i j k hd, hc0 j i k (fun h => hd ((distinct3_swap12 i j k).mp h))]
    have hc23 : ∀ i j k, c i k j = c i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hc1 i j k hd, hc1 i k j ((distinct3_swap23 i j k).mpr hd), (hpt i j k hd).2]
      · rw [hc0 i j k hd, hc0 i k j (fun h => hd ((distinct3_swap23 i j k).mp h))]
    -- an ordering that has the data of its pattern
    have hord : ∀ q : ℕ, SlackHolds C (C.pat q) → ∀ a b d : Fin 10, Distinct3 a b d →
        ordChk L (C.pat q) a b d = true → ((C.pat q).cst : ℝ) / 2 ^ 40 ≤ F a b d := by
      intro q hq a b d hd ho
      obtain ⟨hab, had, hbd⟩ := hd
      obtain ⟨c1, c2, c3, t1, t2, t3, s1, s2, s3⟩ := ordChk_eq L (C.pat q) a b d ho
      have key := hq (inner ℝ (x a) (x b)) (inner ℝ (x a) (x d)) (inner ℝ (x b) (x d))
        (by rw [← t1]; exact hI a b hab) (by rw [← t2]; exact hI a d had) (by rw [← t3]; exact hI b d hbd)
        (gram3_nonneg (hx a) (hx b) (hx d))
      unfold lam at key
      rw [← c1, ← c2, ← c3, ← t1, ← t2, ← t3, ← s1, ← s2, ← s3] at key
      rw [hF1 a b d ⟨hab, had, hbd⟩, hS1 a b d (Ne.symm hab) (Ne.symm had), hS1 b a d hab (Ne.symm hbd),
        hS1 d a b had hbd, hP1, hP1, hP1, hty a b hab, hty a d had, hty b d hbd, hsymm a b, hsymm a d, hsymm b d]
      exact key
    have hsorted : ∀ i j k, i < j → j < k → c i j k ≤ F i j k := by
      intro i j k hij hjk
      have hik := lt_trans hij hjk
      have hd : Distinct3 i j k := ⟨ne_of_lt hij, ne_of_lt hik, ne_of_lt hjk⟩
      obtain ⟨hlt, -, hor⟩ := triChk_eq C L i j k (htri i j k hij hjk)
      rw [hc1 i j k hd]
      have hq := hS _ hlt
      rcases hor with h | h | h | h | h | h
      · exact hord _ hq i j k hd h
      · have := hord _ hq i k j ⟨hd.2.1, hd.1, hd.2.2.symm⟩ h
        rwa [hF23 i j k] at this
      · have := hord _ hq j i k ⟨hd.1.symm, hd.2.2, hd.2.1⟩ h
        rwa [hF12 i j k] at this
      · have := hord _ hq j k i ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩ h
        rwa [hF23 j i k, hF12 i j k] at this
      · have := hord _ hq k i j ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩ h
        rwa [hF12 i k j, hF23 i j k] at this
      · have := hord _ hq k j i ⟨hd.2.2.symm, hd.2.1.symm, hd.1.symm⟩ h
        rwa [hF23 k i j, hF12 i k j, hF23 i j k] at this
    intro i j k hd
    have := sym_le F c hF12 hF23 hc12 hc23 hsorted i j k hd
    rwa [hc1 i j k hd, hF1 i j k hd] at this
  have main := typed_sum S Pp (fun (i j k : Fin 10) => ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40) H hpos hshare hlam
  have hdiag : ∑ i, S i i i = 0 := sum_eq_zero fun i _ => hS0 i i i (Or.inl rfl)
  have hHsym : ∀ i j, H i j = H j i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hHdef]
      show pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j))
        = pot (inner ℝ (x j) (x i)) - penR C (L.tyc j i) (inner ℝ (x j) (x i))
      rw [hsymm i j, hty i j hij]
  rw [hdiag, sum_ne_eq_two_mul_sum_lt H hHsym, hHdef] at main
  linarith

/-! ## The sum of the constants as a number of the kernel -/

theorem sumTo_eq (f : ℕ → ℤ) : ∀ n, sumTo f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, ← sumTo_eq f n]
    rfl

/-- The sum of the constants over the triples of distinct labels is the number `tripZ` of the kernel. -/
theorem tripZ_eq (C : Cert) (L : Lab) :
    dsum3 (fun i j k : Fin 10 => ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40) = (tripZ C L : ℝ) / 2 ^ 40 := by
  unfold tripZ dsum3 sum3
  rw [sumTo_eq, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sumTo_eq, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sumTo_eq, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, sum_div]
  refine sum_congr rfl fun k _ => ?_
  show (if Distinct3 i j k then ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40 else 0)
    = ((if (i : ℕ) ≠ j ∧ (i : ℕ) ≠ k ∧ (j : ℕ) ≠ k then (C.pat (L.ptc i j k)).cst else 0 : ℤ) : ℝ) / 2 ^ 40
  by_cases h : Distinct3 i j k
  · have h' : (i : ℕ) ≠ j ∧ (i : ℕ) ≠ k ∧ (j : ℕ) ≠ k :=
      ⟨fun e => h.1 (Fin.ext e), fun e => h.2.1 (Fin.ext e), fun e => h.2.2 (Fin.ext e)⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ ((i : ℕ) ≠ j ∧ (i : ℕ) ≠ k ∧ (j : ℕ) ≠ k) := by
      rintro ⟨h1, h2, h3⟩
      exact h ⟨fun e => h1 (congrArg Fin.val e), fun e => h2 (congrArg Fin.val e), fun e => h3 (congrArg Fin.val e)⟩
    rw [if_neg h, if_neg h']
    simp

/-- info: 'S3N10.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_bound

end S3N10
