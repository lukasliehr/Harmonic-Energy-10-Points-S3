module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import S3N10.Tree

/-!
# The slack of a pattern as a function of the inner products

The generic program over the real numbers defines the functions of a certificate:

* `varR C t w`: the variable of the pair type `t` at the inner product `w`;
* `sform C r β γ p q w`: the rooted form of the class `r` for the pair types `β`, `γ`;
* `penR C t w`: the penalty of the pair type; `pot w = 1 / (2 - 2 w)`: the potential;
* `psi C t s w`: the share `s` of the pair type `t`; the residual share `0` is defined by the equation of the
  shares;
* `lam C p u v t`: the slack of the pattern `p`.

`slackA_eq`: the polynomial `H` of the checker is `2 * S * D * (lam - cst / 2 ^ 40)`, and `gramA_eq`: the constraint
is `- q0³ * G * D`. Hence the statement of the checker (`PatHolds`) gives the inequality of the pattern on its
domain (`SlackHolds`, `slackHolds_of`).
-/

@[expose] public section

namespace S3N10

open Finset

/-! ## The real numbers as an algebra -/

@[simp] theorem algR_add (a b : ℝ) : (algR ℝ).add a b = a + b := rfl

@[simp] theorem algR_sub (a b : ℝ) : (algR ℝ).sub a b = a - b := rfl

@[simp] theorem algR_mul (a b : ℝ) : (algR ℝ).mul a b = a * b := rfl

@[simp] theorem algR_nat (k : ℕ) : (algR ℝ).nat k = (k : ℝ) := rfl

theorem algR_int (z : ℤ) : (algR ℝ).int z = (z : ℝ) := by
  cases z with
  | ofNat k =>
    show ((k : ℕ) : ℝ) = ((Int.ofNat k : ℤ) : ℝ)
    simp
  | negSucc k =>
    show ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = ((Int.negSucc k : ℤ) : ℝ)
    rw [Int.cast_negSucc]
    push_cast
    ring

theorem algR_imul (z : ℤ) (x : ℝ) : (algR ℝ).imul z x = (z : ℝ) * x := by
  cases z with
  | ofNat k =>
    show ((k : ℕ) : ℝ) * x = ((Int.ofNat k : ℤ) : ℝ) * x
    simp
  | negSucc k =>
    show ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * x = ((Int.negSucc k : ℤ) : ℝ) * x
    rw [Int.cast_negSucc]
    push_cast
    ring

/-! ## The constants of a certificate -/

theorem Cert.rise_pos : ∀ d k : ℕ, 0 < Cert.rise d k
  | 0, _ => Nat.one_pos
  | d + 1, k => Nat.mul_pos (Nat.succ_pos k) (Cert.rise_pos d (k + 1))

theorem Cert.kf_pos (C : Cert) (hq0 : 1 ≤ C.q0) : 0 < C.kf :=
  Nat.mul_pos (Cert.rise_pos _ _) (Nat.pow_pos hq0)

theorem Cert.c3_pos (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) : 0 < C.c3 :=
  Nat.mul_pos hdq (Nat.pow_pos hq0)

theorem Cert.c2_pos (C : Cert) (hq0 : 1 ≤ C.q0) : 0 < C.c2 :=
  Nat.mul_pos (C.kf_pos hq0) (Nat.pow_pos (by norm_num))

theorem Cert.c2_cast (C : Cert) : (C.c2 : ℝ) = (C.kf : ℝ) * 2 ^ 80 := by
  show ((C.kf * 2 ^ 80 : ℕ) : ℝ) = _
  push_cast
  ring

theorem Cert.c1_cast (C : Cert) : (C.c1 : ℝ) = (C.c2 : ℝ) * C.c3 * C.q0 := by
  show ((C.c2 * C.c3 * C.q0 : ℕ) : ℝ) = _
  push_cast
  ring

theorem Cert.c4_cast (C : Cert) : (C.c4 : ℝ) = (C.kf : ℝ) * 2 ^ 40 * C.c3 := by
  show ((C.kf * 2 ^ 40 * C.c3 : ℕ) : ℝ) = _
  push_cast
  ring

theorem Cert.fs_cast (C : Cert) : (C.fs : ℝ) = (C.kf : ℝ) * 2 ^ 40 * 840 * C.c3 := by
  show ((C.kf * 2 ^ 40 * 840 * C.c3 : ℕ) : ℝ) = _
  push_cast
  ring

/-! ## The functions of a certificate -/

/-- The potential. -/
noncomputable def pot (w : ℝ) : ℝ := 1 / (2 - 2 * w)

/-- The local coordinate of the inner product `w` in the interval of the pair type `t`. -/
noncomputable def loc (C : Cert) (t : ℕ) (w : ℝ) : ℝ := (C.q0 * w - ((C.iv t).1 : ℝ)) / ((C.iv t).2 : ℝ)

/-- The variable of the pair type `t` at the inner product `w`. -/
noncomputable def varR (C : Cert) (t : ℕ) (w : ℝ) : VarA ℝ := mkVar (algR ℝ) C t (loc C t w)

theorem varR_P (C : Cert) (t : ℕ) (w : ℝ) (hwid : 1 ≤ (C.iv t).2) : (varR C t w).P = C.q0 * w := by
  show (algR ℝ).add ((algR ℝ).int (C.iv t).1) ((algR ℝ).mul ((algR ℝ).nat (C.iv t).2) (loc C t w)) = _
  rw [algR_int]
  simp only [algR_add, algR_mul, algR_nat]
  unfold loc
  have h : ((C.iv t).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

theorem varR_d (C : Cert) (t : ℕ) (w : ℝ) (hwid : 1 ≤ (C.iv t).2) : (varR C t w).d = C.q0 - C.q0 * w := by
  show (algR ℝ).sub ((algR ℝ).nat C.q0) (varR C t w).P = _
  rw [varR_P C t w hwid]
  rfl

/-- The rooted form of the class `r` for the pair types `β`, `γ` at the inner products `p`, `q` with the root
and `w` between the two points. -/
noncomputable def sform (C : Cert) (r β γ : ℕ) (p q w : ℝ) : ℝ :=
  rootedA (algR ℝ) C r β γ (varR C β p) (varR C γ q) (C.q0 * w) / C.c2

/-- The penalty of the pair type `t`. -/
noncomputable def penR (C : Cert) (t : ℕ) (w : ℝ) : ℝ := penA (algR ℝ) C t (C.q0 * w) / C.c3

/-- The free share `s` of the pair type `t`. -/
noncomputable def freeR (C : Cert) (t s : ℕ) (w : ℝ) : ℝ :=
  lincomb (algR ℝ) (C.share t s) (tl (varR C t w).T) / 2 ^ 40

/-- The share `s` of the pair type `t`: the free share, or, for `s = 0`, the residual share that the equation
of the shares defines. -/
noncomputable def psi (C : Cert) (t s : ℕ) (w : ℝ) : ℝ :=
  if s = 0 then
    (pot w - penR C t w - sform C (C.tc t).1 t t w w 1 - sform C (C.tc t).2 t t w w 1
      - ∑ s' ∈ range C.ns, (if s' = s then 0 else (C.mult t s' : ℝ) * freeR C t s' w)) / C.mult t s
  else freeR C t s w

/-- The slack of the pattern `p`. -/
noncomputable def lam (C : Cert) (p : Pat) (u v t : ℝ) : ℝ :=
  psi C p.t1 p.s1 u + psi C p.t2 p.s2 v + psi C p.t3 p.s3 t
    - 2 * (sform C p.a p.t1 p.t2 u v t + sform C p.b p.t1 p.t3 u t v + sform C p.c p.t2 p.t3 v t u)

/-- The scale of the polynomial `H`. -/
noncomputable def SS (C : Cert) : ℝ := (C.c2 : ℝ) * 840 * C.c3

theorem SS_pos (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) : 0 < SS C := by
  unfold SS
  have h2 : (0 : ℝ) < C.c2 := by exact_mod_cast C.c2_pos hq0
  have h3 : (0 : ℝ) < C.c3 := by exact_mod_cast C.c3_pos hq0 hdq
  positivity

theorem othersGo_eq (C : Cert) (t s0 : ℕ) (Tt : List ℝ) : ∀ n : ℕ,
    othersGo (algR ℝ) C t s0 Tt n
      = ∑ s ∈ range n, (if s = s0 then 0 else (C.mult t s : ℝ) * lincomb (algR ℝ) (C.share t s) Tt)
  | 0 => by
    show ((0 : ℕ) : ℝ) = _
    simp
  | n + 1 => by
    rw [sum_range_succ, ← othersGo_eq C t s0 Tt n]
    show (algR ℝ).add (if n = s0 then (algR ℝ).nat 0
        else (algR ℝ).mul ((algR ℝ).nat (C.mult t n)) (lincomb (algR ℝ) (C.share t n) Tt))
      (othersGo (algR ℝ) C t s0 Tt n) = _
    by_cases h : n = s0
    · rw [if_pos h, if_pos h]
      simp only [algR_add, algR_nat]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      simp only [algR_add, algR_mul, algR_nat]
      ring

/-- **The share in the polynomial `H`.** -/
theorem shareA_eq (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) (t s : ℕ) (w : ℝ) (hw : w < 1) (Doth D : ℝ)
    (hD : D = (C.q0 - C.q0 * w) * Doth) (hwid : 1 ≤ (C.iv t).2)
    (hm : s = 0 → 1 ≤ C.mult t s ∧ 840 / C.mult t s * C.mult t s = 840) :
    shareA (algR ℝ) C t s (varR C t w) Doth D = 2 * SS C * D * psi C t s w := by
  have h2 : (C.c2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.c2_pos hq0).ne'
  have h3 : (C.c3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.c3_pos hq0 hdq).ne'
  have hk : (C.kf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.kf_pos hq0).ne'
  have hw2 : (2 : ℝ) - 2 * w ≠ 0 := by
    intro h
    linarith
  have hw1 : (1 : ℝ) - w ≠ 0 := by
    intro h
    linarith
  unfold shareA psi
  by_cases hc : s = 0
  · rw [if_pos hc, if_pos hc]
    obtain ⟨hm1, hm2⟩ := hm hc
    have hmr : (C.mult t s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk840 : ((840 / C.mult t s : ℕ) : ℝ) = 840 / (C.mult t s : ℝ) := by
      rw [eq_div_iff hmr]
      exact_mod_cast hm2
    simp only [algR_add, algR_sub, algR_mul, algR_nat]
    rw [varR_P C t w hwid, othersGo_eq, hk840]
    unfold penR sform freeR pot SS
    rw [mul_one]
    have hsum : ∑ s' ∈ range C.ns, (if s' = s then (0 : ℝ)
          else (C.mult t s' : ℝ) * (lincomb (algR ℝ) (C.share t s') (tl (varR C t w).T) / 2 ^ 40))
        = (∑ s' ∈ range C.ns, (if s' = s then (0 : ℝ)
          else (C.mult t s' : ℝ) * lincomb (algR ℝ) (C.share t s') (tl (varR C t w).T))) / 2 ^ 40 := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun s' _ => ?_
      split_ifs <;> ring
    rw [hsum, C.c1_cast, C.c4_cast, C.c2_cast, hD]
    generalize penA (algR ℝ) C t (↑C.q0 * w) = pe
    generalize rootedA (algR ℝ) C (C.tc t).1 t t (varR C t w) (varR C t w) ↑C.q0 = r1
    generalize rootedA (algR ℝ) C (C.tc t).2 t t (varR C t w) (varR C t w) ↑C.q0 = r2
    generalize (∑ s' ∈ range C.ns, (if s' = s then (0 : ℝ)
          else (C.mult t s' : ℝ) * lincomb (algR ℝ) (C.share t s') (tl (varR C t w).T))) = sm
    field_simp
    ring
  · rw [if_neg hc, if_neg hc]
    simp only [algR_mul, algR_nat]
    unfold freeR SS
    rw [C.fs_cast, C.c2_cast]
    push_cast
    ring

/-- **The polynomial `H` of a pattern.** -/
theorem slackA_eq (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) (p : Pat) (u v t : ℝ) (hu : u < 1) (hv : v < 1)
    (ht : t < 1) (h1 : 1 ≤ (C.iv p.t1).2) (h2 : 1 ≤ (C.iv p.t2).2) (h3 : 1 ≤ (C.iv p.t3).2)
    (hm1 : p.s1 = 0 → 1 ≤ C.mult p.t1 p.s1 ∧ 840 / C.mult p.t1 p.s1 * C.mult p.t1 p.s1 = 840)
    (hm2 : p.s2 = 0 → 1 ≤ C.mult p.t2 p.s2 ∧ 840 / C.mult p.t2 p.s2 * C.mult p.t2 p.s2 = 840)
    (hm3 : p.s3 = 0 → 1 ≤ C.mult p.t3 p.s3 ∧ 840 / C.mult p.t3 p.s3 * C.mult p.t3 p.s3 = 840) :
    slackA (algR ℝ) C p (loc C p.t1 u) (loc C p.t2 v) (loc C p.t3 t)
      = 2 * SS C * ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t))
        * (lam C p u v t - (p.cst : ℝ) / 2 ^ 40) := by
  have key : slackA (algR ℝ) C p (loc C p.t1 u) (loc C p.t2 v) (loc C p.t3 t)
      = shareA (algR ℝ) C p.t1 p.s1 (varR C p.t1 u) ((varR C p.t2 v).d * (varR C p.t3 t).d)
          ((varR C p.t1 u).d * (varR C p.t2 v).d * (varR C p.t3 t).d)
        + shareA (algR ℝ) C p.t2 p.s2 (varR C p.t2 v) ((varR C p.t1 u).d * (varR C p.t3 t).d)
          ((varR C p.t1 u).d * (varR C p.t2 v).d * (varR C p.t3 t).d)
        + shareA (algR ℝ) C p.t3 p.s3 (varR C p.t3 t) ((varR C p.t1 u).d * (varR C p.t2 v).d)
          ((varR C p.t1 u).d * (varR C p.t2 v).d * (varR C p.t3 t).d)
        - ((3360 * C.c3 : ℕ) : ℝ) * ((varR C p.t1 u).d * (varR C p.t2 v).d * (varR C p.t3 t).d)
          * (rootedA (algR ℝ) C p.a p.t1 p.t2 (varR C p.t1 u) (varR C p.t2 v) (varR C p.t3 t).P
            + rootedA (algR ℝ) C p.b p.t1 p.t3 (varR C p.t1 u) (varR C p.t3 t) (varR C p.t2 v).P
            + rootedA (algR ℝ) C p.c p.t2 p.t3 (varR C p.t2 v) (varR C p.t3 t) (varR C p.t1 u).P)
        - (algR ℝ).imul p.cst
          (((2 : ℕ) : ℝ) * ((varR C p.t1 u).d * (varR C p.t2 v).d * (varR C p.t3 t).d) * (C.fs : ℝ)) := rfl
  have hc2 : (C.c2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.c2_pos hq0).ne'
  have e1 := shareA_eq C hq0 hdq p.t1 p.s1 u hu ((C.q0 - C.q0 * v) * (C.q0 - C.q0 * t))
    ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) (by ring) h1 hm1
  have e2 := shareA_eq C hq0 hdq p.t2 p.s2 v hv ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * t))
    ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) (by ring) h2 hm2
  have e3 := shareA_eq C hq0 hdq p.t3 p.s3 t ht ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v))
    ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) (by ring) h3 hm3
  have r1 : rootedA (algR ℝ) C p.a p.t1 p.t2 (varR C p.t1 u) (varR C p.t2 v) (C.q0 * t)
      = C.c2 * sform C p.a p.t1 p.t2 u v t := by
    unfold sform
    field_simp
  have r2 : rootedA (algR ℝ) C p.b p.t1 p.t3 (varR C p.t1 u) (varR C p.t3 t) (C.q0 * v)
      = C.c2 * sform C p.b p.t1 p.t3 u t v := by
    unfold sform
    field_simp
  have r3 : rootedA (algR ℝ) C p.c p.t2 p.t3 (varR C p.t2 v) (varR C p.t3 t) (C.q0 * u)
      = C.c2 * sform C p.c p.t2 p.t3 v t u := by
    unfold sform
    field_simp
  rw [key, varR_d C p.t1 u h1, varR_d C p.t2 v h2, varR_d C p.t3 t h3, varR_P C p.t1 u h1, varR_P C p.t2 v h2,
    varR_P C p.t3 t h3, e1, e2, e3, r1, r2, r3, algR_imul]
  unfold lam SS
  rw [C.fs_cast, C.c2_cast]
  push_cast
  ring

/-- **The constraint of a pattern.** -/
theorem gramA_eq (C : Cert) (p : Pat) (u v t : ℝ) (h1 : 1 ≤ (C.iv p.t1).2) (h2 : 1 ≤ (C.iv p.t2).2)
    (h3 : 1 ≤ (C.iv p.t3).2) :
    gramA (algR ℝ) C p (loc C p.t1 u) (loc C p.t2 v) (loc C p.t3 t)
      = -((C.q0 : ℝ) ^ 3 * (1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2))
        * ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) := by
  have key : gramA (algR ℝ) C p (loc C p.t1 u) (loc C p.t2 v) (loc C p.t3 t)
      = ((C.q0 : ℝ) * ((varR C p.t1 u).P * (varR C p.t1 u).P + (varR C p.t2 v).P * (varR C p.t2 v).P
            + (varR C p.t3 t).P * (varR C p.t3 t).P)
          - (((C.q0 ^ 3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((varR C p.t1 u).P * (varR C p.t2 v).P * (varR C p.t3 t).P)))
        * ((varR C p.t1 u).d * (varR C p.t2 v).d * (varR C p.t3 t).d) := rfl
  rw [key, varR_d C p.t1 u h1, varR_d C p.t2 v h2, varR_d C p.t3 t h3, varR_P C p.t1 u h1, varR_P C p.t2 v h2,
    varR_P C p.t3 t h3]
  push_cast
  ring

/-! ## The inequality of a pattern -/

/-- The inner product `w` lies in the interval of the pair type `t`. -/
def InIv (C : Cert) (t : ℕ) (w : ℝ) : Prop :=
  ((C.iv t).1 : ℝ) ≤ C.q0 * w ∧ (C.q0 : ℝ) * w ≤ ((C.iv t).1 : ℝ) + ((C.iv t).2 : ℝ)

/-- **The inequality of a pattern**: the slack is at least the constant of the pattern, at the triples of inner
products in the intervals of the pair types whose Gram determinant is nonnegative. -/
def SlackHolds (C : Cert) (p : Pat) : Prop :=
  ∀ u v t : ℝ, InIv C p.t1 u → InIv C p.t2 v → InIv C p.t3 t → 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 →
    (p.cst : ℝ) / 2 ^ 40 ≤ lam C p u v t

theorem typeOk_eq (C : Cert) (t : ℕ) (h : typeOk C t = true) :
    1 ≤ (C.iv t).2 ∧ (C.iv t).1 + ((C.iv t).2 : ℤ) < (C.q0 : ℤ) ∧
      1 ≤ C.mult t 0 ∧ 840 / C.mult t 0 * C.mult t 0 = 840 := by
  unfold typeOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [Nat.ble_eq] at h1 h3
  have h2' := of_decide_eq_true h2
  exact ⟨h1, h2', h3, Nat.eq_of_beq_eq_true h4⟩

theorem InIv.lt_one {C : Cert} {t : ℕ} {w : ℝ} (h : InIv C t w) (hq0 : 1 ≤ C.q0)
    (hl : (C.iv t).1 + ((C.iv t).2 : ℤ) < (C.q0 : ℤ)) : w < 1 := by
  have hq : (0 : ℝ) < C.q0 := by exact_mod_cast hq0
  have h1 : (((C.iv t).1 + ((C.iv t).2 : ℤ) : ℤ) : ℝ) < ((C.q0 : ℤ) : ℝ) := by exact_mod_cast hl
  push_cast at h1
  have h2 : (C.q0 : ℝ) * w < C.q0 * 1 := by linarith [h.2]
  exact lt_of_mul_lt_mul_left h2 hq.le

theorem InIv.loc {C : Cert} {t : ℕ} {w : ℝ} (h : InIv C t w) (hwid : 1 ≤ (C.iv t).2) :
    0 ≤ loc C t w ∧ loc C t w ≤ 1 := by
  have hp : (0 : ℝ) < ((C.iv t).2 : ℝ) := by exact_mod_cast hwid
  unfold S3N10.loc
  constructor
  · exact div_nonneg (by linarith [h.1]) hp.le
  · rw [div_le_one hp]
    linarith [h.2]

/-- **From the statement of the checker to the inequality of the pattern.** -/
theorem slackHolds_of (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) (p : Pat) (p1 : typeOk C p.t1 = true)
    (p2 : typeOk C p.t2 = true) (p3 : typeOk C p.t3 = true) (h : PatHolds C p) : SlackHolds C p := by
  intro u v t hu hv ht hG
  obtain ⟨w1, l1, m1, n1⟩ := typeOk_eq C p.t1 p1
  obtain ⟨w2, l2, m2, n2⟩ := typeOk_eq C p.t2 p2
  obtain ⟨w3, l3, m3, n3⟩ := typeOk_eq C p.t3 p3
  have hu1 := hu.lt_one hq0 l1
  have hv1 := hv.lt_one hq0 l2
  have ht1 := ht.lt_one hq0 l3
  have hq : (0 : ℝ) < C.q0 := by exact_mod_cast hq0
  have hD : 0 < (C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t) := by
    have a1 : (0 : ℝ) < C.q0 - C.q0 * u := by nlinarith
    have a2 : (0 : ℝ) < C.q0 - C.q0 * v := by nlinarith
    have a3 : (0 : ℝ) < C.q0 - C.q0 * t := by nlinarith
    positivity
  have key := h (loc C p.t1 u) (loc C p.t2 v) (loc C p.t3 t) (hu.loc w1).1 (hu.loc w1).2 (hv.loc w2).1
    (hv.loc w2).2 (ht.loc w3).1 (ht.loc w3).2 (by
      rw [gramA_eq C p u v t w1 w2 w3]
      have : 0 ≤ (C.q0 : ℝ) ^ 3 * (1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) := mul_nonneg (by positivity) hG
      nlinarith)
  rw [slackA_eq C hq0 hdq p u v t hu1 hv1 ht1 w1 w2 w3
    (fun hc => by rw [hc]; exact ⟨m1, n1⟩) (fun hc => by rw [hc]; exact ⟨m2, n2⟩)
    (fun hc => by rw [hc]; exact ⟨m3, n3⟩)] at key
  have hS := SS_pos C hq0 hdq
  have hpos : 0 < 2 * SS C * ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) := by positivity
  have := (mul_nonneg_iff_of_pos_left hpos).mp key
  linarith

/-- info: 'S3N10.slackHolds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slackHolds_of

end S3N10
