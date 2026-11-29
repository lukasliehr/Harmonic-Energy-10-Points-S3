module

public import S3N10.Statement
public import S3N10.Tables
public import S3N10.Basic

/-!
# The two minimizers: the Petersen configuration and the two orthogonal pentagons

This file proves the statements of the theorem about the two configurations `Pstar` and `Qstar` of
`S3N10/Statement.lean`, and the rigidity of a tight frame.

* `dot_Pstar`, `dot_Qstar`: the inner products are those of the tables `gP` and `gQ` (`S3N10/Tables.lean`).
  A coordinate of `Pstar` is a rational number times `α = √(5 / 6)` (first three coordinates) or times
  `γ = √(1 / 6)` (fourth coordinate) (`Pstar_coord`), so an inner product is `5 / 6` times a rational number plus
  `1 / 6` times a rational number (`PstarInt_gram`). The inner product of two points of one pentagon of `Qstar`
  is the cosine of the difference of their angles, a multiple of `72°` (`cos_fifth`).
* `onSphere_Pstar`, `onSphere_Qstar`, `injective_Pstar`, `injective_Qstar`: each configuration consists of ten
  distinct points of the unit sphere.
* `energy_Pstar`, `energy_Qstar`: the energy is `45 / 2`. Two points of the unit sphere with the inner product
  `t` contribute `1 / (2 - 2 t)`. In `Pstar`, `15` pairs have `t = -2 / 3` and contribute `3 / 10` each, and `30`
  pairs have `t = 1 / 6` and contribute `3 / 5` each. In `Qstar`, `10` pairs have `t = cos 72°` and contribute
  `1 / 2 + √5 / 10` each, `10` pairs have `t = cos 144°` and contribute `1 / 2 - √5 / 10` each, and `25` pairs
  have `t = 0` and contribute `1 / 2` each.
* `frame_Pstar`, `frame_Qstar`: each configuration is a tight frame: `∑ i, x i a * x i b` is `5 / 2` for `a = b`
  and `0` otherwise.
* `pentaPerm`, `gQc_eq`: the table `gQc` (numbering along the pentagrams) is the table `gQ` (numbering along the
  pentagons) after the relabelling `pentaPerm`.
* `not_congruent_PQ`: `Qstar` does not arise from `Pstar` by an orthogonal map and a relabelling, because `0` is
  an inner product of two points of `Qstar` and not of two points of `Pstar`.
* `congruent_of_gram` (rigidity): a configuration `x` that has, after a relabelling, the inner products of a
  tight frame `A` arises from `A` by an orthogonal map and a relabelling. The proof: let `A` and `X` be the
  matrices whose rows are the points of the two configurations, so `Aᵀ A = 5 / 2` and `X Xᵀ = A Aᵀ`. Then
  `U = (2 / 5) Xᵀ A` is orthogonal, and `Z = X - A Uᵀ` satisfies `Z Zᵀ = 0`, so `X = A Uᵀ`.
* `congruent_Pstar_of_inner`, `congruent_Qstar_of_inner`: the rigidity for the two minimizers, in the form in
  which the theorem uses it: a configuration of points of the unit sphere whose relabelling has the inner
  products `gP i j`, or `gQc i j`, for all pairs `i < j`, arises from `Pstar`, or from `Qstar`, by an orthogonal
  map and a relabelling.
-/

@[expose] public section

namespace S3N10

open Finset

/-! ## Unit vectors and orthogonal matrices -/

/-- The squared distance of two unit vectors `u`, `v` is `2 - 2 ⟪u, v⟫`. -/
theorem sq_dist_of_unit (u v : Fin 4 → ℝ) (hu : ∑ k, u k ^ 2 = 1) (hv : ∑ k, v k ^ 2 = 1) :
    ∑ k, (u k - v k) ^ 2 = 2 - 2 * ∑ k, u k * v k := by
  simp only [Fin.sum_univ_four] at hu hv ⊢
  linear_combination hu + hv

/-- An orthogonal matrix preserves the inner product. -/
theorem dot_mulVec (U : Matrix (Fin 4) (Fin 4) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (v w : Fin 4 → ℝ) : ∑ c, U.mulVec v c * U.mulVec w c = ∑ c, v c * w c := by
  have h1 : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hU
  have h2 : dotProduct (U.mulVec v) (U.mulVec w) = dotProduct v w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact h2

/-- The inner product of two points of Euclidean space in coordinates. -/
theorem inner_pt (x : Fin 10 → Fin 4 → ℝ) (i j : Fin 10) :
    inner ℝ (pt x i) (pt x j) = ∑ k, x i k * x j k := by
  unfold pt
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ## The Petersen configuration -/

/-- Twice the rational factors of the coordinates of `Pstar`. -/
def PstarInt : Fin 10 → Fin 4 → ℤ :=
  ![![2, 0, 0, -2], ![0, 2, 0, -2], ![0, 0, 2, -2], ![1, 1, 1, 3], ![0, 0, -2, -2], ![0, -2, 0, -2],
    ![1, -1, -1, 3], ![-2, 0, 0, -2], ![-1, 1, -1, 3], ![-1, -1, 1, 3]]

/-- The irrational factors of the coordinates of `Pstar`: `α = √(5 / 6)` for the first three coordinates and
`γ = √(1 / 6)` for the fourth. -/
noncomputable def PstarRoot : Fin 4 → ℝ := ![√(5 / 6), √(5 / 6), √(5 / 6), √(1 / 6)]

/-- The coordinates of `Pstar`: rational numbers times `α` or `γ`. -/
theorem Pstar_coord (i : Fin 10) (k : Fin 4) : Pstar i k = PstarInt i k / 2 * PstarRoot k := by
  fin_cases i <;> fin_cases k <;> simp [Pstar, PstarInt, PstarRoot] <;> ring

private theorem alpha_sq : (√(5 / 6) : ℝ) * √(5 / 6) = 5 / 6 := Real.mul_self_sqrt (by norm_num)

private theorem gamma_sq : (√(1 / 6) : ℝ) * √(1 / 6) = 1 / 6 := Real.mul_self_sqrt (by norm_num)

/-- The inner products of the rational factors, with the weights `α² = 5 / 6` and `γ² = 1 / 6`, in units of
`1 / 24`: they are `24` on the diagonal, `-16` for the pairs of the Petersen graph and `4` otherwise. -/
theorem PstarInt_gram : ∀ i j : Fin 10,
    5 * (PstarInt i 0 * PstarInt j 0 + PstarInt i 1 * PstarInt j 1 + PstarInt i 2 * PstarInt j 2)
        + PstarInt i 3 * PstarInt j 3
      = if i = j then 24 else if gadj petersenCode i j then -16 else 4 := by
  decide +kernel

/-- The frame sums of the rational factors. -/
theorem PstarInt_frame : ∀ a b : Fin 4,
    ∑ i, PstarInt i a * PstarInt i b = if a = b then (if a = 3 then 60 else 12) else 0 := by
  decide +kernel

theorem gP_self (i : Fin 10) : gP i i = 1 := by
  unfold gP
  rw [if_pos rfl]

theorem gP_ne_one {i j : Fin 10} (h : i ≠ j) : gP i j ≠ 1 := by
  unfold gP
  rw [if_neg h]
  split_ifs <;> norm_num

theorem gP_ne_zero (i j : Fin 10) : gP i j ≠ 0 := by
  unfold gP
  split_ifs <;> norm_num

private theorem gP_cast (i j : Fin 10) :
    ((gP i j : ℚ) : ℝ) = ((if i = j then 24 else if gadj petersenCode i j then -16 else 4 : ℤ) : ℝ) / 24 := by
  unfold gP
  split_ifs <;> norm_num

/-- **The inner products of the Petersen configuration.** -/
theorem dot_Pstar (i j : Fin 10) : ∑ k, Pstar i k * Pstar j k = ((gP i j : ℚ) : ℝ) := by
  have c0 : PstarRoot 0 = √(5 / 6) := rfl
  have c1 : PstarRoot 1 = √(5 / 6) := rfl
  have c2 : PstarRoot 2 = √(5 / 6) := rfl
  have c3 : PstarRoot 3 = √(1 / 6) := rfl
  rw [gP_cast, ← PstarInt_gram i j]
  simp only [Fin.sum_univ_four, Pstar_coord, c0, c1, c2, c3]
  push_cast
  linear_combination
    (((PstarInt i 0 : ℝ) * PstarInt j 0 + PstarInt i 1 * PstarInt j 1 + PstarInt i 2 * PstarInt j 2) / 4)
        * alpha_sq
      + ((PstarInt i 3 : ℝ) * PstarInt j 3 / 4) * gamma_sq

theorem gP_comm (i j : Fin 10) : gP i j = gP j i := by
  refine Rat.cast_injective (α := ℝ) ?_
  rw [← dot_Pstar, ← dot_Pstar]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **The points of the Petersen configuration lie on the unit sphere.** -/
theorem onSphere_Pstar : OnSphere Pstar := by
  intro i
  have h := dot_Pstar i i
  rw [gP_self, Rat.cast_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => sq (Pstar i k)

/-- **The points of the Petersen configuration are distinct.** -/
theorem injective_Pstar : Function.Injective Pstar := by
  intro i j hij
  by_contra hne
  have h : ((gP i j : ℚ) : ℝ) = ((gP i i : ℚ) : ℝ) := by
    rw [← dot_Pstar i j, ← dot_Pstar i i, hij]
  rw [gP_self] at h
  exact gP_ne_one hne (Rat.cast_injective h)

/-- **The energy of the Petersen configuration is `45 / 2`.** -/
theorem energy_Pstar : energy Pstar = 45 / 2 := by
  have e : ∀ i j : Fin 10,
      (1 : ℝ) / ∑ k, (Pstar i k - Pstar j k) ^ 2 = 1 / (2 - 2 * ((gP i j : ℚ) : ℝ)) := by
    intro i j
    rw [sq_dist_of_unit _ _ (onSphere_Pstar i) (onSphere_Pstar j), dot_Pstar]
  have s : (∑ i : Fin 10, ∑ j with i < j, (1 / (2 - 2 * gP i j) : ℚ)) = 45 / 2 := by decide +kernel
  have s' := congrArg (Rat.cast : ℚ → ℝ) s
  push_cast at s'
  unfold energy
  simp only [e]
  exact s'

/-- **The Petersen configuration is a tight frame.** -/
theorem frame_Pstar (a b : Fin 4) : ∑ i, Pstar i a * Pstar i b = if a = b then 5 / 2 else 0 := by
  have h : ∑ i, Pstar i a * Pstar i b
      = ((∑ i, PstarInt i a * PstarInt i b : ℤ) : ℝ) / 4 * (PstarRoot a * PstarRoot b) := by
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pstar_coord, Pstar_coord]
    ring
  rw [h, PstarInt_frame]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl]
    by_cases h3 : a = 3
    · subst h3
      rw [if_pos rfl]
      have c3 : PstarRoot 3 = √(1 / 6) := rfl
      rw [c3, gamma_sq]
      norm_num
    · rw [if_neg h3]
      have ca : PstarRoot a = √(5 / 6) := by
        fin_cases a
        · rfl
        · rfl
        · rfl
        · exact absurd rfl h3
      rw [ca, alpha_sq]
      norm_num
  · rw [if_neg hab, if_neg hab]
    norm_num

/-! ## The two orthogonal pentagons -/

private theorem sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `cos 72° = (√5 - 1) / 4` -/
theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8) * sqrt5_sq

/-- `cos 144° = -(√5 + 1) / 4` -/
theorem cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(√5 + 1) / 4 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

/-- The value of `cos (2 π d / 5)` for a natural number `d`. -/
noncomputable def cosFifth (d : ℕ) : ℝ :=
  if d % 5 = 0 then 1 else if d % 5 = 1 ∨ d % 5 = 4 then (√5 - 1) / 4 else -(√5 + 1) / 4

/-- The angles `2 π n / 5` for `n = 0, …, 4`: the last two are `2 π` minus the angles for `n = 2` and `n = 1`. -/
private theorem angle_fifth :
    2 * Real.pi * ((0 : ℕ) : ℝ) / 5 = 0 ∧ 2 * Real.pi * ((1 : ℕ) : ℝ) / 5 = 2 * Real.pi / 5 ∧
      2 * Real.pi * ((2 : ℕ) : ℝ) / 5 = 4 * Real.pi / 5 ∧
      2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 ∧
      2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem cos_fifth (d : ℕ) : Real.cos (2 * Real.pi * d / 5) = cosFifth d := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := angle_fifth
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 5 ∧ d = r + 5 * q :=
    ⟨d / 5, d % 5, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div d 5).symm⟩
  have h1 : Real.cos (2 * Real.pi * ((r + 5 * q : ℕ) : ℝ) / 5) = Real.cos (2 * Real.pi * r / 5) := by
    rw [← Real.cos_add_nat_mul_two_pi (2 * Real.pi * r / 5) q]
    congr 1
    push_cast
    ring
  have h2 : cosFifth (r + 5 * q) = cosFifth r := by
    unfold cosFifth
    rw [Nat.add_mul_mod_self_left]
  rw [h1, h2]
  interval_cases r
  · rw [e0, Real.cos_zero]
    simp [cosFifth]
  · rw [e1, cos_two_pi_div_five]
    simp [cosFifth]
  · rw [e2, cos_four_pi_div_five]
    simp [cosFifth]
  · rw [e3, Real.cos_two_pi_sub, cos_four_pi_div_five]
    simp [cosFifth]
  · rw [e4, Real.cos_two_pi_sub, cos_two_pi_div_five]
    simp [cosFifth]

/-- The inner product of the points of the unit circle at the angles `2 π a / 5` and `2 π b / 5`. -/
theorem cos_mul_add_sin_mul (a b : ℕ) (hb : b ≤ 10) :
    Real.cos (2 * Real.pi * a / 5) * Real.cos (2 * Real.pi * b / 5)
      + Real.sin (2 * Real.pi * a / 5) * Real.sin (2 * Real.pi * b / 5) = cosFifth (a + 10 - b) := by
  rw [← Real.cos_sub, ← cos_fifth,
    ← Real.cos_add_nat_mul_two_pi (2 * Real.pi * a / 5 - 2 * Real.pi * b / 5) 2]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem Qstar_of_lt {n : Fin 10} (h : n.val < 5) :
    Qstar n = ![Real.cos (2 * Real.pi * n.val / 5), Real.sin (2 * Real.pi * n.val / 5), 0, 0] :=
  if_pos h

theorem Qstar_of_not_lt {n : Fin 10} (h : ¬ n.val < 5) :
    Qstar n
      = ![0, 0, Real.cos (2 * Real.pi * (n.val - 5 : ℕ) / 5), Real.sin (2 * Real.pi * (n.val - 5 : ℕ) / 5)] :=
  if_neg h

private theorem dot_vec4 (a b c d a' b' c' d' : ℝ) :
    ∑ k, (![a, b, c, d] : Fin 4 → ℝ) k * (![a', b', c', d'] : Fin 4 → ℝ) k
      = a * a' + b * b' + c * c' + d * d' := by
  simp [Fin.sum_univ_four]

private theorem blt_eq_iff (a b : ℕ) : Nat.blt a 5 = Nat.blt b 5 ↔ (a < 5 ↔ b < 5) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]

theorem gQ_eq (i j : Fin 10) :
    gQ i j = if Nat.blt i 5 = Nat.blt j 5 then cosFifth (i.val + 10 - j.val) else 0 := rfl

/-- **The inner products of the two orthogonal pentagons.** -/
theorem dot_Qstar (i j : Fin 10) : ∑ k, Qstar i k * Qstar j k = gQ i j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [gQ_eq]
  by_cases hi5 : i.val < 5 <;> by_cases hj5 : j.val < 5
  · rw [Qstar_of_lt hi5, Qstar_of_lt hj5, dot_vec4, if_pos ((blt_eq_iff _ _).2 (iff_of_true hi5 hj5))]
    simp only [mul_zero, add_zero]
    exact cos_mul_add_sin_mul _ _ (by omega)
  · rw [Qstar_of_lt hi5, Qstar_of_not_lt hj5, dot_vec4,
      if_neg (fun h => hj5 (((blt_eq_iff _ _).1 h).1 hi5))]
    ring
  · rw [Qstar_of_not_lt hi5, Qstar_of_lt hj5, dot_vec4,
      if_neg (fun h => hi5 (((blt_eq_iff _ _).1 h).2 hj5))]
    ring
  · rw [Qstar_of_not_lt hi5, Qstar_of_not_lt hj5, dot_vec4,
      if_pos ((blt_eq_iff _ _).2 (iff_of_false hi5 hj5))]
    simp only [zero_mul, zero_add]
    rw [cos_mul_add_sin_mul _ _ (by omega),
      show i.val - 5 + 10 - (j.val - 5) = i.val + 10 - j.val by omega]

theorem gQ_comm (i j : Fin 10) : gQ i j = gQ j i := by
  rw [← dot_Qstar, ← dot_Qstar]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem gQ_self (i : Fin 10) : gQ i i = 1 := by
  rw [gQ_eq, if_pos rfl, Nat.add_sub_cancel_left]
  simp [cosFifth]

theorem gQ_ne_one {i j : Fin 10} (h : i ≠ j) : gQ i j ≠ 1 := by
  have h5 := sqrt5_sq
  have h0 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  unfold gQ
  split_ifs with hb hd h1
  · have hb' := (blt_eq_iff _ _).1 hb
    omega
  · intro e
    nlinarith
  · intro e
    nlinarith
  · norm_num

/-- **The points of the two orthogonal pentagons lie on the unit sphere.** -/
theorem onSphere_Qstar : OnSphere Qstar := by
  intro i
  have h := dot_Qstar i i
  rw [gQ_self] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => sq (Qstar i k)

/-- **The points of the two orthogonal pentagons are distinct.** -/
theorem injective_Qstar : Function.Injective Qstar := by
  intro i j hij
  by_contra hne
  have h : gQ i j = gQ i i := by
    rw [← dot_Qstar i j, ← dot_Qstar i i, hij]
  rw [gQ_self] at h
  exact gQ_ne_one hne h

/-- The sign of `√5 / 10` in the contribution `1 / (2 - 2 gQ i j) = 1 / 2 ± √5 / 10` of two points of one
pentagon, and `0` for two points of different pentagons. -/
private def potSign (i j : Fin 10) : ℤ :=
  if Nat.blt i 5 = Nat.blt j 5 then
    (if (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4 then 1 else -1)
  else 0

private theorem pot_cos_72 : 1 / (2 - 2 * ((√5 - 1) / 4)) = 1 / 2 + √5 / 10 := by
  have h5 := sqrt5_sq
  have hlt : (√5 : ℝ) < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [div_eq_iff (by linarith)]
  linear_combination (1 / 20) * h5

private theorem pot_cos_144 : 1 / (2 - 2 * (-(√5 + 1) / 4)) = 1 / 2 - √5 / 10 := by
  have h5 := sqrt5_sq
  have h0 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  rw [div_eq_iff (by linarith)]
  linear_combination (1 / 20) * h5

private theorem pot_gQ {i j : Fin 10} (h : i < j) :
    1 / (2 - 2 * gQ i j) = 1 / 2 + (potSign i j : ℝ) * (√5 / 10) := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := h
  unfold gQ potSign
  by_cases hb : Nat.blt i 5 = Nat.blt j 5
  · have hb' := (blt_eq_iff _ _).1 hb
    rw [if_pos hb, if_pos hb, if_neg (by omega)]
    by_cases h1 : (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4
    · rw [if_pos h1, if_pos h1, pot_cos_72]
      push_cast
      ring
    · rw [if_neg h1, if_neg h1, pot_cos_144]
      push_cast
      ring
  · rw [if_neg hb, if_neg hb]
    norm_num

/-- **The energy of the two orthogonal pentagons is `45 / 2`.** -/
theorem energy_Qstar : energy Qstar = 45 / 2 := by
  have e : ∀ i j : Fin 10, i < j →
      (1 : ℝ) / ∑ k, (Qstar i k - Qstar j k) ^ 2 = 1 / 2 + (potSign i j : ℝ) * (√5 / 10) := by
    intro i j hij
    rw [sq_dist_of_unit _ _ (onSphere_Qstar i) (onSphere_Qstar j), dot_Qstar, pot_gQ hij]
  have s1 : ∑ i : Fin 10, ∑ j with i < j, potSign i j = 0 := by decide +kernel
  have s2 : ∑ i : Fin 10, ∑ j with i < j, (1 / 2 : ℚ) = 45 / 2 := by decide +kernel
  unfold energy
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => e i j (Finset.mem_filter.1 hj).2]
  calc ∑ i : Fin 10, ∑ j with i < j, (1 / 2 + (potSign i j : ℝ) * (√5 / 10))
      = ((∑ i : Fin 10, ∑ j with i < j, (1 / 2 : ℚ) : ℚ) : ℝ)
        + ((∑ i : Fin 10, ∑ j with i < j, potSign i j : ℤ) : ℝ) * (√5 / 10) := by
        push_cast
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
    _ = 45 / 2 := by
        rw [s1, s2]
        norm_num

/-- Two regular pentagons in two orthogonal planes, for given values `c₁ = cos 72°`, `s₁ = sin 72°`,
`c₂ = cos 144°`, `s₂ = sin 144°`: the vertices of a pentagon are `(1, 0)`, `(c₁, s₁)`, `(c₂, s₂)`, `(c₂, -s₂)`
and `(c₁, -s₁)`. -/
def pentagons (c₁ s₁ c₂ s₂ : ℝ) : Fin 10 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![c₁, s₁, 0, 0], ![c₂, s₂, 0, 0], ![c₂, -s₂, 0, 0], ![c₁, -s₁, 0, 0],
    ![0, 0, 1, 0], ![0, 0, c₁, s₁], ![0, 0, c₂, s₂], ![0, 0, c₂, -s₂], ![0, 0, c₁, -s₁]]

private theorem Qstar_first (n : ℕ) (h : n < 5) :
    Qstar ⟨n, by omega⟩ = ![Real.cos (2 * Real.pi * n / 5), Real.sin (2 * Real.pi * n / 5), 0, 0] :=
  if_pos h

private theorem Qstar_second (n : ℕ) (h : n < 5) :
    Qstar ⟨n + 5, by omega⟩ = ![0, 0, Real.cos (2 * Real.pi * n / 5), Real.sin (2 * Real.pi * n / 5)] := by
  unfold Qstar
  rw [if_neg (by simp)]
  simp

/-- The coordinates of the points of `Qstar`. -/
theorem Qstar_eq_pentagons :
    Qstar = pentagons (Real.cos (2 * Real.pi / 5)) (Real.sin (2 * Real.pi / 5))
      (Real.cos (4 * Real.pi / 5)) (Real.sin (4 * Real.pi / 5)) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := angle_fifth
  funext n
  fin_cases n
  · refine (Qstar_first 0 (by norm_num)).trans ?_
    rw [e0, Real.cos_zero, Real.sin_zero]
    rfl
  · refine (Qstar_first 1 (by norm_num)).trans ?_
    rw [e1]
    rfl
  · refine (Qstar_first 2 (by norm_num)).trans ?_
    rw [e2]
    rfl
  · refine (Qstar_first 3 (by norm_num)).trans ?_
    rw [e3, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    rfl
  · refine (Qstar_first 4 (by norm_num)).trans ?_
    rw [e4, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    rfl
  · refine (Qstar_second 0 (by norm_num)).trans ?_
    rw [e0, Real.cos_zero, Real.sin_zero]
    rfl
  · refine (Qstar_second 1 (by norm_num)).trans ?_
    rw [e1]
    rfl
  · refine (Qstar_second 2 (by norm_num)).trans ?_
    rw [e2]
    rfl
  · refine (Qstar_second 3 (by norm_num)).trans ?_
    rw [e3, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    rfl
  · refine (Qstar_second 4 (by norm_num)).trans ?_
    rw [e4, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    rfl

/-- Two pentagons in two orthogonal planes form a tight frame if `c₁² + c₂² = 3 / 4`. -/
theorem frame_pentagons (c₁ s₁ c₂ s₂ : ℝ) (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hc : c₁ ^ 2 + c₂ ^ 2 = 3 / 4) (a b : Fin 4) :
    ∑ i, pentagons c₁ s₁ c₂ s₂ i a * pentagons c₁ s₁ c₂ s₂ i b = if a = b then 5 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pentagons, Fin.sum_univ_succ] <;> linarith

/-- **The two orthogonal pentagons are a tight frame.** -/
theorem frame_Qstar (a b : Fin 4) : ∑ i, Qstar i a * Qstar i b = if a = b then 5 / 2 else 0 := by
  rw [Qstar_eq_pentagons]
  refine frame_pentagons _ _ _ _ (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) ?_ a b
  rw [cos_two_pi_div_five, cos_four_pi_div_five]
  linear_combination (1 / 8) * sqrt5_sq

/-! ## The numbering along the pentagrams -/

/-- The relabelling that turns the numbering along the pentagons into the numbering along the pentagrams:
`k ↦ 2 k mod 5` for `k < 5`, and `k ↦ 5 + (2 (k - 5) mod 5)` for `k ≥ 5`. -/
def pentaPerm : Equiv.Perm (Fin 10) where
  toFun := ![0, 2, 4, 1, 3, 5, 7, 9, 6, 8]
  invFun := ![0, 3, 1, 4, 2, 5, 8, 6, 9, 7]
  left_inv := by
    intro i
    revert i
    decide
  right_inv := by
    intro i
    revert i
    decide

theorem pentaPerm_val (k : Fin 10) :
    (pentaPerm k).val = if k.val < 5 then 2 * k.val % 5 else 5 + 2 * (k.val - 5) % 5 := by
  revert k
  decide

/-- The inner products of the two orthogonal pentagons in the numbering along the pentagrams. -/
theorem gQc_eq (i j : Fin 10) : gQc i j = gQ (pentaPerm i) (pentaPerm j) := by
  have h1 : ∀ i : Fin 10, Nat.blt (pentaPerm i) 5 = Nat.blt i 5 := by decide +kernel
  have h2 : ∀ i j : Fin 10,
      ((pentaPerm i).val + 10 - (pentaPerm j).val) % 5 = (2 * ((i.val + 10 - j.val) % 5)) % 5 := by
    decide +kernel
  have hr : (i.val + 10 - j.val) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold gQc gQ
  rw [h1, h1, h2]
  generalize (i.val + 10 - j.val) % 5 = r at hr ⊢
  interval_cases r <;> simp

theorem gQc_comm (i j : Fin 10) : gQc i j = gQc j i := by
  rw [gQc_eq, gQc_eq, gQ_comm]

theorem gQc_self (i : Fin 10) : gQc i i = 1 := by
  rw [gQc_eq, gQ_self]

/-- The inner products of the two orthogonal pentagons, relabelled along the pentagrams. -/
theorem dot_Qstar_pentaPerm (i j : Fin 10) :
    ∑ k, Qstar (pentaPerm i) k * Qstar (pentaPerm j) k = gQc i j := by
  rw [dot_Qstar, gQc_eq]

/-! ## The two configurations are not congruent -/

/-- **The two orthogonal pentagons do not arise from the Petersen configuration by an orthogonal map and a
relabelling.** -/
theorem not_congruent_PQ : ¬ Congruent Pstar Qstar := by
  rintro ⟨U, hU, σ, h⟩
  have h1 : ∑ k, Qstar 0 k * Qstar 5 k = ((gP (σ 0) (σ 5) : ℚ) : ℝ) := by
    rw [h 0, h 5, dot_mulVec U hU, dot_Pstar]
  have h2 : gQ 0 5 = 0 := by
    unfold gQ
    rw [if_neg (by decide)]
  rw [dot_Qstar, h2] at h1
  exact gP_ne_zero (σ 0) (σ 5) (by exact_mod_cast h1.symm)

/-! ## Rigidity -/

/-- **Rigidity**: a configuration with the Gram matrix of a tight frame `A` (after a relabelling) is congruent
to `A`. -/
theorem congruent_of_gram (A x : Fin 10 → Fin 4 → ℝ)
    (hA : ∀ a b : Fin 4, ∑ i, A i a * A i b = if a = b then 5 / 2 else 0)
    (μ : Equiv.Perm (Fin 10)) (hG : ∀ i j, ∑ k, x (μ i) k * x (μ j) k = ∑ k, A i k * A j k) :
    Congruent A x := by
  -- the matrices of the two configurations: the rows are the points
  obtain ⟨Am, hAm⟩ : ∃ Am : Matrix (Fin 10) (Fin 4) ℝ, Am = Matrix.of A := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin 10) (Fin 4) ℝ, X = Matrix.of fun i => x (μ i) := ⟨_, rfl⟩
  have h1 : Am.transpose * Am = (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hAm]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [hA]
    split_ifs <;> simp
  have h2 : X * X.transpose = Am * Am.transpose := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, hAm, hX]
    exact hG i j
  -- `W = Aᵀ X`, and `U = (2 / 5) Wᵀ`
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin 4) (Fin 4) ℝ, W = Am.transpose * X := ⟨_, rfl⟩
  have hWt : W.transpose = X.transpose * Am := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hXW : X * W.transpose = (5 / 2 : ℝ) • Am := by
    rw [hWt, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_one]
  have hWX : W * X.transpose = (5 / 2 : ℝ) • Am.transpose := by
    have h := congrArg Matrix.transpose hXW
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] at h
  have hWW : W * W.transpose = (25 / 4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    calc W * W.transpose = Am.transpose * (X * W.transpose) := by rw [hW, Matrix.mul_assoc]
      _ = (25 / 4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        rw [hXW, Matrix.mul_smul, h1, smul_smul]
        norm_num
  -- `U` is orthogonal
  have hU : ((2 / 5 : ℝ) • W.transpose).transpose * ((2 / 5 : ℝ) • W.transpose) = 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, hWW, smul_smul,
      smul_smul]
    norm_num
  -- `Z = X - (2 / 5) A W` satisfies `Z Zᵀ = 0`
  have e1 : X * (Am * W).transpose = (5 / 2 : ℝ) • (Am * Am.transpose) := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hXW, Matrix.smul_mul]
  have e2 : Am * W * X.transpose = (5 / 2 : ℝ) • (Am * Am.transpose) := by
    rw [Matrix.mul_assoc, hWX, Matrix.mul_smul]
  have e3 : Am * W * (Am * W).transpose = (25 / 4 : ℝ) • (Am * Am.transpose) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hZ : (X - (2 / 5 : ℝ) • (Am * W)) * (X - (2 / 5 : ℝ) • (Am * W)).transpose = 0 := by
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul]
    rw [h2, e1, e2, e3]
    module
  have hZ0 : X - (2 / 5 : ℝ) • (Am * W) = 0 := by
    ext i k
    have h := congrFun (congrFun hZ i) i
    rw [Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply, Matrix.zero_apply] at h
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h k (Finset.mem_univ k))
  have hXeq : X = (2 / 5 : ℝ) • (Am * W) := sub_eq_zero.1 hZ0
  -- the orthogonal matrix and the permutation
  refine ⟨(2 / 5 : ℝ) • W.transpose, (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).2 hU, μ.symm, fun i => ?_⟩
  funext c
  have h := congrFun (congrFun hXeq (μ.symm i)) c
  rw [hX, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.smul_apply, Matrix.mul_apply, hAm] at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- **Rigidity of the Petersen configuration.** A configuration of points of the unit sphere whose relabelling
has the inner products `gP`, for the pairs `i < j`, arises from the Petersen configuration by an orthogonal map
and a relabelling. -/
theorem congruent_Pstar_of_inner {x : Fin 10 → Fin 4 → ℝ} (hx : OnSphere x) (μ : Equiv.Perm (Fin 10))
    (h : ∀ i j, i < j → inner ℝ (pt x (μ i)) (pt x (μ j)) = ((gP i j : ℚ) : ℝ)) : Congruent Pstar x := by
  refine congruent_of_gram Pstar x frame_Pstar μ fun i j => ?_
  rw [dot_Pstar]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [← inner_pt, h i j hij]
  · subst hij
    rw [gP_self, Rat.cast_one, ← hx (μ i)]
    exact Finset.sum_congr rfl fun k _ => (sq (x (μ i) k)).symm
  · rw [← inner_pt, real_inner_comm, h j i hij, gP_comm]

/-- **Rigidity of the two orthogonal pentagons.** A configuration of points of the unit sphere whose relabelling
has the inner products `gQc` (the numbering along the pentagrams), for the pairs `i < j`, arises from the two
orthogonal pentagons by an orthogonal map and a relabelling. -/
theorem congruent_Qstar_of_inner {x : Fin 10 → Fin 4 → ℝ} (hx : OnSphere x) (μ : Equiv.Perm (Fin 10))
    (h : ∀ i j, i < j → inner ℝ (pt x (μ i)) (pt x (μ j)) = gQc i j) : Congruent Qstar x := by
  refine congruent_of_gram Qstar x frame_Qstar (pentaPerm.symm.trans μ) fun i j => ?_
  rw [dot_Qstar, Equiv.trans_apply, Equiv.trans_apply]
  have hg : gQc (pentaPerm.symm i) (pentaPerm.symm j) = gQ i j := by
    rw [gQc_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases lt_trichotomy (pentaPerm.symm i) (pentaPerm.symm j) with hij | hij | hij
  · rw [← inner_pt, h _ _ hij, hg]
  · have hij' : i = j := pentaPerm.symm.injective hij
    subst hij'
    rw [gQ_self, ← hx (μ (pentaPerm.symm i))]
    exact Finset.sum_congr rfl fun k _ => (sq (x (μ (pentaPerm.symm i)) k)).symm
  · rw [← inner_pt, real_inner_comm, h _ _ hij, gQc_comm, hg]

/-- info: 'S3N10.energy_Pstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms energy_Pstar

/-- info: 'S3N10.energy_Qstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms energy_Qstar

/-- info: 'S3N10.not_congruent_PQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_congruent_PQ

/-- info: 'S3N10.congruent_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms congruent_of_gram

/-- info: 'S3N10.congruent_Pstar_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms congruent_Pstar_of_inner

/-- info: 'S3N10.congruent_Qstar_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms congruent_Qstar_of_inner

end S3N10
