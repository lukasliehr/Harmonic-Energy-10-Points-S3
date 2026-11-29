module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import CAP.Wsos.Kron
public import CAP.Subdivision.BernSound
public import S3N10.Hom

/-!
# From the number of a polynomial to its coefficients

The checker computes the polynomial `H` of a pattern as a number modulo `2 ^ M` (`kronH`), adds a bias to every
coefficient, divides every coefficient by `2 ^ r` and stores the results as the data of `CAP.Bernstein`
(`narrow`). This file proves what these data mean.

* `hom_rep`, `hom_maj`, `hom_csum`, `hom_ev`, `hom_deg`: the four relations that the generic program respects
  (`S3N10/Hom.lean`): a number stands for a polynomial; domination coefficient by coefficient, with the sum of the
  coefficients; the value at a real point; a bound for the degree in a variable.
* `box_expand`: a polynomial of degree at most `n` in each variable is the sum of its monomials in the box.
* `wide_packed`: the number of such a polynomial with coefficients below `2 ^ (a - 1)`, plus the bias, is the
  packed array of its coefficients.
* `narrow_le`: at real points with nonnegative coordinates, `2 ^ r` times the polynomial of the data is at most
  the polynomial.
* `read_slack`, `read_gram`: the two statements for the polynomial `H` and for the constraint of a pattern, for
  the functions `slackA (algR ℝ)` and `gramA (algR ℝ)` of real numbers.
-/

@[expose] public section

namespace S3N10

open MvPolynomial Finset CAP CAP.Bernstein CAP.Wsos

/-! ## Algebras from rings -/

/-- A ring as an algebra of the checker. -/
def algR (S : Type) [Ring S] : Alg S where
  add := fun a b => a + b
  sub := fun a b => a - b
  mul := fun a b => a * b
  nat := fun k => (k : S)

/-- Polynomials with natural coefficients, with sums in the place of differences. -/
noncomputable def algN : Alg NPoly where
  add := fun a b => a + b
  sub := fun a b => a + b
  mul := fun a b => a * b
  nat := fun k => (k : NPoly)

/-- The layout of the numbers of the checker: the slot of `x ^ a * y ^ b * z ^ c` is `a + m * b + m² * c`. -/
def wP (Q : PatP) : CAP.Wsos.Params :=
  ⟨Q.W, Q.n + 1, (Q.n + 1) * (Q.n + 1), cube Q.n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The value of a polynomial at a real point. -/
noncomputable def evR (x : Fin 3 → ℝ) : Poly →+* ℝ := eval₂Hom (Int.castRingHom ℝ) x

theorem hom_rep (P : CAP.Wsos.Params) {pM mM : ℕ} (hM : Mod P pM mM) : Hom (algK pM mM) (algR Poly) (Rep P) where
  add := fun h₁ h₂ => h₁.add h₂
  sub := fun h₁ h₂ => (h₁.subM hM h₂).land hM
  mul := fun h₁ h₂ => h₁.mulM hM h₂
  nat := fun k => (Rep.natCast k).congr (map_natCast C k)

theorem hom_maj : Hom (algR Poly) algN Maj where
  add := fun h h' => h.add h'
  sub := fun h h' => h.sub h'
  mul := fun h h' => h.mul h'
  nat := fun k => by
    have h := Maj.C (c := (k : ℤ)) (n := k) (by simp)
    have e1 : (C (k : ℤ) : Poly) = ((k : ℕ) : Poly) := map_natCast C k
    have e2 : (C k : NPoly) = ((k : ℕ) : NPoly) := by simp
    rw [e1, e2] at h
    exact h

theorem hom_csum : Hom algN algMaj (fun G n => csum G = n) where
  add := fun {a a' b b'} h h' => by
    show csum (a + a') = b + b'
    rw [map_add, h, h']
  sub := fun {a a' b b'} h h' => by
    show csum (a + a') = b + b'
    rw [map_add, h, h']
  mul := fun {a a' b b'} h h' => by
    show csum (a * a') = b * b'
    rw [map_mul, h, h']
  nat := fun k => by
    show csum ((k : ℕ) : NPoly) = k
    rw [map_natCast]
    simp

theorem hom_ev (x : Fin 3 → ℝ) : Hom (algR Poly) (algR ℝ) (fun F r => evR x F = r) where
  add := fun {a a' b b'} h h' => by
    show evR x (a + a') = b + b'
    rw [map_add, h, h']
  sub := fun {a a' b b'} h h' => by
    show evR x (a - a') = b - b'
    rw [map_sub, h, h']
  mul := fun {a a' b b'} h h' => by
    show evR x (a * a') = b * b'
    rw [map_mul, h, h']
  nat := fun k => by
    show evR x ((k : ℕ) : Poly) = ((k : ℕ) : ℝ)
    exact map_natCast _ k

theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  split_ifs <;> omega

theorem degreeOf_neg' (i : Fin 3) (p : Poly) : degreeOf i (-p) = degreeOf i p := by
  simp only [degreeOf, degrees_neg]

theorem hom_deg (i : Fin 3) : Hom (algR Poly) algDeg (fun F d => degreeOf i F ≤ d) where
  add := fun {a a' b b'} h h' => by
    show degreeOf i (a + a') ≤ maxN b b'
    rw [maxN_eq]
    exact (degreeOf_add_le i a a').trans (max_le_max h h')
  sub := fun {a a' b b'} h h' => by
    show degreeOf i (a - a') ≤ maxN b b'
    rw [maxN_eq, sub_eq_add_neg]
    refine (degreeOf_add_le i a (-a')).trans (max_le_max h ?_)
    rw [degreeOf_neg']
    exact h'
  mul := fun {a a' b b'} h h' => by
    show degreeOf i (a * a') ≤ b + b'
    exact (degreeOf_mul_le i a a').trans (Nat.add_le_add h h')
  nat := fun k => by
    show degreeOf i ((k : ℕ) : Poly) ≤ 0
    rw [← map_natCast (C : ℤ →+* Poly) k, degreeOf_C]

theorem evR_X (x : Fin 3 → ℝ) (i : Fin 3) : evR x (X i) = x i := by
  unfold evR
  simp

theorem csum_X (i : Fin 3) : csum (X i : NPoly) = 1 := by
  unfold csum
  simp

/-! ## The monomials of a box -/

/-- The exponents of the monomial `x ^ e1 * y ^ e2 * z ^ e3`. -/
noncomputable def mon (e1 e2 e3 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e1 + Finsupp.single 1 e2 + Finsupp.single 2 e3

theorem mon_apply (e1 e2 e3 : ℕ) : mon e1 e2 e3 0 = e1 ∧ mon e1 e2 e3 1 = e2 ∧ mon e1 e2 e3 2 = e3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mon]

theorem mon_eq_iff (e1 e2 e3 : ℕ) (μ : Fin 3 →₀ ℕ) : mon e1 e2 e3 = μ ↔ e1 = μ 0 ∧ e2 = μ 1 ∧ e3 = μ 2 := by
  constructor
  · rintro rfl
    obtain ⟨h0, h1, h2⟩ := mon_apply e1 e2 e3
    exact ⟨h0.symm, h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨h0, h1, h2⟩ := mon_apply (μ 0) (μ 1) (μ 2)
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem prod_mon {R : Type*} [CommMonoid R] (e1 e2 e3 : ℕ) (g : Fin 3 → ℕ → R) (h : ∀ i, g i 0 = 1) :
    (mon e1 e2 e3).prod g = g 0 e1 * g 1 e2 * g 2 e3 := by
  obtain ⟨h0, h1, h2⟩ := mon_apply e1 e2 e3
  rw [Finsupp.prod_fintype _ _ h, Fin.prod_univ_three, h0, h1, h2]

/-- A coefficient of a polynomial vanishes if an exponent exceeds the degree in its variable. -/
theorem coeff_eq_zero_of_deg (F : Poly) (n : ℕ) (hdeg : ∀ i, degreeOf i F ≤ n) (μ : Fin 3 →₀ ℕ) (i : Fin 3)
    (h : n < μ i) : coeff μ F = 0 := by
  by_contra hne
  have hmem : μ ∈ F.support := mem_support_iff.mpr hne
  have := (degreeOf_le_iff.mp (hdeg i)) μ hmem
  omega

/-- **A polynomial of degree at most `n` in each variable is the sum of its monomials in the box.** -/
theorem box_expand (F : Poly) (n : ℕ) (hdeg : ∀ i, degreeOf i F ≤ n) :
    F = ∑ e3 ∈ range (n + 1), ∑ e2 ∈ range (n + 1), ∑ e1 ∈ range (n + 1),
      monomial (mon e1 e2 e3) (coeff (mon e1 e2 e3) F) := by
  ext μ
  simp only [coeff_sum, coeff_monomial, mon_eq_iff]
  by_cases hb : μ 0 < n + 1 ∧ μ 1 < n + 1 ∧ μ 2 < n + 1
  · obtain ⟨b0, b1, b2⟩ := hb
    rw [sum_eq_single (μ 2), sum_eq_single (μ 1), sum_eq_single (μ 0)]
    · rw [if_pos ⟨rfl, rfl, rfl⟩, (mon_eq_iff _ _ _ μ).mpr ⟨rfl, rfl, rfl⟩]
    · intro e1 _ hne
      exact if_neg fun h => hne h.1
    · intro h
      exact absurd (mem_range.mpr b0) h
    · intro e2 _ hne
      exact sum_eq_zero fun e1 _ => if_neg fun h => hne h.2.1
    · intro h
      exact absurd (mem_range.mpr b1) h
    · intro e3 _ hne
      exact sum_eq_zero fun e2 _ => sum_eq_zero fun e1 _ => if_neg fun h => hne h.2.2
    · intro h
      exact absurd (mem_range.mpr b2) h
  · have h0 : coeff μ F = 0 := by
      by_cases c0 : μ 0 < n + 1
      · by_cases c1 : μ 1 < n + 1
        · have c2 : ¬ μ 2 < n + 1 := fun c2 => hb ⟨c0, c1, c2⟩
          exact coeff_eq_zero_of_deg F n hdeg μ 2 (by omega)
        · exact coeff_eq_zero_of_deg F n hdeg μ 1 (by omega)
      · exact coeff_eq_zero_of_deg F n hdeg μ 0 (by omega)
    rw [h0]
    symm
    refine sum_eq_zero fun e3 h3 => sum_eq_zero fun e2 h2 => sum_eq_zero fun e1 h1 => if_neg fun h => hb ?_
    obtain ⟨a0, a1, a2⟩ := h
    rw [← a0, ← a1, ← a2]
    exact ⟨mem_range.mp h1, mem_range.mp h2, mem_range.mp h3⟩

/-- The coefficient of the monomial with the slot `e`. -/
noncomputable def cflat (n : ℕ) (F : Poly) (e : ℕ) : ℤ :=
  coeff (mon (e % (n + 1)) (e / (n + 1) % (n + 1)) (e / (n + 1) / (n + 1))) F

theorem cflat_at (n : ℕ) (F : Poly) (e1 e2 e3 : ℕ) (h1 : e1 < n + 1) (h2 : e2 < n + 1) :
    cflat n F (e1 + (n + 1) * (e2 + (n + 1) * e3)) = coeff (mon e1 e2 e3) F := by
  unfold cflat
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ (Nat.succ_pos n),
    Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2,
    Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt h2, zero_add]

theorem idx_lt_cube (m e1 e2 e3 : ℕ) (h1 : e1 < m) (h2 : e2 < m) (h3 : e3 < m) :
    e1 + m * (e2 + m * e3) < m * m * m := by
  have a1 : m * (e2 + 1) ≤ m * m := Nat.mul_le_mul_left m h2
  have a2 : m * m * (e3 + 1) ≤ m * m * m := Nat.mul_le_mul_left (m * m) h3
  nlinarith [a1, a2, h1]

/-- The number of a polynomial as a sum over the slots. -/
theorem ev_flat (Q : PatP) (F : Poly) (hdeg : ∀ i, degreeOf i F ≤ Q.n) :
    ev (wP Q) F = ∑ e ∈ range ((Q.n + 1) * (Q.n + 1) * (Q.n + 1)), cflat Q.n F e * 2 ^ (Q.W * e) := by
  rw [sum_cube]
  conv_lhs => rw [box_expand F Q.n hdeg]
  rw [map_sum]
  refine sum_congr rfl fun e3 _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun e2 h2 => ?_
  rw [map_sum]
  refine sum_congr rfl fun e1 h1 => ?_
  rw [cflat_at Q.n F e1 e2 e3 (mem_range.mp h1) (mem_range.mp h2)]
  show eval (kpt (wP Q)) (monomial (mon e1 e2 e3) (coeff (mon e1 e2 e3) F)) = _
  rw [eval_monomial, prod_mon _ _ _ _ (fun _ => pow_zero _)]
  show coeff (mon e1 e2 e3) F * ((2 ^ Q.W) ^ e1 * (2 ^ (Q.W * (Q.n + 1))) ^ e2
      * (2 ^ (Q.W * ((Q.n + 1) * (Q.n + 1)))) ^ e3) = _
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 2
  ring

/-- The value of a polynomial at a real point as a sum over the box. -/
theorem evR_box (F : Poly) (n : ℕ) (hdeg : ∀ i, degreeOf i F ≤ n) (x : Fin 3 → ℝ) :
    evR x F = ∑ e3 ∈ range (n + 1), ∑ e2 ∈ range (n + 1), ∑ e1 ∈ range (n + 1),
      ((coeff (mon e1 e2 e3) F : ℤ) : ℝ) * x 0 ^ e1 * x 1 ^ e2 * x 2 ^ e3 := by
  conv_lhs => rw [box_expand F n hdeg]
  rw [map_sum]
  refine sum_congr rfl fun e3 _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun e2 _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun e1 _ => ?_
  show eval₂ (Int.castRingHom ℝ) x (monomial (mon e1 e2 e3) (coeff (mon e1 e2 e3) F)) = _
  rw [eval₂_monomial, prod_mon _ _ _ _ (fun _ => pow_zero _)]
  simp only [eq_intCast]
  ring

/-! ## The packed array of the coefficients -/

theorem reslot_eq (W V r : ℕ) : ∀ (cnt T acc sh : ℕ),
    reslot W V r cnt T acc sh = acc + ∑ d ∈ range cnt, slot W T d / 2 ^ r * 2 ^ (sh + V * d) := by
  intro cnt
  induction cnt with
  | zero =>
    intro T acc sh
    simp [reslot]
  | succ cnt ih =>
    intro T acc sh
    show reslot W V r cnt (T >>> W) (acc + ((T &&& mask W) >>> r) <<< sh) (sh + V) = _
    rw [ih, sum_range_succ', Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have e0 : slot W T 0 = T &&& mask W := by
      show (T >>> (W * 0)) &&& mask W = _
      rw [Nat.mul_zero, Nat.shiftRight_zero]
    have e1 : ∀ d, slot W (T / 2 ^ W) d = slot W T (d + 1) := by
      intro d
      have := slot_div W T 1 d
      rw [Nat.mul_one] at this
      rw [this, Nat.add_comm]
    have hs : ∑ d ∈ range cnt, slot W (T / 2 ^ W) d / 2 ^ r * 2 ^ (sh + V + V * d)
        = ∑ k ∈ range cnt, slot W T (k + 1) / 2 ^ r * 2 ^ (sh + V * (k + 1)) := by
      refine sum_congr rfl fun d _ => ?_
      rw [e1 d]
      congr 2
      ring
    rw [hs, e0, Nat.mul_zero, Nat.add_zero]
    ring

/-- **The number of a polynomial, with the bias, is the packed array of its coefficients.** -/
theorem wide_packed (Q : PatP) (a N : ℕ) (F : Poly) (hW : 1 ≤ Q.W) (ha1 : 1 ≤ a) (haW : a ≤ Q.W)
    (hRep : Rep (wP Q) N F) (hdeg : ∀ i, degreeOf i F ≤ Q.n) (hB : ∀ μ, |coeff μ F| < 2 ^ (a - 1)) :
    (N + (1 <<< (a - 1)) * ones Q.W (cube Q.n)) &&& ((1 <<< (Q.W * cube Q.n)) - 1)
      = packSum Q.W (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat) := by
  have hc : cube Q.n = (Q.n + 1) * (Q.n + 1) * (Q.n + 1) := rfl
  have hb0 : ∀ e, 0 ≤ cflat Q.n F e + 2 ^ (a - 1) := by
    intro e
    have := (abs_lt.mp (hB (mon (e % (Q.n + 1)) (e / (Q.n + 1) % (Q.n + 1)) (e / (Q.n + 1) / (Q.n + 1))))).1
    unfold cflat
    linarith
  have h2a : (2 : ℤ) ^ a = 2 * 2 ^ (a - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  have hfW : ∀ e, (cflat Q.n F e + 2 ^ (a - 1)).toNat < 2 ^ Q.W := by
    intro e
    have h1 := (abs_lt.mp (hB (mon (e % (Q.n + 1)) (e / (Q.n + 1) % (Q.n + 1)) (e / (Q.n + 1) / (Q.n + 1))))).2
    have h2 : (cflat Q.n F e + 2 ^ (a - 1)) < 2 ^ a := by
      unfold cflat
      rw [h2a]
      linarith
    have h3 : (2 : ℤ) ^ a ≤ 2 ^ Q.W := pow_le_pow_right₀ (by norm_num) haW
    have h4 : ((cflat Q.n F e + 2 ^ (a - 1)).toNat : ℤ) < ((2 ^ Q.W : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hb0 e)]
      push_cast
      linarith
    exact_mod_cast h4
  -- the packed array as an integer
  have hZ : ((packSum Q.W (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat) : ℕ) : ℤ)
      = ev (wP Q) F + 2 ^ (a - 1) * (ones Q.W (cube Q.n) : ℕ) := by
    rw [ev_flat Q F hdeg, ones_eq Q.W (cube Q.n) hW, hc]
    unfold packSum
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Int.toNat_of_nonneg (hb0 e)]
    ring
  have hlt : packSum Q.W (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat) < 2 ^ (Q.W * cube Q.n) :=
    packSum_lt Q.W (cube Q.n) _ fun e _ => hfW e
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : (N + 2 ^ (a - 1) * ones Q.W (cube Q.n))
      ≡ packSum Q.W (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat) [MOD 2 ^ (Q.W * cube Q.n)] := by
    rw [← Int.natCast_modEq_iff, hZ]
    push_cast
    have h1 : (N : ℤ) ≡ ev (wP Q) F [ZMOD (2 : ℤ) ^ (Q.W * cube Q.n)] := hRep
    exact h1.add_right _
  rw [hmod, Nat.mod_eq_of_lt hlt]

/-- The data of `CAP.Bernstein` are the packed array of the coefficients, with the bias, divided by `2 ^ r`. -/
theorem narrow_eq (Q : PatP) (a r N : ℕ) (F : Poly) (hW : 1 ≤ Q.W) (ha1 : 1 ≤ a) (haW : a ≤ Q.W)
    (hRep : Rep (wP Q) N F) (hdeg : ∀ i, degreeOf i F ≤ Q.n) (hB : ∀ μ, |coeff μ F| < 2 ^ (a - 1)) :
    narrow Q a r N = packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r) := by
  have hfW : ∀ e, e < cube Q.n → (cflat Q.n F e + 2 ^ (a - 1)).toNat < 2 ^ Q.W := by
    intro e _
    have hb0 : 0 ≤ cflat Q.n F e + 2 ^ (a - 1) := by
      have := (abs_lt.mp (hB (mon (e % (Q.n + 1)) (e / (Q.n + 1) % (Q.n + 1)) (e / (Q.n + 1) / (Q.n + 1))))).1
      unfold cflat
      linarith
    have h1 := (abs_lt.mp (hB (mon (e % (Q.n + 1)) (e / (Q.n + 1) % (Q.n + 1)) (e / (Q.n + 1) / (Q.n + 1))))).2
    have h2a : (2 : ℤ) ^ a = 2 * 2 ^ (a - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    have h3 : (2 : ℤ) ^ a ≤ 2 ^ Q.W := pow_le_pow_right₀ (by norm_num) haW
    have h4 : ((cflat Q.n F e + 2 ^ (a - 1)).toNat : ℤ) < ((2 ^ Q.W : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hb0]
      push_cast
      unfold cflat
      linarith
    exact_mod_cast h4
  show reslot Q.W Q.V r (cube Q.n)
      ((N + (1 <<< (a - 1)) * ones Q.W (cube Q.n)) &&& ((1 <<< (Q.W * cube Q.n)) - 1)) 0 0 = _
  rw [wide_packed Q a N F hW ha1 haW hRep hdeg hB, reslot_eq, Nat.zero_add]
  unfold packSum
  refine sum_congr rfl fun d hd => ?_
  have hslot := slot_packSum Q.W (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat) hfW d (mem_range.mp hd)
  unfold packSum at hslot
  rw [hslot, Nat.zero_add]

/-- **The polynomial of the data lies below the polynomial**, at points with nonnegative coordinates and up to
the factor `2 ^ r`. -/
theorem narrow_le (Q : PatP) (a r A N : ℕ) (F : Poly) (hW : 1 ≤ Q.W) (ha1 : 1 ≤ a) (haW : a ≤ Q.W)
    (hr : r ≤ a - 1) (haV : a - r ≤ Q.V) (hRep : Rep (wP Q) N F) (hdeg : ∀ i, degreeOf i F ≤ Q.n)
    (hB : ∀ μ, |coeff μ F| < 2 ^ (a - 1)) (s1 s2 s3 : ℝ) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) :
    (2 : ℝ) ^ r * pEval (bP Q.n Q.V (a - r) A) (narrow Q a r N) s1 s2 s3 ≤ evR ![s1, s2, s3] F := by
  rw [evR_box F Q.n hdeg, narrow_eq Q a r N F hW ha1 haW hRep hdeg hB]
  show (2 : ℝ) ^ r * (∑ e3 ∈ range (Q.n + 1), ∑ e2 ∈ range (Q.n + 1), ∑ e1 ∈ range (Q.n + 1),
      (coef (bP Q.n Q.V (a - r) A) (packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r))
        (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) : ℝ) * s1 ^ e1 * s2 ^ e2 * s3 ^ e3)
    ≤ ∑ e3 ∈ range (Q.n + 1), ∑ e2 ∈ range (Q.n + 1), ∑ e1 ∈ range (Q.n + 1),
      ((coeff (mon e1 e2 e3) F : ℤ) : ℝ) * s1 ^ e1 * s2 ^ e2 * s3 ^ e3
  rw [mul_sum]
  refine sum_le_sum fun e3 he3 => ?_
  rw [mul_sum]
  refine sum_le_sum fun e2 he2 => ?_
  rw [mul_sum]
  refine sum_le_sum fun e1 he1 => ?_
  have hidx : e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3) < cube Q.n :=
    idx_lt_cube (Q.n + 1) e1 e2 e3 (mem_range.mp he1) (mem_range.mp he2) (mem_range.mp he3)
  -- the coefficient of the data
  have hb0 : ∀ e, 0 ≤ cflat Q.n F e + 2 ^ (a - 1) := by
    intro e
    have := (abs_lt.mp (hB (mon (e % (Q.n + 1)) (e / (Q.n + 1) % (Q.n + 1)) (e / (Q.n + 1) / (Q.n + 1))))).1
    unfold cflat
    linarith
  have hlt : ∀ e, (cflat Q.n F e + 2 ^ (a - 1)).toNat < 2 ^ a := by
    intro e
    have h1 := (abs_lt.mp (hB (mon (e % (Q.n + 1)) (e / (Q.n + 1) % (Q.n + 1)) (e / (Q.n + 1) / (Q.n + 1))))).2
    have h2a : (2 : ℤ) ^ a = 2 * 2 ^ (a - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    have h4 : ((cflat Q.n F e + 2 ^ (a - 1)).toNat : ℤ) < ((2 ^ a : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hb0 e)]
      push_cast
      unfold cflat
      linarith
    exact_mod_cast h4
  have har : 2 ^ a = 2 ^ r * 2 ^ (a - r) := by rw [← pow_add]; congr 1; omega
  have hgV : ∀ e, e < cube Q.n → (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r < 2 ^ Q.V := by
    intro e _
    have h5 : (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r < 2 ^ (a - r) :=
      Nat.div_lt_of_lt_mul (by rw [← har]; exact hlt e)
    exact lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by norm_num) haV)
  have hslot := slot_packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r) hgV _ hidx
  have hcoef : (2 : ℤ) ^ r * coef (bP Q.n Q.V (a - r) A)
        (packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r))
        (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) ≤ coeff (mon e1 e2 e3) F := by
    show (2 : ℤ) ^ r * ((slot Q.V (packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r))
        (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) : ℤ) - 2 ^ (a - r - 1)) ≤ _
    rw [hslot, ← cflat_at Q.n F e1 e2 e3 (mem_range.mp he1) (mem_range.mp he2)]
    have hd : 2 ^ r * ((cflat Q.n F (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) + 2 ^ (a - 1)).toNat / 2 ^ r)
        ≤ (cflat Q.n F (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) + 2 ^ (a - 1)).toNat := Nat.mul_div_le _ _
    have hd' : (2 : ℤ) ^ r
          * (((cflat Q.n F (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) + 2 ^ (a - 1)).toNat / 2 ^ r : ℕ) : ℤ)
        ≤ cflat Q.n F (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) + 2 ^ (a - 1) := by
      have h6 : ((2 ^ r * ((cflat Q.n F (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) + 2 ^ (a - 1)).toNat / 2 ^ r) : ℕ) : ℤ)
          ≤ (((cflat Q.n F (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) + 2 ^ (a - 1)).toNat : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hd
      rw [Int.toNat_of_nonneg (hb0 _)] at h6
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h6
      exact h6
    have hp : (2 : ℤ) ^ r * 2 ^ (a - r - 1) = 2 ^ (a - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [mul_sub, hp]
    linarith
  have hcoefR : (2 : ℝ) ^ r * (coef (bP Q.n Q.V (a - r) A)
        (packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r))
        (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) : ℝ) ≤ ((coeff (mon e1 e2 e3) F : ℤ) : ℝ) := by
    exact_mod_cast hcoef
  have hm : 0 ≤ s1 ^ e1 * s2 ^ e2 * s3 ^ e3 :=
    mul_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _)) (pow_nonneg h3 _)
  have := mul_le_mul_of_nonneg_right hcoefR hm
  calc (2 : ℝ) ^ r * ((coef (bP Q.n Q.V (a - r) A)
          (packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r))
          (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) : ℝ) * s1 ^ e1 * s2 ^ e2 * s3 ^ e3)
      = (2 : ℝ) ^ r * (coef (bP Q.n Q.V (a - r) A)
          (packSum Q.V (cube Q.n) (fun e => (cflat Q.n F e + 2 ^ (a - 1)).toNat / 2 ^ r))
          (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3)) : ℝ) * (s1 ^ e1 * s2 ^ e2 * s3 ^ e3) := by ring
    _ ≤ ((coeff (mon e1 e2 e3) F : ℤ) : ℝ) * (s1 ^ e1 * s2 ^ e2 * s3 ^ e3) := this
    _ = _ := by ring

/-! ## The polynomials of a pattern -/

theorem deg_X (i j : Fin 3) : degreeOf i (X j : Poly) ≤ if i = j then 1 else 0 := by
  rw [degreeOf_X]

theorem sizesOk_eq (C : Cert) (Q : PatP) (p : Pat) (h : sizesOk C Q p = true) :
    (slackA algDeg C p 1 0 0 ≤ Q.n ∧ slackA algDeg C p 0 1 0 ≤ Q.n ∧ slackA algDeg C p 0 0 1 ≤ Q.n) ∧
    (gramA algDeg C p 1 0 0 ≤ Q.n ∧ gramA algDeg C p 0 1 0 ≤ Q.n ∧ gramA algDeg C p 0 0 1 ≤ Q.n) ∧
    slackA algMaj C p 1 1 1 < 2 ^ (Q.aW - 1) ∧ gramA algMaj C p 1 1 1 < 2 ^ (Q.aWG - 1) ∧
    (1 ≤ Q.aW ∧ Q.aW < Q.W ∧ Q.r ≤ Q.aW - 1) ∧ (1 ≤ Q.aWG ∧ Q.aWG < Q.W ∧ Q.rG ≤ Q.aWG - 1) ∧
    Q.aW - Q.r ≤ Q.V ∧ Q.aWG - Q.rG ≤ Q.V := by
  unfold sizesOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, g1⟩, g2⟩, g3⟩, m1⟩, m2⟩, a1⟩, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩, v1⟩, v2⟩ := h
  have e1 : Nat.shiftLeft 1 (Q.aW - 1) = 2 ^ (Q.aW - 1) := Nat.one_shiftLeft _
  have e2 : Nat.shiftLeft 1 (Q.aWG - 1) = 2 ^ (Q.aWG - 1) := Nat.one_shiftLeft _
  rw [e1] at m1
  rw [e2] at m2
  exact ⟨⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩, m1, m2, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, v1, v2⟩

/-- The statement of `narrow_le` for a polynomial that the generic program computes. -/
theorem read_prog (Q : PatP) (prog : {α : Type} → Alg α → α → α → α → α)
    (hprog : ∀ {α β : Type} {A : Alg α} {B : Alg β} {R : α → β → Prop}, Hom A B R →
      ∀ {s1 s2 s3 : α} {t1 t2 t3 : β}, R s1 t1 → R s2 t2 → R s3 t3 → R (prog A s1 s2 s3) (prog B t1 t2 t3))
    (a r A : ℕ) (hd1 : prog algDeg 1 0 0 ≤ Q.n) (hd2 : prog algDeg 0 1 0 ≤ Q.n) (hd3 : prog algDeg 0 0 1 ≤ Q.n)
    (hm : prog algMaj 1 1 1 < 2 ^ (a - 1)) (ha1 : 1 ≤ a) (haW : a < Q.W) (hr : r ≤ a - 1) (haV : a - r ≤ Q.V)
    (s1 s2 s3 : ℝ) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) :
    (2 : ℝ) ^ r * pEval (bP Q.n Q.V (a - r) A)
        (narrow Q a r ((fun pM => prog (algK pM (pM - 1)) (Nat.shiftLeft 1 Q.W)
          (Nat.shiftLeft 1 (Nat.mul Q.W (Q.n + 1))) (Nat.shiftLeft 1 (Nat.mul Q.W (Nat.mul (Q.n + 1) (Q.n + 1)))))
          (Nat.shiftLeft 1 (Nat.mul Q.W (cube Q.n))))) s1 s2 s3
      ≤ prog (algR ℝ) s1 s2 s3 := by
  have hRep : Rep (wP Q) ((fun pM => prog (algK pM (pM - 1)) (Nat.shiftLeft 1 Q.W)
          (Nat.shiftLeft 1 (Nat.mul Q.W (Q.n + 1))) (Nat.shiftLeft 1 (Nat.mul Q.W (Nat.mul (Q.n + 1) (Q.n + 1)))))
          (Nat.shiftLeft 1 (Nat.mul Q.W (cube Q.n)))) (prog (algR Poly) (X 0) (X 1) (X 2)) :=
    hprog (hom_rep (wP Q) (mod_of (wP Q))) (rep_X0 (wP Q)) (rep_X1 (wP Q)) (rep_X2 (wP Q))
  have hMaj : Maj (prog (algR Poly) (X 0) (X 1) (X 2)) (prog algN (X 0) (X 1) (X 2)) :=
    hprog hom_maj (Maj.X 0) (Maj.X 1) (Maj.X 2)
  have hcs : csum (prog algN (X 0) (X 1) (X 2)) = prog algMaj 1 1 1 :=
    hprog hom_csum (csum_X 0) (csum_X 1) (csum_X 2)
  have hB : ∀ μ, |coeff μ (prog (algR Poly) (X 0) (X 1) (X 2))| < 2 ^ (a - 1) := by
    intro μ
    have h1 := hMaj.coeff_le μ
    rw [hcs] at h1
    have h2 : ((prog algMaj 1 1 1 : ℕ) : ℤ) < ((2 ^ (a - 1) : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast at h2
    exact lt_of_le_of_lt h1 h2
  have hdeg : ∀ i : Fin 3, degreeOf i (prog (algR Poly) (X 0) (X 1) (X 2)) ≤ Q.n := by
    intro i
    fin_cases i
    · exact le_trans (hprog (hom_deg 0) (deg_X 0 0) (deg_X 0 1) (deg_X 0 2)) hd1
    · exact le_trans (hprog (hom_deg 1) (deg_X 1 0) (deg_X 1 1) (deg_X 1 2)) hd2
    · exact le_trans (hprog (hom_deg 2) (deg_X 2 0) (deg_X 2 1) (deg_X 2 2)) hd3
  have key := narrow_le Q a r A _ _ (by omega) ha1 haW.le hr haV hRep hdeg hB s1 s2 s3 h1 h2 h3
  have hev : evR ![s1, s2, s3] (prog (algR Poly) (X 0) (X 1) (X 2)) = prog (algR ℝ) s1 s2 s3 :=
    hprog (hom_ev ![s1, s2, s3]) (evR_X _ 0) (evR_X _ 1) (evR_X _ 2)
  rw [hev] at key
  exact key

/-- **The data of `H`.** -/
theorem read_slack (C : Cert) (Q : PatP) (p : Pat) (h : sizesOk C Q p = true) (A : ℕ) (s1 s2 s3 : ℝ)
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) :
    (2 : ℝ) ^ Q.r * pEval (bP Q.n Q.V (Q.aW - Q.r) A) (narrow Q Q.aW Q.r (kronH C Q p)) s1 s2 s3
      ≤ slackA (algR ℝ) C p s1 s2 s3 := by
  obtain ⟨⟨d1, d2, d3⟩, _, m1, _, ⟨a1, a2, a3⟩, _, v1, _⟩ := sizesOk_eq C Q p h
  exact read_prog Q (fun A => slackA A C p) (fun hh _ _ _ _ _ _ r1 r2 r3 => hh.slackA C p r1 r2 r3)
    Q.aW Q.r A d1 d2 d3 m1 a1 a2 a3 v1 s1 s2 s3 h1 h2 h3

/-- **The data of the constraint.** -/
theorem read_gram (C : Cert) (Q : PatP) (p : Pat) (h : sizesOk C Q p = true) (A : ℕ) (s1 s2 s3 : ℝ)
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) :
    (2 : ℝ) ^ Q.rG * pEval (bP Q.n Q.V (Q.aWG - Q.rG) A) (narrow Q Q.aWG Q.rG (kronG C Q p)) s1 s2 s3
      ≤ gramA (algR ℝ) C p s1 s2 s3 := by
  obtain ⟨_, ⟨d1, d2, d3⟩, _, m1, _, ⟨a1, a2, a3⟩, _, v1⟩ := sizesOk_eq C Q p h
  exact read_prog Q (fun A => gramA A C p) (fun hh _ _ _ _ _ _ r1 r2 r3 => hh.gramA C p r1 r2 r3)
    Q.aWG Q.rG A d1 d2 d3 m1 a1 a2 a3 v1 s1 s2 s3 h1 h2 h3

/-- info: 'S3N10.read_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_slack

end S3N10
