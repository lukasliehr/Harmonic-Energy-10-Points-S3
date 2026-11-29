module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import CAP.PSD.Sound
public import S3N10.QuadKernel

/-!
# Quadratic forms in the entries of a matrix of order ten: positivity from a test

`qform_nonneg`: let `F` be a structured form (`S3N10.QForm`). If the checker `CAP.PSD.check` accepts data `rows`,
`cols` of order hundred, and `linkOk` says that `rows` hold the matrix of `F`, then `0 ≤ F.eval Δ` for every real
matrix `Δ` of order ten, where

  `F.eval Δ = ∑ terms, c * trace (Δ * M * Δ * N) + ∑ a b, dg a b * Δ a b ^ 2 + anti * ∑ a b, (Δ a b - Δ b a) ^ 2`.

The proof: `F.eval Δ` is the sum of `Δ a b * Δ c d * cf a b c d` over all indices (`eval_eq_sum`); the matrix
that the checker reads from `rows` has the entries `F.G I J` (`gram_eq`); and it is positive definite
(`CAP.PSD.check_sound`).
-/

@[expose] public section

namespace S3N10

open Finset Matrix CAP CAP.PSD

/-! ## The form as a sum over four indices -/

/-- The real matrix of a table. -/
def QForm.mat (F : QForm) (m : ℕ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun a b => ((F.tab m a b : ℤ) : ℝ)

/-- The value of a structured form at a real matrix. -/
noncomputable def QForm.eval (F : QForm) (Δ : Matrix (Fin 10) (Fin 10) ℝ) : ℝ :=
  (F.terms.map fun t => ((t.1 : ℤ) : ℝ) * Matrix.trace (Δ * F.mat t.2.1 * Δ * F.mat t.2.2)).sum
    + ∑ a : Fin 10, ∑ b : Fin 10, ((F.dg a b : ℤ) : ℝ) * Δ a b ^ 2
    + ((F.anti : ℤ) : ℝ) * ∑ a : Fin 10, ∑ b : Fin 10, (Δ a b - Δ b a) ^ 2

/-- The statement of a certificate of positivity: the structured form is nonnegative at every real matrix. -/
def QuadNonneg (F : QForm) : Prop := ∀ Δ : Matrix (Fin 10) (Fin 10) ℝ, 0 ≤ F.eval Δ

theorem trace4 (Δ M N : Matrix (Fin 10) (Fin 10) ℝ) :
    Matrix.trace (Δ * M * Δ * N) = ∑ a, ∑ b, ∑ c, ∑ d, Δ a b * Δ c d * (M b c * N d a) := by
  have e : Matrix.trace (Δ * M * Δ * N) = ∑ a, ∑ d, ∑ c, ∑ b, Δ a b * Δ c d * (M b c * N d a) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ d, ∑ c, ∑ b, Δ a b * Δ c d * (M b c * N d a)
      = ∑ c, ∑ d, ∑ b, Δ a b * Δ c d * (M b c * N d a) := sum_comm
    _ = ∑ c, ∑ b, ∑ d, Δ a b * Δ c d * (M b c * N d a) := sum_congr rfl fun c _ => sum_comm
    _ = ∑ b, ∑ c, ∑ d, Δ a b * Δ c d * (M b c * N d a) := sum_comm

theorem terms_eq (F : QForm) (Δ : Matrix (Fin 10) (Fin 10) ℝ) : ∀ ts : List (ℤ × ℕ × ℕ),
    (ts.map fun t => ((t.1 : ℤ) : ℝ) * Matrix.trace (Δ * F.mat t.2.1 * Δ * F.mat t.2.2)).sum
      = ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
        Δ a b * Δ c d * ((F.tsum a b c d ts : ℤ) : ℝ)
  | [] => by
    show (0 : ℝ) = _
    symm
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
    show Δ a b * Δ c d * (((0 : ℤ) : ℤ) : ℝ) = 0
    simp
  | t :: ts => by
    rw [List.map_cons, List.sum_cons, terms_eq F Δ ts, trace4, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    show ((t.1 : ℤ) : ℝ) * (Δ a b * Δ c d * (((F.tab t.2.1 b c : ℤ) : ℝ) * ((F.tab t.2.2 d a : ℤ) : ℝ)))
        + Δ a b * Δ c d * ((F.tsum a b c d ts : ℤ) : ℝ)
      = Δ a b * Δ c d * (((t.1 * F.tab t.2.1 b c * F.tab t.2.2 d a + F.tsum a b c d ts : ℤ) : ℤ) : ℝ)
    push_cast
    ring

theorem sum_ite_diag (g : Fin 10 → Fin 10 → ℝ) (a b : Fin 10) :
    ∑ c, ∑ d, (if a = c ∧ b = d then g c d else 0) = g a b := by
  rw [sum_eq_single a (fun c _ hc => sum_eq_zero fun d _ => if_neg (fun h => hc h.1.symm))
      (fun h => absurd (mem_univ a) h),
    sum_eq_single b (fun d _ hd => if_neg (fun h => hd h.2.symm)) (fun h => absurd (mem_univ b) h),
    if_pos ⟨rfl, rfl⟩]

theorem sum_ite_anti (g : Fin 10 → Fin 10 → ℝ) (a b : Fin 10) :
    ∑ c, ∑ d, (if a = d ∧ b = c then g c d else 0) = g b a := by
  rw [sum_eq_single b (fun c _ hc => sum_eq_zero fun d _ => if_neg (fun h => hc h.2.symm))
      (fun h => absurd (mem_univ b) h),
    sum_eq_single a (fun d _ hd => if_neg (fun h => hd h.1.symm)) (fun h => absurd (mem_univ a) h),
    if_pos ⟨rfl, rfl⟩]

theorem cf_cast (F : QForm) (a b c d : Fin 10) :
    ((F.cf a b c d : ℤ) : ℝ) = ((F.tsum a b c d F.terms : ℤ) : ℝ)
      + (if a = c ∧ b = d then ((F.dg a b : ℤ) : ℝ) + 2 * ((F.anti : ℤ) : ℝ) else 0)
      - (if a = d ∧ b = c then 2 * ((F.anti : ℤ) : ℝ) else 0) := by
  unfold QForm.cf
  by_cases h1 : a = c ∧ b = d
  · have h1' : (a : ℕ) = c ∧ (b : ℕ) = d := ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩
    by_cases h2 : a = d ∧ b = c
    · have h2' : (a : ℕ) = d ∧ (b : ℕ) = c := ⟨congrArg Fin.val h2.1, congrArg Fin.val h2.2⟩
      rw [if_pos h1, if_pos h2, if_pos h1', if_pos h2']
      push_cast
      ring
    · have h2' : ¬ ((a : ℕ) = d ∧ (b : ℕ) = c) := fun h => h2 ⟨Fin.ext h.1, Fin.ext h.2⟩
      rw [if_pos h1, if_neg h2, if_pos h1', if_neg h2']
      push_cast
      ring
  · have h1' : ¬ ((a : ℕ) = c ∧ (b : ℕ) = d) := fun h => h1 ⟨Fin.ext h.1, Fin.ext h.2⟩
    by_cases h2 : a = d ∧ b = c
    · have h2' : (a : ℕ) = d ∧ (b : ℕ) = c := ⟨congrArg Fin.val h2.1, congrArg Fin.val h2.2⟩
      rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
      push_cast
      ring
    · have h2' : ¬ ((a : ℕ) = d ∧ (b : ℕ) = c) := fun h => h2 ⟨Fin.ext h.1, Fin.ext h.2⟩
      rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']
      push_cast
      ring

/-- **The value of a structured form** as a sum over four indices. -/
theorem eval_eq_sum (F : QForm) (Δ : Matrix (Fin 10) (Fin 10) ℝ) :
    F.eval Δ = ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
      Δ a b * Δ c d * ((F.cf a b c d : ℤ) : ℝ) := by
  have hrow : ∀ a b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10, Δ a b * Δ c d * ((F.cf a b c d : ℤ) : ℝ)
      = (∑ c : Fin 10, ∑ d : Fin 10, Δ a b * Δ c d * ((F.tsum a b c d F.terms : ℤ) : ℝ))
        + (((F.dg a b : ℤ) : ℝ) * Δ a b ^ 2 + 2 * ((F.anti : ℤ) : ℝ) * Δ a b ^ 2)
        - 2 * ((F.anti : ℤ) : ℝ) * (Δ a b * Δ b a) := by
    intro a b
    have e : ∀ c d : Fin 10, Δ a b * Δ c d * ((F.cf a b c d : ℤ) : ℝ)
        = Δ a b * Δ c d * ((F.tsum a b c d F.terms : ℤ) : ℝ)
          + (if a = c ∧ b = d then
              (fun c d : Fin 10 => Δ a b * Δ c d * (((F.dg a b : ℤ) : ℝ) + 2 * ((F.anti : ℤ) : ℝ))) c d else 0)
          - (if a = d ∧ b = c then (fun c d : Fin 10 => Δ a b * Δ c d * (2 * ((F.anti : ℤ) : ℝ))) c d else 0) := by
      intro c d
      rw [cf_cast]
      split_ifs <;> ring
    rw [sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => e c d))]
    simp only [sum_sub_distrib, sum_add_distrib]
    rw [sum_ite_diag, sum_ite_anti]
    ring
  rw [sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => hrow a b))]
  simp only [sum_sub_distrib, sum_add_distrib]
  unfold QForm.eval
  rw [terms_eq]
  have e1 : ∑ a : Fin 10, ∑ b : Fin 10, (Δ a b - Δ b a) ^ 2
      = 2 * (∑ a : Fin 10, ∑ b : Fin 10, Δ a b ^ 2) - 2 * ∑ a : Fin 10, ∑ b : Fin 10, Δ a b * Δ b a := by
    have e2 : ∑ a : Fin 10, ∑ b : Fin 10, Δ b a ^ 2 = ∑ a : Fin 10, ∑ b : Fin 10, Δ a b ^ 2 := sum_comm
    have e3 : ∀ a b : Fin 10, (Δ a b - Δ b a) ^ 2 = Δ a b ^ 2 + Δ b a ^ 2 - 2 * (Δ a b * Δ b a) := by
      intro a b
      ring
    simp only [e3, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [e2]
    ring
  rw [e1]
  simp only [← mul_sum]
  ring

/-! ## The matrix of the checker -/

theorem linkRow_spec (F : QForm) (w a rows I off : ℕ) : ∀ cnt, linkRow F w a rows I off cnt = true →
    ∀ s, s < cnt → ((slot w rows (off + s) : ℕ) : ℤ) = F.X I (I + s) + 2 ^ (a - 1)
  | 0, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | cnt + 1, h, s, hs => by
    have h' : (decide (Int.ofNat (slot w rows (off + cnt))
        = F.X I (I + cnt) + Int.ofNat (Nat.shiftLeft 1 (a - 1))) && linkRow F w a rows I off cnt) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · exact linkRow_spec F w a rows I off cnt h'.2 s hlt
    · have h1 := of_decide_eq_true h'.1
      have e1 : Nat.shiftLeft 1 (a - 1) = 2 ^ (a - 1) := Nat.one_shiftLeft _
      rw [e1] at h1
      have h2 : ((slot w rows (off + s) : ℕ) : ℤ) = F.X I (I + s) + ((2 ^ (a - 1) : ℕ) : ℤ) := h1
      rw [h2]
      push_cast
      rfl

theorem linkGo_spec (F : QForm) (w a n rows : ℕ) : ∀ k I off, linkGo F w a n rows k I off = true →
    ∀ i, i < k → ∀ s, s < n - (I + i) →
      ((slot w rows (off + (∑ t ∈ range i, (n - (I + t))) + s) : ℕ) : ℤ)
        = F.X (I + i) (I + i + s) + 2 ^ (a - 1)
  | 0, _, _, _, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, I, off, h, i, hi, s, hs => by
    have h' : (linkRow F w a rows I off (n - I) && linkGo F w a n rows k (I + 1) (off + (n - I))) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      rw [range_zero, sum_empty, Nat.add_zero, Nat.add_zero]
      rw [Nat.add_zero] at hs
      exact linkRow_spec F w a rows I off (n - I) h'.1 s hs
    | succ i =>
      have hs' : s < n - (I + 1 + i) := by
        have : I + (i + 1) = I + 1 + i := by omega
        rwa [this] at hs
      have ih := linkGo_spec F w a n rows k (I + 1) (off + (n - I)) h'.2 i (Nat.lt_of_succ_lt_succ hi) s hs'
      have e1 : ∑ t ∈ range (i + 1), (n - (I + t)) = (n - I) + ∑ t ∈ range i, (n - (I + 1 + t)) := by
        rw [sum_range_succ', Nat.add_zero, Nat.add_comm]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        congr 1
        omega
      have e2 : I + (i + 1) = I + 1 + i := by omega
      rw [e1, e2, ← Nat.add_assoc]
      exact ih

theorem QForm.G_symm (F : QForm) (I J : ℕ) : F.G I J = F.G J I := by
  unfold QForm.G
  ring

/-- The entries of the data that the checker of positive definiteness reads. -/
theorem dataEntry_eq (F : QForm) (P : Params) (rows : ℕ) (h : linkOk F P rows = true) (i j : ℕ) (hij : i ≤ j)
    (hj : j < P.n) : dataEntry P rows i j = F.X i j := by
  have hs := linkGo_spec F P.w P.a P.n rows P.n 0 0 h i (lt_of_le_of_lt hij hj) (j - i) (by omega)
  unfold dataEntry triEnt triOff
  have e1 : ∑ t ∈ range i, (P.n - (0 + t)) = ∑ t ∈ range i, (P.n - t) :=
    sum_congr rfl fun t _ => by rw [Nat.zero_add]
  rw [e1, Nat.zero_add, Nat.zero_add] at hs
  rw [hs]
  have e2 : i + (j - i) = j := by omega
  rw [e2]
  ring

/-- **The matrix of the checker is the matrix of the form.** -/
theorem gram_eq (F : QForm) (P : Params) (rows : ℕ) (h : linkOk F P rows = true) (i j : Fin P.n) :
    gram P rows i j = F.G i j := by
  unfold gram
  by_cases hij : i = j
  · rw [if_pos hij, dataEntry_eq F P rows h i i le_rfl i.isLt, hij]
    unfold QForm.X QForm.G
    rw [if_pos rfl]
    ring
  · rw [if_neg hij]
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    by_cases hlt : i < j
    · rw [if_pos hlt, dataEntry_eq F P rows h i j (le_of_lt hlt) j.isLt]
      unfold QForm.X
      rw [if_neg hne]
    · rw [if_neg hlt]
      have hji : (j : ℕ) ≤ i := not_lt.mp hlt
      rw [dataEntry_eq F P rows h j i hji i.isLt]
      unfold QForm.X
      rw [if_neg (Ne.symm hne), F.G_symm]

/-! ## Positivity -/

/-- The entries of a matrix of order ten as a function of two natural numbers. -/
noncomputable def ext10 (Δ : Matrix (Fin 10) (Fin 10) ℝ) (a b : ℕ) : ℝ :=
  if h : a < 10 ∧ b < 10 then Δ ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem ext10_fin (Δ : Matrix (Fin 10) (Fin 10) ℝ) (a b : Fin 10) : ext10 Δ a b = Δ a b := by
  unfold ext10
  rw [dif_pos ⟨a.isLt, b.isLt⟩]

/-- A sum over `I < 100` as a sum over `I = 10 * a + b`. -/
theorem sum_range_100 (g : ℕ → ℝ) :
    ∑ I ∈ range 100, g I = ∑ a : Fin 10, ∑ b : Fin 10, g (10 * a + b) := by
  have e1 : ∑ I ∈ range 100, g I = ∑ I : Fin (10 * 10), g I := (Fin.sum_univ_eq_sum_range g (10 * 10)).symm
  rw [e1, ← Equiv.sum_comp finProdFinEquiv (fun I : Fin (10 * 10) => g I), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  simp [finProdFinEquiv]
  ring

/-- **A structured form whose matrix is accepted by the checker of positive definiteness is nonnegative.** -/
theorem qform_nonneg (F : QForm) (P : Params) (hn : P.n = 100) (rows cols : ℕ)
    (hchk : check P rows cols = true) (hlink : linkOk F P rows = true) (Δ : Matrix (Fin 10) (Fin 10) ℝ) :
    0 ≤ F.eval Δ := by
  have hpd := check_sound P rows cols hchk
  obtain ⟨v, hv⟩ : ∃ v : Fin P.n → ℝ, v = fun I => ext10 Δ (I.val / 10) (I.val % 10) := ⟨_, rfl⟩
  -- the quadratic form of the matrix of the checker
  have h0 : 0 ≤ ∑ I : Fin P.n, ∑ J : Fin P.n, v I * ((gram P rows I J : ℤ) : ℝ) * v J := by
    have e : ∑ I : Fin P.n, ∑ J : Fin P.n, v I * ((gram P rows I J : ℤ) : ℝ) * v J
        = star v ⬝ᵥ ((gram P rows).map (Int.cast : ℤ → ℝ)) *ᵥ v := by
      simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum, mul_assoc, Matrix.map_apply]
    rw [e]
    by_cases hx : v = 0
    · rw [hx]
      simp
    · exact (hpd.dotProduct_mulVec_pos hx).le
  -- as a sum over the natural numbers below 100
  have h1 : ∑ I : Fin P.n, ∑ J : Fin P.n, v I * ((gram P rows I J : ℤ) : ℝ) * v J
      = ∑ I ∈ range 100, ∑ J ∈ range 100,
        ext10 Δ (I / 10) (I % 10) * ((F.G I J : ℤ) : ℝ) * ext10 Δ (J / 10) (J % 10) := by
    rw [← hn, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun I _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun J _ => ?_
    rw [gram_eq F P rows hlink, hv]
  -- as a sum over four indices
  have h2 : ∑ I ∈ range 100, ∑ J ∈ range 100,
        ext10 Δ (I / 10) (I % 10) * ((F.G I J : ℤ) : ℝ) * ext10 Δ (J / 10) (J % 10)
      = ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
        Δ a b * Δ c d * (((F.cf a b c d : ℤ) : ℝ) + ((F.cf c d a b : ℤ) : ℝ)) := by
    rw [sum_range_100]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_range_100]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    have ea : (10 * (a : ℕ) + b) / 10 = a := by omega
    have eb : (10 * (a : ℕ) + b) % 10 = b := by omega
    have ec : (10 * (c : ℕ) + d) / 10 = c := by omega
    have ed : (10 * (c : ℕ) + d) % 10 = d := by omega
    unfold QForm.G
    rw [ea, eb, ec, ed, ext10_fin, ext10_fin]
    push_cast
    ring
  have h3 : ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
        Δ a b * Δ c d * (((F.cf a b c d : ℤ) : ℝ) + ((F.cf c d a b : ℤ) : ℝ)) = 2 * F.eval Δ := by
    have e1 : ∀ a b c d : Fin 10, Δ a b * Δ c d * (((F.cf a b c d : ℤ) : ℝ) + ((F.cf c d a b : ℤ) : ℝ))
        = Δ a b * Δ c d * ((F.cf a b c d : ℤ) : ℝ) + Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ) := by
      intro a b c d
      ring
    simp only [e1, sum_add_distrib]
    have e2 : ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
          Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ)
        = ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
          Δ a b * Δ c d * ((F.cf a b c d : ℤ) : ℝ) := by
      calc ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10, Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ)
          = ∑ a : Fin 10, ∑ c : Fin 10, ∑ b : Fin 10, ∑ d : Fin 10, Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ) :=
            sum_congr rfl fun a _ => sum_comm
        _ = ∑ c : Fin 10, ∑ a : Fin 10, ∑ b : Fin 10, ∑ d : Fin 10, Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ) :=
            sum_comm
        _ = ∑ c : Fin 10, ∑ a : Fin 10, ∑ d : Fin 10, ∑ b : Fin 10, Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ) :=
            sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_comm
        _ = ∑ c : Fin 10, ∑ d : Fin 10, ∑ a : Fin 10, ∑ b : Fin 10, Δ c d * Δ a b * ((F.cf c d a b : ℤ) : ℝ) :=
            sum_congr rfl fun c _ => sum_comm
    rw [e2, eval_eq_sum]
    ring
  rw [h1, h2, h3] at h0
  linarith

/-- The same as a statement about the form: the statement of a certificate of positivity. -/
theorem quadNonneg_of (F : QForm) (P : Params) (hn : P.n = 100) (rows cols : ℕ)
    (hchk : check P rows cols = true) (hlink : linkOk F P rows = true) : QuadNonneg F :=
  fun Δ => qform_nonneg F P hn rows cols hchk hlink Δ

/-- info: 'S3N10.qform_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms qform_nonneg

end S3N10
