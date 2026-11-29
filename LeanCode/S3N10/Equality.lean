module

public import S3N10.Cover
public import S3N10.CellP
public import S3N10.CellQ
public import S3N10.LocalP
public import S3N10.LocalQ
public import S3N10.Config

/-!
# The theorem for ten points: the minimum, the case of equality, and the theorem

`Certified`: the statements of the certificates that the proof uses: 80 cells of the cover contain no
configuration with an energy of at most `45 / 2`; the bounds for the penalties in the cells `P` and `Q`; and the
positivity of three quadratic forms.

`minimum_cases`: let `x` consist of ten distinct unit vectors with an energy of at most `45 / 2`. Then the energy
is `45 / 2`, and after a relabelling the inner products are those of the Petersen configuration or those of the
two orthogonal pentagons. The proof: the configuration is separated (`separated_of_energy`), so a relabelling
lies in one of the cells of the cover (`cover`). The energy does not depend on the labelling, so 80 of the cells
are impossible. In the cell `P` a further relabelling is close to the Petersen configuration (`cellP_close`), in
the cell `Q` the configuration is close to the two pentagons (`cellQ_close`), and the local theorems (`local_P`,
`local_Q`) give `45 / 2 + (1 / 200) * (the sum of the squares of the differences of the inner products) ≤ E`. With
`E ≤ 45 / 2` all differences vanish.

`harmonic10_of`: the theorem `S3N10.Harmonic10`, given the statements of the certificates. The two configurations
have the stated properties (`S3N10/Config.lean`), and a configuration with the inner products of a minimizer
arises from it by an orthogonal map and a relabelling (`congruent_Pstar_of_inner`, `congruent_Qstar_of_inner`).
-/

@[expose] public section

namespace S3N10

open Finset

/-- **The statements of the certificates.** -/
structure Certified : Prop where
  /-- the slab with the smallest inner product in `[-1, -19 / 20]` -/
  s0 : Excl 1000 (ivS (-1000, -950) (-799, 570) (-1000, 570))
  /-- the slab with the smallest inner product in `[-19 / 20, -9 / 10]` -/
  s1 : Excl 500 (ivS (-475, -450) (-436, 285) (-475, 285))
  /-- the slab with the smallest inner product in `[-9 / 10, -43 / 50]` -/
  s2 : Excl 100 (ivS (-90, -86) (-90, 57) (-90, 57))
  /-- a point with three deep neighbours -/
  k : Excl 100 ivK
  /-- the cells of the graphs of deep pairs, except the empty graph and the two cycles with five points -/
  e : ∀ c, c < 77 → deepCode c ≠ 0 → deepCode c ≠ codeC5C5 → Excl 100 (ivE (deepCode c))
  /-- the cell `X` -/
  x : Excl 100 ivX
  /-- the cell `P`: the bound for the penalty -/
  p : CoreP
  /-- the cell `Q`: the bound for the penalty -/
  q : CoreQ
  /-- the quadratic form of the local theorem at the Petersen configuration -/
  fP : QuadNonneg formP
  /-- the quadratic form of the local theorem at the two pentagons, with `2236 / 1000` in the place of `√5` -/
  fQlo : QuadNonneg (formQ 2236)
  /-- the same with `2237 / 1000` -/
  fQhi : QuadNonneg (formQ 2237)

/-- A sum of squares over the pairs `i < j` that is at most zero consists of zeros. -/
theorem eq_of_sum_sq_le_zero (a b : Fin 10 → Fin 10 → ℝ)
    (h : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (a i j - b i j) ^ 2 ≤ 0) (i j : Fin 10) (hij : i < j) :
    a i j = b i j := by
  have h0 : ∀ i ∈ (univ : Finset (Fin 10)), 0 ≤ ∑ j ∈ univ.filter (fun j => i < j), (a i j - b i j) ^ 2 :=
    fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have h1 := (sum_eq_zero_iff_of_nonneg h0).mp (le_antisymm h (sum_nonneg h0)) i (mem_univ i)
  have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a i j - b i j))).mp h1 j
    (mem_filter.mpr ⟨mem_univ j, hij⟩)
  have h3 : a i j - b i j = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
  linarith

/-- The conclusion of a local theorem for a configuration with an energy of at most `45 / 2`: the energy is
`45 / 2` and the inner products are those of the table. -/
theorem minimum_of_close (g : Fin 10 → Fin 10 → ℝ) (y : Fin 10 → E4)
    (hloc : 45 / 2 + 1 / 200 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (y i) (y j) - g i j) ^ 2
      ≤ energyE y)
    (hE : energyE y ≤ 45 / 2) :
    energyE y = 45 / 2 ∧ ∀ i j : Fin 10, i < j → inner ℝ (y i) (y j) = g i j := by
  have hS : 0 ≤ ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (y i) (y j) - g i j) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  exact ⟨by linarith, fun i j hij =>
    eq_of_sum_sq_le_zero (fun i j => inner ℝ (y i) (y j)) g (by linarith) i j hij⟩

/-- **The minimum and the inner products of the minimizers.** Ten distinct unit vectors with an energy of at
most `45 / 2` have the energy `45 / 2`, and after a relabelling their inner products are those of the Petersen
configuration or those of the two orthogonal pentagons. -/
theorem minimum_cases (h : Certified) (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x)
    (hE : energyE x ≤ 45 / 2) :
    energyE x = 45 / 2 ∧
      ((∃ μ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, i < j →
          inner ℝ (x (μ i)) (x (μ j)) = ((gP i j : ℚ) : ℝ)) ∨
        (∃ μ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, i < j → inner ℝ (x (μ i)) (x (μ j)) = gQc i j)) := by
  have hsep := separated_of_energy hx hinj hE
  obtain ⟨σ, hc⟩ := cover x hx hsep
  have hxσ : ∀ i, ‖(x ∘ σ) i‖ = 1 := fun i => hx (σ i)
  have hEσ : energyE (x ∘ σ) ≤ 45 / 2 := by
    rw [energyE_comp_perm]
    exact hE
  rcases hc with h0 | h1 | h2 | hk | ⟨c, hc77, hc0, hc5, hin⟩ | hX | hP | ⟨hQ, hdeep⟩
  · exact absurd (h.s0 _ hxσ h0) (not_lt.mpr hEσ)
  · exact absurd (h.s1 _ hxσ h1) (not_lt.mpr hEσ)
  · exact absurd (h.s2 _ hxσ h2) (not_lt.mpr hEσ)
  · exact absurd (h.k _ hxσ hk) (not_lt.mpr hEσ)
  · exact absurd (h.e c hc77 hc0 hc5 _ hxσ hin) (not_lt.mpr hEσ)
  · exact absurd (h.x _ hxσ hX) (not_lt.mpr hEσ)
  · -- the cell `P`
    obtain ⟨τ, hτ⟩ := cellP_close h.p (x ∘ σ) hxσ hP hEσ
    have hy : ∀ i, ‖(x ∘ (τ.trans σ)) i‖ = 1 := fun i => hx _
    have hEy : energyE (x ∘ (τ.trans σ)) = energyE x := energyE_comp_perm x _
    have hloc := local_P h.fP (x ∘ (τ.trans σ)) hy hτ
    obtain ⟨hmin, hin⟩ := minimum_of_close _ _ hloc (by rw [hEy]; exact hE)
    exact ⟨by rw [← hEy]; exact hmin, Or.inl ⟨τ.trans σ, hin⟩⟩
  · -- the cell `Q`
    have hclose := cellQ_close h.q (x ∘ σ) hxσ hQ hdeep hEσ
    have hloc := local_Q h.fQlo h.fQhi (x ∘ σ) hxσ hclose
    obtain ⟨hmin, hin⟩ := minimum_of_close _ _ hloc hEσ
    exact ⟨by rw [← energyE_comp_perm x σ]; exact hmin, Or.inr ⟨σ, hin⟩⟩

/-- **The theorem for ten points on the three-sphere**, given the statements of the certificates. -/
theorem harmonic10_of (h : Certified) : Harmonic10 := by
  refine ⟨⟨onSphere_Pstar, injective_Pstar, energy_Pstar⟩, ⟨onSphere_Qstar, injective_Qstar, energy_Qstar⟩,
    not_congruent_PQ, fun x hx hinj => ?_⟩
  have hu : ∀ i, ‖pt x i‖ = 1 := (onSphere_iff x).mp hx
  have hinj' : Function.Injective (pt x) := (injective_pt x).mpr hinj
  rw [energy_eq]
  constructor
  · by_contra hlt
    have h1 := (minimum_cases h (pt x) hu hinj' (not_le.mp hlt).le).1
    exact hlt h1.ge
  · intro hE
    rcases (minimum_cases h (pt x) hu hinj' hE.le).2 with ⟨μ, hμ⟩ | ⟨μ, hμ⟩
    · exact Or.inl (congruent_Pstar_of_inner hx μ hμ)
    · exact Or.inr (congruent_Qstar_of_inner hx μ hμ)

/-- info: 'S3N10.harmonic10_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harmonic10_of

end S3N10
