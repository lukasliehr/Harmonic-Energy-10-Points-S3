module

public import S3N10.Spec
public import S3N10.Graphs

/-!
# The cover of the separated configurations by the cells

Let `x` be a labelled configuration of ten unit vectors of `ℝ⁴` whose inner products are below `57 / 100`
(`S3N10.Separated`). A pair of points with an inner product of at most `-39 / 50` is *deep*.

**The theorem** (`cover`). After a relabelling of the points by a permutation `σ`, the configuration `x ∘ σ` lies
in one of the following cells (`S3N10.InCell`, with the intervals of `S3N10/GraphCode.lean`):

* one of the three slabs (`ivS`), in which the inner product `m` of the pair `(0, 1)` satisfies `m ≤ -19 / 20`,
  or `-19 / 20 ≤ m ≤ -9 / 10`, or `-9 / 10 ≤ m ≤ -43 / 50`;
* the cell `K` (`ivK`), in which the point `0` has the three deep neighbours `1`, `2`, `3`;
* the cell `ivE (deepCode c)` of one of the 77 graphs of deep pairs, which is neither the graph without edges nor
  the graph of the two cycles with five points;
* the cell `X` (`ivX`), a part of the cell of the two cycles `0 1 2 3 4` and `5 6 7 8 9`, in which the pair
  `(0, 5)` has an inner product of at most `-17 / 50`;
* the cell `P` (`ivP`), in which all inner products are at least `-39 / 50`;
* the cell `Q` (`ivQ`), in which two points of the different sets `0, …, 4` and `5, …, 9` have an inner product
  of at least `-17 / 50`; in this case the deep pairs of `x ∘ σ` are, in addition, the edges of the two cycles
  (`DeepIs codeC5C5`).

**The proof.** Let `m` be the smallest inner product of a pair of distinct points (`exists_min_pair`).

1. `m ≤ -43 / 50`. A relabelling moves a pair with the inner product `m` to the labels `0`, `1` (`relabel_two`),
   and the configuration lies in one of the three slabs (`inCell_slab0`, `inCell_slab1`, `inCell_slab2`). In the
   first two slabs the inner product of a point of the pair with a third point is at least `-799 / 1000` and
   `-109 / 125`, respectively: this is the cap bound (`inner_ge_cap`, `slab_pair_cap`).
2. `m > -43 / 50`, and some point has three deep neighbours. A relabelling moves this point to the label `0` and
   the neighbours to the labels `1`, `2`, `3` (`relabel_four`), and the configuration lies in the cell `K`
   (`inCell_ivK`): two deep neighbours of a point have an inner product of at least `271 / 1250`
   (`inner_ge_of_two_deep`).
3. `m > -43 / 50`, and every point has at most two deep neighbours. The graph of the deep pairs has no triangle,
   again by `inner_ge_of_two_deep`. By the classification of these graphs (`deep_classify` of
   `S3N10/Graphs.lean`), a relabelling turns it into one of the 77 graphs `deepCode c`, and the configuration
   lies in the cell of this graph (`inCell_ivE`): an edge is a deep pair, and two points with a common neighbour
   in the graph are deep neighbours of this point. For the graph without edges this is the cell `P`
   (`inCell_ivP`). For the two cycles with five points (`inCell_ivQ_or_ivX`): if all inner products of two points
   of different cycles are at least `-17 / 50`, then the configuration lies in the cell `Q` (`inCell_ivQ`);
   otherwise a rotation of the two cycles, which is an automorphism of the graph (`exists_c5rot`), moves a pair
   with a smaller inner product to the labels `0`, `5`, and the configuration lies in the cell `X`
   (`inCell_ivX`).

The cap bound and the bound for two deep neighbours follow from the fact that the square of the norm of a linear
combination of three unit vectors is not negative (`gram3_form_nonneg`).

The auxiliary statements are in the namespace `S3N10.Cover`. `Cover.cover_of_classify` is the theorem with the
classification of the graphs as a hypothesis; `cover` applies it to `deep_classify`.
-/

@[expose] public section

namespace S3N10

open Finset

namespace Cover

/-! ## Three unit vectors -/

/-- The square of the norm of `α p + β q + γ y` for three unit vectors, which is not negative. -/
theorem gram3_form_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q y : V}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) (α β γ : ℝ) :
    0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 + 2 * (α * β) * inner ℝ p q + 2 * (β * γ) * inner ℝ q y
      + 2 * (α * γ) * inner ℝ p y := by
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h := real_inner_self_nonneg (x := α • p + β • q + γ • y)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpp, hqq, hyy] at h
  rw [real_inner_comm p q, real_inner_comm q y, real_inner_comm p y] at h
  linarith

/-- The inner product of two unit vectors is at least `-1`. -/
theorem unit_inner_ge_neg_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v : V}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ inner ℝ u v := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  exact (abs_le.1 h).1

/-- **The cap bound.** Let `p`, `q`, `y` be unit vectors with `⟪p, q⟫ ≤ c` and `⟪q, y⟫ ≤ T`, where
`c ≤ -T ≤ 0`. If the number `s = c T - lo` is not negative and `s ^ 2 ≥ (1 - c ^ 2) (1 - T ^ 2)`, then
`⟪p, y⟫ ≥ lo`.

For `c ≤ -1` the vectors `p` and `q` are opposite. For `-1 < c` put `g = 1 - c ^ 2` and `β = -(s c + g T)`. Then
`s ≥ g > 0` and `β ≥ 0`, and the square of the norm of `s p + β q + g y` is at most `2 s g (⟪p, y⟫ - lo)`. -/
theorem inner_ge_cap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q y : V} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) {c T lo : ℝ} (hT : 0 ≤ T) (hcT : c ≤ -T) (hs : 0 ≤ c * T - lo)
    (hs2 : (1 - c ^ 2) * (1 - T ^ 2) ≤ (c * T - lo) ^ 2) (hpq : inner ℝ p q ≤ c) (hqy : inner ℝ q y ≤ T) :
    lo ≤ inner ℝ p y := by
  rcases le_or_gt c (-1) with hc | hc
  · -- the vectors `p` and `q` are opposite
    have hpq1 : inner ℝ p q = -1 := le_antisymm (le_trans hpq hc) (unit_inner_ge_neg_one hp hq)
    have h0 : ‖p + q‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hp, hq, hpq1]
      norm_num
    have hpq0 : p + q = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    have e : inner ℝ p y = -inner ℝ q y := by
      rw [eq_neg_of_add_eq_zero_left hpq0, inner_neg_left]
    have hc1 : c = -1 := le_antisymm hc (by rw [← hpq1]; exact hpq)
    rw [hc1] at hs
    rw [e]
    linarith
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, a = inner ℝ p q := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = inner ℝ q y := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = inner ℝ p y := ⟨_, rfl⟩
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = c * T - lo := ⟨_, rfl⟩
    obtain ⟨g, hg'⟩ : ∃ g : ℝ, g = 1 - c ^ 2 := ⟨_, rfl⟩
    rw [← ha] at hpq
    rw [← hb] at hqy
    rw [← ht]
    rw [← hs'] at hs hs2
    rw [← hg'] at hs2
    have hg : 0 < g := by
      rw [hg']
      nlinarith
    have hTg : g ≤ 1 - T ^ 2 := by
      rw [hg']
      nlinarith
    have hsg : g ≤ s := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_le_mul_of_nonneg_left hTg hg.le]
    have hβ : 0 ≤ -(s * c + g * T) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hsg) (by linarith : (0 : ℝ) ≤ -c),
        mul_nonneg hg.le (by linarith : (0 : ℝ) ≤ -c - T)]
    have hpsd := gram3_form_nonneg hp hq hy s (-(s * c + g * T)) g
    rw [← ha, ← hb, ← ht] at hpsd
    have h1 : 0 ≤ s * (-(s * c + g * T)) * (c - a) :=
      mul_nonneg (mul_nonneg (le_trans hg.le hsg) hβ) (sub_nonneg.2 hpq)
    have h2 : 0 ≤ -(s * c + g * T) * g * (T - b) := mul_nonneg (mul_nonneg hβ hg.le) (sub_nonneg.2 hqy)
    have h3 : 0 ≤ g * (s ^ 2 - g * (1 - T ^ 2)) := mul_nonneg hg.le (sub_nonneg.2 hs2)
    have hpos : 0 < s * g := mul_pos (lt_of_lt_of_le hg hsg) hg
    have key : 0 ≤ 2 * (s * g) * (t - lo) := by
      subst hs' hg'
      linarith
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hpos (sub_pos.2 hcon)]

/-- If the unit vectors `y` and `z` have inner products of at most `c ≤ 0` with the unit vector `x`, then
`⟪y, z⟫ ≥ 2 c ^ 2 - 1`: the square of the norm of `y - 2 c x + z` is not negative. -/
theorem inner_ge_of_two_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y z : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) {c : ℝ} (hc : c ≤ 0) (hxy : inner ℝ x y ≤ c)
    (hxz : inner ℝ x z ≤ c) : 2 * c ^ 2 - 1 ≤ inner ℝ y z := by
  have h := gram3_form_nonneg hy hx hz 1 (-2 * c) 1
  rw [real_inner_comm x y] at h
  nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hxy), mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hxz)]

/-- **Two deep neighbours.** If the unit vectors `y` and `z` have inner products of at most `-39 / 50` with the
unit vector `x`, then `⟪y, z⟫ ≥ 271 / 1250`. -/
theorem inner_ge_of_two_deep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y z : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hxy : inner ℝ x y ≤ -39 / 50)
    (hxz : inner ℝ x z ≤ -39 / 50) : 271 / 1250 ≤ inner ℝ y z := by
  have h := inner_ge_of_two_le hx hy hz (c := -39 / 50) (by norm_num) hxy hxz
  linarith

/-! ## Intervals in units of `1 / q` -/

/-- Bounds for a number give bounds, between integers, for its multiple by `q`. -/
theorem scaled_bounds {q : ℕ} {a b : ℤ} {t lo hi : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) (ha : (a : ℝ) ≤ q * lo)
    (hb : (q : ℝ) * hi ≤ b) : (a : ℝ) ≤ q * t ∧ (q : ℝ) * t ≤ b :=
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  ⟨le_trans ha (mul_le_mul_of_nonneg_left h1 hq), le_trans (mul_le_mul_of_nonneg_left h2 hq) hb⟩

/-! ## Relabellings -/

/-- Distinct labels `f 0, …, f (k - 1)` are the images of the labels `0, …, k - 1` under a permutation. -/
theorem relabel_prefix (f : ℕ → Fin 10) : ∀ (k : ℕ) (hk : k ≤ 10), (∀ m n, m < n → n < k → f m ≠ f n) →
    ∃ σ : Equiv.Perm (Fin 10), ∀ n (hn : n < k), σ ⟨n, lt_of_lt_of_le hn hk⟩ = f n
  | 0, _, _ => ⟨1, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | k + 1, hk, hf => by
    obtain ⟨σ, hσ⟩ := relabel_prefix f k (Nat.le_of_succ_le hk)
      (fun m n hmn hn => hf m n hmn (Nat.lt_succ_of_lt hn))
    refine ⟨Equiv.swap (σ ⟨k, hk⟩) (f k) * σ, fun n hn => ?_⟩
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | heq
    · have e := hσ n hlt
      have h1 : σ ⟨n, lt_of_lt_of_le hn hk⟩ ≠ σ ⟨k, hk⟩ := fun h =>
        absurd (congrArg Fin.val (σ.injective h)) (Nat.ne_of_lt hlt)
      have h2 : σ ⟨n, lt_of_lt_of_le hn hk⟩ ≠ f k := by
        rw [e]
        exact hf n k hlt (Nat.lt_succ_self k)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact e
    · subst heq
      exact Equiv.swap_apply_left _ _

/-- Two distinct labels are the images of the labels `0` and `1` under a permutation. -/
theorem relabel_two {i j : Fin 10} (hij : i ≠ j) : ∃ σ : Equiv.Perm (Fin 10), σ 0 = i ∧ σ 1 = j := by
  obtain ⟨σ, hσ⟩ := relabel_prefix (fun n => if n = 0 then i else j) 2 (by norm_num) (by
    intro m n hmn hn
    interval_cases n <;> interval_cases m
    exact hij)
  exact ⟨σ, hσ 0 (by norm_num), hσ 1 (by norm_num)⟩

/-- Four distinct labels are the images of the labels `0`, `1`, `2`, `3` under a permutation. -/
theorem relabel_four {i a b c : Fin 10} (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ σ : Equiv.Perm (Fin 10), σ 0 = i ∧ σ 1 = a ∧ σ 2 = b ∧ σ 3 = c := by
  obtain ⟨σ, hσ⟩ := relabel_prefix (fun n => if n = 0 then i else if n = 1 then a else if n = 2 then b else c) 4
    (by norm_num) (by
      intro m n hmn hn
      interval_cases n <;> interval_cases m <;>
        first | exact hia | exact hib | exact hic | exact hab | exact hac | exact hbc)
  exact ⟨σ, hσ 0 (by norm_num), hσ 1 (by norm_num), hσ 2 (by norm_num), hσ 3 (by norm_num)⟩

/-! ## The slabs -/

/-- The test `Nat.blt` of the intervals of the cells, for `a < b`. -/
theorem blt_true_of_lt {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]
  exact h

/-- The test `Nat.blt` of the intervals of the cells, for `b ≤ a`. -/
theorem blt_false_of_not_lt {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]
  exact h

/-- The interval of a slab for the two points of the pair. -/
theorem ivS_pair (p r o : ℤ × ℤ) {i j : ℕ} (hi : i < 2) (hj : j < 2) : ivS p r o i j = p := by
  unfold ivS
  rw [blt_true_of_lt hi, blt_true_of_lt hj]
  rfl

/-- The interval of a slab for a point of the pair and another point, in this order. -/
theorem ivS_left (p r o : ℤ × ℤ) {i j : ℕ} (hi : i < 2) (hj : ¬ j < 2) : ivS p r o i j = r := by
  unfold ivS
  rw [blt_true_of_lt hi, blt_false_of_not_lt hj]
  rfl

/-- The interval of a slab for a point outside of the pair and a point of the pair. -/
theorem ivS_right (p r o : ℤ × ℤ) {i j : ℕ} (hi : ¬ i < 2) (hj : j < 2) : ivS p r o i j = r := by
  unfold ivS
  rw [blt_false_of_not_lt hi, blt_true_of_lt hj]
  rfl

/-- The interval of a slab for two points outside of the pair. -/
theorem ivS_other (p r o : ℤ × ℤ) {i j : ℕ} (hi : ¬ i < 2) (hj : ¬ j < 2) : ivS p r o i j = o := by
  unfold ivS
  rw [blt_false_of_not_lt hi, blt_false_of_not_lt hj]
  rfl

/-- A configuration lies in a slab if the pair `(0, 1)`, the pairs of one of the points `0`, `1` with another
point, and the other pairs have inner products in the three intervals of the slab. -/
theorem inCell_slab {y : Fin 10 → E4} {q : ℕ} {p r o : ℤ × ℤ}
    (hp : (p.1 : ℝ) ≤ q * inner ℝ (y 0) (y 1) ∧ (q : ℝ) * inner ℝ (y 0) (y 1) ≤ p.2)
    (hr : ∀ i j : Fin 10, i.val < 2 → 2 ≤ j.val →
      (r.1 : ℝ) ≤ q * inner ℝ (y i) (y j) ∧ (q : ℝ) * inner ℝ (y i) (y j) ≤ r.2)
    (ho : ∀ i j : Fin 10, i ≠ j → 2 ≤ i.val → 2 ≤ j.val →
      (o.1 : ℝ) ≤ q * inner ℝ (y i) (y j) ∧ (q : ℝ) * inner ℝ (y i) (y j) ≤ o.2) :
    InCell q (ivS p r o) y := by
  intro i j hij
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · rw [ivS_pair p r o hi hj]
      rcases (by omega : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) with ⟨a, b⟩ | ⟨a, b⟩
      · have ei : i = 0 := Fin.ext a
        have ej : j = 1 := Fin.ext b
        rw [ei, ej]
        exact hp
      · have ei : i = 1 := Fin.ext a
        have ej : j = 0 := Fin.ext b
        rw [ei, ej, real_inner_comm]
        exact hp
    · rw [ivS_left p r o hi hj]
      exact hr i j hi (not_lt.1 hj)
  · by_cases hj : j.val < 2
    · rw [ivS_right p r o hi hj, real_inner_comm]
      exact hr j i hj (not_lt.1 hi)
    · rw [ivS_other p r o hi hj]
      exact ho i j hij (not_lt.1 hi) (not_lt.1 hj)

/-- The cap bound for one of the points `0`, `1` and a third point, when the pair `(0, 1)` has an inner product
of at most `c ≤ -57 / 100`. -/
theorem slab_pair_cap {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y) {c lo : ℝ}
    (hcT : c ≤ -(57 / 100)) (hlo : 0 ≤ c * (57 / 100) - lo)
    (hlo2 : (1 - c ^ 2) * (1 - (57 / 100) ^ 2) ≤ (c * (57 / 100) - lo) ^ 2) (h01 : inner ℝ (y 0) (y 1) ≤ c)
    {i j : Fin 10} (hi : i.val < 2) (hj : 2 ≤ j.val) : lo ≤ inner ℝ (y i) (y j) := by
  have h0j : (0 : Fin 10) ≠ j := fun h => by
    rw [← h] at hj
    exact absurd hj (by decide)
  have h1j : (1 : Fin 10) ≠ j := fun h => by
    rw [← h] at hj
    exact absurd hj (by decide)
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
  · have ei : i = 0 := Fin.ext h
    rw [ei]
    exact inner_ge_cap (hy 0) (hy 1) (hy j) (by norm_num) hcT hlo hlo2 h01 (le_of_lt (hs 1 j h1j))
  · have ei : i = 1 := Fin.ext h
    rw [ei]
    exact inner_ge_cap (hy 1) (hy 0) (hy j) (by norm_num) hcT hlo hlo2
      (by rw [real_inner_comm]; exact h01) (le_of_lt (hs 0 j h0j))

/-- The slab of the configurations in which the pair `(0, 1)` has an inner product of at most `-19 / 20`. -/
theorem inCell_slab0 {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y)
    (h : inner ℝ (y 0) (y 1) ≤ -19 / 20) :
    InCell 1000 (ivS (-1000, -950) (-799, 570) (-1000, 570)) y := by
  refine inCell_slab ?_ ?_ ?_
  · exact scaled_bounds (unit_inner_ge_neg_one (hy 0) (hy 1)) h (by norm_num) (by norm_num)
  · intro i j hi hj
    have hij : i ≠ j := fun e => by
      rw [e] at hi
      omega
    have h1 : -799 / 1000 ≤ inner ℝ (y i) (y j) :=
      slab_pair_cap hy hs (c := -19 / 20) (by norm_num) (by norm_num) (by norm_num) h hi hj
    exact scaled_bounds h1 (le_of_lt (hs i j hij)) (by norm_num) (by norm_num)
  · intro i j hij _ _
    exact scaled_bounds (unit_inner_ge_neg_one (hy i) (hy j)) (le_of_lt (hs i j hij)) (by norm_num)
      (by norm_num)

/-- The slab of the configurations in which all inner products are above `-19 / 20` and the pair `(0, 1)` has an
inner product of at most `-9 / 10`. -/
theorem inCell_slab1 {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y)
    (h : inner ℝ (y 0) (y 1) ≤ -9 / 10) (hm : ∀ i j, i ≠ j → -19 / 20 < inner ℝ (y i) (y j)) :
    InCell 500 (ivS (-475, -450) (-436, 285) (-475, 285)) y := by
  refine inCell_slab ?_ ?_ ?_
  · exact scaled_bounds (le_of_lt (hm 0 1 (by decide))) h (by norm_num) (by norm_num)
  · intro i j hi hj
    have hij : i ≠ j := fun e => by
      rw [e] at hi
      omega
    have h1 : -109 / 125 ≤ inner ℝ (y i) (y j) :=
      slab_pair_cap hy hs (c := -9 / 10) (by norm_num) (by norm_num) (by norm_num) h hi hj
    exact scaled_bounds h1 (le_of_lt (hs i j hij)) (by norm_num) (by norm_num)
  · intro i j hij _ _
    exact scaled_bounds (le_of_lt (hm i j hij)) (le_of_lt (hs i j hij)) (by norm_num) (by norm_num)

/-- The slab of the configurations in which all inner products are above `-9 / 10` and the pair `(0, 1)` has an
inner product of at most `-43 / 50`. -/
theorem inCell_slab2 {y : Fin 10 → E4} (hs : Separated y) (h : inner ℝ (y 0) (y 1) ≤ -43 / 50)
    (hm : ∀ i j, i ≠ j → -9 / 10 < inner ℝ (y i) (y j)) :
    InCell 100 (ivS (-90, -86) (-90, 57) (-90, 57)) y := by
  refine inCell_slab ?_ ?_ ?_
  · exact scaled_bounds (le_of_lt (hm 0 1 (by decide))) h (by norm_num) (by norm_num)
  · intro i j hi hj
    have hij : i ≠ j := fun e => by
      rw [e] at hi
      omega
    exact scaled_bounds (le_of_lt (hm i j hij)) (le_of_lt (hs i j hij)) (by norm_num) (by norm_num)
  · intro i j hij _ _
    exact scaled_bounds (le_of_lt (hm i j hij)) (le_of_lt (hs i j hij)) (by norm_num) (by norm_num)

/-! ## A point with three deep neighbours -/

/-- The intervals of the cell `K`: `[-86, -78]` for the pairs of the label `0` with the labels `1`, `2`, `3`,
`[21, 57]` for two of the labels `1`, `2`, `3`, and `[-86, 57]` for all other pairs. -/
theorem ivK_cases : ∀ i j : Fin 10, i ≠ j →
    (ivK i j = (-86, -78) ∧ ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)))) ∨
    (ivK i j = (21, 57) ∧ (i = 1 ∨ i = 2 ∨ i = 3) ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
    ivK i j = (-86, 57) := by decide +kernel

/-- A configuration in which all inner products are above `-43 / 50` and the pairs `(0, 1)`, `(0, 2)`, `(0, 3)`
are deep lies in the cell `K`. -/
theorem inCell_ivK {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y)
    (hlow : ∀ i j, i ≠ j → -43 / 50 < inner ℝ (y i) (y j))
    (h1 : inner ℝ (y 0) (y 1) ≤ -39 / 50) (h2 : inner ℝ (y 0) (y 2) ≤ -39 / 50)
    (h3 : inner ℝ (y 0) (y 3) ≤ -39 / 50) : InCell 100 ivK y := by
  have hN : ∀ k : Fin 10, k = 1 ∨ k = 2 ∨ k = 3 → inner ℝ (y 0) (y k) ≤ -39 / 50 := by
    rintro k (rfl | rfl | rfl) <;> assumption
  intro i j hij
  have hup := hs i j hij
  have hlo := hlow i j hij
  rcases ivK_cases i j hij with ⟨e, h⟩ | ⟨e, hi, hj⟩ | e
  · rw [e]
    have hd : inner ℝ (y i) (y j) ≤ -39 / 50 := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hN j h
      · rw [real_inner_comm]
        exact hN i h
    exact scaled_bounds (le_of_lt hlo) hd (by norm_num) (by norm_num)
  · rw [e]
    have hd := inner_ge_of_two_deep (hy 0) (hy i) (hy j) (hN i hi) (hN j hj)
    exact scaled_bounds hd (le_of_lt hup) (by norm_num) (by norm_num)
  · rw [e]
    exact scaled_bounds (le_of_lt hlo) (le_of_lt hup) (by norm_num) (by norm_num)

/-! ## The cells of the graphs of deep pairs -/

/-- The loop `anyTo` finds an index below `n` at which `f` is true. -/
theorem exists_of_anyTo (f : ℕ → Bool) : ∀ n, anyTo f n = true → ∃ k, k < n ∧ f k = true
  | 0, h => absurd (show false = true from h) Bool.false_ne_true
  | n + 1, h => by
    have h' : (f n || anyTo f n) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨n, Nat.lt_succ_self n, h'⟩
    · obtain ⟨k, hk, hk'⟩ := exists_of_anyTo f n h'
      exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩

/-- A configuration in which all inner products are above `-43 / 50` and whose deep pairs are the edges of the
graph `g` lies in the cell of this graph: two points with a common neighbour in the graph are deep neighbours of
this point. -/
theorem inCell_ivE {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y)
    (hlow : ∀ i j, i ≠ j → -43 / 50 < inner ℝ (y i) (y j)) {g : ℕ} (hD : DeepIs g y) :
    InCell 100 (ivE g) y := by
  intro i j hij
  have hup := hs i j hij
  have hlo := hlow i j hij
  unfold ivE
  by_cases h1 : gadj g i j = true
  · rw [if_pos h1]
    exact scaled_bounds (le_of_lt hlo) ((hD i j hij).2 h1) (by norm_num) (by norm_num)
  · rw [if_neg h1]
    have hnd : -39 / 50 < inner ℝ (y i) (y j) := by
      by_contra hcon
      exact h1 ((hD i j hij).1 (not_lt.1 hcon))
    by_cases h2 : gcommon g i j = true
    · rw [if_pos h2]
      obtain ⟨k, hk, hk'⟩ := exists_of_anyTo _ 10 h2
      rw [Bool.and_eq_true] at hk'
      have hik : i ≠ ⟨k, hk⟩ := fun e => by
        rw [e] at h1
        exact h1 hk'.2
      have hkj : (⟨k, hk⟩ : Fin 10) ≠ j := fun e => by
        rw [← e] at h1
        exact h1 hk'.1
      have d1 : inner ℝ (y i) (y ⟨k, hk⟩) ≤ -39 / 50 := (hD i ⟨k, hk⟩ hik).2 hk'.1
      have d2 : inner ℝ (y ⟨k, hk⟩) (y j) ≤ -39 / 50 := (hD ⟨k, hk⟩ j hkj).2 hk'.2
      have hd := inner_ge_of_two_deep (hy ⟨k, hk⟩) (hy i) (hy j) (by rw [real_inner_comm]; exact d1) d2
      exact scaled_bounds hd (le_of_lt hup) (by norm_num) (by norm_num)
    · rw [if_neg h2]
      exact scaled_bounds (le_of_lt hnd) (le_of_lt hup) (by norm_num) (by norm_num)

/-- The intervals of the cell of the graph without edges are those of the cell `P`. -/
theorem ivE_zero : ∀ i j : Fin 10, ivE 0 i j = ivP i j := by decide +kernel

/-- The cell of the graph without edges is the cell `P`. -/
theorem inCell_ivP {y : Fin 10 → E4} (h : InCell 100 (ivE 0) y) : InCell 100 ivP y := by
  intro i j hij
  have h' := h i j hij
  rw [ivE_zero i j] at h'
  exact h'

/-! ## Two cycles with five points -/

/-- A configuration in which the inner products of two points of the different sets `0, …, 4` and `5, …, 9` are
at least `-17 / 50` lies in the cell `Q`. -/
theorem inCell_ivQ {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y)
    (hA : ∀ i j : Fin 10, i.val < 5 → 5 ≤ j.val → -17 / 50 ≤ inner ℝ (y i) (y j)) : InCell 100 ivQ y := by
  intro i j hij
  have hup := hs i j hij
  have hlo := unit_inner_ge_neg_one (hy i) (hy j)
  unfold ivQ
  by_cases hi : i.val < 5
  · by_cases hj : j.val < 5
    · rw [blt_true_of_lt hi, blt_true_of_lt hj, if_pos rfl]
      exact scaled_bounds hlo (le_of_lt hup) (by norm_num) (by norm_num)
    · rw [blt_true_of_lt hi, blt_false_of_not_lt hj, if_neg (by decide)]
      exact scaled_bounds (hA i j hi (not_lt.1 hj)) (le_of_lt hup) (by norm_num) (by norm_num)
  · by_cases hj : j.val < 5
    · rw [blt_false_of_not_lt hi, blt_true_of_lt hj, if_neg (by decide)]
      have h := hA j i hj (not_lt.1 hi)
      rw [real_inner_comm] at h
      exact scaled_bounds h (le_of_lt hup) (by norm_num) (by norm_num)
    · rw [blt_false_of_not_lt hi, blt_false_of_not_lt hj, if_pos rfl]
      exact scaled_bounds hlo (le_of_lt hup) (by norm_num) (by norm_num)

/-- A configuration of the cell of the two cycles in which the pair `(0, 5)` has an inner product between
`-39 / 50` and `-17 / 50` lies in the cell `X`. -/
theorem inCell_ivX {y : Fin 10 → E4} (hE : InCell 100 (ivE codeC5C5) y) (h1 : -39 / 50 < inner ℝ (y 0) (y 5))
    (h2 : inner ℝ (y 0) (y 5) < -17 / 50) : InCell 100 ivX y := by
  intro i j hij
  unfold ivX
  by_cases h : (i.val = 0 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 0)
  · rw [if_pos h]
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · have ei : i = 0 := Fin.ext a
      have ej : j = 5 := Fin.ext b
      rw [ei, ej]
      exact scaled_bounds (le_of_lt h1) (le_of_lt h2) (by norm_num) (by norm_num)
    · have ei : i = 5 := Fin.ext a
      have ej : j = 0 := Fin.ext b
      rw [ei, ej, real_inner_comm]
      exact scaled_bounds (le_of_lt h1) (le_of_lt h2) (by norm_num) (by norm_num)
  · rw [if_neg h]
    exact hE i j hij

/-- The rotation of the labels of the two cycles `0 1 2 3 4` and `5 6 7 8 9` by `a` and by `b` steps. -/
def c5rotN (a b k : ℕ) : ℕ := if k < 5 then (k + a) % 5 else 5 + (k + b) % 5

/-- The rotation maps labels to labels. -/
theorem c5rotN_lt (a b k : ℕ) : c5rotN a b k < 10 := by
  unfold c5rotN
  split_ifs <;> omega

/-- The rotation of the two cycles as a map of the ten labels. -/
def c5rot (a b : ℕ) (k : Fin 10) : Fin 10 := ⟨c5rotN a b k, c5rotN_lt a b k⟩

/-- The rotation is injective, hence a permutation of the ten labels. -/
theorem c5rot_injective (a b : ℕ) : Function.Injective (c5rot a b) := by
  intro k l h
  have h' : c5rotN a b k = c5rotN a b l := congrArg Fin.val h
  have hk := k.isLt
  have hl := l.isLt
  apply Fin.ext
  unfold c5rotN at h'
  split_ifs at h' <;> omega

/-- The 25 rotations are automorphisms of the graph of the two cycles. -/
theorem c5rot_gadj : ∀ a b : Fin 5, ∀ i j : Fin 10,
    gadj codeC5C5 (c5rot a b i) (c5rot a b j) = gadj codeC5C5 i j := by decide +kernel

/-- An automorphism of the graph of the two cycles that maps the labels `0` and `5` to a given label of the first
cycle and to a given label of the second one. -/
theorem exists_c5rot {a b : Fin 10} (ha : a.val < 5) (hb : 5 ≤ b.val) :
    ∃ ρ : Equiv.Perm (Fin 10), ρ 0 = a ∧ ρ 5 = b ∧
      ∀ i j : Fin 10, gadj codeC5C5 (ρ i) (ρ j) = gadj codeC5C5 i j := by
  have hb10 := b.isLt
  refine ⟨Equiv.ofBijective (c5rot a.val (b.val - 5))
    (Finite.injective_iff_bijective.1 (c5rot_injective _ _)), ?_, ?_, ?_⟩
  · apply Fin.ext
    show c5rotN a.val (b.val - 5) 0 = a.val
    unfold c5rotN
    rw [if_pos (by norm_num)]
    omega
  · apply Fin.ext
    show c5rotN a.val (b.val - 5) 5 = b.val
    unfold c5rotN
    rw [if_neg (by norm_num)]
    omega
  · intro i j
    exact c5rot_gadj ⟨a.val, ha⟩ ⟨b.val - 5, by omega⟩ i j

/-- A configuration in which all inner products are above `-43 / 50` and whose deep pairs are the edges of the
two cycles lies in the cell `Q`, or it lies in the cell `X` after a rotation of the two cycles. -/
theorem inCell_ivQ_or_ivX {y : Fin 10 → E4} (hy : ∀ i, ‖y i‖ = 1) (hs : Separated y)
    (hlow : ∀ i j, i ≠ j → -43 / 50 < inner ℝ (y i) (y j)) (hD : DeepIs codeC5C5 y) :
    InCell 100 ivQ y ∨ ∃ ρ : Equiv.Perm (Fin 10), InCell 100 ivX (y ∘ ρ) := by
  by_cases hA : ∀ i j : Fin 10, i.val < 5 → 5 ≤ j.val → -17 / 50 ≤ inner ℝ (y i) (y j)
  · exact Or.inl (inCell_ivQ hy hs hA)
  · push Not at hA
    obtain ⟨a, b, ha, hb, hab⟩ := hA
    obtain ⟨ρ, hρ0, hρ5, hρ⟩ := exists_c5rot ha hb
    have hD' : DeepIs codeC5C5 (y ∘ ρ) := by
      intro i j hij
      rw [← hρ i j]
      exact hD (ρ i) (ρ j) (fun e => hij (ρ.injective e))
    have hE : InCell 100 (ivE codeC5C5) (y ∘ ρ) :=
      inCell_ivE (fun i => hy (ρ i)) (fun i j hij => hs (ρ i) (ρ j) (fun e => hij (ρ.injective e)))
        (fun i j hij => hlow (ρ i) (ρ j) (fun e => hij (ρ.injective e))) hD'
    have e05 : inner ℝ ((y ∘ ρ) 0) ((y ∘ ρ) 5) = inner ℝ (y a) (y b) := by
      show inner ℝ (y (ρ 0)) (y (ρ 5)) = inner ℝ (y a) (y b)
      rw [hρ0, hρ5]
    have hnd : -39 / 50 < inner ℝ ((y ∘ ρ) 0) ((y ∘ ρ) 5) := by
      by_contra hcon
      exact absurd ((hD' 0 5 (by decide)).1 (not_lt.1 hcon)) (by decide)
    exact Or.inr ⟨ρ, inCell_ivX hE hnd (by rw [e05]; exact hab)⟩

/-! ## The cover -/

/-- The cover of the separated configurations, with the classification of the graphs in which every label has at
most two neighbours and which have no triangle (`deep_classify`) as a hypothesis. -/
theorem cover_of_classify
    (hclass : ∀ R : Fin 10 → Fin 10 → Bool, (∀ i j, R i j = R j i) → (∀ i, R i i = false) →
      (∀ i a b c, R i a = true → R i b = true → R i c = true → a = b ∨ a = c ∨ b = c) →
      (∀ i j k, R i j = true → R j k = true → R i k = true → False) →
      ∃ σ : Equiv.Perm (Fin 10), ∃ c, c < 77 ∧ ∀ i j : Fin 10, R (σ i) (σ j) = gadj (deepCode c) i j)
    (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hsep : Separated x) :
    ∃ σ : Equiv.Perm (Fin 10),
      InCell 1000 (ivS (-1000, -950) (-799, 570) (-1000, 570)) (x ∘ σ) ∨
      InCell 500 (ivS (-475, -450) (-436, 285) (-475, 285)) (x ∘ σ) ∨
      InCell 100 (ivS (-90, -86) (-90, 57) (-90, 57)) (x ∘ σ) ∨
      InCell 100 ivK (x ∘ σ) ∨
      (∃ c, c < 77 ∧ deepCode c ≠ 0 ∧ deepCode c ≠ codeC5C5 ∧ InCell 100 (ivE (deepCode c)) (x ∘ σ)) ∨
      InCell 100 ivX (x ∘ σ) ∨
      InCell 100 ivP (x ∘ σ) ∨
      (InCell 100 ivQ (x ∘ σ) ∧ DeepIs codeC5C5 (x ∘ σ)) := by
  have hyσ : ∀ σ : Equiv.Perm (Fin 10), ∀ i, ‖(x ∘ σ) i‖ = 1 := fun σ i => hx (σ i)
  have hsσ : ∀ σ : Equiv.Perm (Fin 10), Separated (x ∘ σ) := fun σ i j hij =>
    hsep (σ i) (σ j) (fun h => hij (σ.injective h))
  -- a pair with the smallest inner product
  obtain ⟨i0, -, j0, -, hij0, hmin⟩ := exists_min_pair x univ (by simp)
  have hmin' : ∀ (σ : Equiv.Perm (Fin 10)) (i j : Fin 10), i ≠ j →
      inner ℝ (x i0) (x j0) ≤ inner ℝ ((x ∘ σ) i) ((x ∘ σ) j) := fun σ i j hij =>
    hmin (σ i) (mem_univ _) (σ j) (mem_univ _) (fun h => hij (σ.injective h))
  by_cases hB : inner ℝ (x i0) (x j0) ≤ -43 / 50
  · -- the three slabs
    obtain ⟨σ, h0, h1⟩ := relabel_two hij0
    have e01 : inner ℝ ((x ∘ σ) 0) ((x ∘ σ) 1) = inner ℝ (x i0) (x j0) := by
      show inner ℝ (x (σ 0)) (x (σ 1)) = _
      rw [h0, h1]
    refine ⟨σ, ?_⟩
    by_cases h95 : inner ℝ (x i0) (x j0) ≤ -19 / 20
    · exact Or.inl (inCell_slab0 (hyσ σ) (hsσ σ) (by rw [e01]; exact h95))
    · rw [not_le] at h95
      by_cases h90 : inner ℝ (x i0) (x j0) ≤ -9 / 10
      · exact Or.inr (Or.inl (inCell_slab1 (hyσ σ) (hsσ σ) (by rw [e01]; exact h90)
          (fun i j hij => lt_of_lt_of_le h95 (hmin' σ i j hij))))
      · rw [not_le] at h90
        exact Or.inr (Or.inr (Or.inl (inCell_slab2 (hsσ σ) (by rw [e01]; exact hB)
          (fun i j hij => lt_of_lt_of_le h90 (hmin' σ i j hij)))))
  · -- all inner products are above `-43 / 50`; `R` is the graph of the deep pairs
    rw [not_le] at hB
    have hlow : ∀ (σ : Equiv.Perm (Fin 10)) (i j : Fin 10), i ≠ j →
        -43 / 50 < inner ℝ ((x ∘ σ) i) ((x ∘ σ) j) := fun σ i j hij => lt_of_lt_of_le hB (hmin' σ i j hij)
    obtain ⟨R, hR⟩ : ∃ R : Fin 10 → Fin 10 → Bool,
        ∀ i j, R i j = true ↔ (i ≠ j ∧ inner ℝ (x i) (x j) ≤ -39 / 50) := by
      classical
      exact ⟨fun i j => decide (i ≠ j ∧ inner ℝ (x i) (x j) ≤ -39 / 50), fun i j => decide_eq_true_iff⟩
    have hsymm : ∀ i j, R i j = R j i := by
      have key : ∀ i j, R i j = true → R j i = true := by
        intro i j h
        rw [hR] at h ⊢
        exact ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩
      intro i j
      rw [Bool.eq_iff_iff]
      exact ⟨key i j, key j i⟩
    have hirr : ∀ i, R i i = false := by
      intro i
      rw [Bool.eq_false_iff]
      intro h
      exact ((hR i i).1 h).1 rfl
    by_cases hdeg : ∀ i a b c, R i a = true → R i b = true → R i c = true → a = b ∨ a = c ∨ b = c
    · -- every point has at most two deep neighbours, and there is no triangle of deep pairs
      have htri : ∀ i j k, R i j = true → R j k = true → R i k = true → False := by
        intro i j k hij hjk hik
        have h1 := ((hR i j).1 hij).2
        have h2 := ((hR i k).1 hik).2
        have h3 := ((hR j k).1 hjk).2
        have h4 := inner_ge_of_two_deep (hx i) (hx j) (hx k) h1 h2
        linarith
      obtain ⟨σ, c, hc, hσ⟩ := hclass R hsymm hirr hdeg htri
      have hD : DeepIs (deepCode c) (x ∘ σ) := by
        intro i j hij
        rw [← hσ i j, hR]
        exact ⟨fun h => ⟨fun e => hij (σ.injective e), h⟩, fun h => h.2⟩
      have hE := inCell_ivE (hyσ σ) (hsσ σ) (hlow σ) hD
      by_cases h0 : deepCode c = 0
      · -- no deep pair: the cell `P`
        rw [h0] at hE
        exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (inCell_ivP hE)))))))⟩
      · by_cases h5 : deepCode c = codeC5C5
        · -- two cycles with five points: the cell `Q` or, after a rotation, the cell `X`
          rw [h5] at hD
          rcases inCell_ivQ_or_ivX (hyσ σ) (hsσ σ) (hlow σ) hD with hQ | ⟨ρ, hX⟩
          · exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hQ, hD⟩))))))⟩
          · have hX' : InCell 100 ivX (x ∘ (ρ.trans σ)) := hX
            exact ⟨ρ.trans σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hX')))))⟩
        · -- the cell of another graph
          exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, h0, h5, hE⟩))))⟩
    · -- a point with three deep neighbours: the cell `K`
      push Not at hdeg
      obtain ⟨i, a, b, c, hia, hib, hic, hab, hac, hbc⟩ := hdeg
      obtain ⟨hia1, hia2⟩ := (hR i a).1 hia
      obtain ⟨hib1, hib2⟩ := (hR i b).1 hib
      obtain ⟨hic1, hic2⟩ := (hR i c).1 hic
      obtain ⟨σ, h0, h1, h2, h3⟩ := relabel_four hia1 hib1 hic1 hab hac hbc
      refine ⟨σ, Or.inr (Or.inr (Or.inr (Or.inl (inCell_ivK (hyσ σ) (hsσ σ) (hlow σ) ?_ ?_ ?_))))⟩
      · show inner ℝ (x (σ 0)) (x (σ 1)) ≤ -39 / 50
        rw [h0, h1]
        exact hia2
      · show inner ℝ (x (σ 0)) (x (σ 2)) ≤ -39 / 50
        rw [h0, h2]
        exact hib2
      · show inner ℝ (x (σ 0)) (x (σ 3)) ≤ -39 / 50
        rw [h0, h3]
        exact hic2

end Cover

/-- **The cover of the separated configurations by the cells.** A configuration of ten unit vectors of `ℝ⁴` whose
inner products are below `57 / 100` lies, after a relabelling of the points, in one of the three slabs, in the
cell `K`, in the cell of one of the graphs of deep pairs other than the graph without edges and the two cycles
with five points, in the cell `X`, in the cell `P`, or in the cell `Q` with the two cycles as the graph of its
deep pairs. -/
theorem cover (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hsep : Separated x) :
    ∃ σ : Equiv.Perm (Fin 10),
      InCell 1000 (ivS (-1000, -950) (-799, 570) (-1000, 570)) (x ∘ σ) ∨
      InCell 500 (ivS (-475, -450) (-436, 285) (-475, 285)) (x ∘ σ) ∨
      InCell 100 (ivS (-90, -86) (-90, 57) (-90, 57)) (x ∘ σ) ∨
      InCell 100 ivK (x ∘ σ) ∨
      (∃ c, c < 77 ∧ deepCode c ≠ 0 ∧ deepCode c ≠ codeC5C5 ∧ InCell 100 (ivE (deepCode c)) (x ∘ σ)) ∨
      InCell 100 ivX (x ∘ σ) ∨
      InCell 100 ivP (x ∘ σ) ∨
      (InCell 100 ivQ (x ∘ σ) ∧ DeepIs codeC5C5 (x ∘ σ)) :=
  Cover.cover_of_classify deep_classify x hx hsep

/-- info: 'S3N10.Cover.cover_of_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cover.cover_of_classify

/-- info: 'S3N10.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cover

end S3N10
