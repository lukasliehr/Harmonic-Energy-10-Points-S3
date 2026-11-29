module

public import N14.Box.Cell
public import S3N10.Reading

/-!
# The check of a pattern: from the accepted checks to the inequality

`patHolds_of`: if the kernel accepts the check of the roots of a pattern (`rootChk`) and the statement
`N14.Box.GoodT` holds for the two arrays of the root, then at every point `s ∈ [0, 1]³` at which the constraint
is satisfied, the polynomial `H` of the pattern is nonnegative (`PatHolds`). The functions are those of the generic
program over the real numbers, `slackA (algR ℝ)` and `gramA (algR ℝ)`.

The statement `GoodT` for the arrays of the root follows from the accepted parts of the subdivision tree:
`part_good` for a part, `split_walk` for a bisection above the parts.
-/

@[expose] public section

namespace S3N10

open CAP CAP.Bernstein N14.Box Finset

theorem walks_length (P : Params) : ∀ (path : List (ℕ × ℕ)) (Ys : List ℕ), (walks P path Ys).length = Ys.length
  | [], _ => rfl
  | (a, s) :: path, Ys => by
    show (childs P a s (walks P path Ys)).length = _
    rw [childs_length, walks_length P path Ys]

theorem treeFit_eq (Q : PatP) (h : treeFit Q = true) : TreeFit Q.pH Q.AG 1 Q.mb := by
  unfold treeFit at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 : Nat.shiftLeft 1 (Q.V - 1) = 2 ^ (Q.V - 1) := Nat.one_shiftLeft _
  have e2 : Nat.shiftLeft 1 Q.mb = 2 ^ Q.mb := Nat.one_shiftLeft _
  rw [e1, e2] at h3
  refine ⟨h1, h2, ?_⟩
  show 2 * (Q.A + 1 * 2 ^ Q.mb * (Q.AG + 1)) * 2 ^ (3 * Q.n) < 2 ^ (Q.V - 1)
  rw [Nat.one_mul]
  exact h3

/-- An accepted part of a tree: the statement `GoodT` for the arrays of its node. -/
theorem part_good (Q : PatP) (hfit : treeFit Q = true) (path : List (ℕ × ℕ)) (s X0 Y0 : ℕ)
    (h : partOk Q path s X0 Y0 = true) : GoodT Q.pH Q.AG (walk Q.pH path X0) (walks Q.pH path [Y0]) :=
  (go_sound Q.run Q.pH 1 (treeFit_eq Q hfit) le_rfl Q.fuel s _ _ _
    (by rw [walks_length]; exact le_rfl) h).1

/-- A bisection: the statement for the two halves gives the statement for the node. -/
theorem split_walk (Q : PatP) (hfit : treeFit Q = true) (a : ℕ) (path : List (ℕ × ℕ)) (X0 : ℕ) (Ys : List ℕ)
    (hl : GoodT Q.pH Q.AG (walk Q.pH ((a, 0) :: path) X0) (walks Q.pH ((a, 0) :: path) Ys))
    (hr : GoodT Q.pH Q.AG (walk Q.pH ((a, 1) :: path) X0) (walks Q.pH ((a, 1) :: path) Ys)) :
    GoodT Q.pH Q.AG (walk Q.pH path X0) (walks Q.pH path Ys) :=
  split_goodT Q.pH Q.AG 1 Q.mb a (treeFit_eq Q hfit) le_rfl _ _ hl hr

/-- The statement of a pattern: the polynomial `H` is nonnegative at the points of the cube `[0, 1]³` at which
the constraint holds. -/
def PatHolds (C : Cert) (p : Pat) : Prop :=
  ∀ s1 s2 s3 : ℝ, 0 ≤ s1 → s1 ≤ 1 → 0 ≤ s2 → s2 ≤ 1 → 0 ≤ s3 → s3 ≤ 1 →
    gramA (algR ℝ) C p s1 s2 s3 ≤ 0 → 0 ≤ slackA (algR ℝ) C p s1 s2 s3

/-- **The check of a pattern.** -/
theorem patHolds_of (C : Cert) (Q : PatP) (p : Pat) (X0 Y0 : ℕ) (hroot : rootChk C Q p X0 Y0 = true)
    (hgood : GoodT Q.pH Q.AG X0 [Y0]) : PatHolds C p := by
  intro s1 s2 s3 h1 h1' h2 h2' h3 h3' hg
  have hroot' : (sizesOk C Q p && rootIs Q.pH (narrow Q Q.aW Q.r (kronH C Q p)) X0
      && rootIs Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p)) Y0) = true := hroot
  rw [Bool.and_eq_true, Bool.and_eq_true] at hroot'
  obtain ⟨⟨hs, hH⟩, hG⟩ := hroot'
  have hH' : (rootOk Q.pH (narrow Q Q.aW Q.r (kronH C Q p))
      && Nat.beq (rootX Q.pH (narrow Q Q.aW Q.r (kronH C Q p))) X0) = true := hH
  have hG' : (rootOk Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p))
      && Nat.beq (rootX Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p))) Y0) = true := hG
  rw [Bool.and_eq_true] at hH' hG'
  have eX : rootX Q.pH (narrow Q Q.aW Q.r (kronH C Q p)) = X0 := Nat.eq_of_beq_eq_true hH'.2
  have eY : rootX Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p)) = Y0 := Nat.eq_of_beq_eq_true hG'.2
  obtain ⟨f, hf, hfv⟩ := rootX_val Q.pH _ hH'.1
  obtain ⟨g, hgA, hgv⟩ := rootX_val Q.pG _ hG'.1
  rw [eX] at hf
  rw [eY] at hgA
  have hgA' : Arr Q.pH Q.AG Y0 g := hgA
  -- the point of the cube in homogeneous coordinates
  have hv : ∀ i : ℕ, 0 ≤ (if i = 0 then s1 else if i = 1 then s2 else s3) := by
    intro i
    split_ifs <;> assumption
  have hu : ∀ i : ℕ, 0 ≤ 1 - (if i = 0 then s1 else if i = 1 then s2 else s3) := by
    intro i
    split_ifs <;> linarith
  have hJv : Jv Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
      (fun i => if i = 0 then s1 else if i = 1 then s2 else s3) = 1 := by
    unfold Jv
    simp
  have e1 : (((Q.pH).q1 : ℕ) : ℝ) * s1 = ((Q.pH).c1 : ℕ) + ((Q.pH).w1 : ℕ) * s1 - ((Q.pH).o1 : ℕ) := by
    show ((1 : ℕ) : ℝ) * s1 = ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * s1 - ((0 : ℕ) : ℝ)
    push_cast
    ring
  have e2 : (((Q.pH).q2 : ℕ) : ℝ) * s2 = ((Q.pH).c2 : ℕ) + ((Q.pH).w2 : ℕ) * s2 - ((Q.pH).o2 : ℕ) := by
    show ((1 : ℕ) : ℝ) * s2 = ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * s2 - ((0 : ℕ) : ℝ)
    push_cast
    ring
  have e3 : (((Q.pH).q3 : ℕ) : ℝ) * s3 = ((Q.pH).c3 : ℕ) + ((Q.pH).w3 : ℕ) * s3 - ((Q.pH).o3 : ℕ) := by
    show ((1 : ℕ) : ℝ) * s3 = ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * s3 - ((0 : ℕ) : ℝ)
    push_cast
    ring
  have vf := hfv s1 s2 s3 s1 s2 s3 e1 e2 e3
  have vg := hgv s1 s2 s3 s1 s2 s3 e1 e2 e3
  have vf' : Phi (Q.n + 1) (hwω Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
      (fun i => if i = 0 then s1 else if i = 1 then s2 else s3)) f
      = (Q.A : ℝ) + pEval Q.pH (narrow Q Q.aW Q.r (kronH C Q p)) s1 s2 s3 := by
    have : (((Q.pH).q1 : ℕ) : ℝ) ^ (Q.pH).n * (((Q.pH).q2 : ℕ) : ℝ) ^ (Q.pH).n * (((Q.pH).q3 : ℕ) : ℝ) ^ (Q.pH).n
        = 1 := by
      show ((1 : ℕ) : ℝ) ^ Q.n * ((1 : ℕ) : ℝ) ^ Q.n * ((1 : ℕ) : ℝ) ^ Q.n = 1
      simp
    rw [this, one_mul] at vf
    exact vf
  have vg' : Phi (Q.n + 1) (hwω Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
      (fun i => if i = 0 then s1 else if i = 1 then s2 else s3)) g
      = (Q.AG : ℝ) + pEval Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p)) s1 s2 s3 := by
    have : (((Q.pG).q1 : ℕ) : ℝ) ^ (Q.pG).n * (((Q.pG).q2 : ℕ) : ℝ) ^ (Q.pG).n * (((Q.pG).q3 : ℕ) : ℝ) ^ (Q.pG).n
        = 1 := by
      show ((1 : ℕ) : ℝ) ^ Q.n * ((1 : ℕ) : ℝ) ^ Q.n * ((1 : ℕ) : ℝ) ^ Q.n = 1
      simp
    rw [this, one_mul] at vg
    exact vg
  -- the constraint
  have rg := read_gram C Q p hs Q.AG s1 s2 s3 h1 h2 h3
  have hpG : pEval Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p)) s1 s2 s3 ≤ 0 := by
    have hpos : (0 : ℝ) < 2 ^ Q.rG := by positivity
    have : (2 : ℝ) ^ Q.rG * pEval Q.pG (narrow Q Q.aWG Q.rG (kronG C Q p)) s1 s2 s3 ≤ 0 := le_trans rg hg
    by_contra hcon
    have := mul_pos hpos (not_le.mp hcon)
    linarith
  have hprem : ∀ g' ∈ [g], Phi (Q.n + 1) (hwω Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
      (fun i => if i = 0 then s1 else if i = 1 then s2 else s3)) g'
      ≤ (Q.AG : ℝ) * Jv Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
        (fun i => if i = 0 then s1 else if i = 1 then s2 else s3) := by
    intro g' hg'
    rw [List.mem_singleton] at hg'
    rw [hg', hJv, mul_one, vg']
    linarith
  have key : (Q.A : ℝ) * Jv Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
        (fun i => if i = 0 then s1 else if i = 1 then s2 else s3)
      ≤ Phi (Q.n + 1) (hwω Q.n (fun i => 1 - (if i = 0 then s1 else if i = 1 then s2 else s3))
        (fun i => if i = 0 then s1 else if i = 1 then s2 else s3)) f :=
    hgood f [g] hf (List.Forall₂.cons hgA' List.Forall₂.nil) _ _ hu hv hprem
  rw [hJv, mul_one, vf'] at key
  have hpH : 0 ≤ pEval Q.pH (narrow Q Q.aW Q.r (kronH C Q p)) s1 s2 s3 := by linarith
  have rs := read_slack C Q p hs Q.A s1 s2 s3 h1 h2 h3
  have hpos : (0 : ℝ) < 2 ^ Q.r := by positivity
  have := mul_nonneg hpos.le hpH
  exact le_trans this rs

/-- info: 'S3N10.patHolds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms patHolds_of

end S3N10
