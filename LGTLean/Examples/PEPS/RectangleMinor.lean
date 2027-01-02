/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.HoppingDeterminant
import LGTLean.Examples.PEPS.RectangleAverage
import LGTLean.Gauge.Lattices.SquareTorusRectangle

/-!
# The minors of the lowest order around a strip of plaquettes

A strip of `l` plaquettes on the torus has `l` bottom links and `l` top links. In the expansion of
`a_𝒢(z)² = det(1 - z²N)` in principal minors of `N`, a set of `2l` directed links that contains
each of these links once, in one of its directions and with one of the two colours, gives a product
of two tridiagonal determinants, one for the steps from the bottom to the top and one for the steps
back (`LGT.RectangleMinor.det_bridge_stripModes`).

Source of the loop expansion: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, lines 1584–1586.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace RectangleMinor

open PlaquetteExpansion RectangleTransfer RectangleAverage FermionicPEPS
  FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus

variable {L : ℕ}

/-- The product of the weights of the two corners of a step over a rung. -/
theorem stepWeight_mul_stepWeight (a o p q : Bool) :
    stepWeight (a, o) (!a, p) * stepWeight (!a, p) (a, q) =
      1 / 2 * if p = a ∧ o ≠ q then -1 else 1 := by
  have h : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h1 : ∀ x y : ℂ, 1 / ((√2 : ℝ) : ℂ) * x * (1 / ((√2 : ℝ) : ℂ) * y) = 1 / 2 * (x * y) :=
    fun x y ↦ by
      rw [← h]
      ring
  rw [stepWeight, stepWeight, h1]
  cases a <;> cases o <;> cases p <;> cases q <;> simp [cornerSign]

/-- The entries of the two steps. -/
theorem bridge_apply [NeZero L] (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2)
    (x y : ZMod L × ZMod L) (o q : Bool) (s s' : Fin 2) :
    bridge a g ((x, o), s) ((y, q), s') =
      ∑ p : Bool, if y = nbr (nbr x (a, o)) (!a, p) then
        1 / 2 * (if p = a ∧ o ≠ q then -1 else 1) * (doublet (legElement g x (a, o)) *
          doublet (legElement g (nbr x (a, o)) (!a, p))) s s' else 0 := by
  rw [bridge, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single (nbr x (a, o))]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← stepWeight_mul_stepWeight, Matrix.mul_apply, Finset.mul_sum]
    by_cases h : y = nbr (nbr x (a, o)) (!a, p)
    · simp only [stepBlock, of_apply, h, ite_true]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    · simp [stepBlock, h]
  · intro y' _ hy'
    simp [stepBlock, hy']
  · simp

/-! ### The directed links of a strip -/

/-- A directed link of a side, with a colour. -/
def stripMode (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) (φ : LinkMode) :
    ((ZMod L × ZMod L) × Bool) × Fin 2 :=
  ((side a x r (if φ.1 then i else i + 1), φ.1), φ.2)

theorem nbr_stripMode (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) (φ : LinkMode) :
    nbr (stripMode a x r i φ).1.1 (a, φ.1) = side a x r (if φ.1 then i + 1 else i) := by
  obtain ⟨_ | _, s⟩ := φ <;> simp [stripMode, nbr, side_succ]

/-- The group element of a directed link of a side. -/
theorem legElement_stripMode (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) (φ : LinkMode)
    (g : (ZMod L × ZMod L) × Bool → SU2) :
    legElement g (stripMode a x r i φ).1.1 (a, φ.1) =
      if φ.1 then g (sideLink a x r i) else (g (sideLink a x r i))⁻¹ := by
  obtain ⟨_ | _, s⟩ := φ <;> simp [stripMode, legElement, side_succ, sideLink]

/-- The group element of a rung. -/
theorem legElement_rung (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ)
    (g : (ZMod L × ZMod L) × Bool → SU2) :
    legElement g (side a x r i) (!a, !r) =
      if r then (g (rungLink a x i))⁻¹ else g (rungLink a x i) := by
  cases r <;> simp [legElement, rungLink, side_true]

variable [NeZero L]

/-- The entries of the two steps between the directed links of the sides of a strip. -/
theorem bridge_stripMode (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L)
    (g : (ZMod L × ZMod L) × Bool → SU2) (r r' : Bool) {i j : ℕ} (hi : i + 1 < L) (hj : j + 1 < L)
    (φ ψ : LinkMode) :
    bridge a g (stripMode a x r i φ) (stripMode a x r' j ψ) =
      if r' = !r ∧ (if ψ.1 then j else j + 1) = (if φ.1 then i + 1 else i) then
        1 / 2 * (if r' = a ∧ φ.1 ≠ ψ.1 then -1 else 1) *
          (doublet (if φ.1 then g (sideLink a x r i) else (g (sideLink a x r i))⁻¹) *
            doublet (if r then (g (rungLink a x (if φ.1 then i + 1 else i)))⁻¹
              else g (rungLink a x (if φ.1 then i + 1 else i)))) φ.2 ψ.2 else 0 := by
  have h := bridge_apply a g (stripMode a x r i φ).1.1 (stripMode a x r' j ψ).1.1 φ.1 ψ.1 φ.2 ψ.2
  refine h.trans ?_
  have h1 : (stripMode a x r' j ψ).1.1 = side a x r' (if ψ.1 then j else j + 1) := rfl
  have h2 : ∀ p, side a x r' (if ψ.1 then j else j + 1) =
      nbr (side a x r (if φ.1 then i + 1 else i)) (!a, p) ↔
        (if ψ.1 then j else j + 1) = (if φ.1 then i + 1 else i) ∧ r' = p ∧ r = !p := fun p ↦
    side_eq_nbr_iff hL a x r r' p (by split_ifs <;> lia) (by split_ifs <;> lia)
  simp only [nbr_stripMode, legElement_stripMode, h1, h2]
  rw [Finset.sum_eq_single (!r)]
  · rw [legElement_rung]
    have h3 : ((if ψ.1 then j else j + 1) = (if φ.1 then i + 1 else i) ∧ r' = !r ∧ r = !!r) ↔
        r' = !r ∧ (if ψ.1 then j else j + 1) = (if φ.1 then i + 1 else i) := by
      rw [Bool.not_not]
      tauto
    simp only [h3]
    refine if_ctx_congr Iff.rfl (fun h4 ↦ ?_) fun _ ↦ rfl
    rw [h4.1]
  · intro p _ hp
    rw [ite_eq_right]
    rintro ⟨-, -, rfl⟩
    simp at hp
  · simp

/-! ### The minors -/

/-- The directed links of the two sides selected by a sequence of labels. -/
def stripModes (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (f : Fin l → CellMode) :
    Fin l ⊕ Fin l → ((ZMod L × ZMod L) × Bool) × Fin 2
  | .inl i => stripMode a x false i (f i).1
  | .inr i => stripMode a x true i (f i).2

theorem det_fromBlocks_zero_diag {l : ℕ} (B C : Matrix (Fin l) (Fin l) ℂ) :
    (fromBlocks 0 B C 0).det = (-1) ^ l * (B.det * C.det) := by
  have h1 : (fromBlocks 0 1 1 0 : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) ℂ).det = (-1) ^ l := by
    have h2 : (fromBlocks 1 1 0 1 : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) ℂ) *
        fromBlocks 0 1 1 0 = fromBlocks 1 1 1 0 := by
      simp [fromBlocks_multiply]
    have h3 := congrArg det h2
    rw [det_mul, det_fromBlocks_one₁₁, det_fromBlocks_one₁₁] at h3
    simpa [det_neg] using h3
  have h4 : fromBlocks 0 B C 0 = fromBlocks B 0 0 C *
      (fromBlocks 0 1 1 0 : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) ℂ) := by
    simp [fromBlocks_multiply]
  rw [h4, det_mul, h1, det_fromBlocks_zero₁₂, mul_comm]

theorem tridiagDet_neg (α β : ℕ → ℂ) : ∀ n, tridiagDet (fun i ↦ -α i) β n =
    (-1) ^ n * tridiagDet α β n
  | 0 => by simp [tridiagDet]
  | 1 => by simp [tridiagDet]
  | n + 2 => by
    rw [tridiagDet, tridiagDet, tridiagDet_neg α β n, tridiagDet_neg α β (n + 1)]
    ring

/-- The entries of the steps from one side to the other, with the sign `σ` for the steps between the
two links of one plaquette. -/
def stepEntry (σ : ℂ) (A : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℂ) (φ ψ : ℕ → LinkMode) (i j : ℕ) :
    ℂ :=
  if (if (ψ j).1 then j else j + 1) = (if (φ i).1 then i + 1 else i) then
    1 / 2 * (if (φ i).1 ≠ (ψ j).1 then σ else 1) * A i (φ i).1 (φ i).2 (ψ j).2 else 0

theorem det_stepEntry {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (A : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℂ)
    (φ ψ : ℕ → LinkMode) (l : ℕ) :
    (of fun i j : Fin l ↦ stepEntry σ A φ ψ i j).det = σ ^ l *
      tridiagDet (fun i ↦ if (φ i).1 ≠ (ψ i).1 then 1 / 2 * A i (φ i).1 (φ i).2 (ψ i).2 else 0)
        (fun i ↦ if (φ i).1 ∧ (ψ (i + 1)).1 ∧ ¬(φ (i + 1)).1 ∧ ¬(ψ i).1 then
          1 / 4 * (A i true (φ i).2 (ψ (i + 1)).2 * A (i + 1) false (φ (i + 1)).2 (ψ i).2)
            else 0) l := by
  rw [det_eq_tridiagDet (stepEntry σ A φ ψ)]
  · have h1 : (fun i ↦ stepEntry σ A φ ψ i i) = fun i ↦
        σ * if (φ i).1 ≠ (ψ i).1 then 1 / 2 * A i (φ i).1 (φ i).2 (ψ i).2 else 0 := by
      funext i
      rw [stepEntry]
      generalize φ i = p
      generalize ψ i = q
      obtain ⟨_ | _, s⟩ := p <;> obtain ⟨_ | _, s'⟩ := q <;> simp
      all_goals ring
    have h2 : (fun i ↦ stepEntry σ A φ ψ i (i + 1) * stepEntry σ A φ ψ (i + 1) i) = fun i ↦
        if (φ i).1 ∧ (ψ (i + 1)).1 ∧ ¬(φ (i + 1)).1 ∧ ¬(ψ i).1 then
          1 / 4 * (A i true (φ i).2 (ψ (i + 1)).2 * A (i + 1) false (φ (i + 1)).2 (ψ i).2)
            else 0 := by
      funext i
      rw [stepEntry, stepEntry]
      generalize φ i = p
      generalize ψ i = q
      generalize φ (i + 1) = p'
      generalize ψ (i + 1) = q'
      obtain ⟨_ | _, s⟩ := p <;> obtain ⟨_ | _, s'⟩ := q <;> obtain ⟨_ | _, r⟩ := p' <;>
        obtain ⟨_ | _, r'⟩ := q' <;>
          simp [show ¬i + 1 + 1 = i by lia, show ¬i = i + 1 + 1 by lia]
      ring
    rw [h1, h2]
    rcases hσ with rfl | rfl
    · simp only [one_mul, one_pow]
    · simp only [neg_one_mul]
      rw [tridiagDet_neg]
  · intro i j hij
    rw [stepEntry, ite_eq_right]
    split_ifs <;> lia
  · intro i j hij
    rw [stepEntry, ite_eq_right]
    split_ifs <;> lia

/-- **The minor of the lowest order** is the product of the two tridiagonal determinants. The signs
of the steps between the links of one plaquette cancel the sign of the exchange of the two sides. -/
theorem det_bridge_stripModes (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L)
    (g : (ZMod L × ZMod L) × Bool → SU2) {l : ℕ} (hl : l < L) (f : Fin l → CellMode) :
    ((bridge a g).submatrix (stripModes a x f) (stripModes a x f)).det =
      labelDet (upDiag (doubletAt (sideLink a x false) g) (doubletAt (rungLink a x) g))
        (upCross (doubletAt (sideLink a x false) g) (doubletAt (rungLink a x) g)) (extend f) l *
      labelDet (downDiag (doubletAt (sideLink a x true) g) (doubletAt (rungLink a x) g))
        (downCross (doubletAt (sideLink a x true) g) (doubletAt (rungLink a x) g))
          (extend f) l := by
  let b := doubletAt (sideLink a x false) g
  let t := doubletAt (sideLink a x true) g
  let v := doubletAt (rungLink a x) g
  let A : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℂ := fun i o ↦
    if o then b i * v (i + 1) else (b i).adjugate * v i
  let B : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℂ := fun i o ↦
    if o then t i * (v (i + 1)).adjugate else (t i).adjugate * (v i).adjugate
  have he : ∀ i : Fin l, extend f i = f i := fun i ↦ by simp [extend, i.isLt]
  have h1 : (bridge a g).submatrix (stripModes a x f) (stripModes a x f) =
      fromBlocks 0
        (of fun i j : Fin l ↦ stepEntry (if true = a then -1 else 1) A
          (fun i ↦ (extend f i).1) (fun i ↦ (extend f i).2) i j)
        (of fun i j : Fin l ↦ stepEntry (if false = a then -1 else 1) B
          (fun i ↦ (extend f i).2) (fun i ↦ (extend f i).1) i j) 0 := by
    ext (i | i) (j | j) <;>
      simp only [submatrix_apply, stripModes, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, stepEntry, he]
    all_goals
      have hi := i.isLt
      have hj := j.isLt
      rw [bridge_stripMode hL a x g _ _ (by lia) (by lia)]
    · simp
    · generalize (f i).1 = φ
      generalize (f j).2 = ψ
      obtain ⟨_ | _, s⟩ := φ <;> obtain ⟨_ | _, s'⟩ := ψ <;>
        simp [A, b, v, doubletAt, adjugate_doublet]
    · generalize (f i).2 = φ
      generalize (f j).1 = ψ
      obtain ⟨_ | _, s⟩ := φ <;> obtain ⟨_ | _, s'⟩ := ψ <;>
        simp [B, t, v, doubletAt, adjugate_doublet]
    · simp
  have hs : ∀ p : Bool, (if p = a then (-1 : ℂ) else 1) = 1 ∨
      (if p = a then (-1 : ℂ) else 1) = -1 := fun p ↦ by
    split_ifs <;> simp
  rw [h1, det_fromBlocks_zero_diag, det_stepEntry (hs _), det_stepEntry (hs _)]
  have h2 : ((-1 : ℂ) ^ l) *
      ((if true = a then -1 else 1) ^ l * (if false = a then -1 else 1) ^ l) = 1 := by
    have h3 : (-1 : ℂ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
    cases a <;> simp [h3]
  have hu : tridiagDet _ _ l = labelDet (upDiag b v) (upCross b v) (extend f) l :=
    tridiagDet_congr (a := fun i ↦ if (extend f i).1.1 ≠ (extend f i).2.1 then
        1 / 2 * A i (extend f i).1.1 (extend f i).1.2 (extend f i).2.2 else 0)
      (β := fun i ↦ if (extend f i).1.1 ∧ (extend f (i + 1)).2.1 ∧ ¬(extend f (i + 1)).1.1 ∧
          ¬(extend f i).2.1 then
        1 / 4 * (A i true (extend f i).1.2 (extend f (i + 1)).2.2 *
          A (i + 1) false (extend f (i + 1)).1.2 (extend f i).2.2) else 0)
      (fun i _ ↦ by
        generalize extend f i = φ
        obtain ⟨⟨_ | _, s⟩, ⟨_ | _, s'⟩⟩ := φ <;> simp [upDiag, A])
      (fun i _ ↦ by
        generalize extend f i = φ
        generalize extend f (i + 1) = ψ
        obtain ⟨⟨_ | _, s⟩, ⟨_ | _, s'⟩⟩ := φ <;> obtain ⟨⟨_ | _, r⟩, ⟨_ | _, r'⟩⟩ := ψ <;>
          simp [upCross, A])
  have hd : tridiagDet _ _ l = labelDet (downDiag t v) (downCross t v) (extend f) l :=
    tridiagDet_congr (a := fun i ↦ if (extend f i).2.1 ≠ (extend f i).1.1 then
        1 / 2 * B i (extend f i).2.1 (extend f i).2.2 (extend f i).1.2 else 0)
      (β := fun i ↦ if (extend f i).2.1 ∧ (extend f (i + 1)).1.1 ∧ ¬(extend f (i + 1)).2.1 ∧
          ¬(extend f i).1.1 then
        1 / 4 * (B i true (extend f i).2.2 (extend f (i + 1)).1.2 *
          B (i + 1) false (extend f (i + 1)).2.2 (extend f i).1.2) else 0)
      (fun i _ ↦ by
        generalize extend f i = φ
        obtain ⟨⟨_ | _, s⟩, ⟨_ | _, s'⟩⟩ := φ <;> simp [downDiag, B])
      (fun i _ ↦ by
        generalize extend f i = φ
        generalize extend f (i + 1) = ψ
        obtain ⟨⟨_ | _, s⟩, ⟨_ | _, s'⟩⟩ := φ <;> obtain ⟨⟨_ | _, r⟩, ⟨_ | _, r'⟩⟩ := ψ <;>
          simp [downCross, B])
  rw [hu, hd]
  linear_combination (labelDet (upDiag b v) (upCross b v) (extend f) l *
    labelDet (downDiag t v) (downCross t v) (extend f) l) * h2

/-- **The sum of the minors of the lowest order** is given by the transfer recursion. -/
theorem sum_det_bridge_stripModes (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L)
    (g : (ZMod L × ZMod L) × Bool → SU2) {n : ℕ} (hn : n + 1 < L) :
    ∑ f : Fin (n + 1) → CellMode,
      ((bridge a g).submatrix (stripModes a x f) (stripModes a x f)).det =
      ((doubletAt (sideLink a x true) g n).adjugate *
        loopTransfer (sideLink a x false) (sideLink a x true) (rungLink a x) g n *
          doubletAt (sideLink a x false) g n * doubletAt (rungLink a x) g (n + 1)).trace := by
  rw [Finset.sum_congr rfl fun f _ ↦ det_bridge_stripModes hL a x g hn f]
  exact (sums_eq _ _ _ n).1

end RectangleMinor

end LGT

end
