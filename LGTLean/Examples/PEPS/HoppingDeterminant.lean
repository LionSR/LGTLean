/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import LGTLean.Examples.PEPS.PlaquetteCoefficient

/-!
# The amplitude of the pure gauge `SU(2)` state as a determinant on the links of one direction

For `t = x = 0` the state of arXiv:1607.08115 in the background field `𝒢` is `a_𝒢(z) |Ω⟩`, and
`a_𝒢(z)² = det(1 + zM)`, where `M` leads along a directed link and turns a corner at its end. After
a change of the basis of the colours, the step along the directed link `(x, P)` followed by a turn
into `Q` is `w(P, Q) D(𝒢(x, P))` with numbers `w(P, Q)` that do not depend on the vertex
(`LGT.PlaquetteExpansion.stepWeight`).

Every step of `M` leads from one of the two directions of the lattice to the other one. Hence the
directed links of the direction `!a` can be eliminated: `det(1 + zM) = det(1 - z²N)`, where `N`
leads from a link of the direction `a` over one link of the direction `!a` to a link of the
direction `a` (`LGT.PlaquetteExpansion.eval_amplitude_sq_eq_bridge`).

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 535–556 and
1543–1586.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

namespace PlaquetteExpansion

open FermionFock FermionicPEPS FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps
  SquareTorus

open private pos corner cornerMatrix bondMatrix linkFactor turn vertexMatrix_apply
  gaugedBond_sub_transpose ε_mul_ε ε_mul_ε_mul step_out step_in
  from LGTLean.Examples.PEPS.PlaquetteCoefficient

variable {L : ℕ}

/-! ### The matrix of the directed links -/

/-- The group element of a directed link. -/
def legElement (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) (P : TorusLeg) : SU2 :=
  if P.2 then g (x, P.1) else (g (x - unitVec P.1, P.1))⁻¹

/-- The signs of the corners: `√2 T(0, 0, 1)` between the leg opposite to `P` and the leg `Q`. -/
def cornerSign : TorusLeg → TorusLeg → ℂ
  | (false, false), (true, false) => 1
  | (false, false), (true, true) => -1
  | (false, true), (true, _) => 1
  | (true, false), (false, _) => -1
  | (true, true), (false, true) => -1
  | (true, true), (false, false) => 1
  | (false, _), (false, _) => 0
  | (true, _), (true, _) => 0

/-- The weight of a step along `P` followed by a turn into `Q`. -/
def stepWeight (P Q : TorusLeg) : ℂ :=
  1 / √2 * ((if P.2 = Q.2 then Complex.I else -Complex.I) * cornerSign P Q)

theorem stepWeight_eq_zero {P Q : TorusLeg} (h : Q.1 = P.1) : stepWeight P Q = 0 := by
  obtain ⟨_ | _, _ | _⟩ := P <;> obtain ⟨_ | _, _ | _⟩ := Q <;>
    simp_all [stepWeight, cornerSign]

/-- The change of the basis of the colours of a directed link. -/
private def frameMatrix (even : ZMod L × ZMod L → Prop) [DecidablePred even] (x : ZMod L × ZMod L)
    (P : TorusLeg) : Matrix (Fin 2) (Fin 2) ℂ :=
  if even x then (if P.2 then 1 else ε) else (if P.2 then Complex.I • ε else -Complex.I • 1)

private def frameInv (even : ZMod L × ZMod L → Prop) [DecidablePred even] (x : ZMod L × ZMod L)
    (P : TorusLeg) : Matrix (Fin 2) (Fin 2) ℂ :=
  if even x then (if P.2 then 1 else -ε) else (if P.2 then Complex.I • ε else Complex.I • 1)

variable {even : ZMod L × ZMod L → Prop} [DecidablePred even]

private theorem frameMatrix_mul_frameInv (x : ZMod L × ZMod L) (P : TorusLeg) :
    frameMatrix even x P * frameInv even x P = 1 := by
  rw [frameMatrix, frameInv]
  split_ifs <;> simp [ε_mul_ε, smul_smul]

private theorem corner_opp (P Q : TorusLeg) : corner P.opp Q = (1 / √2 * cornerSign P Q : ℂ) •
    if P.2 then (if Q.2 then 1 else ε) else if Q.2 then -ε else 1 := by
  obtain ⟨_ | _, _ | _⟩ := P <;> obtain ⟨_ | _, _ | _⟩ := Q <;>
    simp [corner, TorusLeg.opp, pos, sourceMatrix, cornerSign]

private theorem colour_identity (s : ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) (e o q : Bool) :
    (if o then (if e then -(D * ε) else -(ε * D)) else if e then -(ε * D) else -(D * ε)) *
        (s • if o then (if q then 1 else ε) else if q then -ε else 1) =
      (if e then (if o then 1 else ε) else (if o then Complex.I • ε else -Complex.I • 1)) *
        ((s * if o = q then Complex.I else -Complex.I) • D) *
        if e then (if q then Complex.I • ε else Complex.I • 1) else (if q then 1 else -ε) := by
  have hI : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Complex.I • Complex.I • A = -A := fun A ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  cases e <;> cases o <;> cases q <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, reduceCtorEq, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc, ε_mul_ε, neg_smul, smul_neg, mul_smul, smul_comm Complex.I s, hI, mul_neg]

private theorem turn_eq (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e))
    (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) (P Q : TorusLeg) :
    turn even g x P Q = frameMatrix even x P *
      (stepWeight P Q • doublet (legElement g x P)) * frameInv even (nbr x P) Q := by
  have hp : ∀ x a, even (x + unitVec a) ↔ ¬even x := fun x a ↦ by
    have := hbip (x, a)
    rwa [squareTorus_dst] at this
  have hm : ∀ x a, even (x - unitVec a) ↔ ¬even x := fun x a ↦ by
    have := hp (x - unitVec a) a
    rw [sub_add_cancel] at this
    tauto
  have h := colour_identity (1 / √2 * cornerSign P Q) (doublet (legElement g x P))
    (decide (even x)) P.2 Q.2
  have h1 : legBond (fun e ↦ linkFactor even g e * ε) x P =
      if P.2 then (if even x then -(doublet (legElement g x P) * ε)
        else -(ε * doublet (legElement g x P)))
      else if even x then -(ε * doublet (legElement g x P))
        else -(doublet (legElement g x P) * ε) := by
    obtain ⟨a, _ | _⟩ := P
    · rw [step_in]
      simp only [hm, ite_not, legElement, Bool.false_eq_true, ite_false]
    · rw [step_out]
      simp only [legElement, ite_true]
  have h2 : even (nbr x P) ↔ ¬even x := by
    rw [nbr]
    split_ifs
    · exact hp _ _
    · exact hm _ _
  have h3 : stepWeight P Q =
      1 / √2 * cornerSign P Q * if P.2 = Q.2 then Complex.I else -Complex.I := by
    rw [stepWeight]
    ring
  simp only [decide_eq_true_eq] at h
  rw [turn, h1, corner_opp, h, h3, frameMatrix, frameInv]
  simp only [h2, ite_not]

/-! ### The determinant -/

/-- The step from the directed links of the direction `a` to those of the direction `b`. -/
def stepBlock (a b : Bool) (g : (ZMod L × ZMod L) × Bool → SU2) :
    Matrix (((ZMod L × ZMod L) × Bool) × Fin 2) (((ZMod L × ZMod L) × Bool) × Fin 2) ℂ :=
  of fun i j ↦ if j.1.1 = nbr i.1.1 (a, i.1.2) then
    stepWeight (a, i.1.2) (b, j.1.2) * doublet (legElement g i.1.1 (a, i.1.2)) i.2 j.2 else 0

variable [NeZero L]

/-- **The two steps** from a directed link of the direction `a` over a link of the other direction
to a link of the direction `a`. -/
def bridge (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2) :
    Matrix (((ZMod L × ZMod L) × Bool) × Fin 2) (((ZMod L × ZMod L) × Bool) × Fin 2) ℂ :=
  stepBlock a (!a) g * stepBlock (!a) a g

/-- The directed links, sorted by their direction. -/
private def axisEquiv (a : Bool) :
    (((ZMod L × ZMod L) × Bool) × Fin 2) ⊕ (((ZMod L × ZMod L) × Bool) × Fin 2) ≃
      ((ZMod L × ZMod L) × TorusLeg) × Fin 2 where
  toFun
    | .inl ((x, o), s) => ((x, (a, o)), s)
    | .inr ((x, o), s) => ((x, (!a, o)), s)
  invFun
    | ((x, (b, o)), s) => if b = a then .inl ((x, o), s) else .inr ((x, o), s)
  left_inv := by rintro (⟨⟨x, o⟩, s⟩ | ⟨⟨x, o⟩, s⟩) <;> cases a <;> simp
  right_inv := by rintro ⟨⟨x, b, o⟩, s⟩; cases a <;> cases b <;> simp

private def colourBlock (F : ZMod L × ZMod L → TorusLeg → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (((ZMod L × ZMod L) × TorusLeg) × Fin 2) (((ZMod L × ZMod L) × TorusLeg) × Fin 2) ℂ :=
  of fun i j ↦ if i.1 = j.1 then F i.1.1 i.1.2 i.2 j.2 else 0

private theorem colourBlock_mul (F G : ZMod L × ZMod L → TorusLeg → Matrix (Fin 2) (Fin 2) ℂ) :
    colourBlock F * colourBlock G = colourBlock fun x P ↦ F x P * G x P := by
  ext ⟨p, s⟩ ⟨q, s'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · by_cases h : p = q <;> simp [colourBlock, h, Matrix.mul_apply]
  · intro r _ hr
    simp [colourBlock, hr.symm]
  · simp

private theorem hopMatrix_eq
    {K K' : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix (Fin 2) (Fin 2) ℂ}
    {F G : ZMod L × ZMod L → TorusLeg → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ x P Q, K x P Q = F x P * K' x P Q * G (nbr x P) Q) :
    (hopMatrix K : Matrix (((ZMod L × ZMod L) × TorusLeg) × Fin 2) _ ℂ) =
      colourBlock F * hopMatrix K' * colourBlock G := by
  ext ⟨⟨x, P⟩, s⟩ ⟨⟨y, Q⟩, s'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (y, Q)]
  · have h1 : ∀ r, (colourBlock F * hopMatrix K') ((x, P), s) ((y, Q), r) =
        if y = nbr x P then (F x P * K' x P Q) s r else 0 := fun r ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (x, P)]
      · simp only [colourBlock, hopMatrix, of_apply, ite_true, mul_ite, mul_zero]
        split_ifs <;> simp [Matrix.mul_apply]
      · intro r _ hr
        simp [colourBlock, hr.symm]
      · simp
    simp only [h1]
    simp only [colourBlock, hopMatrix, of_apply, ite_true, h, ite_mul, zero_mul]
    split_ifs with hy
    · subst hy
      rw [Matrix.mul_apply]
    · simp
  · intro r _ hr
    simp [colourBlock, hr]
  · simp

private theorem det_one_add_conj {n : Type*} [Fintype n] [DecidableEq n] {V W M : Matrix n n ℂ}
    (h : V * W = 1) (z : ℂ) : (1 + z • (V * M * W)).det = (1 + z • M).det := by
  have h1 : 1 + z • (V * M * W) = V * (1 + z • M) * W := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : V.det * W.det = 1 := by rw [← det_mul, h, det_one]
  rw [h1, det_mul, det_mul, mul_right_comm, h2, one_mul]

/-- **The square of the amplitude is a determinant on the directed links of one direction.**
Source of the state: arXiv:1607.08115, lines 1543–1586. -/
theorem eval_amplitude_sq_eq_bridge
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) (a : Bool) (z : ℂ) :
    (amplitude even η g).eval z ^ 2 = (1 - z ^ 2 • bridge a g).det := by
  have h1 : ((bondMatrix even g - (bondMatrix even g)ᵀ)ᴴ *
      (cornerMatrix L η - (cornerMatrix L η)ᵀ).toBlocks₂₂).submatrix torusLegMode torusLegMode =
        hopMatrix (turn even g) := by
    rw [← submatrix_mul_equiv _ _ _ torusLegMode]
    ext ⟨⟨x, P⟩, i⟩ ⟨⟨y, Q⟩, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (nbr x P, P.opp)]
    · simp only [submatrix_apply, bondMatrix, cornerMatrix,
        conjTranspose_bondBlocks (gaugedBond_sub_transpose g),
        toBlocks₂₂_vertexBlocks (K := fun _ ↦ corner)
          (fun v Q Q' i j h h' ↦ vertexMatrix_apply η v v v Q Q' i j h h'),
        and_self, ite_true, hopMatrix, of_apply, turn, Matrix.mul_apply]
      split_ifs <;> simp
    · rintro ⟨w, R⟩ - hw
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [submatrix_apply, bondMatrix, conjTranspose_bondBlocks (gaugedBond_sub_transpose g),
        ite_eq_right fun h ↦ hw (Prod.ext h.1 h.2), zero_mul]
    · simp
  have h2 : ∀ M : Matrix (TorusVirtualMode L (Fin 2)) (TorusVirtualMode L (Fin 2)) ℂ,
      (-M).charpolyRev.eval z = (1 + z • M.submatrix torusLegMode torusLegMode).det := fun M ↦ by
    rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det, ← det_submatrix_equiv_self torusLegMode]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij] <;> ring
  have h3 : colourBlock (frameMatrix even) * colourBlock (frameInv even) =
      (1 : Matrix (((ZMod L × ZMod L) × TorusLeg) × Fin 2) _ ℂ) := by
    rw [colourBlock_mul]
    ext ⟨p, s⟩ ⟨q, s'⟩
    simp only [frameMatrix_mul_frameInv, colourBlock, of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [← eval_pow, amplitude, amplitudePoly_sq, h2, h1,
    hopMatrix_eq (turn_eq hbip g), det_one_add_conj h3,
    ← det_submatrix_equiv_self (axisEquiv a)]
  have h4 : (1 + z • hopMatrix fun x P Q ↦ stepWeight P Q • doublet (legElement g x P)).submatrix
      (axisEquiv a) (axisEquiv a) =
        fromBlocks 1 (z • stepBlock a (!a) g) (z • stepBlock (!a) a g) 1 := by
    ext (⟨⟨x, o⟩, s⟩ | ⟨⟨x, o⟩, s⟩) (⟨⟨y, q⟩, s'⟩ | ⟨⟨y, q⟩, s'⟩) <;>
      simp [axisEquiv, hopMatrix, stepBlock, stepWeight_eq_zero, Matrix.one_apply]
  rw [h4, det_fromBlocks_one₂₂, bridge, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

end PlaquetteExpansion

end LGT

end
