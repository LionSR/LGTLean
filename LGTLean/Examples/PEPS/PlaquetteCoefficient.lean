/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.PlaquetteExpansion
import LGTLean.Examples.PEPS.StaggeredSU2
import LGTLean.Gauge.Lattices.SquareTorusLegs
import LGTLean.Realization.FermionGaussian.AmplitudeExpansion

/-!
# The first correction of the `SU(2)` state is `z⁴/4` times the sum of the plaquettes

Zohar, Wahl, Burrello and Cirac take the state of
`LGT.FermionicPEPS.SU2.staggeredState` on a square lattice with the rotation-invariant matrix
`T(t, x, z)` at every vertex. For `t = x = 0` they expand it in `z` around one plaquette `P`, as
`|Ω⟩ + (z⁴/4) |W⟩ + (z⁴/4) |W†⟩ + …`, without a derivation. For `SU(2)` the two corrections are the
same vector (`LGT.PlaquetteExpansion.wilsonLoop_reverse`), so the coefficient of `|W⟩` would be
`z⁴/2`. This file computes it on the torus `L × L`, `L ≥ 3`, with a staggering of the vertices, that
is, on the lattice of the source with `L` even: the state in the background field `𝒢` is
`a_𝒢(z) |Ω⟩` with

`a_𝒢(z) = 1 + (z⁴/4) Σ_P tr 𝒢(P) + O(z⁵)`,

uniformly in `𝒢`. Every plaquette occurs once, with the coefficient `z⁴/4`, so the printed second
term is to be omitted.

The amplitude satisfies `a_𝒢(z)² = det(1 + z σ† d)`. The matrix `σ† d` leads from a leg of a vertex
over the link to the neighbour and there around a corner. Its closed paths with fewer than four
corners vanish, and those with four corners are the plaquettes in both orientations, each with the
trace `-tr 𝒢(P) / 4`.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 535–556 and
1543–1582.

## Main definitions

* `LGT.PlaquetteExpansion.sourceMatrix` — the matrix `T(t, x, z)`.
* `LGT.PlaquetteExpansion.torusState` — the state on the torus.

## Main results

* `LGT.PlaquetteExpansion.torusState_projectedState` — the state is a polynomial times the vacuum.
* `LGT.PlaquetteExpansion.exists_norm_projectedState_sub_le` — the first correction.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

namespace PlaquetteExpansion

open FermionFock FermionicPEPS FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps
  SquareTorus

/-! ### The matrix of the source -/

/-- **The matrix `T(t, x, z)`** in the modes `ψ, l, d` and `r, u`, with the phase `η` of the
rotation of the matter. Source: arXiv:1607.08115, `Tgen`, lines 546–556. -/
def sourceMatrix (η t x z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, t, η⁻¹ * t, -(η⁻¹ ^ 2 * t), -(η⁻¹ ^ 3 * t);
    t, x, z / √2, 0, z / √2;
    η⁻¹ * t, z / √2, x, -(z / √2), 0;
    η⁻¹ ^ 2 * t, 0, z / √2, -x, -(z / √2);
    η⁻¹ ^ 3 * t, -(z / √2), 0, -(z / √2), -x]

variable {L : ℕ}

/-- The position of a leg in the list `ψ, l, d, r, u`. -/
def legIndex (v : ZMod L × ZMod L) :
    RightLeg (squareTorus L) v ⊕ LeftLeg (squareTorus L) v → Fin 5
  | .inl (.inl _) => 0
  | .inl (.inr e) => if e.val.2 then 2 else 1
  | .inr e => if e.val.2 then 4 else 3

/-- The matrix of the source has the form that the Gauss law requires. Source: arXiv:1607.08115,
`TSU2`, lines 478–488. -/
theorem isSchurForm_sourceMatrix (η t x z : ℂ) (v : ZMod L × ZMod L) :
    IsSchurForm ((sourceMatrix η t x z).submatrix (legIndex v) (legIndex v)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | ⟨⟨i, _ | _⟩, hi⟩) (j | ⟨⟨j, _ | _⟩, hj⟩) <;> simp [legIndex, sourceMatrix]
  · rintro ⟨⟨i, _ | _⟩, hi⟩ ⟨⟨j, _ | _⟩, hj⟩ <;> simp [legIndex, sourceMatrix]
  · rintro (i | ⟨⟨i, _ | _⟩, hi⟩) ⟨⟨j, _ | _⟩, hj⟩ <;> simp [legIndex, sourceMatrix]

variable [NeZero L] {even : ZMod L × ZMod L → Prop} [DecidablePred even]

/-- **The state of the source on the torus**, with the singlets on the links. Source:
arXiv:1607.08115, lines 283–311 and 546–556. -/
def torusState (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e))
    (η t x z : ℂ) :
    Staggered (squareTorus L) even doublet fun _ : (ZMod L × ZMod L) × Bool ↦ doublet :=
  staggeredState hbip (fun v ↦ (sourceMatrix η t x z).submatrix (legIndex v) (legIndex v))
    (isSchurForm_sourceMatrix η t x z) fun _ ↦ 1

omit [NeZero L] in
/-- **A torus of even size is bipartite**, as the source requires. -/
theorem exists_bipartite_squareTorus (hL : Even L) : ∃ even : ZMod L × ZMod L → Prop,
    ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e) := by
  let f := ZMod.castHom hL.two_dvd (ZMod 2)
  refine ⟨fun v ↦ f (v.1 + v.2) = 0, fun ⟨v, a⟩ ↦ ?_⟩
  have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬y = 0 := by decide
  have h1 : f (v.1 + v.2 + 1) = 0 ↔ ¬f (v.1 + v.2) = 0 := by rw [map_add, map_one, h]
  rw [squareTorus_dst, ← h1]
  cases a <;> simp [unitVec, add_right_comm, add_assoc]

/-! ### The matrices of the vertices and of the bonds between the legs -/

/-- The position of a virtual leg in the list `ψ, l, d, r, u`. -/
private def pos (P : TorusLeg) : Fin 5 :=
  if P.2 then (if P.1 then 4 else 3) else if P.1 then 2 else 1

/-- The corner from the leg `P` to the leg `Q` of a vertex. -/
private def corner (P Q : TorusLeg) : Matrix (Fin 2) (Fin 2) ℂ :=
  if P.2 then
    if Q.2 then -(sourceMatrix 1 0 0 1 (pos P) (pos Q)) • ε
    else sourceMatrix 1 0 0 1 (pos P) (pos Q) • 1
  else if Q.2 then sourceMatrix 1 0 0 1 (pos P) (pos Q) • 1
  else sourceMatrix 1 0 0 1 (pos P) (pos Q) • ε

omit [NeZero L] in
/-- The antisymmetric part of the matrix of the fiducial state, leg by leg. -/
private theorem fiducialMatrix_sub_transpose_apply {R L : Type*} [Fintype R] [Fintype L]
    [DecidableEq R] [DecidableEq L] {S : Matrix (R ⊕ L) (R ⊕ L) ℂ} (hS : IsSchurForm S)
    (i j : Fin 2) (p q : R ⊕ L) :
    (fiducialMatrix S - (fiducialMatrix S)ᵀ) (i, p) (j, q) =
      match p, q with
      | .inl p, .inl q => S (.inl p) (.inl q) * ε i j
      | .inl p, .inr q => S (.inl p) (.inr q) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      | .inr p, .inl q => S (.inr p) (.inl q) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      | .inr p, .inr q => -S (.inr p) (.inr q) * ε i j := by
  have hinj := (bijective_modes (R := R) (L := L)).1
  have h1 : ∀ p q, (fiducialMatrix S - (fiducialMatrix S)ᵀ) (negMode p) (posMode q) = S p q :=
    fun p q ↦ extend_sub_transpose_apply_inl_inr hinj S p q
  have h2 : ∀ p q, (fiducialMatrix S - (fiducialMatrix S)ᵀ) (posMode q) (negMode p) = -S p q :=
    fun p q ↦ by
      rw [← h1 p q]
      simp
  have h3 : ∀ p q, (fiducialMatrix S - (fiducialMatrix S)ᵀ) (negMode p) (negMode q) = 0 :=
    fun p q ↦ by
      rw [Matrix.sub_apply, Matrix.transpose_apply, fiducialMatrix, extend_apply_inl_inl hinj,
        extend_apply_inl_inl hinj, sub_zero]
  have h4 : ∀ p q, (fiducialMatrix S - (fiducialMatrix S)ᵀ) (posMode p) (posMode q) = 0 :=
    fun p q ↦ by
      rw [Matrix.sub_apply, Matrix.transpose_apply, fiducialMatrix, extend_apply_inr_inr hinj,
        extend_apply_inr_inr hinj, sub_zero]
  have e1 := h1 p q
  have e2 := h2 q p
  have e3 := h3 p q
  have e4 := h4 p q
  rcases p with p | p <;> rcases q with q | q <;>
    simp only [negMode, posMode, Sum.elim_inl, Sum.elim_inr] at e1 e2 e3 e4
  · rw [hS.right] at e2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e1, e2, e3, e4] <;>
      simp [ε]
  · rw [hS.mixed, neg_neg] at e2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e1, e2, e3, e4] <;> simp
  · rw [← hS.mixed] at e2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e1, e2, e3, e4] <;> simp
  · rw [hS.left] at e2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e1, e2, e3, e4] <;>
      simp [ε]

/-- The virtual modes of the torus. -/
private abbrev VirtualMode (L : ℕ) : Type :=
  (Σ _ : (ZMod L × ZMod L) × Bool, Fin 2) ⊕ Σ _ : (ZMod L × ZMod L) × Bool, Fin 2

omit [NeZero L] in
/-- The virtual modes are the components of the legs of the vertices. -/
private def legMode : ((ZMod L × ZMod L) × TorusLeg) × Fin 2 ≃ VirtualMode L where
  toFun
    | ((x, (a, true)), i) => .inl ⟨(x, a), i⟩
    | ((x, (a, false)), i) => .inr ⟨(x - unitVec a, a), i⟩
  invFun
    | .inl ⟨(x, a), i⟩ => ((x, (a, true)), i)
    | .inr ⟨(x, a), i⟩ => ((x + unitVec a, (a, false)), i)
  left_inv := by rintro ⟨⟨x, a, _ | _⟩, i⟩ <;> simp
  right_inv := by rintro (⟨⟨x, a⟩, i⟩ | ⟨⟨x, a⟩, i⟩) <;> simp

omit [NeZero L] in
private theorem modeVertex_legMode (y : ZMod L × ZMod L) (Q : TorusLeg) (i : Fin 2) :
    modeVertex (n := fun _ ↦ Fin 2) (squareTorus L) (.inr (legMode ((y, Q), i))) = y := by
  obtain ⟨a, _ | _⟩ := Q
  · change (squareTorus L).dst (y - unitVec a, a) = y
    rw [squareTorus_dst, sub_add_cancel]
  · rfl

private theorem blockDiagonal'_vertexEquiv {V E : Type*} [DecidableEq V] {n : V → Type*}
    {r s : E → Type*} {Λ : Lattice V E}
    (K : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) (m m' : Mode n r s) :
    ((blockDiagonal' K).submatrix (FermionicPEPS.vertexEquiv n r s Λ).symm
        (FermionicPEPS.vertexEquiv n r s Λ).symm) m m' =
      if h : modeVertex Λ m' = modeVertex Λ m then K (modeVertex Λ m) ⟨m, rfl⟩ ⟨m', h⟩ else 0 := by
  have h1 : ∀ m, (FermionicPEPS.vertexEquiv n r s Λ).symm m = ⟨modeVertex Λ m, ⟨m, rfl⟩⟩ := fun _ ↦ rfl
  rw [submatrix_apply, h1, h1]
  split_ifs with h
  · rw [show (⟨modeVertex Λ m', ⟨m', rfl⟩⟩ : Σ x, VertexMode n r s Λ x) =
      ⟨modeVertex Λ m, ⟨m', h⟩⟩ from Sigma.subtype_ext h rfl, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ fun h' ↦ h h'.symm]

/-- The matrix of all vertices for `t = x = 0` and `z = 1`. -/
private def cornerMatrix (L : ℕ) [NeZero L] (η : ℂ) :
    Matrix (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2) (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2)
      fun _ ↦ Fin 2) (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2) ℂ :=
  (blockDiagonal' (vertexMatrix (Λ := squareTorus L) fun v ↦
    (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v))).submatrix
      (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm

private theorem cornerMatrix_sub_transpose (η : ℂ) :
    cornerMatrix L η - (cornerMatrix L η)ᵀ =
      (blockDiagonal' fun v ↦ vertexMatrix (Λ := squareTorus L) (fun v ↦
        (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v -
          (vertexMatrix (Λ := squareTorus L) (fun v ↦
        (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v)ᵀ).submatrix
      (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm := by
  rw [cornerMatrix, transpose_submatrix, blockDiagonal'_transpose,
    show (fun v ↦ vertexMatrix (Λ := squareTorus L) (fun v ↦
        (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v -
          (vertexMatrix (Λ := squareTorus L) (fun v ↦
        (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v)ᵀ) = _ - _ from rfl,
    blockDiagonal'_sub]
  rfl

private theorem vertexMatrix_apply (η : ℂ) (v y y' : ZMod L × ZMod L) (Q Q' : TorusLeg)
    (i j : Fin 2) (h h') :
    (vertexMatrix (Λ := squareTorus L) (fun v ↦
        (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v -
          (vertexMatrix (Λ := squareTorus L) (fun v ↦
        (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v)ᵀ)
      ⟨.inr (legMode ((y, Q), i)), h⟩ ⟨.inr (legMode ((y', Q'), j)), h'⟩ = corner Q Q' i j := by
  refine (fiducialMatrix_sub_transpose_apply (isSchurForm_sourceMatrix η 0 0 1 v) _ _ _ _).trans ?_
  obtain ⟨_ | _, _ | _⟩ := Q <;> obtain ⟨_ | _, _ | _⟩ := Q' <;>
    simp [legMode, legIndex, corner, pos, sourceMatrix] <;> rfl

/-- **The corners**: the matrix of the vertices between the legs. -/
private theorem toBlocks₂₂_cornerMatrix (η : ℂ) (y y' : ZMod L × ZMod L) (Q Q' : TorusLeg)
    (i j : Fin 2) :
    (cornerMatrix L η - (cornerMatrix L η)ᵀ).toBlocks₂₂ (legMode ((y, Q), i))
        (legMode ((y', Q'), j)) = if y' = y then corner Q Q' i j else 0 := by
  rw [toBlocks₂₂, of_apply, cornerMatrix_sub_transpose, blockDiagonal'_vertexEquiv]
  simp only [modeVertex_legMode, vertexMatrix_apply, dite_eq_ite]

/-- The matter is not coupled for `t = 0`. -/
private theorem cornerMatrix_inl (η : ℂ) (i : Σ _ : ZMod L × ZMod L, Fin 2) (j) :
    (cornerMatrix L η - (cornerMatrix L η)ᵀ) (.inl i) j = 0 := by
  rw [cornerMatrix_sub_transpose, blockDiagonal'_vertexEquiv]
  split_ifs with h
  · refine (fiducialMatrix_sub_transpose_apply
      (isSchurForm_sourceMatrix η 0 0 1 _) _ _ _ _).trans ?_
    rcases j with j | ⟨⟨j, _ | _⟩, _⟩ | ⟨⟨j, _ | _⟩, _⟩ <;>
      simp [legIndex, sourceMatrix]
  · rfl

/-! ### The bonds in a background field -/

/-- The matrix by which the group element of a link enters the bond. -/
private def linkFactor (even : ZMod L × ZMod L → Prop) [DecidablePred even]
    (g : (ZMod L × ZMod L) × Bool → SU2) (e : (ZMod L × ZMod L) × Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (stagger (¬even ((squareTorus L).src e)) doublet (g e)⁻¹)ᴴ

/-- The matrix of all bonds in the background field `g`. -/
private def bondMatrix (even : ZMod L × ZMod L → Prop) [DecidablePred even]
    (g : (ZMod L × ZMod L) × Bool → SU2) : Matrix (VirtualMode L) (VirtualMode L) ℂ :=
  (blockDiagonal' (gaugedBond (s := fun _ ↦ Fin 2)
    (fun e ↦ stagger (¬even ((squareTorus L).src e)) doublet) (fun _ ↦ singletBond 1) g)).submatrix
      (linkEquiv _ _).symm (linkEquiv _ _).symm

omit [NeZero L] in
private theorem gaugedBond_sub_transpose (g : (ZMod L × ZMod L) × Bool → SU2)
    (e : (ZMod L × ZMod L) × Bool) :
    gaugedBond (s := fun _ ↦ Fin 2) (fun e ↦ stagger (¬even ((squareTorus L).src e)) doublet)
        (fun _ ↦ singletBond 1) g e -
      (gaugedBond (s := fun _ ↦ Fin 2) (fun e ↦ stagger (¬even ((squareTorus L).src e)) doublet)
        (fun _ ↦ singletBond 1) g e)ᵀ =
      fromBlocks 0 (linkFactor even g e * ε) (ε * (linkFactor even g e)ᵀ) 0 := by
  have h : ∀ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
      A * B * Aᵀ - (A * B * Aᵀ)ᵀ = A * (B - Bᵀ) * Aᵀ := fun A B ↦ by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc A Bᵀ]
  rw [gaugedBond, h, singletBond_sub_transpose, one_smul, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, transpose_one,
    Matrix.mul_one, Matrix.one_mul]
  rfl

/-- The step along a leg. -/
private def step (even : ZMod L × ZMod L → Prop) [DecidablePred even]
    (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) (P : TorusLeg) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if P.2 then (ε * (linkFactor even g (x, P.1))ᵀ)ᴴ
  else (linkFactor even g (x - unitVec P.1, P.1) * ε)ᴴ

omit [NeZero L] in
/-- **The links**: the matrix of the bonds between the legs. -/
private theorem conjTranspose_bondMatrix (g : (ZMod L × ZMod L) × Bool → SU2)
    (x y : ZMod L × ZMod L) (P Q : TorusLeg) (i j : Fin 2) :
    (bondMatrix even g - (bondMatrix even g)ᵀ)ᴴ (legMode ((x, P), i)) (legMode ((y, Q), j)) =
      if y = nbr x P ∧ Q = P.opp then step even g x P i j else 0 := by
  have h1 : bondMatrix even g - (bondMatrix even g)ᵀ =
      (blockDiagonal' fun e ↦ fromBlocks 0 (linkFactor even g e * ε)
        (ε * (linkFactor even g e)ᵀ) 0).submatrix (linkEquiv _ _).symm (linkEquiv _ _).symm := by
    rw [bondMatrix, transpose_submatrix, blockDiagonal'_transpose,
      show (fun e ↦ fromBlocks 0 (linkFactor even g e * ε) (ε * (linkFactor even g e)ᵀ) 0) =
        _ - _ from funext fun e ↦ (gaugedBond_sub_transpose g e).symm, blockDiagonal'_sub]
    rfl
  have h2 : ∀ e e' (k k' : Fin 2 ⊕ Fin 2),
      (blockDiagonal' fun e ↦ fromBlocks 0 (linkFactor even g e * ε)
        (ε * (linkFactor even g e)ᵀ) 0) ⟨e, k⟩ ⟨e', k'⟩ =
        if e = e' then (fromBlocks 0 (linkFactor even g e * ε)
        (ε * (linkFactor even g e)ᵀ) 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) k k' else 0 := by
    intro e e' k k'
    split_ifs with h
    · subst h
      rw [blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
  rw [conjTranspose_apply, h1, submatrix_apply]
  obtain ⟨a, _ | _⟩ := P <;> obtain ⟨b, _ | _⟩ := Q
  · refine (congrArg star (h2 (y - unitVec b, b) (x - unitVec a, a) (.inr j) (.inr i))).trans ?_
    simp [TorusLeg.opp]
  · refine (congrArg star (h2 (y, b) (x - unitVec a, a) (.inl j) (.inr i))).trans ?_
    by_cases h : y = x - unitVec a ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [nbr, TorusLeg.opp, step]
    · simp [nbr, TorusLeg.opp, h]
  · refine (congrArg star (h2 (y - unitVec b, b) (x, a) (.inr j) (.inl i))).trans ?_
    by_cases h : y = x + unitVec a ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [nbr, TorusLeg.opp, step]
    · have h' : ¬(y - unitVec b = x ∧ b = a) := by
        rintro ⟨rfl, rfl⟩
        simp at h
      simp [nbr, TorusLeg.opp, h, h']
  · refine (congrArg star (h2 (y, b) (x, a) (.inl j) (.inl i))).trans ?_
    simp [TorusLeg.opp]

/-! ### Closed paths -/

/-- The step along a leg followed by a corner. -/
private def turn (even : ZMod L × ZMod L → Prop) [DecidablePred even]
    (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) (P Q : TorusLeg) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  step even g x P * corner P.opp Q

private theorem submatrix_mul_eq_hopMatrix (η : ℂ) (g : (ZMod L × ZMod L) × Bool → SU2) :
    ((bondMatrix even g - (bondMatrix even g)ᵀ)ᴴ *
      (cornerMatrix L η - (cornerMatrix L η)ᵀ).toBlocks₂₂).submatrix legMode legMode =
      hopMatrix (turn even g) := by
  rw [← submatrix_mul_equiv _ _ _ legMode]
  ext ⟨⟨x, P⟩, i⟩ ⟨⟨y, Q⟩, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (nbr x P, P.opp)]
  · simp only [submatrix_apply, conjTranspose_bondMatrix, toBlocks₂₂_cornerMatrix, and_self,
      ite_true, hopMatrix, of_apply, turn, Matrix.mul_apply]
    split_ifs <;> simp
  · rintro ⟨z, R⟩ - hz
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [submatrix_apply, conjTranspose_bondMatrix, ite_eq_right fun h ↦ hz (Prod.ext h.1 h.2),
      zero_mul]
  · simp

omit [NeZero L] in
private theorem turn_eq_zero (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L)
    (P Q : TorusLeg) (h : Q.1 = P.1) : turn even g x P Q = 0 := by
  obtain ⟨_ | _, _ | _⟩ := P <;> obtain ⟨_ | _, _ | _⟩ := Q <;>
    simp_all [turn, corner, TorusLeg.opp, pos, sourceMatrix]

private theorem trace_submatrix_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix n n ℂ) (e : m ≃ n) (k : ℕ) :
    ((M.submatrix e e) ^ k).trace = (M ^ k).trace := by
  have h : ∀ k, (M.submatrix e e) ^ k = (M ^ k).submatrix e e := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]
  rw [h]
  exact e.sum_comp fun i ↦ (M ^ k) i i

private theorem trace_pow (η : ℂ) (g : (ZMod L × ZMod L) × Bool → SU2) (k : ℕ) :
    (((bondMatrix even g - (bondMatrix even g)ᵀ)ᴴ *
      (cornerMatrix L η - (cornerMatrix L η)ᵀ).toBlocks₂₂) ^ k).trace =
      (hopMatrix (turn even g) ^ k).trace := by
  rw [← submatrix_mul_eq_hopMatrix η g, trace_submatrix_pow]

/-! ### The plaquettes -/

private theorem ε_mul_ε : ε * ε = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]

private theorem ε_mul_ε_mul (A : Matrix (Fin 2) (Fin 2) ℂ) : ε * (ε * A) = -A := by
  rw [← Matrix.mul_assoc, ε_mul_ε, Matrix.neg_mul, Matrix.one_mul]

private theorem conjTranspose_ε : εᴴ = -ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε]

/-- The inverse of an element of `SU(2)` is `-ε gᵀ ε`. -/
private theorem doublet_inv_transpose (g : SU2) : (doublet g⁻¹)ᵀ = -(ε * doublet g * ε) := by
  have h1 : doublet g * doublet g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : doublet g * ε * (doublet g)ᵀ = ε := by
    rw [mul_ε_mul_transpose, show (doublet g).det = 1 from g.property.2, one_smul]
  have h3 : (doublet g)ᵀ * (doublet g⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]
  have h4 : ε * (doublet g⁻¹)ᵀ = doublet g * ε := by
    calc ε * (doublet g⁻¹)ᵀ = doublet g * ε * ((doublet g)ᵀ * (doublet g⁻¹)ᵀ) := by
          rw [← Matrix.mul_assoc, h2]
      _ = _ := by rw [h3, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← h4, ε_mul_ε_mul, neg_neg]

private theorem conjTranspose_doublet (g : SU2) : (doublet g)ᴴ = doublet g⁻¹ := rfl

omit [NeZero L] in
/-- The step along a leg that leaves the vertex. -/
private theorem step_out (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) (a : Bool) :
    step even g x (a, true) =
      if even x then -(doublet (g (x, a)) * ε) else -(ε * doublet (g (x, a))) := by
  have h : step even g x (a, true) = (ε * (linkFactor even g (x, a))ᵀ)ᴴ := rfl
  rw [h, conjTranspose_mul, conjTranspose_ε, linkFactor]
  split_ifs with hx
  · rw [stagger_of_neg (not_not.mpr hx), dualHom_apply, inv_inv, Matrix.mul_neg]
    congr 2
    ext i j
    simp
  · rw [stagger_of_pos hx, conjTranspose_doublet, inv_inv]
    have h1 : (doublet (g (x, a)))ᵀᴴ = (doublet (g (x, a))⁻¹)ᵀ := by
      rw [← conjTranspose_doublet]
      ext i j
      simp
    rw [h1, doublet_inv_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, ε_mul_ε,
      Matrix.mul_neg, Matrix.mul_one, neg_neg]

omit [NeZero L] in
/-- The step along a leg that enters the vertex. -/
private theorem step_in (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) (a : Bool) :
    step even g x (a, false) =
      if even (x - unitVec a) then -(doublet (g (x - unitVec a, a))⁻¹ * ε)
      else -(ε * doublet (g (x - unitVec a, a))⁻¹) := by
  have h : step even g x (a, false) = (linkFactor even g (x - unitVec a, a) * ε)ᴴ := rfl
  rw [h, conjTranspose_mul, conjTranspose_ε, linkFactor, conjTranspose_conjTranspose]
  split_ifs with hx
  · rw [stagger_of_neg (not_not.mpr hx), dualHom_apply, doublet_inv_transpose, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc, ε_mul_ε_mul]
  · rw [stagger_of_pos hx, Matrix.neg_mul]

private theorem trace_even (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * ε * (ε * B * ε) * (ε * C) * (D * ε * ε)).trace = -(A * B * C * D).trace := by
  simp only [Matrix.mul_assoc, ε_mul_ε_mul, ε_mul_ε, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_one, trace_neg, neg_neg]

private theorem trace_odd (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (ε * A * (B * ε * ε) * (C * ε) * (ε * D * ε)).trace = -(A * B * C * D).trace := by
  have h : ε * A * (B * ε * ε) * (C * ε) * (ε * D * ε) = ε * (A * B * C * D * ε) := by
    simp only [Matrix.mul_assoc, ε_mul_ε_mul, ε_mul_ε, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.one_mul, neg_neg]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc _ ε, ε_mul_ε, Matrix.mul_neg, Matrix.mul_one,
    trace_neg]

omit [NeZero L] in
/-- **The four corners of a plaquette** in the two orientations. -/
private theorem trace_plaquette
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e))
    (g : (ZMod L × ZMod L) × Bool → SU2) (x : ZMod L × ZMod L) :
    (turn even g x (false, true) (true, true) *
        turn even g (x + unitVec false) (true, true) (false, false) *
        turn even g (x + unitVec false + unitVec true) (false, false) (true, false) *
        turn even g (x + unitVec true) (true, false) (false, true)).trace +
      (turn even g x (true, true) (false, true) *
        turn even g (x + unitVec true) (false, true) (true, false) *
        turn even g (x + unitVec true + unitVec false) (true, false) (false, false) *
        turn even g (x + unitVec false) (false, false) (true, true)).trace =
      -(1 / 2) * (doublet ((squarePlaquette x).holonomy g)).trace := by
  have hp : ∀ a, even (x + unitVec a) ↔ ¬even x := fun a ↦ by
    have := hbip (x, a)
    rwa [squareTorus_dst] at this
  have e1 : (x.1 + 1, x.2) = x + unitVec false := by ext <;> simp [unitVec]
  have e2 : (x.1, x.2 + 1) = x + unitVec true := by ext <;> simp [unitVec]
  have hw : (1 / (√2 : ℂ)) ^ 4 = 1 / 4 := by
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
    norm_num
  rw [holonomy_squarePlaquette, e1, e2]
  have e3 : x + unitVec false + unitVec true - unitVec false = x + unitVec true := by abel
  have e4 : x + unitVec true + unitVec false - unitVec true = x + unitVec false := by abel
  have c1 : corner (false, false) (true, true) = (1 / (√2 : ℂ)) • 1 := by
    simp [corner, pos, sourceMatrix]
  have c2 : corner (true, false) (false, false) = (1 / (√2 : ℂ)) • ε := by
    simp [corner, pos, sourceMatrix]
  have c3 : corner (false, true) (true, false) = (1 / (√2 : ℂ)) • 1 := by
    simp [corner, pos, sourceMatrix]
  have c4 : corner (true, true) (false, true) = (1 / (√2 : ℂ)) • ε := by
    simp [corner, pos, sourceMatrix]
  have c5 : corner (true, false) (false, true) = -(1 / (√2 : ℂ)) • 1 := by
    simp [corner, pos, sourceMatrix]
  have c6 : corner (false, false) (true, false) = (1 / (√2 : ℂ)) • ε := by
    simp [corner, pos, sourceMatrix]
  have c7 : corner (true, true) (false, false) = -(1 / (√2 : ℂ)) • 1 := by
    simp [corner, pos, sourceMatrix]
  have c8 : corner (false, true) (true, true) = (1 / (√2 : ℂ)) • ε := by
    simp [corner, pos, sourceMatrix]
  -- the plaquette in the opposite orientation
  have hinv : (doublet (g (x, true)) * doublet (g (x + unitVec true, false)) *
      doublet (g (x + unitVec false, true))⁻¹ * doublet (g (x, false))⁻¹).trace =
      (doublet (g (x, false) * g (x + unitVec false, true) * (g (x + unitVec true, false))⁻¹ *
        (g (x, true))⁻¹)).trace := by
    refine trace_inv (g (x, false) * g (x + unitVec false, true) *
      (g (x + unitVec true, false))⁻¹ * (g (x, true))⁻¹).property.2 ?_
    simp only [← map_mul]
    rw [← map_one doublet]
    congr 1
    group
  simp only [turn, TorusLeg.opp, Bool.not_true, Bool.not_false, c1, c2, c3, c4, c5, c6, c7, c8,
    step_out, step_in, e3, e4, add_sub_cancel_right, hp]
  generalize (1 / (√2 : ℂ)) = w at hw
  by_cases hx : even x
  · simp only [hx, not_true_eq_false, ite_true, ite_false, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg, trace_smul, smul_neg,
      neg_smul, trace_even, hinv, smul_eq_mul]
    simp only [map_mul]
    linear_combination (-2 * (doublet (g (x, false)) * doublet (g (x + unitVec false, true)) *
      doublet (g (x + unitVec true, false))⁻¹ * doublet (g (x, true))⁻¹).trace) * hw
  · simp only [hx, not_false_eq_true, ite_true, ite_false, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg, trace_smul, smul_neg,
      neg_smul, trace_odd, hinv, smul_eq_mul]
    simp only [map_mul]
    linear_combination (-2 * (doublet (g (x, false)) * doublet (g (x + unitVec false, true)) *
      doublet (g (x + unitVec true, false))⁻¹ * doublet (g (x, true))⁻¹).trace) * hw

/-! ### The amplitude -/

/-- **The amplitude `a_𝒢(z)`** of the state for `t = x = 0` in the background field `𝒢`, a
polynomial in `z`. -/
def amplitude (even : ZMod L × ZMod L → Prop) [DecidablePred even] (η : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) : ℂ[X] :=
  amplitudePoly (bondMatrix even g) (cornerMatrix L η)

/-- **For `t = x = 0` the state is the amplitude times the vacuum of the fermions.** Source:
arXiv:1607.08115, lines 1543–1582. -/
theorem torusState_projectedState
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η z : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) :
    (torusState hbip η 0 0 z).projectedState g = (amplitude even η g).eval z • 1 := by
  have hv : ∀ v, vertexMatrix (Λ := squareTorus L) (fun v ↦
      (sourceMatrix η 0 0 z).submatrix (legIndex v) (legIndex v)) v =
        z • vertexMatrix (Λ := squareTorus L) (fun v ↦
          (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v)) v := fun v ↦ by
    have hs : (sourceMatrix η 0 0 z).submatrix (legIndex v) (legIndex v) =
        z • (sourceMatrix η 0 0 1).submatrix (legIndex v) (legIndex v) := by
      ext i j
      simp only [submatrix_apply, Matrix.smul_apply]
      generalize legIndex v i = a
      generalize legIndex v j = b
      fin_cases a <;> fin_cases b <;> simp [sourceMatrix, div_eq_mul_inv]
    rw [vertexMatrix, vertexMatrix, hs, fiducialMatrix, fiducialMatrix, Matrix.mul_smul,
      Matrix.smul_mul]
    rfl
  have ht : (blockDiagonal' (vertexMatrix (Λ := squareTorus L) fun v ↦
      (sourceMatrix η 0 0 z).submatrix (legIndex v) (legIndex v))).submatrix
        (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm = z • cornerMatrix L η := by
    rw [funext hv, cornerMatrix]
    exact congrArg (fun M : Matrix (Σ x, VertexMode (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (fun _ ↦ Fin 2) (squareTorus L) x) (Σ x, VertexMode (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (fun _ ↦ Fin 2) (squareTorus L) x) ℂ ↦ M.submatrix _ _) (blockDiagonal'_smul z _)
  have h0 : (torusState hbip η 0 0 z).projectedState g =
      prodVec (contract (gaussianState (bondMatrix even g))
        (gaussianState (z • cornerMatrix L η))) 1 := by
    rw [← ht, torusState, staggeredState, staggeredGaussian, gaussian_projectedState]
    rfl
  have h1 : ∀ i j, (z • cornerMatrix L η - (z • cornerMatrix L η)ᵀ) (.inl i) j = 0 :=
    fun i j ↦ by
      rw [transpose_smul, ← smul_sub, Matrix.smul_apply, cornerMatrix_inl, smul_zero]
  rw [h0, contract_gaussianState_eq_smul_one h1, amplitude, eval_amplitudePoly, map_smul,
    LinearMap.smul_apply, prodVec_one_one]

variable (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (hL : 3 ≤ L)
  (η : ℂ) (g : (ZMod L × ZMod L) × Bool → SU2)

theorem coeff_amplitude_zero : (amplitude even η g).coeff 0 = 1 :=
  coeff_amplitudePoly_zero _ _

private theorem trace_eq_zero (hL : 3 ≤ L) (i : ℕ) (h1 : 0 < i) (h2 : i < 4) :
    (((bondMatrix even g - (bondMatrix even g)ᵀ)ᴴ *
      (cornerMatrix L η - (cornerMatrix L η)ᵀ).toBlocks₂₂) ^ i).trace = 0 := by
  rw [trace_pow]
  interval_cases i
  · rw [pow_one, trace_hopMatrix hL]
  · exact trace_hopMatrix_pow_two hL (turn_eq_zero g)
  · exact trace_hopMatrix_pow_three (turn_eq_zero g)

include hL in
/-- There are no corrections of the orders one, two and three. -/
theorem coeff_amplitude_eq_zero {j : ℕ} (h1 : 0 < j) (h2 : j < 4) :
    (amplitude even η g).coeff j = 0 :=
  coeff_amplitudePoly_eq_zero (trace_eq_zero η g hL) h1 h2

include hbip hL in
/-- **The first correction**: the coefficient of `z⁴` is one quarter of the sum over the plaquettes
of the traces of their holonomies. Source: arXiv:1607.08115, lines 1572–1576, where each plaquette
has the terms `W/4` and `W†/4`, that is `W/2`. -/
theorem coeff_amplitude_four :
    (amplitude even η g).coeff 4 =
      1 / 4 * ∑ x, (doublet ((squarePlaquette x).holonomy g)).trace := by
  rw [amplitude, coeff_amplitudePoly four_pos (trace_eq_zero η g hL), trace_pow,
    trace_hopMatrix_pow_four hL (turn_eq_zero g),
    Finset.sum_congr rfl fun x _ ↦ trace_plaquette hbip g x, ← Finset.mul_sum]
  push_cast
  ring

omit [NeZero L] in
private theorem continuous_linkFactor (e : (ZMod L × ZMod L) × Bool) :
    Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ linkFactor even g e :=
  ((continuous_stagger_doublet _).comp ((continuous_apply e).inv)).matrix_conjTranspose

private theorem continuous_coeff_amplitude (j : ℕ) :
    Continuous fun g ↦ (amplitude even η g).coeff j := by
  have h1 : ∀ g, gaussianState (bondMatrix even g) =
      secondQ (gaugingMatrix (s := fun _ ↦ Fin 2)
        (fun e ↦ stagger (¬even ((squareTorus L).src e)) doublet) g)ᴴ
        (bondState fun _ ↦ singletBond 1) := fun g ↦
    (secondQ_conjTranspose_gaugingMatrix_bondState g).symm
  have h2 : Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦
      gaussianState (bondMatrix even g) := by
    simp only [h1]
    refine (continuous_secondQ_apply _).comp (Continuous.matrix_conjTranspose ?_)
    refine Continuous.matrix_fromBlocks (Continuous.matrix_blockDiagonal' ?_) continuous_const
      continuous_const continuous_const
    exact continuous_pi fun e ↦ (continuous_stagger_doublet _).comp (continuous_apply e).inv
  simp only [amplitude, coeff_amplitudePoly_eq]
  refine continuous_const.mul ?_
  generalize (quadratic (cornerMatrix L η) ^ j : Module.End ℂ _) 1 = v
  have h3 : ∀ ω, fockInner (Σ _ : ZMod L × ZMod L, Fin 2) 1 (contract ω v) =
      star ((fockInner _ v).comp (prodVec 1) ω) := fun ω ↦ by
    rw [fockInner_contract, LinearMap.comp_apply, star_fockInner]
  simp only [h3]
  exact (((fockInner _ v).comp (prodVec 1)).continuous_of_finiteDimensional.comp h2).star

include hL in
/-- **The first correction of the state is `z⁴/4` times the sum of all plaquettes**, uniformly in
the background field: for `t = x = 0` and `|z| ≤ 1`,
`‖ |ψ(𝒢)⟩ - (1 + (z⁴/4) Σ_P tr 𝒢(P)) |Ω⟩ ‖ ≤ C |z|⁵`. This corrects the expansion of the source, in
which the plaquette occurs twice, as `W` and as `W†`. Source: arXiv:1607.08115, lines 1572–1576. -/
theorem exists_norm_projectedState_sub_le :
    ∃ C : ℝ, ∀ (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℂ), ‖z‖ ≤ 1 →
      ‖(torusState hbip η 0 0 z).projectedState g -
        (1 + z ^ 4 / 4 * ∑ x, (doublet ((squarePlaquette x).holonomy g)).trace) • 1‖ ≤
          C * ‖z‖ ^ 5 := by
  choose c hc using fun j ↦ isCompact_univ.exists_bound_of_continuousOn
    (continuous_coeff_amplitude (even := even) η j).continuousOn
  let N := nilpotencyClass (quadratic (cornerMatrix L η))
  refine ⟨(∑ j ∈ Finset.range (N + 1), c (5 + j)) *
    ‖(1 : Fock (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))‖, fun g z hz ↦ ?_⟩
  have hd : (amplitude even η g).natDegree < 5 + (N + 1) :=
    (natDegree_amplitudePoly_le _ _).trans_lt (by lia)
  have he : (amplitude even η g).eval z -
      (1 + z ^ 4 / 4 * ∑ x, (doublet ((squarePlaquette x).holonomy g)).trace) =
        ∑ j ∈ Finset.range (N + 1), (amplitude even η g).coeff (5 + j) * z ^ (5 + j) := by
    rw [eval_eq_sum_range' hd, Finset.sum_range_add]
    simp only [Finset.sum_range_succ (n := 4), Finset.sum_range_succ (n := 3),
      Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1),
      Finset.sum_range_one, coeff_amplitude_zero,
      coeff_amplitude_eq_zero hL η g one_pos (by norm_num),
      coeff_amplitude_eq_zero hL η g two_pos (by norm_num),
      coeff_amplitude_eq_zero hL η g three_pos (by norm_num), coeff_amplitude_four hbip hL]
    ring
  rw [torusState_projectedState, ← sub_smul, he, norm_smul, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_pow]
  have h1 := hc (5 + j) g (Set.mem_univ _)
  refine mul_le_mul h1 ?_ (by positivity) ((norm_nonneg _).trans h1)
  exact pow_le_pow_of_le_one (norm_nonneg _) hz (by lia)

end PlaquetteExpansion

end LGT

end
