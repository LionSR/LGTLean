/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.StaggeredSU2
import LGTLean.States.PEPS.Fermionic.LocalSymmetry

/-!
# The `SU(2)` state with the matrix `T(t, x, z)` on a lattice with two directions

Zohar, Wahl, Burrello and Cirac put the rotation-invariant matrix `T(t, x, z)` of the modes
`ψ, l, d` and `r, u` at every vertex of the square lattice. The state only needs to know which links
are horizontal and which are vertical. So it is defined here on every finite bipartite graph
whose links carry one of two directions, `false` for horizontal and `true` for vertical links
(`LGT.FermionicPEPS.SU2.sourceState`): on the square torus, on rectangular tori and on the cyclic
covers of these that occur in the contraction row by row. A vertex may have any number of links.
The definition is made for every matrix `T` in the list of legs `ψ, l, d, r, u` that has the blocks
required by the Gauss law (`LGT.FermionicPEPS.SU2.legState`).

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `Tgen`, lines 549–560,
and lines 283–327.

## Main definitions

* `LGT.PlaquetteExpansion.sourceMatrix` — the matrix `T(t, x, z)`.
* `LGT.FermionicPEPS.SU2.legState` — the state of a matrix `T` in the list of legs.
* `LGT.FermionicPEPS.SU2.sourceState` — the state of the matrix `T(t, x, z)`.

## Main results

* `LGT.FermionicPEPS.SU2.vertexMatrix_leg_apply` — the matrix of a vertex, mode by mode.
-/

open Matrix

noncomputable section

namespace LGT

/-- **The matrix `T(t, x, z)`** in the modes `ψ, l, d` and `r, u`, with the phase `η` of the
rotation of the matter. Source: arXiv:1607.08115, `Tgen`, lines 549–560. -/
def PlaquetteExpansion.sourceMatrix (η t x z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, t, η⁻¹ * t, -(η⁻¹ ^ 2 * t), -(η⁻¹ ^ 3 * t);
    t, x, z / √2, 0, z / √2;
    η⁻¹ * t, z / √2, x, -(z / √2), 0;
    η⁻¹ ^ 2 * t, 0, z / √2, -x, -(z / √2);
    η⁻¹ ^ 3 * t, -(z / √2), 0, -(z / √2), -x]

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2

variable {V E : Type*} [DecidableEq V] {Λ : Lattice V E} (dir : E → Bool)

/-- The position of a leg in the list `ψ, l, d, r, u`: the links that enter a vertex are its legs
`l` and `d`, those that leave it its legs `r` and `u`. -/
def legIndex (v : V) : RightLeg Λ v ⊕ LeftLeg Λ v → Fin 5
  | .inl (.inl _) => 0
  | .inl (.inr e) => if dir e.val then 2 else 1
  | .inr e => if dir e.val then 4 else 3

/-- **The blocks that the Gauss law requires** of a matrix in the list of legs `ψ, l, d, r, u`: the
block of the right legs `ψ, l, d` and that of the left legs `r, u` are symmetric, and the lower left
block is minus the transpose of the upper right one. Source: arXiv:1607.08115, `TSU2`, lines
476–488. -/
structure IsLegForm (T : Matrix (Fin 5) (Fin 5) ℂ) : Prop where
  /-- The blocks on the diagonal are symmetric. -/
  same : ∀ p q, (p < 3 ↔ q < 3) → T q p = T p q
  /-- The other two blocks are minus the transposes of each other. -/
  mixed : ∀ p q, p < 3 → 3 ≤ q → T q p = -T p q

omit [DecidableEq V] in
theorem IsLegForm.isSchurForm {T : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T) (v : V) :
    IsSchurForm (T.submatrix (legIndex (Λ := Λ) dir v) (legIndex (Λ := Λ) dir v)) := by
  have hR : ∀ i, legIndex (Λ := Λ) dir v (.inl i) < 3 := by
    rintro (i | ⟨i, hi⟩)
    · exact (by decide : (0 : Fin 5) < 3)
    · cases h : dir i <;> simp [legIndex, h]
  have hL : ∀ i, 3 ≤ legIndex (Λ := Λ) dir v (.inr i) := by
    rintro ⟨i, hi⟩
    cases h : dir i <;> simp [legIndex, h]
  exact ⟨fun i j ↦ hT.same _ _ (iff_of_true (hR j) (hR i)),
    fun i j ↦ hT.same _ _ (iff_of_false (not_lt.mpr (hL j)) (not_lt.mpr (hL i))),
    fun i j ↦ hT.mixed _ _ (hR i) (hL j)⟩

/-- The matrix of the source has the form that the Gauss law requires. Source: arXiv:1607.08115,
`TSU2`, lines 476–488. -/
theorem isLegForm_sourceMatrix (η t x z : ℂ) : IsLegForm (sourceMatrix η t x z) := by
  constructor <;> intro p q <;> fin_cases p <;> fin_cases q <;> simp [sourceMatrix]

variable [Fintype V] [Fintype E] [DecidableEq E] {even : V → Prop} [DecidablePred even]

/-- **The state with one matrix `T` in the legs `ψ, l, d, r, u` at every vertex** and the singlets
on the links, on a bipartite graph whose links have one of two directions. Source:
arXiv:1607.08115, lines 283–327 and 468–488. -/
def legState (hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)) {T : Matrix (Fin 5) (Fin 5) ℂ}
    (hT : IsLegForm T) : Staggered Λ even doublet fun _ : E ↦ doublet :=
  staggeredState hbip (fun v ↦ T.submatrix (legIndex dir v) (legIndex dir v))
    (hT.isSchurForm dir) fun _ ↦ 1

/-- **The state of the source** with the matrix `T(t, x, z)` at every vertex. Source:
arXiv:1607.08115, lines 283–327 and 549–560. -/
def sourceState (hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)) (η t x z : ℂ) :
    Staggered Λ even doublet fun _ : E ↦ doublet :=
  legState dir hbip (isLegForm_sourceMatrix η t x z)

/-! ### The matrix of a vertex, mode by mode -/

omit [DecidableEq V] in
/-- The antisymmetric part of the matrix of the fiducial state, leg by leg. -/
theorem fiducialMatrix_sub_transpose_apply {R L : Type*} [Fintype R] [Fintype L]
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

/-- The component of a mode in its doublet. -/
def component : SiteMode V E (Fin 2) (Fin 2) → Fin 2
  | .inl i => i.2
  | .inr (.inl i) => i.2
  | .inr (.inr i) => i.2

/-- The leg of a mode in the list `ψ, l, d, r, u`. -/
def label : SiteMode V E (Fin 2) (Fin 2) → Fin 5
  | .inl _ => 0
  | .inr (.inl i) => if dir i.1 then 4 else 3
  | .inr (.inr i) => if dir i.1 then 2 else 1

/-- **The coupling of two legs** of a vertex: a multiple of `ε` between legs of the same kind, a
multiple of the identity between a right leg `ψ, l, d` and a left leg `r, u`. Source:
arXiv:1607.08115, lines 439–488. -/
def legBlock (T : Matrix (Fin 5) (Fin 5) ℂ) (p q : Fin 5) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p < 3 then
    if q < 3 then T p q • ε else T p q • 1
  else if q < 3 then T p q • 1 else -T p q • ε

omit [Fintype V] in
/-- **The matrix of a vertex, mode by mode.** -/
theorem vertexMatrix_leg_apply {T : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T) (v : V)
    (i j : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v) :
    (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v -
      (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v)ᵀ) i j =
      legBlock T (label dir i.val) (label dir j.val) (component i.val) (component j.val) := by
  refine (fiducialMatrix_sub_transpose_apply (hT.isSchurForm dir v) _ _ _ _).trans ?_
  obtain ⟨⟨_, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hi⟩ := i <;> obtain ⟨⟨_, j⟩ | ⟨e', j⟩ | ⟨e', j⟩, hj⟩ := j
  · simp [label, component, legBlock, legIndex]
  · cases h : dir e' <;> simp [label, component, legBlock, legIndex, h]
  · cases h : dir e' <;> simp [label, component, legBlock, legIndex, h]
  · cases h : dir e <;> simp [label, component, legBlock, legIndex, h]
  · cases h : dir e <;> cases h' : dir e' <;>
      simp [label, component, legBlock, legIndex, h, h']
  · cases h : dir e <;> cases h' : dir e' <;>
      simp [label, component, legBlock, legIndex, h, h']
  · cases h : dir e <;> simp [label, component, legBlock, legIndex, h]
  · cases h : dir e <;> cases h' : dir e' <;>
      simp [label, component, legBlock, legIndex, h, h']
  · cases h : dir e <;> cases h' : dir e' <;>
      simp [label, component, legBlock, legIndex, h, h']

end SU2

end FermionicPEPS

end LGT

end
