/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FermionicSU2Vertex
import LGTLean.Examples.PEPS.GaussianSU2
import LGTLean.States.PEPS.Fermionic.StaggeredGaussian

/-!
# The `SU(2)` state of the source and its Gauss law on a lattice

Zohar, Wahl, Burrello and Cirac put on every vertex of a square lattice, even or odd, the fiducial
state `exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩` with the same modes `a = (ψ₁, l₁, d₁, r₂, u₂)`,
`b = (ψ₂, l₂, d₂, r₁, u₁)` and `T = [[λ^R, ρ], [-ρᵀ, λ^L]]`, `λ^R` and `λ^L` symmetric, join the
vertices by the singlets `exp(ε_{mn} l†_m(x + e₁) r†_n(x))`, `exp(ε_{mn} u†_m(x) d†_n(x + e₂))`, and
gauge the outgoing virtual modes with `U` at the even and with `Ū` at the odd vertices.

This file writes that construction on an arbitrary finite bipartite graph: the matter and the
incoming links take the place of the right legs `ψ, l, d`, and the outgoing links that of the left
legs `r, u`. The matrices of the vertices may be different. It is an instance of
`LGT.FermionicPEPS.staggeredGaussian` (`LGT.FermionicPEPS.SU2.staggeredState`), so its gauged state
satisfies the Gauss law at every vertex, for the matter in the doublet at the even and in the
contragredient doublet at the odd vertices
(`LGT.FermionicPEPS.SU2.staggeredState_gaugedStateL2_mem_physical`).

The bond matrix `ε` between the outgoing and the incoming doublet covers both kinds of links of the
source, because `ε_{mn} l†_m r†_n = ε_{mn} r†_m l†_n`.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 283–311, 330–490 and
886–974.

## Main definitions

* `LGT.FermionicPEPS.SU2.fiducialMatrix` — the matrix of `Σ T_{ij} a†_i b†_j`.
* `LGT.FermionicPEPS.SU2.staggeredState` — the state.

## Main results

* `LGT.FermionicPEPS.SU2.evenGauss_mul_fiducialMatrix`.
* `LGT.FermionicPEPS.SU2.staggeredState_gaugedStateL2_mem_physical`,
  `LGT.FermionicPEPS.SU2.staggeredState_projectedState_mem_physical`.
-/

open Matrix MeasureTheory ManyBody.FibreL2

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open FermionFock SU2Half SU2Irreps GaugedSU2

/-! ### The fiducial matrix -/

section Fiducial

variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]

/-- **The matrix of the fiducial state**: `Σ_{ij} T_{ij} a†_i b†_j` as a form in all modes. Source:
arXiv:1607.08115, `Ageneric`, lines 468–477. -/
def fiducialMatrix (S : Matrix (R ⊕ L) (R ⊕ L) ℂ) :
    Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ :=
  (1 : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ).submatrix id negMode * S *
    ((1 : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ).submatrix id posMode)ᵀ

/-- The fiducial matrix satisfies the Gauss law of an even vertex. Source: arXiv:1607.08115,
lines 439–488. -/
theorem evenGauss_mul_fiducialMatrix {S : Matrix (R ⊕ L) (R ⊕ L) ℂ} (hS : IsSchurForm S)
    (g : SU2) :
    evenGauss R L g * (fiducialMatrix S - (fiducialMatrix S)ᵀ) * (evenGauss R L g)ᵀ =
      fiducialMatrix S - (fiducialMatrix S)ᵀ := by
  have h := ((evenGauss_gaussianState_iff
    (IsNilpotent.exp (pairingOf (negMode (R := R) (L := L)) posMode S) 1) fun _ ↦ 1).mpr
      ⟨fun _ ↦ rfl, S, ⟨hS, rfl⟩, fun S' hS' ↦
        exp_pairingOf_one_injective bijective_modes.1 hS'.2.symm⟩).2 g
  rw [one_smul, exp_pairingOf] at h
  exact (secondQ_gaussianState_eq_iff _ _).mp h

end Fiducial

/-! ### The modes at a vertex -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The right legs of a vertex: the matter and the links that enter it. -/
abbrev RightLeg (Λ : Lattice V E) (x : V) : Type _ :=
  Unit ⊕ {e // Λ.dst e = x}

/-- The left legs of a vertex: the links that leave it. -/
abbrev LeftLeg (Λ : Lattice V E) (x : V) : Type _ :=
  {e // Λ.src e = x}

/-- **The modes at a vertex** are a component of a doublet and a leg. -/
def vertexLegEquiv (Λ : Lattice V E) (x : V) :
    VertexMode (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Λ x ≃
      Fin 2 × (RightLeg Λ x ⊕ LeftLeg Λ x) where
  toFun
    | ⟨.inl i, _⟩ => (i.2, .inl (.inl ()))
    | ⟨.inr (.inl i), h⟩ => (i.2, .inr ⟨i.1, h⟩)
    | ⟨.inr (.inr i), h⟩ => (i.2, .inl (.inr ⟨i.1, h⟩))
  invFun
    | (a, .inl (.inl _)) => ⟨.inl ⟨x, a⟩, rfl⟩
    | (a, .inl (.inr e)) => ⟨.inr (.inr ⟨e.val, a⟩), e.property⟩
    | (a, .inr e) => ⟨.inr (.inl ⟨e.val, a⟩), e.property⟩
  left_inv := by
    rintro ⟨⟨y, i⟩ | _ | _, h⟩
    · obtain rfl : y = x := h
      rfl
    · rfl
    · rfl
  right_inv := by rintro ⟨_, (_ | _) | _⟩ <;> rfl

variable {Λ : Lattice V E}

/-- The transformation of the modes at an even vertex is the virtual Gauss transformation `Θ̂_g`
of the source, for `g = k⁻¹`. -/
theorem vertexRep_eq_evenGauss (x : V) (k : SU2) :
    vertexRep Λ (fun _ ↦ doublet) (fun _ : E ↦ dualHom doublet) (fun _ ↦ doublet) x k =
      (evenGauss (RightLeg Λ x) (LeftLeg Λ x) k⁻¹).submatrix (vertexLegEquiv Λ x)
        (vertexLegEquiv Λ x) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with ⟨y, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ <;> rcases j with ⟨z, j⟩ | ⟨e', j⟩ | ⟨e', j⟩
  · obtain rfl : y = x := hi
    obtain rfl : z = y := hj
    simp [vertexRep, localMatrix, vertexLegEquiv, evenLeg, doublet]
  · simp [vertexRep, localMatrix, vertexLegEquiv, blockDiagonal_apply]
  · simp [vertexRep, localMatrix, vertexLegEquiv, blockDiagonal_apply]
  · simp [vertexRep, localMatrix, vertexLegEquiv, blockDiagonal_apply]
  · by_cases h : e = e'
    · subst h
      simp [vertexRep, localMatrix, vertexLegEquiv, evenLeg, doublet]
    · rw [submatrix_apply, evenGauss, blockDiagonal_apply, ite_eq_right fun h' ↦ h (by
        have h1 : (⟨e, hi⟩ : {e // Λ.src e = x}) = ⟨e', hj⟩ := by simpa [vertexLegEquiv] using h'
        exact congrArg Subtype.val h1)]
      simp [vertexRep, localMatrix, h, blockDiagonal'_apply_ne]
  · simp [vertexRep, localMatrix, vertexLegEquiv, blockDiagonal_apply]
  · simp [vertexRep, localMatrix, vertexLegEquiv, blockDiagonal_apply]
  · simp [vertexRep, localMatrix, vertexLegEquiv, blockDiagonal_apply]
  · by_cases h : e = e'
    · subst h
      simp [vertexRep, localMatrix, vertexLegEquiv, evenLeg, doublet]
    · rw [submatrix_apply, evenGauss, blockDiagonal_apply, ite_eq_right fun h' ↦ h (by
        have h1 : (⟨e, hi⟩ : {e // Λ.dst e = x}) = ⟨e', hj⟩ := by simpa [vertexLegEquiv] using h'
        exact congrArg Subtype.val h1)]
      simp [vertexRep, localMatrix, h, blockDiagonal'_apply_ne]

/-- **The matrix of the fiducial state at a vertex of the graph.** -/
def vertexMatrix (S : ∀ x, Matrix (RightLeg Λ x ⊕ LeftLeg Λ x) (RightLeg Λ x ⊕ LeftLeg Λ x) ℂ)
    (x : V) : Matrix (VertexMode (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Λ x)
      (VertexMode (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Λ x) ℂ :=
  (fiducialMatrix (S x)).submatrix (vertexLegEquiv Λ x) (vertexLegEquiv Λ x)

theorem vertexRep_mul_vertexMatrix
    {S : ∀ x, Matrix (RightLeg Λ x ⊕ LeftLeg Λ x) (RightLeg Λ x ⊕ LeftLeg Λ x) ℂ}
    (hS : ∀ x, IsSchurForm (S x)) (x : V) (k : SU2) :
    vertexRep Λ (fun _ ↦ doublet) (fun _ : E ↦ dualHom doublet) (fun _ ↦ doublet) x k *
      (vertexMatrix S x - (vertexMatrix S x)ᵀ) *
      (vertexRep Λ (fun _ ↦ doublet) (fun _ : E ↦ dualHom doublet) (fun _ ↦ doublet) x k)ᵀ =
      vertexMatrix S x - (vertexMatrix S x)ᵀ := by
  have h : vertexMatrix S x - (vertexMatrix S x)ᵀ =
      (fiducialMatrix (S x) - (fiducialMatrix (S x))ᵀ).submatrix (vertexLegEquiv Λ x)
        (vertexLegEquiv Λ x) := rfl
  rw [h, vertexRep_eq_evenGauss, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    evenGauss_mul_fiducialMatrix (hS x)]

/-- **The matrix of a bond**, a multiple of the singlet `ε_{mn} r†_m(x) l†_n(x + e)`. Source:
arXiv:1607.08115, lines 293–311, with coefficient one. -/
def singletBond (β : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks 0 (β • ε) 0 0

theorem singletBond_sub_transpose (β : ℂ) :
    singletBond β - (singletBond β)ᵀ = fromBlocks 0 (β • ε) (β • ε) 0 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [singletBond, ε]

theorem doublet_mul_singletBond (β : ℂ) (g : SU2) :
    fromBlocks (doublet g) 0 0 (doublet g) * (singletBond β - (singletBond β)ᵀ) *
      (fromBlocks (doublet g) 0 0 (doublet g))ᵀ = singletBond β - (singletBond β)ᵀ := by
  have h : doublet g * (β • ε) * (doublet g)ᵀ = β • ε := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_ε_mul_transpose,
      show (doublet g).det = 1 from g.property.2, one_smul]
  rw [singletBond_sub_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, h]

omit [Fintype E] [DecidableEq E] in
/-- The matrices of `SU(2)` are closed under transposition. -/
theorem exists_doublet_eq_transpose (g : SU2) :
    ∃ h, doublet h = (doublet g)ᵀ ∧ ∀ _ : E, doublet h = (doublet g)ᵀ :=
  ⟨transpose g, rfl, fun _ ↦ rfl⟩

/-! ### The state -/

variable {even : V → Prop} [DecidablePred even]

/-- **The `SU(2)` state of the source on a finite bipartite graph**, with matter in the doublet at
the even vertices and in its contragredient at the odd ones, for the matrices `T` of the source,
which may depend on the vertex. Source: arXiv:1607.08115, lines 283–311 and 468–490. -/
def staggeredState (hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e))
    (S : ∀ x, Matrix (RightLeg Λ x ⊕ LeftLeg Λ x) (RightLeg Λ x ⊕ LeftLeg Λ x) ℂ)
    (hS : ∀ x, IsSchurForm (S x)) (β : E → ℂ) :
    Staggered Λ even doublet fun _ : E ↦ doublet :=
  staggeredGaussian hbip exists_doublet_eq_transpose (fun _ ↦ doublet_mem_unitaryGroup)
    (vertexMatrix S) (fun e ↦ singletBond (β e)) (vertexRep_mul_vertexMatrix hS)
    fun e ↦ doublet_mul_singletBond (β e)

theorem continuous_stagger_doublet (p : Prop) [Decidable p] : Continuous (stagger p doublet) := by
  by_cases h : p
  · rw [stagger_of_pos h]
    exact continuous_doublet
  · rw [stagger_of_neg h]
    exact (continuous_doublet.comp continuous_inv).matrix_transpose

/-- **The Gauss law of the `SU(2)` state on the lattice**: the gauged state, a vector of
`L²(SU(2)^E; Λ)`, is invariant under the gauge transformations of the links and of the staggered
matter at every vertex, for the gauge field in the representation of spin `j = k/2`. Source:
arXiv:1607.08115, lines 886–974. -/
theorem staggeredState_gaugedStateL2_mem_physical
    {hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)}
    {S : ∀ x, Matrix (RightLeg Λ x ⊕ LeftLeg Λ x) (RightLeg Λ x ⊕ LeftLeg Λ x) ℂ}
    {hS : ∀ x, IsSchurForm (S x)} {β : E → ℂ} (k : ℕ) :
    (staggeredState hbip S hS β).gaugedStateL2 haarSU2
        (fun _ ↦ continuous_stagger_doublet _) ∈
      (compactSystem (fun _ : E ↦ Fin 2) (fun _ : E ↦ Fin 2) Λ
        (fun x ↦ stagger (even x) doublet) haarSU2 (continuous_wignerHom k)).physical :=
  gaugedStateL2_mem_physical _ haarSU2 _ _

/-- **The Gauss law of the state without virtual modes.** Source: arXiv:1607.08115, lines
940–974. -/
theorem staggeredState_projectedState_mem_physical
    {hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)}
    {S : ∀ x, Matrix (RightLeg Λ x ⊕ LeftLeg Λ x) (RightLeg Λ x ⊕ LeftLeg Λ x) ℂ}
    {hS : ∀ x, IsSchurForm (S x)} {β : E → ℂ} (k : ℕ) :
    ((staggeredState hbip S hS β).memLp_projectedState haarSU2
        (fun _ ↦ continuous_stagger_doublet _) 2).toLp (staggeredState hbip S hS β).projectedState ∈
      (compactSystem (fun _ : E ↦ Fin 2) (fun _ : E ↦ Fin 2) Λ
        (fun x ↦ stagger (even x) doublet) haarSU2 (continuous_wignerHom k)).physical :=
  toLp_projectedState_mem_physical _ haarSU2 _ fun _ ↦ continuous_stagger_doublet _

end SU2

end FermionicPEPS

end LGT

end
