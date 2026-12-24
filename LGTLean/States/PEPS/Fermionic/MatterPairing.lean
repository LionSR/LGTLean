/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.MatterPairing
import LGTLean.Rep.PiKroneckerRepresentation
import LGTLean.States.PEPS.Fermionic.GaussianProbability
import LGTLean.States.PEPS.Fermionic.SquareTorusPaths

/-!
# Gaussian states whose virtual modes couple only to the matter

If the pairs created at the vertices of a Gaussian fermionic projected entangled pair state consist
of one matter mode and one virtual mode, then the contraction of the links gives, in every
background field `𝒢`, the vector

`exp(-Σ_e Σ_{ij} (O_e D_e^∨(𝒢_e) M̄_e I_eᵀ)_{ij} ψ†_i ψ†_j) |Ω⟩`,

where `O_e` and `I_e` are the couplings of the matter to the outgoing and to the incoming virtual
modes of the link `e`, `M_e` is the matrix of the bond and `D^∨(g) = D(g⁻¹)ᵀ`
(`LGT.FermionicPEPS.gaussian_projectedState_of_matter`). The exponent is a sum over the links of
pairs with one fermion at each end and the group element of the link in between. The graph, the
gauge group and the numbers of modes are arbitrary.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 1654–1661, where
this form is stated for `SU(2)` and the square lattice.

## Main definitions

* `LGT.FermionicPEPS.vertexPairs` — the pairs created at the vertices, as one matrix.
* `LGT.FermionicPEPS.mesonMatrix` — the amplitudes of the pairs on a link.

## Main results

* `LGT.FermionicPEPS.gaussian_projectedState_of_matter` — the state in a background field.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E}

/-- The antisymmetric matrix of the pairs that the vertices create, on all modes. -/
def vertexPairs (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) :
    Matrix (Mode n r s) (Mode n r s) ℂ :=
  (blockDiagonal' fun x ↦ T x - (T x)ᵀ).submatrix (vertexEquiv n r s Λ).symm
    (vertexEquiv n r s Λ).symm

/-- The couplings of the matter to the outgoing virtual modes of the link `e`. -/
def outCoupling (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) (e : E) :
    Matrix (Σ x, n x) (r e) ℂ :=
  of fun i a ↦ vertexPairs T (.inl i) (.inr (.inl ⟨e, a⟩))

/-- The couplings of the matter to the incoming virtual modes of the link `e`. -/
def inCoupling (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) (e : E) :
    Matrix (Σ x, n x) (s e) ℂ :=
  of fun i a ↦ vertexPairs T (.inl i) (.inr (.inr ⟨e, a⟩))

/-- **The amplitudes of the pairs on the link `e`** in the background field `g` on it:
`O_e D_e^∨(g) M̄_e I_eᵀ`. -/
def mesonMatrix (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ)
    (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ)
    (M : ∀ e, Matrix (r e) (s e) ℂ) (e : E) (g : G) : Matrix (Σ x, n x) (Σ x, n x) ℂ :=
  outCoupling T e * dualHom (Dout e) g * (M e).map star * (inCoupling T e)ᵀ

variable {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
  {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
  {hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
    (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ}
  {hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
    B e - (B e)ᵀ} {M : ∀ e, Matrix (r e) (s e) ℂ}

omit [Fintype E] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] in
/-- The pairs between the two families of virtual modes, link by link. -/
private theorem blockDiagonal'_fromBlocks (N : ∀ e, Matrix (r e) (s e) ℂ)
    (a b : (Σ e, r e) ⊕ (Σ e, s e)) :
    blockDiagonal' (fun e ↦ fromBlocks 0 (N e) (-(N e)ᵀ) 0) ((linkEquiv r s).symm a)
        ((linkEquiv r s).symm b) =
      fromBlocks 0 (blockDiagonal' N) (-(blockDiagonal' N)ᵀ) 0 a b := by
  let K : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ := fun e ↦ fromBlocks 0 (N e) (-(N e)ᵀ) 0
  rcases a with ⟨e, i⟩ | ⟨e, i⟩ <;> rcases b with ⟨e', j⟩ | ⟨e', j⟩
  · change blockDiagonal' K ⟨e, Sum.inl i⟩ ⟨e', Sum.inl j⟩ = 0
    by_cases he : e = e'
    · subst he
      exact blockDiagonal'_apply_eq K e _ _
    · exact blockDiagonal'_apply_ne K _ _ he
  · change blockDiagonal' K ⟨e, Sum.inl i⟩ ⟨e', Sum.inr j⟩ = blockDiagonal' N ⟨e, i⟩ ⟨e', j⟩
    by_cases he : e = e'
    · subst he
      exact (blockDiagonal'_apply_eq K e _ _).trans (blockDiagonal'_apply_eq N e i j).symm
    · rw [blockDiagonal'_apply_ne K _ _ he, blockDiagonal'_apply_ne N _ _ he]
  · change blockDiagonal' K ⟨e, Sum.inr i⟩ ⟨e', Sum.inl j⟩ = -blockDiagonal' N ⟨e', j⟩ ⟨e, i⟩
    by_cases he : e = e'
    · subst he
      exact (blockDiagonal'_apply_eq K e _ _).trans
        (congrArg Neg.neg (blockDiagonal'_apply_eq N e j i).symm)
    · rw [blockDiagonal'_apply_ne K _ _ he, blockDiagonal'_apply_ne N _ _ (Ne.symm he), neg_zero]
  · change blockDiagonal' K ⟨e, Sum.inr i⟩ ⟨e', Sum.inr j⟩ = 0
    by_cases he : e = e'
    · subst he
      exact blockDiagonal'_apply_eq K e _ _
    · exact blockDiagonal'_apply_ne K _ _ he

omit [Fintype E] in
/-- The pairs of the bonds of a background field, as a matrix on the virtual modes. -/
private theorem bondPairs_eq (hM : ∀ e, B e - (B e)ᵀ = fromBlocks 0 (M e) (-(M e)ᵀ) 0)
    (g : E → G) :
    (blockDiagonal' (gaugedBond Dout B g)).submatrix (linkEquiv r s).symm (linkEquiv r s).symm -
        ((blockDiagonal' (gaugedBond Dout B g)).submatrix (linkEquiv r s).symm
          (linkEquiv r s).symm)ᵀ =
      fromBlocks 0 (blockDiagonal' fun e ↦ (Dout e (g e)⁻¹)ᴴ * M e)
        (-(blockDiagonal' fun e ↦ (Dout e (g e)⁻¹)ᴴ * M e)ᵀ) 0 := by
  have h : ∀ e, gaugedBond Dout B g e - (gaugedBond Dout B g e)ᵀ =
      fromBlocks 0 ((Dout e (g e)⁻¹)ᴴ * M e) (-((Dout e (g e)⁻¹)ᴴ * M e)ᵀ) 0 := fun e ↦ by
    have h1 : ∀ A B : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ,
        A * B * Aᵀ - (A * B * Aᵀ)ᵀ = A * (B - Bᵀ) * Aᵀ := fun A B ↦ by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc A Bᵀ]
    rw [gaugedBond, h1, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [transpose_mul]
  rw [transpose_submatrix, blockDiagonal'_transpose]
  ext a b
  have h2 : ((blockDiagonal' (gaugedBond Dout B g)).submatrix (linkEquiv r s).symm
      (linkEquiv r s).symm - (blockDiagonal' fun e ↦ (gaugedBond Dout B g e)ᵀ).submatrix
        (linkEquiv r s).symm (linkEquiv r s).symm) a b =
      blockDiagonal' (fun e ↦ fromBlocks 0 ((Dout e (g e)⁻¹)ᴴ * M e)
        (-((Dout e (g e)⁻¹)ᴴ * M e)ᵀ) 0) ((linkEquiv r s).symm a) ((linkEquiv r s).symm b) := by
    rw [← funext h]
    exact (congrFun₂ (blockDiagonal'_sub (gaugedBond Dout B g)
      fun e ↦ (gaugedBond Dout B g e)ᵀ) _ _).symm
  rw [h2]
  exact blockDiagonal'_fromBlocks (fun e ↦ (Dout e (g e)⁻¹)ᴴ * M e) a b

omit [Fintype V] [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, DecidableEq (s e)] in
/-- The sum over the links of the amplitudes of the pairs. -/
private theorem sum_mesonMatrix (g : E → G) :
    ∑ e, mesonMatrix Dout T M e (g e) =
      (vertexPairs T).toBlocks₁₂.submatrix id Sum.inl *
        (blockDiagonal' fun e ↦ (Dout e (g e)⁻¹)ᴴ * M e).map star *
          ((vertexPairs T).toBlocks₁₂.submatrix id Sum.inr)ᵀ := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mesonMatrix, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine congrArg (· * _) ?_
  have h : dualHom (Dout e) (g e) * (M e).map star = ((Dout e (g e)⁻¹)ᴴ * M e).map star := by
    ext a c
    simp [Matrix.mul_apply, dualHom_apply]
  rw [Matrix.mul_assoc, h, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
    rw [map_apply, map_apply, blockDiagonal'_apply_eq]
  · intro e' _ he
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_apply, blockDiagonal'_apply_ne _ _ _ he, star_zero, mul_zero]
  · simp

/-- **A Gaussian state whose virtual modes couple only to the matter is a condensate of pairs on
single links**, in every background field. Source: arXiv:1607.08115, lines 1654–1661, for `SU(2)`
and the square lattice. -/
theorem gaussian_projectedState_of_matter
    (h0 : ∀ i j, vertexPairs T (.inl i) (.inl j) = 0)
    (hv : ∀ i j, vertexPairs T (.inr i) (.inr j) = 0)
    (hM : ∀ e, B e - (B e)ᵀ = fromBlocks 0 (M e) (-(M e)ᵀ) 0) (g : E → G) :
    (gaussian T B hT hB).projectedState g =
      prodVec (gaussianState (-∑ e, mesonMatrix Dout T M e (g e))) 1 := by
  rw [gaussian_projectedState, bondState, vertexState, contract_gaussianState_of_toBlocks₂₂]
  · refine congrArg (fun v : Fock (Σ x, n x) ↦ prodVec v 1) (gaussianState_congr ?_)
    rw [vertexBlocks_sub_transpose, bondPairs_eq (M := M) hM, sum_mesonMatrix, ← vertexPairs,
      show (vertexPairs T).toBlocks₁₁ = 0 from Matrix.ext h0, zero_add]
    generalize blockDiagonal' (fun e ↦ (Dout e (g e)⁻¹)ᴴ * M e) = D
    generalize (vertexPairs T).toBlocks₁₂ = W
    have h1 : W * (fromBlocks 0 D (-Dᵀ) 0)ᴴ * Wᵀ =
        (W.submatrix id Sum.inl * D.map star * (W.submatrix id Sum.inr)ᵀ)ᵀ -
          W.submatrix id Sum.inl * D.map star * (W.submatrix id Sum.inr)ᵀ := by
      have hW : W = fromCols (W.submatrix id Sum.inl) (W.submatrix id Sum.inr) := by
        ext i (j | j) <;> rfl
      conv_lhs => rw [hW]
      generalize W.submatrix id Sum.inl = O
      generalize W.submatrix id Sum.inr = I
      have h2 : (D.map star)ᵀ = Dᴴ := rfl
      have h3 : (-Dᵀ)ᴴ = -D.map star := rfl
      rw [fromBlocks_conjTranspose, h3, fromCols_mul_fromBlocks, transpose_fromCols,
        fromCols_mul_fromRows, transpose_mul, transpose_mul, h2]
      simp only [conjTranspose_zero, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
        Matrix.neg_mul, transpose_transpose, Matrix.mul_assoc]
      abel
    rw [h1]
    generalize W.submatrix id Sum.inl * D.map star * (W.submatrix id Sum.inr)ᵀ = P
    rw [transpose_smul, transpose_sub, transpose_transpose, transpose_neg]
    module
  · rw [vertexBlocks_sub_transpose]
    exact Matrix.ext hv

end FermionicPEPS

end LGT

end
