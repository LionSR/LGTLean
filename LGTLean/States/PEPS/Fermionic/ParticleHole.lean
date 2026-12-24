/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.ParticleHole
import LGTLean.States.PEPS.Fermionic.GaussianProbability
import LGTLean.States.PEPS.Fermionic.LocalSymmetry

/-!
# Particles and holes of the virtual modes of a Gaussian state

Let a Gaussian fermionic projected entangled pair state be given by the matrices `T x` of the
vertices and `B e` of the links, for a group `G` with representations on the physical modes and on
the virtual modes. Exchange the particles and holes of all virtual modes, those of the vertices and
those of the bonds. If the antisymmetric matrices of the links and the virtual blocks of those of
the vertices are invertible, the result is again a Gaussian state, with the contragredient
representations on the virtual modes, the same representation on the physical ones, and the matrices

`T'(x) - T'(x)ᵀ = (F + W E)⁻¹ (W F + E)`, `B'(e) - B'(e)ᵀ = (B(e) - B(e)ᵀ)⁻¹`,

where `W = T(x) - T(x)ᵀ`, `E` is the projection on the virtual modes at `x` and `F = 1 - E`
(`LGT.FermionicPEPS.gaussianHole`). The two states in a background field `𝒢` are proportional
(`LGT.FermionicPEPS.exists_projectedState_eq_smul_gaussianHole`):

`|ψ(𝒢)⟩ = z ∏_e det Dout_e(𝒢(e)⁻¹) |ψ'(𝒢)⟩`, `z ≠ 0`.

The constant `z` does not depend on `𝒢`. If the representations have determinant one, as for
`SU(N)`, the two gauged states are proportional and describe the same physical state. No unitarity
of the representations is used, the graph is arbitrary, and the physical modes may be present.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 1103–1183, for an
`SU(2)` state on the square lattice without physical fermions.

## Main definitions

* `LGT.FermionicPEPS.virtualModesAt` — the virtual modes at a vertex.
* `LGT.FermionicPEPS.gaussianHole` — the state with particles and holes exchanged.

## Main results

* `LGT.FermionicPEPS.exists_projectedState_eq_smul_of_holeMatrix`
* `LGT.FermionicPEPS.exists_projectedState_eq_smul_gaussianHole`
-/

open Matrix

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} {n : V → Type*} {r s : E → Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]

variable (n r s) in
/-- The virtual modes at the vertex `x`. -/
def virtualModesAt (Λ : Lattice V E) (x : V) : Finset (VertexMode n r s Λ x) :=
  Finset.univ.filter fun i ↦ i.val.isRight

variable {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}

private theorem sub_transpose_submatrix {ι κ : Type*} (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    A.submatrix e.symm e.symm - (A.submatrix e.symm e.symm)ᵀ =
      (A - Aᵀ).submatrix e.symm e.symm := rfl

private theorem blockDiagonal'_sub_transpose {o : Type*} [DecidableEq o] {m : o → Type*}
    (A : ∀ x, Matrix (m x) (m x) ℂ) :
    blockDiagonal' A - (blockDiagonal' A)ᵀ = blockDiagonal' fun x ↦ A x - (A x)ᵀ := by
  rw [blockDiagonal'_transpose, ← blockDiagonal'_sub]
  rfl

/-- **The exchange of the particles and holes of all virtual modes**, for any two families of
matrices related by it. The states in a background field are proportional, and the constant depends
on the background field only through the determinants of the representations. Source:
arXiv:1607.08115, lines 1103–1183, for an `SU(2)` state without matter. -/
theorem exists_projectedState_eq_smul_of_holeMatrix
    {T T' : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    {B B' : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
    (hTd : ∀ x, IsUnit (holeDenom (virtualModesAt n r s Λ x) (T x - (T x)ᵀ)).det)
    (hTT : ∀ x, T' x - (T' x)ᵀ = holeMatrix (virtualModesAt n r s Λ x) (T x - (T x)ᵀ))
    (hBd : ∀ e, IsUnit (B e - (B e)ᵀ).det) (hBB : ∀ e, B' e - (B' e)ᵀ = (B e - (B e)ᵀ)⁻¹)
    {hT hB hT' hB'} :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ^ 2 = (∏ e, ‖(B e - (B e)ᵀ).det‖) *
        ∏ x, ‖(holeDenom (virtualModesAt n r s Λ x) (T x - (T x)ᵀ)).det‖ ∧
      ∀ g : E → G, (gaussian (Dm := Dm) (Dout := Dout) (Din := Din) T B hT hB).projectedState g =
        (z * ∏ e, (Dout e (g e)⁻¹).det) •
          (gaussian (Dm := Dm) (Dout := fun e ↦ dualHom (Dout e)) (Din := fun e ↦ dualHom (Din e))
            T' B' hT' hB').projectedState g := by
  have ht : ∀ x (i : VertexMode n r s Λ x),
      ⟨x, i⟩ ∈ Finset.univ.sigma (virtualModesAt n r s Λ) ↔ i ∈ virtualModesAt n r s Λ x :=
    fun x i ↦ by simp
  have hs : ∀ i, i ∈ Finset.univ.sigma (virtualModesAt n r s Λ) ↔
      vertexEquiv n r s Λ i ∈ virtualFinset (Σ x, n x) ((Σ e, r e) ⊕ (Σ e, s e)) := fun i ↦ by
    rw [mem_virtualFinset]
    exact (ht i.1 i.2).trans (by simp [virtualModesAt]; rfl)
  have hu : ∀ e i, (⟨e, i⟩ : Σ e, r e ⊕ s e) ∈ Finset.univ ↔
      i ∈ (Finset.univ : Finset (r e ⊕ s e)) := fun e i ↦ by simp
  obtain ⟨z, hz0, hz, h⟩ := exists_contract_gaussianState_eq_smul
    (T := (blockDiagonal' T).submatrix (vertexEquiv n r s Λ).symm (vertexEquiv n r s Λ).symm)
    (T' := (blockDiagonal' T').submatrix (vertexEquiv n r s Λ).symm (vertexEquiv n r s Λ).symm)
    (B := (blockDiagonal' B).submatrix (linkEquiv r s).symm (linkEquiv r s).symm)
    (B' := (blockDiagonal' B').submatrix (linkEquiv r s).symm (linkEquiv r s).symm)
    (by
      rw [sub_transpose_submatrix, holeDenom_submatrix _ hs, det_submatrix_equiv_self,
        blockDiagonal'_sub_transpose]
      exact isUnit_det_holeDenom_blockDiagonal' ht hTd)
    (by
      rw [sub_transpose_submatrix, sub_transpose_submatrix, holeMatrix_submatrix _ hs,
        blockDiagonal'_sub_transpose, blockDiagonal'_sub_transpose,
        holeMatrix_blockDiagonal' ht hTd]
      simp only [hTT])
    (by
      rw [sub_transpose_submatrix, det_submatrix_equiv_self, blockDiagonal'_sub_transpose,
        det_blockDiagonal'_eq_prod, IsUnit.prod_univ_iff]
      exact hBd)
    (by
      rw [sub_transpose_submatrix, sub_transpose_submatrix, inv_submatrix_equiv,
        blockDiagonal'_sub_transpose, blockDiagonal'_sub_transpose, ← holeMatrix_univ,
        holeMatrix_blockDiagonal' hu fun e ↦ by rw [holeDenom_univ]; exact hBd e]
      simp only [hBB, holeMatrix_univ])
  refine ⟨z, hz0, ?_, fun g ↦ ?_⟩
  · rw [hz, sub_transpose_submatrix, sub_transpose_submatrix, holeDenom_submatrix _ hs,
      det_submatrix_equiv_self, det_submatrix_equiv_self, blockDiagonal'_sub_transpose,
      blockDiagonal'_sub_transpose, holeDenom_blockDiagonal' ht, det_blockDiagonal'_eq_prod,
      det_blockDiagonal'_eq_prod, norm_prod, norm_prod]
  · have h1 := h (gaugingMatrix (s := s) Dout g)ᴴ
      (gaugingMatrix (s := s) (fun e ↦ dualHom (Dout e)) g)ᴴ (by
        rw [show ((gaugingMatrix (s := s) (fun e ↦ dualHom (Dout e)) g)ᴴ)ᵀ =
            ((gaugingMatrix (s := s) (fun e ↦ dualHom (Dout e)) g)ᵀ)ᴴ from rfl,
          ← conjTranspose_mul, gaugingMatrix, gaugingMatrix,
          fromBlocks_transpose, fromBlocks_multiply, blockDiagonal'_transpose, ← blockDiagonal'_mul]
        have h2 : ∀ e, ((dualHom (Dout e)) (g e)⁻¹)ᵀ * Dout e (g e)⁻¹ = 1 := fun e ↦ by
          rw [dualHom_apply, transpose_transpose, ← map_mul, inv_inv, mul_inv_cancel, map_one]
        simp only [h2]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero,
          transpose_one, Matrix.one_mul]
        have h3 : (blockDiagonal' fun e ↦ (1 : Matrix (r e) (r e) ℂ)) = 1 := blockDiagonal'_one
        rw [h3, fromBlocks_one, conjTranspose_one])
    have h3 : star (gaugingMatrix (s := s) Dout g)ᴴ.det = ∏ e, (Dout e (g e)⁻¹).det := by
      rw [det_conjTranspose, star_star, gaugingMatrix, det_fromBlocks_zero₂₁, det_one, mul_one,
        det_blockDiagonal'_eq_prod]
    rw [h3] at h1
    rw [gaussian_projectedState, gaussian_projectedState,
      ← secondQ_conjTranspose_gaugingMatrix_bondState,
      ← secondQ_conjTranspose_gaugingMatrix_bondState]
    refine (congrArg (fun v ↦ prodVec v 1) h1).trans ?_
    rw [map_smul, LinearMap.smul_apply]
    rfl

/-! ### The transformed state -/

variable (Λ) in
/-- The block of the modes at the vertex `x` of the matrix of a family of matrices of the sites. -/
private def vertexBlock (x : V) (K : LocalMatrix n r s) :
    Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ :=
  (localMatrix K).submatrix Subtype.val Subtype.val

private theorem vertexBlock_mul (K K' : LocalMatrix n r s) (x : V) :
    vertexBlock Λ x K * vertexBlock Λ x K' = vertexBlock Λ x (K * K') := by
  ext i j
  rw [vertexBlock, vertexBlock, vertexBlock, map_mul, Matrix.mul_apply, submatrix_apply,
    Matrix.mul_apply]
  refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (fun k _ hk ↦ ?_) fun _ _ ↦ rfl
  rw [mul_eq_zero]
  refine Or.inl (by_contra fun h ↦ hk ?_)
  have h1 := (modeEnd_eq_of_localMatrix_ne_zero h Λ).1
  exact ⟨⟨k, h1.symm.trans i.property⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩

private theorem vertexBlock_transpose (K : LocalMatrix n r s) (x : V) :
    (vertexBlock Λ x K)ᵀ = vertexBlock Λ x
      (fun x ↦ (K.1 x)ᵀ, fun e ↦ (K.2.1 e)ᵀ, fun e ↦ (K.2.2 e)ᵀ) := by
  rw [vertexBlock, transpose_submatrix, vertexBlock]
  congr 1
  simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_transpose,
    blockDiagonal'_transpose, transpose_zero]

private theorem modeProj_virtualModesAt (x : V) :
    modeProj (virtualModesAt n r s Λ x) = vertexBlock Λ x (0, 1, 1) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [modeProj, virtualModesAt, vertexBlock, localMatrix, diagonal_apply, Matrix.one_apply]

private theorem one_sub_modeProj_virtualModesAt (x : V) :
    1 - modeProj (virtualModesAt n r s Λ x) = vertexBlock Λ x (1, 0, 0) := by
  rw [modeProj_virtualModesAt]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [vertexBlock, localMatrix, Matrix.one_apply]

private theorem mul_dualHom_transpose {m : Type*} [Fintype m] [DecidableEq m]
    (D : G →* Matrix m m ℂ) (g : G) : D g * (dualHom D g)ᵀ = 1 := by
  rw [dualHom_apply, transpose_transpose, ← map_mul, mul_inv_cancel, map_one]

private theorem transpose_mul_dualHom {m : Type*} [Fintype m] [DecidableEq m]
    (D : G →* Matrix m m ℂ) (g : G) : (D g)ᵀ * dualHom D g = 1 := by
  rw [dualHom_apply, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]

/-- The transformed matrix of a vertex is invariant under the representation with the contragredient
on the virtual modes. -/
theorem vertexRep_mul_holeMatrix {x : V}
    {W : Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    (h : IsUnit (holeDenom (virtualModesAt n r s Λ x) W).det) {g : G}
    (hW : vertexRep Λ Dm Dout Din x g * W * (vertexRep Λ Dm Dout Din x g)ᵀ = W) :
    vertexRep Λ Dm (fun e ↦ dualHom (Dout e)) (fun e ↦ dualHom (Din e)) x g *
        holeMatrix (virtualModesAt n r s Λ x) W *
        (vertexRep Λ Dm (fun e ↦ dualHom (Dout e)) (fun e ↦ dualHom (Din e)) x g)ᵀ =
      holeMatrix (virtualModesAt n r s Λ x) W := by
  set R : LocalMatrix n r s := (fun x ↦ Dm x g, fun e ↦ Dout e g, fun e ↦ Din e g) with hR
  set R' : LocalMatrix n r s :=
    (fun x ↦ Dm x g, fun e ↦ dualHom (Dout e) g, fun e ↦ dualHom (Din e) g) with hR'
  change vertexBlock Λ x R * W * (vertexBlock Λ x R)ᵀ = W at hW
  change vertexBlock Λ x R' * _ * (vertexBlock Λ x R')ᵀ = _
  refine mul_holeMatrix_mul_transpose h hW ?_ ?_ ?_ ?_ ?_
  · rw [modeProj_virtualModesAt, vertexBlock_mul, vertexBlock_mul]
    congr 1
    simp [hR]
  · rw [modeProj_virtualModesAt, vertexBlock_mul, vertexBlock_mul]
    congr 1
    simp [hR', -dualHom_apply]
  · rw [one_sub_modeProj_virtualModesAt, vertexBlock_mul, vertexBlock_mul]
    congr 1
    simp [hR, hR', -dualHom_apply]
  · rw [modeProj_virtualModesAt, vertexBlock_transpose, vertexBlock_mul, vertexBlock_mul]
    congr 1
    refine Prod.ext (by simp) (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · exact (congrArg (· * _) (mul_one _)).trans (mul_dualHom_transpose (Dout e) g)
    · exact (congrArg (· * _) (mul_one _)).trans (mul_dualHom_transpose (Din e) g)
  · rw [modeProj_virtualModesAt, vertexBlock_transpose, vertexBlock_mul, vertexBlock_mul]
    congr 1
    refine Prod.ext (by simp) (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · exact (congrArg (· * _) (mul_one _)).trans (transpose_mul_dualHom (Dout e) g)
    · exact (congrArg (· * _) (mul_one _)).trans (transpose_mul_dualHom (Din e) g)

/-- **The Gaussian state with the particles and holes of all virtual modes exchanged**, with the
contragredient representations on the virtual modes. Source: arXiv:1607.08115, lines 1103–1183. -/
def gaussianHole (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ)
    (B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ)
    (hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
      (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
      B e - (B e)ᵀ)
    (hTd : ∀ x, IsUnit (holeDenom (virtualModesAt n r s Λ x) (T x - (T x)ᵀ)).det) :
    FermionicPEPS Λ Dm (fun e ↦ dualHom (Dout e)) fun e ↦ dualHom (Din e) :=
  gaussian (fun x ↦ (1 / 2 : ℂ) • holeMatrix (virtualModesAt n r s Λ x) (T x - (T x)ᵀ))
    (fun e ↦ (1 / 2 : ℂ) • (B e - (B e)ᵀ)⁻¹)
    (fun x g ↦ by
      rw [half_smul_sub_transpose (holeMatrix_transpose (hTd x) (by simp))]
      exact vertexRep_mul_holeMatrix (hTd x) (hT x g))
    (fun e g ↦ by
      rw [half_smul_sub_transpose (inv_sub_transpose_transpose _)]
      have h2 : (linkRep (fun e ↦ dualHom (Dout e)) (fun e ↦ dualHom (Din e)) e g) =
          (linkRep Dout Din e g⁻¹)ᵀ := by
        rw [linkRep, linkRep, fromBlocks_transpose]
        rfl
      have h3 : (linkRep Dout Din e g).map star * ((linkRep Dout Din e g⁻¹)ᵀ)ᴴ = 1 := by
        have h4 : linkRep Dout Din e g * linkRep Dout Din e g⁻¹ = 1 := by
          simp [linkRep, fromBlocks_multiply, ← map_mul]
        rw [show (linkRep Dout Din e g).map star = ((linkRep Dout Din e g)ᵀ)ᴴ from rfl,
          ← conjTranspose_mul, ← transpose_mul, h4, transpose_one, conjTranspose_one]
      have h5 : ((linkRep Dout Din e g⁻¹)ᵀ).map star * (linkRep Dout Din e g)ᴴ = 1 := by
        have h4 := congrArg (fun M ↦ Mᵀ) h3
        rw [transpose_mul, transpose_one] at h4
        exact h4
      conv_rhs => rw [← hB e g]
      rw [h2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv h3, inv_eq_left_inv h5,
        Matrix.mul_assoc])

/-- **A Gaussian state and the state with the particles and holes of all virtual modes exchanged are
proportional in every background field**, up to the determinants of the representations. Source:
arXiv:1607.08115, lines 1103–1183, for an `SU(2)` state without matter. -/
theorem exists_projectedState_eq_smul_gaussianHole
    {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
    (hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
      (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
      B e - (B e)ᵀ)
    (hTd : ∀ x, IsUnit (holeDenom (virtualModesAt n r s Λ x) (T x - (T x)ᵀ)).det)
    (hBd : ∀ e, IsUnit (B e - (B e)ᵀ).det) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ g : E → G, (gaussian T B hT hB).projectedState g =
      (z * ∏ e, (Dout e (g e)⁻¹).det) • (gaussianHole T B hT hB hTd).projectedState g := by
  obtain ⟨z, hz, -, h⟩ := exists_projectedState_eq_smul_of_holeMatrix hTd
    (fun x ↦ half_smul_sub_transpose (holeMatrix_transpose (hTd x) (by simp))) hBd
    (fun e ↦ half_smul_sub_transpose (inv_sub_transpose_transpose _))
    (hT := hT) (hB := hB) (hT' := _) (hB' := _)
  exact ⟨z, hz, h⟩

end FermionicPEPS

end LGT

end
