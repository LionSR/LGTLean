/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.BondContraction
import LGTLean.Realization.FermionGaussian.DirectSum
import LGTLean.States.PEPS.Fermionic.Gaussian

/-!
# The probability of a background field as a determinant

For the Gaussian fermionic projected entangled pair state of matrices `T x`, `B e`
(`LGT.FermionicPEPS.gaussian`) let

* `|A⟩ = ∏_x A(x) |Ω⟩` be the state of the vertices, the pairing state of `⨁_x T x`, with the
  covariance matrix `M = [[M_A, M_B], [-M_Bᵀ, M_D]]` of the physical and virtual modes;
* `|β⟩ = ∏_e V(e) |Ω⟩` be the state of the bonds, the pairing state of `⨁_e B e` of the virtual
  modes;
* `|β(𝒢)⟩` be the state of the bonds with `B e` replaced by `L B Lᵀ`, `L = Dout_e(𝒢(e)⁻¹)† ⊕ 1`,
  which is `Dout_e(𝒢(e)) ⊕ 1` for a unitary representation, and `Γ_in(𝒢)` its covariance matrix.

Then `|ψ(𝒢)⟩ = ⟨β(𝒢)|A⟩ ⊠ |β⟩` (`LGT.FermionicPEPS.gaussian_backgroundState`): the virtual modes
are left in the state of the bonds, and the physical modes are in the contracted state. With

`w(𝒢) = √det((1 - Γ_in(𝒢) M_D) / 2)`

this gives

* `⟨ψ(𝒢)|ψ(𝒢)⟩ = ⟨A|A⟩ ⟨β|β⟩ ⟨β(𝒢)|β(𝒢)⟩ w(𝒢)`
  (`LGT.FermionicPEPS.fockInner_gaussian_backgroundState`), for arbitrary representations, and for
  unitary ones the constant `⟨A|A⟩ ⟨β|β⟩²` does not depend on `𝒢`;
* `p(𝒢) = w(𝒢) / Σ_𝒢' w(𝒢')` for unitary representations of a finite group
  (`LGT.FermionicPEPS.configProb_gaussian`). The same holds for the state with the virtual modes
  projected onto their vacuum;
* the covariance matrix of the physical modes in the background field `𝒢` is
  `M_A + M_B (M_D + Γ_in(𝒢))⁻¹ M_Bᵀ`
  (`LGT.FermionicPEPS.covSplit_gaussian_backgroundState`).

All matrices are explicit: `M` and `Γ_in(𝒢)` are the direct sums of the covariance matrices of the
vertices and of the links, and those of a pairing state are given by
`LGT.FermionFock.corr_gaussianState`. For unitary representations the background field can be
moved from the bonds to the vertices by an orthogonal matrix
(`LGT.FermionicPEPS.det_overlap_gauged`).

**Local fix (sign of `Γ_in` in the output covariance matrix):** the source prints
`M_A + M_B (M_D - Γ_in)⁻¹ M_Bᵀ`; see `docs/paper-gaps/zc17_gaussian_map_sign.tex`.

The normalization of `p` is a sum over the configurations of a finite group; the statements for a
fixed configuration hold for any group. For a compact group the normalization is an integral over
the Haar measure (`LGT.FermionicPEPS.density_gaussian`).

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, `psiG` (lines 173–182), the probability
(lines 198–206) and appendix `appd` (lines 418–523).

## Main definitions

* `LGT.FermionicPEPS.vertexState`, `LGT.FermionicPEPS.bondState` — `|A⟩` and `|β⟩`.
* `LGT.FermionicPEPS.gaugedBond` — the matrices of the bonds in a background field.
* `LGT.FermionicPEPS.overlapWeight` — `w(𝒢)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

/-- A probability is the ratio of weights proportional to the norms. -/
private theorem configProb_eq_of_norm {E G l : Type*} [Fintype E]
    [DecidableEq E] [Fintype G] [Fintype l] [LinearOrder l] {ψ : (E → G) → Fock l} {z : ℂ}
    (hz : z ≠ 0)
    {w : (E → G) → ℝ} (h : ∀ g, fockInner _ (ψ g) (ψ g) = z * w g) (g : E → G) :
    GroupElement.configProb (basis l) ψ g = w g / ∑ g', w g' := by
  refine Complex.ofReal_injective ?_
  rw [GroupElement.coe_configProb]
  simp only [← fockInner_eq_basisInner, h, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hz]
  push_cast
  rfl

variable {V E : Type*} {n : V → Type*} {r s : E → Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]

/-! ### The states of the vertices and of the bonds -/

variable (n r s) in
/-- The modes, vertex by vertex. -/
def vertexEquiv (Λ : Lattice V E) : (Σ x, VertexMode n r s Λ x) ≃ Mode n r s :=
  Equiv.sigmaFiberEquiv (modeVertex Λ)

variable (r s) in
/-- The virtual modes, link by link. -/
def linkEquiv : (Σ e, r e ⊕ s e) ≃ (Σ e, r e) ⊕ (Σ e, s e) :=
  Equiv.sigmaSumDistrib r s

/-- **The state of the vertices** `|A⟩ = ∏_x A(x) |Ω⟩`, the pairing state of the direct sum of the
matrices `T x`. Source: arXiv:1710.11013, lines 435–438. -/
def vertexState (Λ : Lattice V E)
    (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) : Fock (Mode n r s) :=
  gaussianState ((blockDiagonal' T).submatrix (vertexEquiv n r s Λ).symm
    (vertexEquiv n r s Λ).symm)

/-- **The state of the bonds** `|β⟩ = ∏_e V(e) |Ω⟩` of the virtual modes, the pairing state of the
direct sum of the matrices `B e`. Source: arXiv:1710.11013, lines 131–134 and 446–453. -/
def bondState (B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) : Fock ((Σ e, r e) ⊕ (Σ e, s e)) :=
  gaussianState ((blockDiagonal' B).submatrix (linkEquiv r s).symm (linkEquiv r s).symm)

variable {Λ : Lattice V E} {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
  {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}

theorem isGaussian_vertexState : IsGaussian (vertexState Λ T) :=
  isGaussian_gaussianState _

theorem isGaussian_bondState : IsGaussian (bondState B) :=
  isGaussian_gaussianState _

/-- **The covariance matrix of the vertices is the direct sum `⨁_x M(x)`** of those of the states
`A(x) |Ω⟩`. Source: arXiv:1710.11013, lines 439–443. -/
theorem covMajorana_vertexState :
    (covMajorana (vertexState Λ T)).submatrix (sigmaModes (vertexEquiv n r s Λ))
        (sigmaModes (vertexEquiv n r s Λ)) =
      blockDiagonal' fun x ↦ covMajorana (gaussianState (T x)) :=
  covMajorana_gaussianState_blockDiagonal _ T

/-- **The covariance matrix `Γ_in` of the bonds is the direct sum of those of the links.** Source:
arXiv:1710.11013, lines 465–466. -/
theorem covMajorana_bondState :
    (covMajorana (bondState B)).submatrix (sigmaModes (linkEquiv r s))
        (sigmaModes (linkEquiv r s)) =
      blockDiagonal' fun e ↦ covMajorana (gaussianState (B e)) :=
  covMajorana_gaussianState_blockDiagonal _ B

theorem fockInner_vertexState_self :
    fockInner _ (vertexState Λ T) (vertexState Λ T) =
      ∏ x, fockInner _ (gaussianState (T x)) (gaussianState (T x)) :=
  fockInner_gaussianState_blockDiagonal _ T

theorem fockInner_bondState_self :
    fockInner _ (bondState B) (bondState B) =
      ∏ e, fockInner _ (gaussianState (B e)) (gaussianState (B e)) :=
  fockInner_gaussianState_blockDiagonal _ B

/-! ### The products of the vertex and of the link operators -/

variable {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ} {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ}
  {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
    (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ}
  {hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
    B e - (B e)ᵀ}

/-- **`∏_x A(x) |Ω⟩ = |A⟩`.** Source: arXiv:1710.11013, lines 435–438. -/
theorem gaussian_vertexProduct_one :
    (gaussian T B hT hB).vertexProduct 1 = vertexState Λ T := by
  have hA : ∀ x, (gaussian T B hT hB).A x =
      gaussianOp ((1 : Matrix (Mode n r s) (Mode n r s) ℂ).submatrix id
          (fun i ↦ vertexEquiv n r s Λ ⟨x, i⟩) * T x *
        ((1 : Matrix (Mode n r s) (Mode n r s) ℂ).submatrix id
          fun i ↦ vertexEquiv n r s Λ ⟨x, i⟩)ᵀ) := fun x ↦ exp_pairingOf _ _ (T x)
  have hc : ((Finset.univ : Finset V) : Set V).Pairwise fun x y ↦
      Commute (gaussianOp ((1 : Matrix (Mode n r s) (Mode n r s) ℂ).submatrix id
          (fun i ↦ vertexEquiv n r s Λ ⟨x, i⟩) * T x *
        ((1 : Matrix (Mode n r s) (Mode n r s) ℂ).submatrix id
          fun i ↦ vertexEquiv n r s Λ ⟨x, i⟩)ᵀ))
        (gaussianOp ((1 : Matrix (Mode n r s) (Mode n r s) ℂ).submatrix id
          (fun i ↦ vertexEquiv n r s Λ ⟨y, i⟩) * T y *
        ((1 : Matrix (Mode n r s) (Mode n r s) ℂ).submatrix id
          fun i ↦ vertexEquiv n r s Λ ⟨y, i⟩)ᵀ)) := fun x _ y _ _ ↦ by
    change _ * _ = _ * _
    rw [← gaussianOp_add, ← gaussianOp_add, add_comm]
  have h : (gaussian T B hT hB).vertexProduct =
      gaussianOp ((blockDiagonal' T).submatrix (vertexEquiv n r s Λ).symm
        (vertexEquiv n r s Λ).symm) := by
    rw [← sum_submatrix_one_mul_mul, ← noncommProd_gaussianOp _ _ hc]
    exact Finset.noncommProd_congr rfl (fun x _ ↦ hA x) _
  rw [h]
  rfl

/-- **The projection of the virtual modes onto the bonds**: `∏_e ω(e) |Ψ⟩ = ⟨β|Ψ⟩ ⊠ |β⟩`. Source:
arXiv:1710.11013, lines 446–453. -/
theorem gaussian_linkProduct_apply (Ψ : Fock (Mode n r s)) :
    (gaussian T B hT hB).linkProduct Ψ =
      prodVec (contract (bondState B) Ψ) (bondState B) := by
  have hincl : ∀ e i, linkIncl (n := n) (r := r) (s := s) e i =
      Sum.inr (linkEquiv r s ⟨e, i⟩) := fun e i ↦ by rcases i with i | i <;> rfl
  have hS : ⋃ e ∈ (Finset.univ : Finset E), linkModes e =
      Set.range (Sum.inr : _ → Mode n r s) := by
    ext i
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨e, he⟩
      rw [← range_linkIncl] at he
      obtain ⟨j, rfl⟩ := he
      exact ⟨_, (hincl e j).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨⟨e, j⟩, rfl⟩ := (linkEquiv r s).surjective j
      exact ⟨e, hincl e j ▸ linkIncl_mem e j⟩
  have hsum : ∑ e, pairingOf (linkIncl (n := n) e) (linkIncl e) (B e) =
      quadratic (fromBlocks 0 0 0
        ((blockDiagonal' B).submatrix (linkEquiv r s).symm (linkEquiv r s).symm)) := by
    rw [Finset.sum_congr rfl fun e _ ↦ pairingOf_eq_quadratic (linkIncl e) (linkIncl e) (B e),
      ← map_sum]
    congr 1
    rw [← sum_submatrix_one_mul_mul]
    ext (i | i) (j | j) <;> rw [Matrix.sum_apply]
    · simp only [extend_apply, hincl]
      simp
    · simp only [extend_apply, hincl]
      simp
    · simp only [extend_apply, hincl]
      simp
    · rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      simp only [extend_apply, hincl, Sum.inr_injective.eq_iff]
  obtain ⟨h1, h2, h3⟩ := noncommProd_bond (n := Mode n r s) (Finset.univ : Finset E)
    (S := linkModes) (fun e e' h ↦ disjoint_linkModes h)
    (q := fun e ↦ pairingOf (linkIncl e) (linkIncl e) (B e))
    (q' := fun e ↦ pairingOfAdj (linkIncl e) (linkIncl e) (B e))
    (fun e ↦ pairingOf_mem_evenModeAlgebra (linkIncl_mem e) (linkIncl_mem e) (B e))
    (fun e ↦ pairingOfAdj_mem_evenModeAlgebra (linkIncl_mem e) (linkIncl_mem e) (B e))
    (fun e ↦ isNilpotent_pairingOf _ _ _) (fun e ↦ isNilpotent_pairingOfAdj _ _ _)
    fun e _ e' _ h ↦ commute_of_mem_evenModeAlgebra (disjoint_linkModes h)
      ((gaussian T B hT hB).ω_mem e) (mem_evenModeAlgebra_iff.mp ((gaussian T B hT hB).ω_mem e')).1
  have hadj : ∀ u v, fockInner _ ((∑ e, pairingOf (linkIncl (n := n) e) (linkIncl e) (B e)) u) v =
      fockInner _ u ((∑ e, pairingOfAdj (linkIncl e) (linkIncl e) (B e)) v) := fun u v ↦ by
    simp only [LinearMap.sum_apply, map_sum, fockInner_pairingOf_left]
  have hadj' := (fockInner_exp_left hadj h1).2
  rw [hsum] at hadj' h3
  rw [hS] at h3
  exact (LinearMap.congr_fun h3 Ψ).trans (bond_apply _ hadj' Ψ)

/-! ### The background field on the bonds -/

variable (Dout) in
/-- **The matrices of the bonds in a background field**: `L B Lᵀ` with `L = Dout_e(𝒢(e)⁻¹)† ⊕ 1`.
For a unitary representation `L = Dout_e(𝒢(e)) ⊕ 1`. Source: arXiv:1710.11013, lines 479–488
(`ρ_B(𝒢)`). -/
def gaugedBond (B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) (g : E → G) (e : E) :
    Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ :=
  fromBlocks (Dout e (g e)⁻¹)ᴴ 0 0 1 * B e * (fromBlocks (Dout e (g e)⁻¹)ᴴ 0 0 1)ᵀ

variable (Dout) in
/-- The matrix of the gauging operators of all links on the virtual modes. -/
def gaugingMatrix (g : E → G) :
    Matrix ((Σ e, r e) ⊕ (Σ e, s e)) ((Σ e, r e) ⊕ (Σ e, s e)) ℂ :=
  fromBlocks (blockDiagonal' fun e ↦ Dout e (g e)⁻¹) 0 0 1

theorem gaugingOps_eq (g : E → G) :
    gaugingOps (n := n) (s := s) Dout g =
      secondQ (fromBlocks 1 0 0 (gaugingMatrix (s := s) Dout g)) := by
  rw [gaugingOps, modeAct_apply, gaugingMatrix]
  congr 1
  simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, blockDiagonal'_one]

/-- **The gauging operators act on the bonds.** Source: arXiv:1710.11013, lines 479–488. -/
theorem secondQ_conjTranspose_gaugingMatrix_bondState (g : E → G) :
    secondQ (gaugingMatrix (s := s) Dout g)ᴴ (bondState B) = bondState (gaugedBond Dout B g) := by
  have hL : (gaugingMatrix (s := s) Dout g)ᴴ =
      (blockDiagonal' fun e ↦ (fromBlocks (Dout e (g e)⁻¹)ᴴ 0 0 1 :
        Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ)).submatrix (linkEquiv r s).symm
        (linkEquiv r s).symm := by
    ext i j
    obtain ⟨⟨e, i⟩, rfl⟩ := (linkEquiv r s).surjective i
    obtain ⟨⟨e', j⟩, rfl⟩ := (linkEquiv r s).surjective j
    rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, gaugingMatrix,
      fromBlocks_conjTranspose, blockDiagonal'_conjTranspose]
    by_cases h : e = e'
    · subst h
      rcases i with i | i <;> rcases j with j | j <;>
        simp [linkEquiv, Equiv.sigmaSumDistrib, Matrix.one_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [linkEquiv, Equiv.sigmaSumDistrib, blockDiagonal'_apply_ne _ _ _ h, h]
  rw [bondState, secondQ_gaussianState, hL, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  rfl

/-- **The state in a background field**: `|ψ(𝒢)⟩ = ⟨β(𝒢)|A⟩ ⊠ |β⟩`. The virtual modes are left in
the state of the bonds, and the background field changes the bonds with which the vertices are
contracted. Source: arXiv:1710.11013, `psiG`, lines 173–178, and lines 472–492. -/
theorem gaussian_backgroundState (g : E → G) :
    (gaussian T B hT hB).backgroundState g =
      prodVec (contract (bondState (gaugedBond Dout B g)) (vertexState Λ T)) (bondState B) := by
  rw [backgroundState, gaussian_vertexProduct_one, gaussian_linkProduct_apply, gaugingOps_eq,
    contract_secondQ, secondQ_one, one_apply_eq_self,
    secondQ_conjTranspose_gaugingMatrix_bondState]

/-- The state with the virtual modes projected onto their vacuum. Source: arXiv:1507.08837,
`globPEPS`, lines 174–178. -/
theorem gaussian_projectedState (g : E → G) :
    (gaussian T B hT hB).projectedState g =
      prodVec (contract (bondState (gaugedBond Dout B g)) (vertexState Λ T)) 1 := by
  rw [projectedState, gaussian_backgroundState]
  exact emptyProj_prodVec_gaussianState _ _

/-! ### Norms and probabilities -/

variable (Λ T B Dout) in
/-- **The weight `w(𝒢) = √det((1 - Γ_in(𝒢) M_D) / 2)`** of a background field, with `Γ_in(𝒢)` the
covariance matrix of the bonds in the background field and `M_D` the block of the virtual modes of
the covariance matrix of the vertices. Source: arXiv:1710.11013, `nrmtrace`, `overlap`,
lines 511–522. -/
def overlapWeight (g : E → G) : ℝ :=
  √((1 / 2 : ℂ) • (1 - covMajorana (bondState (gaugedBond Dout B g)) *
    (covSplit (vertexState Λ T)).toBlocks₂₂)).det.re

/-- The norm of the contracted state of the physical modes. -/
theorem fockInner_contract_vertexState (g : E → G) :
    fockInner _ (contract (bondState (gaugedBond Dout B g)) (vertexState Λ T))
        (contract (bondState (gaugedBond Dout B g)) (vertexState Λ T)) =
      fockInner _ (vertexState Λ T) (vertexState Λ T) *
        fockInner _ (bondState (gaugedBond Dout B g)) (bondState (gaugedBond Dout B g)) *
          (overlapWeight Λ T B Dout g : ℂ) := by
  have h := (isGaussian_vertexState (Λ := Λ) (T := T)).contract_norm
    (isGaussian_bondState (B := gaugedBond Dout B g))
  rw [div_eq_iff (mul_ne_zero (fockInner_self_ne_zero isGaussian_vertexState.ne_zero)
    (fockInner_self_ne_zero isGaussian_bondState.ne_zero))] at h
  rw [overlapWeight, h]
  exact mul_comm _ _

/-- **The norm of the state in a background field**, for arbitrary representations:
`⟨ψ(𝒢)|ψ(𝒢)⟩ = ⟨A|A⟩ ⟨β|β⟩ ⟨β(𝒢)|β(𝒢)⟩ √det((1 - Γ_in(𝒢) M_D)/2)`. Source: arXiv:1710.11013,
`normcalc`, `nrmtrace`, lines 504–516. -/
theorem fockInner_gaussian_backgroundState (g : E → G) :
    fockInner _ ((gaussian T B hT hB).backgroundState g)
        ((gaussian T B hT hB).backgroundState g) =
      fockInner _ (vertexState Λ T) (vertexState Λ T) * fockInner _ (bondState B) (bondState B) *
        fockInner _ (bondState (gaugedBond Dout B g)) (bondState (gaugedBond Dout B g)) *
          (overlapWeight Λ T B Dout g : ℂ) := by
  rw [gaussian_backgroundState, fockInner_prodVec, fockInner_contract_vertexState]
  ring

theorem gaugingMatrix_mul_conjTranspose (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (g : E → G) :
    gaugingMatrix (s := s) Dout g * (gaugingMatrix (s := s) Dout g)ᴴ = 1 := by
  rw [gaugingMatrix, fromBlocks_conjTranspose, fromBlocks_multiply,
    blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  have h : (fun e ↦ Dout e (g e)⁻¹ * (Dout e (g e)⁻¹)ᴴ) = 1 :=
    funext fun e ↦ mem_unitaryGroup_iff.mp (hout e _)
  simp [h, -blockDiagonal'_mul]

/-- The norm of the state of the bonds does not depend on the background field, for a unitary
representation. -/
theorem fockInner_bondState_gaugedBond (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (g : E → G) :
    fockInner _ (bondState (gaugedBond Dout B g)) (bondState (gaugedBond Dout B g)) =
      fockInner _ (bondState B) (bondState B) := by
  rw [← secondQ_conjTranspose_gaugingMatrix_bondState]
  refine fockInner_secondQ_secondQ ?_ _ _
  rw [conjTranspose_conjTranspose]
  exact gaugingMatrix_mul_conjTranspose hout g

/-- **The norm of the state in a background field**, for unitary representations:
`⟨ψ(𝒢)|ψ(𝒢)⟩ = ⟨A|A⟩ ⟨β|β⟩² √det((1 - Γ_in(𝒢) M_D)/2)`, where the first two factors, products
over the vertices and over the links (`LGT.FermionicPEPS.fockInner_vertexState_self`,
`LGT.FermionicPEPS.fockInner_bondState_self`), do not depend on `𝒢`. This is the constant of
proportionality left open in the source. Source: arXiv:1710.11013, `normcalc`, `nrmtrace`,
lines 504–516. -/
theorem fockInner_gaussian_backgroundState_of_unitary
    (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (g : E → G) :
    fockInner _ ((gaussian T B hT hB).backgroundState g)
        ((gaussian T B hT hB).backgroundState g) =
      fockInner _ (vertexState Λ T) (vertexState Λ T) *
        fockInner _ (bondState B) (bondState B) ^ 2 * (overlapWeight Λ T B Dout g : ℂ) := by
  rw [fockInner_gaussian_backgroundState, fockInner_bondState_gaugedBond hout]
  ring

/-- **The background field on the vertices instead of the bonds**: with `O` the orthogonal matrix
of the gauging operators on the Majorana operators of the virtual modes,
`det((1 - Γ_in(𝒢) M_D)/2) = det((1 - Γ_in O M_D Oᵀ)/2)`. Source: arXiv:1710.11013,
lines 494–503 and `nrmtrace`. -/
theorem det_overlap_gauged (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (g : E → G)
    (M : Matrix (((Σ e, r e) ⊕ (Σ e, s e)) ⊕ ((Σ e, r e) ⊕ (Σ e, s e)))
      (((Σ e, r e) ⊕ (Σ e, s e)) ⊕ ((Σ e, r e) ⊕ (Σ e, s e))) ℂ) :
    ((1 / 2 : ℂ) • (1 - covMajorana (bondState (gaugedBond Dout B g)) * M)).det =
      ((1 / 2 : ℂ) • (1 - covMajorana (bondState B) *
        (majoranaRotation (gaugingMatrix Dout g) * M *
          (majoranaRotation (gaugingMatrix Dout g))ᵀ))).det := by
  have hU := gaugingMatrix_mul_conjTranspose (s := s) hout g
  have hU' : (gaugingMatrix (s := s) Dout g)ᴴ * ((gaugingMatrix (s := s) Dout g)ᴴ)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  have hO : majoranaRotation (gaugingMatrix (s := s) Dout g)ᴴ =
      (majoranaRotation (gaugingMatrix (s := s) Dout g))ᵀ := by
    rw [majoranaRotation, majoranaRotation, fromBlocks_transpose]
    congr 1 <;>
    · ext i j
      simp
  set O := majoranaRotation (gaugingMatrix (s := s) Dout g)
  have hOO : O * Oᵀ = 1 := majoranaRotation_mul_transpose hU
  rw [← secondQ_conjTranspose_gaugingMatrix_bondState,
    covMajorana_secondQ hU' isGaussian_bondState.ne_zero, hO, transpose_transpose]
  set Γ := covMajorana (bondState B)
  have h1 : O * ((1 / 2 : ℂ) • (1 - Oᵀ * Γ * O * M)) * Oᵀ =
      (1 / 2 : ℂ) • (1 - Γ * (O * M * Oᵀ)) := by
    have h2 : O * (Oᵀ * Γ * O * M) * Oᵀ = Γ * (O * M * Oᵀ) := by
      calc O * (Oᵀ * Γ * O * M) * Oᵀ = (O * Oᵀ) * Γ * (O * M * Oᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hOO, Matrix.one_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hOO, h2]
  rw [← h1, det_mul_right_comm, hOO, Matrix.one_mul]

section Probability

open GroupElement

variable [Fintype G] [LinearOrder (Mode n r s)]

/-- **The probability of a background field**: for unitary representations of a finite group,
`p(𝒢) = √det((1 - Γ_in(𝒢) M_D)/2) / Σ_𝒢' √det((1 - Γ_in(𝒢') M_D)/2)`. Source:
arXiv:1710.11013, lines 198–206 and appendix `appd`, lines 503–522. -/
theorem configProb_gaussian (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (g : E → G) :
    configProb (basis (Mode n r s)) (gaussian T B hT hB).backgroundState g =
      overlapWeight Λ T B Dout g / ∑ g', overlapWeight Λ T B Dout g' :=
  configProb_eq_of_norm (mul_ne_zero (fockInner_self_ne_zero isGaussian_vertexState.ne_zero)
    (pow_ne_zero 2 (fockInner_self_ne_zero isGaussian_bondState.ne_zero)))
    (fockInner_gaussian_backgroundState_of_unitary hout) g

/-- **The probability is the same after projecting the virtual modes onto their vacuum.** Source:
arXiv:1507.08837, `globPEPS`, lines 174–178. -/
theorem configProb_gaussian_projectedState (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (g : E → G) :
    configProb (basis (Mode n r s)) (gaussian T B hT hB).projectedState g =
      overlapWeight Λ T B Dout g / ∑ g', overlapWeight Λ T B Dout g' := by
  refine configProb_eq_of_norm (mul_ne_zero
    (fockInner_self_ne_zero (isGaussian_vertexState (Λ := Λ) (T := T)).ne_zero)
    (fockInner_self_ne_zero (isGaussian_bondState (B := B)).ne_zero)) (fun g ↦ ?_) g
  rw [gaussian_projectedState, fockInner_prodVec, fockInner_contract_vertexState,
    fockInner_bondState_gaugedBond hout, fockInner_one_one, mul_one]

end Probability

/-! ### The state of the physical modes -/

/-- The state in a background field is nonzero if and only if `M_D + Γ_in(𝒢)` is invertible. -/
theorem gaussian_backgroundState_ne_zero_iff (g : E → G) :
    (gaussian T B hT hB).backgroundState g ≠ 0 ↔
      IsUnit ((covSplit (vertexState Λ T)).toBlocks₂₂ +
        covMajorana (bondState (gaugedBond Dout B g))).det := by
  rw [← isGaussian_vertexState.contract_ne_zero_iff isGaussian_bondState,
    gaussian_backgroundState]
  refine ⟨fun h h0 ↦ h (by rw [h0, map_zero, LinearMap.zero_apply]), fun h ↦ ?_⟩
  exact prodVec_ne_zero h isGaussian_bondState.ne_zero

/-- **The state in a background field is Gaussian**, if it is not zero. Source:
arXiv:1710.11013, lines 179–182. -/
theorem isGaussian_gaussian_backgroundState {g : E → G}
    (h : (gaussian T B hT hB).backgroundState g ≠ 0) :
    IsGaussian ((gaussian T B hT hB).backgroundState g) := by
  have hc := (isGaussian_vertexState.contract_ne_zero_iff isGaussian_bondState).mpr
    ((gaussian_backgroundState_ne_zero_iff g).mp h)
  rw [gaussian_backgroundState]
  exact (isGaussian_vertexState.contract isGaussian_bondState hc).prodVec isGaussian_bondState

/-- **The covariance matrix of the physical modes in a background field**,
`Γ_out(𝒢) = M_A + M_B (M_D + Γ_in(𝒢))⁻¹ M_Bᵀ`; the virtual modes are uncorrelated with them and
have the covariance matrix `Γ_in` of the bonds. The source has `M_D - Γ_in(𝒢)`; see
`docs/paper-gaps/zc17_gaussian_map_sign.tex`. Source: arXiv:1710.11013, lines 494–500. -/
theorem covSplit_gaussian_backgroundState {g : E → G}
    (h : (gaussian T B hT hB).backgroundState g ≠ 0) :
    covSplit ((gaussian T B hT hB).backgroundState g) =
      fromBlocks ((covSplit (vertexState Λ T)).toBlocks₁₁ +
        (covSplit (vertexState Λ T)).toBlocks₁₂ *
          ((covSplit (vertexState Λ T)).toBlocks₂₂ +
            covMajorana (bondState (gaugedBond Dout B g)))⁻¹ *
          (covSplit (vertexState Λ T)).toBlocks₁₂ᵀ) 0 0 (covMajorana (bondState B)) := by
  have hc := (isGaussian_vertexState.contract_ne_zero_iff isGaussian_bondState).mpr
    ((gaussian_backgroundState_ne_zero_iff g).mp h)
  rw [gaussian_backgroundState, covSplit_prodVec hc isGaussian_bondState,
    isGaussian_vertexState.covMajorana_contract isGaussian_bondState hc]

/-! ### Without physical modes -/

/-- **The pure gauge theory**: without physical modes the norm is an overlap of two Gaussian
states of the same modes, `⟨ψ(𝒢)|ψ(𝒢)⟩ = ⟨β|β⟩ |⟨β(𝒢)|A⟩|²`. Source: arXiv:1710.11013,
lines 517–522. -/
theorem fockInner_gaussian_backgroundState_of_isEmpty [∀ x, IsEmpty (n x)] (g : E → G) :
    fockInner _ ((gaussian T B hT hB).backgroundState g)
        ((gaussian T B hT hB).backgroundState g) =
      fockInner _ (bondState B) (bondState B) *
        (fockInner _ (prodVec 1 (bondState (gaugedBond Dout B g))) (vertexState Λ T) *
          fockInner _ (vertexState Λ T) (prodVec 1 (bondState (gaugedBond Dout B g)))) := by
  have h : ∀ v : Fock (Σ x, n x), v = fockInner _ 1 v • 1 := fun v ↦
    eq_smul_one_of_forall_c fun a ↦ isEmptyElim a
  rw [gaussian_backgroundState, fockInner_prodVec,
    h (contract (bondState (gaugedBond Dout B g)) (vertexState Λ T)), fockInner_contract]
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
    fockInner_one_one, mul_one, starRingEnd_apply, star_fockInner]
  ring

end FermionicPEPS

end LGT

end
