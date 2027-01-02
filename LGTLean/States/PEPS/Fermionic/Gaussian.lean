/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.PairingAdjoint
import LGTLean.States.PEPS.Fermionic.BondProjector
import LGTLean.States.PEPS.Fermionic.Gauged
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Gaussian fermionic projected entangled pair states with a gauge symmetry

The Gaussian states of Zohar and Cirac as an instance of the fermionic projected entangled pair
states `LGT.FermionicPEPS`, on an arbitrary finite graph, for an arbitrary group acting linearly
on arbitrary finite sets of modes. The data are

* at every vertex `x` a matrix `T x` of the modes sitting at `x`, physical and virtual, with
  `A(x) = exp(Σ_{ij} T_{ij} a†_i a†_j)`;
* on every link `e` a matrix `B e` of the virtual modes at both ends of `e`, with
  `V(e) = exp(Σ_{kl} B_{kl} c†_k c†_l)` and the unnormalized projector `ω(e) = V(e) Ω(e) V(e)†`.
  In the source `V(e)` couples the modes at the source to the modes at the target only,
  `B e = [[0, B], [0, 0]]`; this form is treated separately.

The operators determine the matrices only up to their symmetric parts, and the symmetry conditions
are exactly conditions on `T - Tᵀ` and `B - Bᵀ`:

* `θ̂_g(x) A(x) θ̂_g(x)⁻¹ = A(x)` (`transver`) if and only if
  `D̂_x(g) (T - Tᵀ) D̂_x(g)ᵀ = T - Tᵀ`, where `D̂_x` is the representation on the modes at `x`
  (`LGT.FermionicPEPS.commute_virtualGauge_gaussianVertexOp_iff`);
* `ω(e)` absorbs the transformation of the modes of `e` if and only if
  `R(g)† (B - Bᵀ) R̄(g) = B - Bᵀ` with `R = Dout_e ⊕ Din_e`, and commutes with it
  (`translink`) if and only if in addition `R(g) (B - Bᵀ) R(g)ᵀ = B - Bᵀ`
  (`LGT.FermionicPEPS.gaussianBondOp_mul_linkAct_iff`,
  `LGT.FermionicPEPS.commute_linkAct_gaussianBondOp_iff`). For unitary representations both are
  the condition of the source, `Dout_e(g) B Din_e(g)ᵀ = B` for all `g`
  (`LGT.FermionicPEPS.forall_gaussianBondOp_mul_linkAct_iff_of_unitary`).

The resulting state in a background field is covariant and the gauged state gauge invariant by the
theorems for `LGT.FermionicPEPS`; no unitarity is needed.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 118–182; Zohar, Burrello, Wahl and
Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 122–178.

## Main definitions

* `LGT.FermionicPEPS.gaussianVertexOp`, `LGT.FermionicPEPS.gaussianBondOp` — `A(x)` and `ω(e)`.
* `LGT.FermionicPEPS.gaussian` — the Gaussian fermionic projected entangled pair state.

## Main results

* `LGT.FermionicPEPS.commute_virtualGauge_gaussianVertexOp_iff`,
  `LGT.FermionicPEPS.gaussianBondOp_mul_linkAct_iff` — the exact symmetry conditions.
* `LGT.FermionicPEPS.gaussian_gaugedState_mem_physical` — gauge invariance.
-/

open Matrix

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} {n : V → Type*} {r s : E → Type*}

variable (n r s) in
/-- The modes sitting at the vertex `x`, physical and virtual. -/
abbrev VertexMode (Λ : Lattice V E) (x : V) : Type _ :=
  {i : Mode n r s // modeVertex Λ i = x}

/-- The virtual modes at the two ends of the link `e` among all modes. -/
def linkIncl (e : E) : r e ⊕ s e → Mode n r s :=
  Sum.elim (fun i ↦ Sum.inr (Sum.inl ⟨e, i⟩)) fun i ↦ Sum.inr (Sum.inr ⟨e, i⟩)

theorem range_val_vertexMode (Λ : Lattice V E) (x : V) :
    Set.range (Subtype.val : VertexMode n r s Λ x → Mode n r s) = vertexModes Λ x :=
  Set.ext fun i ↦ ⟨fun ⟨j, h⟩ ↦ h ▸ j.property, fun h ↦ ⟨⟨i, h⟩, rfl⟩⟩

theorem injective_linkIncl (e : E) :
    Function.Injective (linkIncl (n := n) (r := r) (s := s) e) := by
  rintro (i | i) (j | j) h <;> simp_all [linkIncl]

theorem range_linkIncl (e : E) :
    Set.range (linkIncl (n := n) (r := r) (s := s) e) = linkModes e := by
  ext i
  constructor
  · rintro ⟨i | i, rfl⟩ <;> rfl
  · rcases i with i | ⟨e', i⟩ | ⟨e', i⟩ <;> intro h
    · exact absurd h (by simp [linkModes, modeLink])
    · obtain rfl : e' = e := Option.some_injective _ h
      exact ⟨Sum.inl i, rfl⟩
    · obtain rfl : e' = e := Option.some_injective _ h
      exact ⟨Sum.inr i, rfl⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]

/-! ### The vertex operators -/

/-- **The Gaussian operator of a vertex** `A(x) = exp(Σ_{ij} T_{ij} a†_i a†_j)`, with `a†_i` the
creation operators, physical and virtual, of the modes at `x`. Source: arXiv:1710.11013,
lines 122–123; arXiv:1507.08837, `fst`, lines 129–137. -/
def gaussianVertexOp (Λ : Lattice V E) (x : V)
    (T : Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) :
    Module.End ℂ (Fock (Mode n r s)) :=
  IsNilpotent.exp (pairingOf Subtype.val Subtype.val T)

theorem gaussianVertexOp_mem (Λ : Lattice V E) (x : V)
    (T : Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) :
    gaussianVertexOp Λ x T ∈ evenModeAlgebra (vertexModes Λ x) :=
  exp_mem_evenModeAlgebra (pairingOf_mem_evenModeAlgebra (fun i ↦ i.property)
    (fun i ↦ i.property) T)

variable (Λ : Lattice V E) (Dm : ∀ x, G →* Matrix (n x) (n x) ℂ)
  (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) (Din : ∀ e, G →* Matrix (s e) (s e) ℂ)

/-- **The matrix `D̂_x(g)` of a group element on the modes at the vertex `x`**: `Dm x` on the
physical modes, `Dout e` on the virtual modes of the links leaving `x` and `Din e` on those of the
links entering `x`. Source: arXiv:1710.11013, lines 117–120. -/
def vertexRep (x : V) (g : G) : Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ :=
  (localMatrix (fun x ↦ Dm x g, fun e ↦ Dout e g, fun e ↦ Din e g)).submatrix Subtype.val
    Subtype.val

/-- The matrix of the virtual gauge transformation of the vertex `x`. -/
private abbrev gaugeMatrix (x : V) (g : G) : Matrix (Mode n r s) (Mode n r s) ℂ :=
  localMatrix (Pi.mulSingle x (Dm x g), fun e ↦ if Λ.src e = x then Dout e g else 1,
    fun e ↦ if Λ.dst e = x then Din e g else 1)

private theorem isOneOn_gaugeMatrix (x : V) (g : G) :
    IsOneOn (gaugeMatrix Λ Dm Dout Din x g)
      (Set.range (Subtype.val : VertexMode n r s Λ x → Mode n r s))ᶜ := by
  rw [range_val_vertexMode]
  refine isOneOn_localMatrix (fun y i h ↦ ?_) (fun e i h ↦ ?_) fun e i h ↦ ?_
  · have : y ≠ x := h
    simp [this]
  · have : Λ.src e ≠ x := h
    simp [this]
  · have : Λ.dst e ≠ x := h
    simp [this]

private theorem submatrix_gaugeMatrix (x : V) (g : G) :
    (gaugeMatrix Λ Dm Dout Din x g).submatrix Subtype.val Subtype.val =
      vertexRep Λ Dm Dout Din x g := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with ⟨y, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ <;> rcases j with ⟨z, j⟩ | ⟨e', j⟩ | ⟨e', j⟩ <;>
    simp only [submatrix_apply, gaugeMatrix, vertexRep, localMatrix, MonoidHom.coe_mk,
      OneHom.coe_mk, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply]
  · have hy : y = x := hi
    subst hy
    by_cases hz : y = z
    · subst hz
      simp
    · rw [blockDiagonal'_apply_ne _ _ _ hz, blockDiagonal'_apply_ne _ _ _ hz]
  · have hy : Λ.src e = x := hi
    by_cases hz : e = e'
    · subst hz
      simp [hy]
    · rw [blockDiagonal'_apply_ne _ _ _ hz, blockDiagonal'_apply_ne _ _ _ hz]
  · have hy : Λ.dst e = x := hi
    by_cases hz : e = e'
    · subst hz
      simp [hy]
    · rw [blockDiagonal'_apply_ne _ _ _ hz, blockDiagonal'_apply_ne _ _ _ hz]

/-- **The vertex operator is a singlet if and only if the antisymmetric part of its matrix is
invariant**: `θ̂_g(x) A(x) = A(x) θ̂_g(x)` if and only if
`D̂_x(g) (T - Tᵀ) D̂_x(g)ᵀ = T - Tᵀ`. Source: arXiv:1710.11013, `transver`, lines 121–128. -/
theorem commute_virtualGauge_gaussianVertexOp_iff (x : V) (g : G)
    (T : Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) :
    Commute (virtualGauge Λ Dm Dout Din x g) (gaussianVertexOp Λ x T) ↔
      vertexRep Λ Dm Dout Din x g * (T - Tᵀ) * (vertexRep Λ Dm Dout Din x g)ᵀ = T - Tᵀ := by
  have h := commute_secondQ_exp_pairingOf_iff Subtype.val_injective
    (isOneOn_gaugeMatrix Λ Dm Dout Din x g) T
  rwa [submatrix_gaugeMatrix] at h

/-! ### The bond projectors -/

/-- **The Gaussian projector of a link** `ω(e) = V(e) Ω(e) V(e)†` with
`V(e) = exp(Σ_{kl} B_{kl} c†_k c†_l)` on the virtual modes at the two ends of `e`. The operator
`V(e)†` is the adjoint for the inner product of the Fock space
(`LGT.FermionFock.fockInner_exp_pairingOf_left`). Source: arXiv:1710.11013, lines 131–134;
arXiv:1507.08837, `projdef`, lines 154–172. -/
def gaussianBondOp (e : E) (B : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) :
    Module.End ℂ (Fock (Mode n r s)) :=
  bondProjector e (IsNilpotent.exp (pairingOf (linkIncl e) (linkIncl e) B))
    (IsNilpotent.exp (pairingOfAdj (linkIncl e) (linkIncl e) B))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] in
theorem linkIncl_mem (e : E) (i : r e ⊕ s e) :
    linkIncl (n := n) (r := r) (s := s) e i ∈ linkModes e :=
  range_linkIncl (n := n) e ▸ Set.mem_range_self i

theorem gaussianBondOp_mem (e : E) (B : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) :
    gaussianBondOp (n := n) e B ∈ evenModeAlgebra (linkModes e) :=
  bondProjector_mem
    (exp_mem_evenModeAlgebra (pairingOf_mem_evenModeAlgebra (linkIncl_mem e) (linkIncl_mem e) B))
    (exp_mem_evenModeAlgebra
      (pairingOfAdj_mem_evenModeAlgebra (linkIncl_mem e) (linkIncl_mem e) B))

/-- **The bond projector is self-adjoint.** -/
theorem fockInner_gaussianBondOp_left (e : E) (B : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ)
    (u v : Fock (Mode n r s)) :
    fockInner _ (gaussianBondOp e B u) v = fockInner _ u (gaussianBondOp e B v) :=
  fockInner_bond_left _ _ _ B u v

/-- The matrix by which a group element acts on the virtual modes at the two ends of a link. -/
def linkRep (e : E) (g : G) : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ :=
  fromBlocks (Dout e g) 0 0 (Din e g)

private theorem isOneOn_linkMatrix (e : E) (g : G) :
    IsOneOn (localMatrix (n := n) (1, Pi.mulSingle e (Dout e g), Pi.mulSingle e (Din e g)))
      (Set.range (linkIncl (n := n) (r := r) (s := s) e))ᶜ := by
  rw [range_linkIncl]
  refine isOneOn_localMatrix (fun _ _ _ ↦ rfl) ?_ ?_
  all_goals
    intro e' i h
    have he : e' ≠ e := fun h' ↦ h (congrArg some h')
    simp [he]

private theorem submatrix_linkMatrix (e : E) (g : G) :
    (localMatrix (n := n) (1, Pi.mulSingle e (Dout e g), Pi.mulSingle e (Din e g))).submatrix
      (linkIncl e) (linkIncl e) = linkRep Dout Din e g := by
  ext (i | i) (j | j) <;> simp [linkIncl, localMatrix, linkRep]

/-- **The bond projector absorbs the transformation of the virtual modes of its link if and only
if** `R(g)† (B - Bᵀ) R̄(g) = B - Bᵀ`, with `R = Dout_e ⊕ Din_e`. This is the condition that the
covariance of the state in a background field uses. Source: arXiv:1710.11013, `translink`,
lines 134–140. -/
theorem gaussianBondOp_mul_linkAct_iff (e : E) (g : G) (B : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) :
    gaussianBondOp (n := n) e B * linkAct Dout Din e g = gaussianBondOp e B ↔
      (linkRep Dout Din e g)ᴴ * (B - Bᵀ) * (linkRep Dout Din e g).map star = B - Bᵀ := by
  have h := bond_mul_secondQ_iff (injective_linkIncl (n := n) e)
    (isOneOn_linkMatrix (n := n) Dout Din e g) B
  rwa [submatrix_linkMatrix, range_linkIncl] at h

/-- **`translink` for a Gaussian bond projector**: `ω(e)` commutes with the transformation of the
virtual modes of its link if and only if `R(g) (B - Bᵀ) R(g)ᵀ = B - Bᵀ` and
`R(g)† (B - Bᵀ) R̄(g) = B - Bᵀ`, with `R = Dout_e ⊕ Din_e`. Source: arXiv:1710.11013,
`translink`, lines 134–140. -/
theorem commute_linkAct_gaussianBondOp_iff (e : E) (g : G)
    (B : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) :
    Commute (linkAct (n := n) Dout Din e g) (gaussianBondOp e B) ↔
      linkRep Dout Din e g * (B - Bᵀ) * (linkRep Dout Din e g)ᵀ = B - Bᵀ ∧
        (linkRep Dout Din e g)ᴴ * (B - Bᵀ) * (linkRep Dout Din e g).map star = B - Bᵀ := by
  have h := commute_secondQ_bond_iff (injective_linkIncl (n := n) e)
    (isOneOn_linkMatrix (n := n) Dout Din e g) B
  rwa [submatrix_linkMatrix, range_linkIncl] at h

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] in
private theorem bipartite_eq_iff {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p p ℂ)
    (N : Matrix q q ℂ) (b : Matrix p q ℂ) :
    fromBlocks M 0 0 N * (fromBlocks 0 b 0 0 - (fromBlocks 0 b 0 0)ᵀ) *
        (fromBlocks M 0 0 N)ᵀ = fromBlocks 0 b 0 0 - (fromBlocks 0 b 0 0)ᵀ ↔
      M * b * Nᵀ = b := by
  have h : (fromBlocks 0 b 0 0 - (fromBlocks 0 b 0 0)ᵀ : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      fromBlocks 0 b (-bᵀ) 0 := by
    rw [fromBlocks_transpose, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  rw [h, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, true_and,
    and_true]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose] at this
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, this]

/-- **The condition on a bond matrix coupling the two ends of a link**: `ω(e)` for
`V(e) = exp(Σ_{kl} B_{kl} c†_k(x,+) c†_l(x + e, -))` absorbs the transformation of the virtual
modes if and only if `Dout_e(g)† B D̄in_e(g) = B`. Source: arXiv:1710.11013, lines 131–140. -/
theorem gaussianBondOp_fromBlocks_mul_linkAct_iff (e : E) (g : G) (B : Matrix (r e) (s e) ℂ) :
    gaussianBondOp (n := n) e (fromBlocks 0 B 0 0) * linkAct Dout Din e g =
        gaussianBondOp e (fromBlocks 0 B 0 0) ↔
      (Dout e g)ᴴ * B * (Din e g).map star = B := by
  rw [gaussianBondOp_mul_linkAct_iff, linkRep]
  have h := bipartite_eq_iff (Dout e g)ᴴ (Din e g)ᴴ B
  rwa [show (fromBlocks (Dout e g)ᴴ 0 0 (Din e g)ᴴ)ᵀ =
      (fromBlocks (Dout e g) 0 0 (Din e g)).map star from by
        ext (i | i) (j | j) <;> simp,
    show fromBlocks (Dout e g)ᴴ 0 0 (Din e g)ᴴ = (fromBlocks (Dout e g) 0 0 (Din e g))ᴴ from by
      rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]] at h

omit [Fintype E] [DecidableEq E] in
/-- The conjugate transpose of a unitary representative is the representative of the inverse. -/
theorem conjTranspose_eq_of_unitary {l : Type*} [Fintype l] [DecidableEq l]
    {D : G →* Matrix l l ℂ} (hD : ∀ g, D g ∈ unitaryGroup l ℂ) (g : G) : (D g)ᴴ = D g⁻¹ := by
  have h1 : (D g)ᴴ * D g = 1 := mem_unitaryGroup_iff'.mp (hD g)
  calc (D g)ᴴ = (D g)ᴴ * (D g * D g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = D g⁻¹ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **The condition of the source for unitary representations**: `ω(e)` absorbs the
transformations of the virtual modes of `e` by all group elements if and only if
`Dout_e(g) B Din_e(g)ᵀ = B` for all `g`. Source: arXiv:1710.11013, lines 131–140. -/
theorem forall_gaussianBondOp_mul_linkAct_iff_of_unitary (e : E)
    (hout : ∀ g, Dout e g ∈ unitaryGroup (r e) ℂ) (hin : ∀ g, Din e g ∈ unitaryGroup (s e) ℂ)
    (B : Matrix (r e) (s e) ℂ) :
    (∀ g, gaussianBondOp (n := n) e (fromBlocks 0 B 0 0) * linkAct Dout Din e g =
        gaussianBondOp e (fromBlocks 0 B 0 0)) ↔
      ∀ g, Dout e g * B * (Din e g)ᵀ = B := by
  simp only [gaussianBondOp_fromBlocks_mul_linkAct_iff,
    show ∀ g, (Din e g).map star = (Din e g)ᴴᵀ from fun _ ↦ rfl,
    conjTranspose_eq_of_unitary hout, conjTranspose_eq_of_unitary hin]
  exact ⟨fun h g ↦ by simpa using h g⁻¹, fun h g ↦ h g⁻¹⟩

/-! ### The instance -/

variable {Λ Dm Dout Din}

/-- **The Gaussian fermionic projected entangled pair state** of matrices `T x` of the modes at
the vertices and `B e` of the virtual modes of the links, with the invariance conditions of
`LGT.FermionicPEPS.commute_virtualGauge_gaussianVertexOp_iff` and
`LGT.FermionicPEPS.gaussianBondOp_mul_linkAct_iff`, which are necessary and sufficient. Source:
arXiv:1710.11013, lines 118–145. -/
def gaussian (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ)
    (B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ)
    (hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
      (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
      B e - (B e)ᵀ) :
    FermionicPEPS Λ Dm Dout Din where
  A x := gaussianVertexOp Λ x (T x)
  A_mem x := gaussianVertexOp_mem Λ x (T x)
  A_invariant x g := (commute_virtualGauge_gaussianVertexOp_iff Λ Dm Dout Din x g (T x)).mpr
    (hT x g)
  ω e := gaussianBondOp e (B e)
  ω_mem e := gaussianBondOp_mem e (B e)
  ω_mul_linkAct e g := (gaussianBondOp_mul_linkAct_iff Dout Din e g (B e)).mpr (hB e g)

variable {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
  {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
  {hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
    (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ}
  {hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
    B e - (B e)ᵀ}

/-- **The gauged Gaussian state is gauge invariant.** Source: arXiv:1710.11013, line 171 and
appendix `appc`, lines 407–416. -/
theorem gaussian_gaugedState_mem_physical [Fintype G] {m : Type*} [Fintype m] [DecidableEq m]
    (D : G →* Matrix m m ℂ) :
    (gaussian T B hT hB).gaugedState ∈ (system r s D Λ Dm).physical :=
  gaugedState_mem_physical D _

end FermionicPEPS

end LGT

end
