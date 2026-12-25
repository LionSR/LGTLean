/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.Gaussian
import LGTLean.States.PEPS.Fermionic.Staggered

/-!
# Gaussian fermionic projected entangled pair states with the staggering of the sources

In the papers on gauged Gaussian fermionic projected entangled pair states the physical modes
transform under `D` at an even vertex and under its contragredient `D^∨` at an odd one, and the
virtual modes under `R` or `R^∨` as in `LGT.FermionicPEPS.Staggered`. The *same* fiducial operator
`A = exp(Σ_{ij} T_{ij} a†_i a†_j)` is put on both sublattices, although the two Gauss laws at a
vertex are different, and the bonds are asked to be invariant under `R` only, although a link that
starts at an even vertex carries `R^∨` at both ends.

This file proves that both are consistent when the matrices `(D(g), R(g))` are closed under
transposition, `D(h) = D(g)ᵀ` and `R(h) = R(g)ᵀ` for some `h`. This holds for the defining
representations of `U(N)`, `SU(N)` and for diagonal matrices, hence for the groups `U(1)`, `ℤ_N`
and `SU(2)` of the sources. The state is then an instance `LGT.FermionicPEPS.staggeredGaussian` of
the general state `LGT.FermionicPEPS.Staggered`, on any finite bipartite graph, so that its gauged
state satisfies the Gauss law at every vertex
(`LGT.FermionicPEPS.staggeredGaussian_gaugedState_mem_physical` for a finite group;
`LGT.FermionicPEPS.gaugedStateL2_mem_physical` for a compact one). The matrices `T x` may depend on
the vertex.

Without closure under transposition the condition on the bonds is not sufficient
(`LGT.FermionicPEPS.exists_bond_right_invariant_not_left`).

Sources: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 283–291,
330–410 and 886–974; Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 113–182; Emonts, Bañuls,
Cirac and Zohar, arXiv:2008.00882, `main.tex`, lines 303–432.

## Main definitions

* `LGT.FermionicPEPS.staggeredGaussian` — the Gaussian state with staggered representations.

## Main results

* `LGT.FermionicPEPS.vertexRep_stagger_of_even`,
  `LGT.FermionicPEPS.exists_vertexRep_stagger_of_odd` — the Gauss laws of the two sublattices.
-/

open Matrix

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {d : Type*} [Fintype d] [DecidableEq d] {l : E → Type*} [∀ e, Fintype (l e)]
  [∀ e, DecidableEq (l e)] {G : Type*} [Group G] {Λ : Lattice V E} {even : V → Prop}
  [DecidablePred even] {D : G →* Matrix d d ℂ} {R : ∀ e, G →* Matrix (l e) (l e) ℂ}

/-- The matrix of a group element on the modes at a vertex depends only on the representations at
that vertex. -/
theorem vertexRep_congr {n : V → Type*} {r s : E → Type*} [∀ x, Fintype (n x)]
    [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
    [∀ e, DecidableEq (s e)] {Dm Dm' : ∀ x, G →* Matrix (n x) (n x) ℂ}
    {Dout Dout' : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din Din' : ∀ e, G →* Matrix (s e) (s e) ℂ}
    {x : V} {g g' : G} (hm : Dm x g = Dm' x g')
    (hout : ∀ e, Λ.src e = x → Dout e g = Dout' e g')
    (hin : ∀ e, Λ.dst e = x → Din e g = Din' e g') :
    vertexRep Λ Dm Dout Din x g = vertexRep Λ Dm' Dout' Din' x g' := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with ⟨y, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ <;> rcases j with ⟨z, j⟩ | ⟨e', j⟩ | ⟨e', j⟩ <;>
    simp only [submatrix_apply, vertexRep, localMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply]
  · have hy : y = x := hi
    subst hy
    by_cases hz : y = z
    · subst hz
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, hm]
    · rw [blockDiagonal'_apply_ne _ _ _ hz, blockDiagonal'_apply_ne _ _ _ hz]
  · by_cases hz : e = e'
    · subst hz
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, hout e hi]
    · rw [blockDiagonal'_apply_ne _ _ _ hz, blockDiagonal'_apply_ne _ _ _ hz]
  · by_cases hz : e = e'
    · subst hz
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, hin e hi]
    · rw [blockDiagonal'_apply_ne _ _ _ hz, blockDiagonal'_apply_ne _ _ _ hz]

/-- **The Gauss law at an even vertex**: `D` on the physical modes, `R^∨` on the outgoing and `R`
on the incoming virtual modes. Source: arXiv:1710.11013, lines 117–120. -/
theorem vertexRep_stagger_of_even {x : V} (hx : even x) (g : G) :
    vertexRep Λ (fun x ↦ stagger (even x) D) (fun e ↦ stagger (¬even (Λ.src e)) (R e))
        (fun e ↦ stagger (even (Λ.dst e)) (R e)) x g =
      vertexRep Λ (fun _ ↦ D) (fun e ↦ dualHom (R e)) R x g :=
  vertexRep_congr (by rw [stagger_of_pos hx])
    (fun e he ↦ by rw [stagger_of_neg (not_not.mpr (he ▸ hx))])
    fun e he ↦ by rw [stagger_of_pos (he ▸ hx)]

/-- **The Gauss law at an odd vertex is that of an even one for another group element**, when the
matrices of the group are closed under transposition. Source: arXiv:1607.08115, Statement 1,
lines 333–361. -/
theorem exists_vertexRep_stagger_of_odd
    (hcl : ∀ g, ∃ h, D h = (D g)ᵀ ∧ ∀ e, R e h = (R e g)ᵀ) {x : V} (hx : ¬even x) (g : G) :
    ∃ h, vertexRep Λ (fun x ↦ stagger (even x) D) (fun e ↦ stagger (¬even (Λ.src e)) (R e))
        (fun e ↦ stagger (even (Λ.dst e)) (R e)) x g =
      vertexRep Λ (fun _ ↦ D) (fun e ↦ dualHom (R e)) R x h := by
  obtain ⟨h, hD, hR⟩ := hcl g⁻¹
  refine ⟨h, vertexRep_congr ?_ (fun e he ↦ ?_) fun e he ↦ ?_⟩
  · rw [stagger_of_neg hx, hD]
    rfl
  · rw [stagger_of_pos (he ▸ hx)]
    have h1 : (R e h)ᵀ * (R e h⁻¹)ᵀ = 1 := by
      rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]
    have h2 : R e g * (R e h)ᵀ = 1 := by
      rw [hR, transpose_transpose, ← map_mul, mul_inv_cancel, map_one]
    change R e g = (R e h⁻¹)ᵀ
    rw [← Matrix.mul_one (R e g), ← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · rw [stagger_of_neg (he ▸ hx), hR]
    rfl

/-- **The Gaussian state with the staggering of the sources**, on a finite bipartite graph. The
hypotheses are those of the sources: the fiducial operator of *every* vertex satisfies the Gauss
law of an even vertex, and the bonds are invariant under `R` at both ends. Closure of the matrices
of the group under transposition gives the Gauss law of the odd vertices and the invariance of the
bonds under `R^∨`. Source: arXiv:1607.08115, Statements 1 and 2, lines 333–393;
arXiv:1710.11013, `transver` and `translink`, lines 113–140. -/
def staggeredGaussian (hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e))
    (hcl : ∀ g, ∃ h, D h = (D g)ᵀ ∧ ∀ e, R e h = (R e g)ᵀ)
    (hR : ∀ e g, R e g ∈ unitaryGroup (l e) ℂ)
    (T : ∀ x, Matrix (VertexMode (fun _ ↦ d) l l Λ x) (VertexMode (fun _ ↦ d) l l Λ x) ℂ)
    (B : ∀ e, Matrix (l e ⊕ l e) (l e ⊕ l e) ℂ)
    (hT : ∀ x g, vertexRep Λ (fun _ ↦ D) (fun e ↦ dualHom (R e)) R x g * (T x - (T x)ᵀ) *
      (vertexRep Λ (fun _ ↦ D) (fun e ↦ dualHom (R e)) R x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, fromBlocks (R e g) 0 0 (R e g) * (B e - (B e)ᵀ) *
      (fromBlocks (R e g) 0 0 (R e g))ᵀ = B e - (B e)ᵀ) :
    Staggered Λ even D R :=
  gaussian T B
    (fun x g ↦ by
      by_cases hx : even x
      · rw [vertexRep_stagger_of_even hx]
        exact hT x g
      · obtain ⟨h, hh⟩ := exists_vertexRep_stagger_of_odd hcl hx g
        rw [hh]
        exact hT x h)
    (fun e g ↦ by
      have key : ∀ g, ∃ h, (linkRep (fun e ↦ stagger (¬even (Λ.src e)) (R e))
          (fun e ↦ stagger (even (Λ.dst e)) (R e)) e g)ᴴ = fromBlocks (R e h) 0 0 (R e h) := by
        intro g
        have hs : ∀ g, (R e g)ᴴ = R e g⁻¹ := fun g ↦ by
          have h1 : (R e g)ᴴ * R e g = 1 := mem_unitaryGroup_iff'.mp (hR e g)
          rw [← Matrix.mul_one (R e g)ᴴ, ← map_one (R e), ← mul_inv_cancel g, map_mul,
            ← Matrix.mul_assoc, h1, Matrix.one_mul]
        obtain ⟨h, -, hh⟩ := hcl g
        rw [linkRep, stagger_dst hbip, fromBlocks_conjTranspose, conjTranspose_zero]
        by_cases hx : even (Λ.src e)
        · refine ⟨h, ?_⟩
          rw [stagger_of_neg (not_not.mpr hx), hh]
          have h2 : (dualHom (R e) g)ᴴ = (R e g)ᵀ := by
            change ((R e g⁻¹)ᵀ)ᴴ = _
            rw [← hs]
            ext i j
            simp
          rw [h2]
        · exact ⟨g⁻¹, by rw [stagger_of_pos hx, hs]⟩
      obtain ⟨h, hh⟩ := key g
      have h3 : (linkRep (fun e ↦ stagger (¬even (Λ.src e)) (R e))
          (fun e ↦ stagger (even (Λ.dst e)) (R e)) e g).map star =
          (fromBlocks (R e h) 0 0 (R e h))ᵀ := by
        rw [← hh]
        rfl
      rw [h3, hh]
      exact hB e h)

variable {hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)}
  {hcl : ∀ g, ∃ h, D h = (D g)ᵀ ∧ ∀ e, R e h = (R e g)ᵀ}
  {hR : ∀ e g, R e g ∈ unitaryGroup (l e) ℂ}
  {T : ∀ x, Matrix (VertexMode (fun _ ↦ d) l l Λ x) (VertexMode (fun _ ↦ d) l l Λ x) ℂ}
  {B : ∀ e, Matrix (l e ⊕ l e) (l e ⊕ l e) ℂ}
  {hT : ∀ x g, vertexRep Λ (fun _ ↦ D) (fun e ↦ dualHom (R e)) R x g * (T x - (T x)ᵀ) *
    (vertexRep Λ (fun _ ↦ D) (fun e ↦ dualHom (R e)) R x g)ᵀ = T x - (T x)ᵀ}
  {hB : ∀ e g, fromBlocks (R e g) 0 0 (R e g) * (B e - (B e)ᵀ) *
    (fromBlocks (R e g) 0 0 (R e g))ᵀ = B e - (B e)ᵀ}

/-- **The Gauss law of the staggered Gaussian state on the lattice**, for a finite gauge group: the
gauged state is invariant under the gauge transformations of the links and of the staggered matter
at every vertex. Source: arXiv:1607.08115, lines 940–974; arXiv:1710.11013, lines 407–416. -/
theorem staggeredGaussian_gaugedState_mem_physical [Fintype G] {m : Type*} [Fintype m]
    [DecidableEq m] (D' : G →* Matrix m m ℂ) :
    (staggeredGaussian hbip hcl hR T B hT hB).gaugedState ∈
      (system l l D' Λ fun x ↦ stagger (even x) D).physical :=
  gaugedState_mem_physical D' _

end FermionicPEPS

end LGT

end
