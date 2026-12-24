/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.GaussianProbability
import Mathlib.Analysis.Complex.Circle

/-!
# Gaussian fermionic states with diagonal representations

If a group element multiplies every mode by a phase, as for an abelian group or for the `U(1)`
charges of the modes, the invariance conditions on the matrices of a Gaussian fermionic projected
entangled pair state (`LGT.FermionicPEPS.gaussian`) are selection rules: a vertex and a link create
only neutral pairs (`LGT.FermionicPEPS.vertexRep_diagonalRep_iff`,
`LGT.FermionicPEPS.linkRep_diagonalRep_iff`). The lattice is an arbitrary finite graph, the group
is arbitrary, and the phases of the modes are arbitrary characters.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, Statement `th:gauss`
(lines 301–337) and `prjinv` (lines 356–361), there for the charges `±1` of `U(1)`.

## Main definitions

* `LGT.FermionicPEPS.diagonalRep` — the representation by phases on a set of modes.
* `LGT.FermionicPEPS.modeChar` — the character of a mode.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

variable {G : Type*} [Group G]

/-- The representation multiplying the mode `i` by the phase `χ i g`. -/
def diagonalRep {l : Type*} [Fintype l] [DecidableEq l] (χ : l → G →* Circle) :
    G →* Matrix l l ℂ where
  toFun g := diagonal fun i ↦ (χ i g : ℂ)
  map_one' := by simp
  map_mul' g h := by simp

theorem diagonalRep_apply {l : Type*} [Fintype l] [DecidableEq l] (χ : l → G →* Circle) (g : G) :
    diagonalRep χ g = diagonal fun i ↦ (χ i g : ℂ) :=
  rfl

theorem diagonalRep_mem_unitaryGroup {l : Type*} [Fintype l] [DecidableEq l]
    (χ : l → G →* Circle) (g : G) : diagonalRep χ g ∈ unitaryGroup l ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonalRep_apply, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simp [Complex.mul_conj]

/-- A matrix is invariant under a diagonal congruence if and only if its nonzero entries are at
the pairs with product of weights one. -/
private theorem diagonal_congr_iff {l : Type*} [Fintype l] [DecidableEq l] (w : l → ℂ)
    (A : Matrix l l ℂ) :
    diagonal w * A * diagonal w = A ↔ ∀ i j, A i j ≠ 0 → w i * w j = 1 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [mul_diagonal, diagonal_mul]
  refine ⟨fun h h0 ↦ mul_right_cancel₀ h0 ?_, fun h ↦ ?_⟩
  · rw [one_mul]
    linear_combination h
  · by_cases h0 : A i j = 0
    · simp [h0]
    · linear_combination A i j * h h0

variable {V E : Type*} {n : V → Type*} {r s : E → Type*}

/-- The character of a mode. -/
def modeChar (p : ∀ x, n x → G →* Circle) (q : ∀ e, r e → G →* Circle)
    (q' : ∀ e, s e → G →* Circle) : Mode n r s → G →* Circle
  | .inl i => p i.1 i.2
  | .inr (.inl i) => q i.1 i.2
  | .inr (.inr i) => q' i.1 i.2

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]
  {p : ∀ x, n x → G →* Circle} {q : ∀ e, r e → G →* Circle} {q' : ∀ e, s e → G →* Circle}

/-- **A vertex creates only neutral pairs**: the matrix of a vertex is invariant under a group
element if and only if it pairs only modes with opposite phases. Source: arXiv:1507.08837,
Statement `th:gauss`, lines 301–337. -/
theorem vertexRep_diagonalRep_iff {Λ : Lattice V E} (x : V) (g : G)
    (A : Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) :
    vertexRep Λ (fun x ↦ diagonalRep (p x)) (fun e ↦ diagonalRep (q e))
        (fun e ↦ diagonalRep (q' e)) x g * A *
      (vertexRep Λ (fun x ↦ diagonalRep (p x)) (fun e ↦ diagonalRep (q e))
        (fun e ↦ diagonalRep (q' e)) x g)ᵀ = A ↔
      ∀ i j, A i j ≠ 0 → modeChar p q q' i.val g * modeChar p q q' j.val g = 1 := by
  have h : vertexRep Λ (fun x ↦ diagonalRep (p x)) (fun e ↦ diagonalRep (q e))
      (fun e ↦ diagonalRep (q' e)) x g =
        diagonal fun i ↦ (modeChar p q q' i.val g : ℂ) := by
    have h' : localMatrix (n := n) (r := r) (s := s) (fun x ↦ diagonalRep (p x) g,
        fun e ↦ diagonalRep (q e) g, fun e ↦ diagonalRep (q' e) g) =
          diagonal fun i ↦ (modeChar p q q' i g : ℂ) := by
      simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, diagonalRep_apply,
        blockDiagonal'_diagonal, fromBlocks_diagonal]
      congr 1
      funext i
      rcases i with i | i | i <;> rfl
    rw [vertexRep, h', submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  rw [h, diagonal_transpose, diagonal_congr_iff]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ by
    rw [← Circle.coe_mul, Circle.coe_eq_one]

omit [Fintype E] [DecidableEq E] in
/-- **A link creates only neutral pairs**: the matrix of a link is invariant under a group element
if and only if it pairs only modes with opposite phases. Source: arXiv:1507.08837, `prjinv`,
lines 356–361. -/
theorem linkRep_diagonalRep_iff (e : E) (g : G) (A : Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ) :
    (linkRep (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) e g)ᴴ * A *
        (linkRep (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) e g).map star = A ↔
      ∀ i j, A i j ≠ 0 → Sum.elim (q e) (q' e) i g * Sum.elim (q e) (q' e) j g = 1 := by
  have h : linkRep (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) e g =
      diagonal fun i ↦ (Sum.elim (q e) (q' e) i g : ℂ) := by
    simp only [linkRep, diagonalRep_apply, fromBlocks_diagonal]
    congr 1
    funext i
    rcases i with i | i <;> rfl
  rw [h, diagonal_conjTranspose, diagonal_map (star_zero ℂ)]
  refine (diagonal_congr_iff _ A).trans (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  change star (_ : ℂ) * star (_ : ℂ) = 1 ↔ _
  rw [← star_mul', star_eq_iff_star_eq, star_one, eq_comm, ← Circle.coe_mul, Circle.coe_eq_one]

end FermionicPEPS

end LGT

end
