/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.PiKroneckerRepresentation
import LGTLean.States.PEPS.Fermionic.Defs
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The staggered representations of a gauged fermionic projected entangled pair state

Zohar and Cirac use a staggered picture on a bipartite lattice, with two transformations of the
creation operators of a representation `D`,

`θ_g ψ†_m θ_g† = Σ_{m'} ψ†_{m'} D_{m'm}(g)` and `θ̃_g ψ†_m θ̃_g† = Σ_{m'} D_{mm'}(g) ψ†_{m'}`.

In terms of `Λ(M)` these are `θ_g = Λ(D(g))` and `θ̃_g = Λ(D(g)ᵀ) = Λ(D^∨(g⁻¹))`. The symmetries
of the source are then those of `LGT.FermionicPEPS` for the following representations of
`k = g⁻¹`:

| modes | even vertex | odd vertex |
|-------|-------------|------------|
| physical | `D` | `D^∨` |
| outgoing virtual | `R^∨` | `R` |
| incoming virtual | `R` | `R^∨` |

On a bipartite lattice the two ends of a link carry the same representation, `R^∨` for a link that
starts at an even vertex and `R` for one that starts at an odd vertex
(`LGT.FermionicPEPS.stagger_dst`), so `ω` must satisfy `translink` with `θ̃` on the links of the
first kind and with `θ` on those of the second.

**Local fix (left and right symmetry of a bond):** the source asks for `translink` with `θ` only,
which for `V = exp(B_{kl} c†_k c†_l)` is `D(g) B D(g)ᵀ = B`, and says that it "will automatically
hold for left transformations as well", which is `D(g)ᵀ B D(g) = B`. This is so for the matrices
of `SU(2)` in the standard basis, but not for every unitary representation of a finite group
(`LGT.FermionicPEPS.exists_bond_right_invariant_not_left`). The structure `LGT.FermionicPEPS`
therefore asks on every link for the condition that is used there, and at every vertex for the
invariance of `A(x)` under the transformation of that vertex (compare lines 122–127). See
`docs/paper-gaps/zc17_translink_left_right.tex`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 77–84, 113–140 and 391–399.

## Main definitions

* `LGT.FermionicPEPS.stagger` — `D` or `D^∨`.
* `LGT.FermionicPEPS.Staggered` — the fermionic projected entangled pair states with the
  staggered representations.

## Main results

* `LGT.FermionicPEPS.matterAct_mul_cdag` — the transformation of the physical creation operators.
* `LGT.FermionicPEPS.matterAct_inv_backgroundState` — the covariance in the form of the source.
* `LGT.FermionicPEPS.exists_bond_right_invariant_not_left`.
-/

open Matrix

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

/-! ### The staggered representations -/

section Stagger

variable {G : Type*} [Group G] {l : Type*} [Fintype l] [DecidableEq l]

/-- The representation `D` if `p` holds, and its contragredient `D^∨(g) = D(g⁻¹)ᵀ` otherwise. -/
def stagger (p : Prop) [Decidable p] (D : G →* Matrix l l ℂ) : G →* Matrix l l ℂ :=
  if p then D else dualHom D

theorem stagger_of_pos {p : Prop} [Decidable p] (h : p) (D : G →* Matrix l l ℂ) :
    stagger p D = D :=
  ite_eq_left h

theorem stagger_of_neg {p : Prop} [Decidable p] (h : ¬p) (D : G →* Matrix l l ℂ) :
    stagger p D = dualHom D :=
  ite_eq_right h

/-- On a bipartite lattice the virtual modes at the two ends of a link carry the same
representation. -/
theorem stagger_dst {V E : Type*} {Λ : Lattice V E} {even : V → Prop} [DecidablePred even]
    (h : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)) (e : E) (D : G →* Matrix l l ℂ) :
    stagger (even (Λ.dst e)) D = stagger (¬even (Λ.src e)) D := by
  by_cases h' : even (Λ.src e)
  · rw [stagger_of_neg (fun h'' ↦ (h e).mp h'' h'), stagger_of_neg (not_not.mpr h')]
  · rw [stagger_of_pos ((h e).mpr h'), stagger_of_pos h']

end Stagger

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]

/-- **The transformation of the physical creation operators**:
`θ_k ψ†_a(x) = Σ_b ψ†_b(x) D_x(k(x))_{ba} θ_k`. For `D_x = D` and `k = g` this is the source's
`θ_g`, and for `D_x = D^∨` and `k = g⁻¹` its `θ̃_g`. Source: arXiv:1710.11013, lines 77–79. -/
theorem matterAct_mul_cdag (Dm : ∀ x, G →* Matrix (n x) (n x) ℂ) (k : V → G) (x : V) (a : n x) :
    matterAct (r := r) (s := s) Dm k * cdag (Sum.inl ⟨x, a⟩) =
      (∑ b, Dm x (k x) b a • cdag (Sum.inl ⟨x, b⟩)) * matterAct Dm k := by
  rw [matterAct_apply, modeAct_apply, secondQ_mul_cdag]
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp [localMatrix]
  · intro y _ hy
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [localMatrix, blockDiagonal'_apply_ne _ _ _ hy]
  · simp

/-- **The fermionic projected entangled pair states with the staggered representations** of the
source, on a lattice with a set of even vertices: physical modes in the representation `D`, and
virtual modes of the link `e` in a representation `R e`, which may be reducible and contain
several copies of an irreducible one. Source: arXiv:1710.11013, lines 80–84 and 113–140. -/
abbrev Staggered {d : Type*} [Fintype d] [DecidableEq d] {l : E → Type*} [∀ e, Fintype (l e)]
    [∀ e, DecidableEq (l e)] (Λ : Lattice V E) (even : V → Prop) [DecidablePred even]
    (D : G →* Matrix d d ℂ) (R : ∀ e, G →* Matrix (l e) (l e) ℂ) : Type _ :=
  FermionicPEPS Λ (fun x ↦ stagger (even x) D) (fun e ↦ stagger (¬even (Λ.src e)) (R e))
    fun e ↦ stagger (even (Λ.dst e)) (R e)

/-- **The covariance in the form of the source**: `∏_x θ̌†_{h(x)}(x) |ψ(𝒢)⟩ = |ψ(𝒢')⟩` with
`𝒢'(e) = h(src e)⁻¹ 𝒢(e) h(dst e)`. Source: arXiv:1710.11013, lines 391–399. -/
theorem matterAct_inv_backgroundState {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
    {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
    (T : FermionicPEPS Λ Dm Dout Din) (h : V → G) (g : E → G) :
    matterAct Dm h⁻¹ (T.backgroundState g) =
      T.backgroundState fun e ↦ (h (Λ.src e))⁻¹ * g e * h (Λ.dst e) := by
  rw [matterAct_backgroundState]
  congr 1
  funext e
  simp [GroupElement.gaugeAct]

/-! ### Left and right invariance of a bond matrix -/

/-- The unitary matrices `g` with `g B gᵀ = B`. -/
private def bondStabilizer {l : Type*} [Fintype l] [DecidableEq l] (B : Matrix l l ℂ) :
    Subgroup (unitaryGroup l ℂ) where
  carrier := {g | g.val * B * g.valᵀ = B}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change a.val * b.val * B * (a.val * b.val)ᵀ = B
    rw [transpose_mul]
    calc a.val * b.val * B * (b.valᵀ * a.valᵀ) = a.val * (b.val * B * b.valᵀ) * a.valᵀ := by
          simp only [Matrix.mul_assoc]
      _ = B := by rw [show b.val * B * b.valᵀ = B from hb]; exact ha
  inv_mem' {a} ha := by
    have h1 : (a⁻¹).val * a.val = 1 := congrArg Subtype.val (inv_mul_cancel a)
    change (a⁻¹).val * B * (a⁻¹).valᵀ = B
    calc (a⁻¹).val * B * (a⁻¹).valᵀ = (a⁻¹).val * (a.val * B * a.valᵀ) * (a⁻¹).valᵀ := by
          rw [show a.val * B * a.valᵀ = B from ha]
      _ = ((a⁻¹).val * a.val) * B * ((a⁻¹).val * a.val)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- A bond matrix invariant under `U` is invariant under the cyclic group generated by `U`. -/
theorem mul_mul_transpose_eq_of_mem_zpowers {l : Type*} [Fintype l] [DecidableEq l]
    {B : Matrix l l ℂ} {U : unitaryGroup l ℂ} (h : U.val * B * U.valᵀ = B) :
    ∀ g ∈ Subgroup.zpowers U, g.val * B * g.valᵀ = B :=
  (Subgroup.zpowers_le (H := bondStabilizer B)).mpr h

/-- **A bond matrix invariant under right transformations need not be invariant under left
ones.** There are a unitary `U` with `U⁴ = 1` and a matrix `B` with `g B gᵀ = B` for all `g` in
the cyclic group generated by `U`, but `Uᵀ B U ≠ B`. Here `U = i H` with
`H = (3 σ_x + 4 σ_y) / 5`. This refutes the remark of arXiv:1710.11013, line 140, for a general
representation. -/
theorem exists_bond_right_invariant_not_left :
    ∃ (U : unitaryGroup (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ), U ^ 4 = 1 ∧
      (∀ g ∈ Subgroup.zpowers U, (g : Matrix (Fin 2) (Fin 2) ℂ) * B * (g : Matrix _ _ ℂ)ᵀ = B) ∧
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * B * U ≠ B := by
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    !![0, (4 + 3 * Complex.I) / 5; (-4 + 3 * Complex.I) / 5, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![3 - 4 * Complex.I, 0; 0, -(3 + 4 * Complex.I)]
  have hI := Complex.I_sq
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, Complex.conj_ofNat] <;>
      linear_combination (-9 / 25) * hI
  have hB : U * B * Uᵀ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, B, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(3 + 4 * Complex.I) * 9 / 25 - 96 / 25) * hI
    · linear_combination ((3 - 4 * Complex.I) * 9 / 25 + 96 / 25) * hI
  have hne : Uᵀ * B * U ≠ B := fun h ↦ by
    have h01 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [U, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨⟨U, hU⟩, B, ?_, mul_mul_transpose_eq_of_mem_zpowers hB, hne⟩
  have h2 : U * U = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination (9 / 25) * hI
  refine Subtype.ext ?_
  change U ^ 4 = 1
  rw [show U ^ 4 = (U * U) * (U * U) by noncomm_ring, h2]
  simp

end FermionicPEPS

end LGT

end
