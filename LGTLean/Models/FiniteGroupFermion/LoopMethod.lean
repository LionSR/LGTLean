/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CompactGroupFermion.LoopMethod
import LGTLean.Models.FiniteGroupFermion.GaussProtection

/-!
# The loop method for a finite gauge group

The link variables of a finite gauge group in the group-element basis are unitary matrices of
commuting operators, `u_{ab} = Σ_g D₀(g)_{ab} |g⟩⟨g|` for any unitary representation `D₀`. The loop
method on the hypercubic torus (`LGT.GaugeSystem.exists_loopMethod_hypercubic`) therefore applies to
every finite group, abelian or not, with ancillas in `|σ|` copies of `D₀`, and its effective
Hamiltonian contains the plaquettes `Tr D₀(g_□) + h.c.`

Source: arXiv:1503.02312, lines 2415–2428, for `ℤ_N`, which needs no truncation.

## Main results

* `LGT.FiniteGroupFermion.IsFermionSystem.isUnitaryLinkMatrix` — the hypotheses of the loop method.
* `LGT.FiniteGroupFermion.plaquetteTrace_repLink` — the plaquette operator is the multiplication by
  `Tr D₀(g_□)`.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open GaugeSystem Digital

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {τ : ∀ v, AM v} {Q : ∀ e, G → AL e} {c : Type*} [Fintype c] [DecidableEq c]

/-- **The link variable in the representation `D₀`**, `u_{ab} = Σ_g D₀(g)_{ab} Q_g`, with `Q_g` the
projection of the link onto `g`. -/
def repLink (Q : ∀ e, G → AL e) (D₀ : G → Matrix c c ℂ) (e : E) : Matrix c c (AL e) :=
  Matrix.of fun a b ↦ ∑ g, D₀ g a b • Q e g

omit [DecidableEq c] [Fintype c] in
/-- As an observable, the link variable in the representation `D₀` is the multiplication by
`D₀(g_e)_{ab}`. -/
theorem linkEmb_repLink (hQ : IsLinkDiagonal S Q) (D₀ : G → Matrix c c ℂ) (e : E) (a b : c) :
    S.linkEmb e (repLink Q D₀ e a b) = diagonal fun q ↦ D₀ (q.1 e) a b := by
  rw [repLink, of_apply, map_sum]
  simp only [map_smul, hQ e]
  ext q q'
  by_cases h : q = q'
  · subst h
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

namespace IsFermionSystem

variable (hS : IsFermionSystem S τ Q)
include hS

/-- **The links of a finite gauge group in the group-element basis are unitary matrices of commuting
operators**, in every unitary representation `D₀`. -/
theorem isUnitaryLinkMatrix {D₀ : G →* Matrix c c ℂ} (hD : ∀ g, D₀ g ∈ unitaryGroup c ℂ) :
    S.IsUnitaryLinkMatrix (repLink Q D₀) (repLink Q fun g ↦ D₀ g⁻¹) := by
  have hc : ∀ e (z z' : G → ℂ), Commute (∑ g, z g • Q e g) (∑ g, z' g • Q e g) := fun e z z' ↦
    Commute.sum_left _ _ _ fun g _ ↦
      ((hS.isGroupElementBasis e).commute_sum z' g).smul_left _
  refine ⟨fun e ↦ ?_, fun e a b ↦ ?_, fun e a b a' b' ↦ hc e _ _, fun e a b a' b' ↦ hc e _ _⟩
  · refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.mul_apply, repLink, of_apply, Finset.sum_mul_sum, smul_mul_smul_comm,
      (hS.isGroupElementBasis e).complete.mul_eq, smul_ite, smul_zero, sum_ite_eq, mem_univ,
      ite_true]
    rw [sum_comm]
    simp only [← sum_smul, ← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_apply]
    split_ifs <;> simp [(hS.isGroupElementBasis e).complete.complete]
  · rw [linkEmb_repLink hS.isLinkDiagonal, linkEmb_repLink hS.isLinkDiagonal, star_eq_conjTranspose,
      diagonal_conjTranspose]
    congr 1
    ext q
    have h1 : D₀ (q.1 e)⁻¹ = (D₀ (q.1 e))ᴴ := by
      refine (left_inv_eq_right_inv (mem_unitaryGroup_iff'.mp (hD (q.1 e))) ?_).symm
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [h1, conjTranspose_apply, Pi.star_apply]

end IsFermionSystem

section Plaquette

variable {L d : ℕ} {D : G →* Matrix n n ℂ} {AL : (Fin d → ZMod L) × Fin d → Type*}
  {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] [NeZero L]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM
    (Matrix (((Fin d → ZMod L) × Fin d → G) × M) (((Fin d → ZMod L) × Fin d → G) × M) ℂ)}
  {Q : ∀ e, G → AL e}

/-- **The plaquette operator of the loop method is the multiplication by `Tr D₀(g_□)`**, with `g_□`
the holonomy of the plaquette. -/
theorem plaquetteTrace_repLink (hQ : IsLinkDiagonal S Q) {D₀ : G →* Matrix c c ℂ}
    (hD : ∀ g, D₀ g ∈ unitaryGroup c ℂ) (x : Fin d → ZMod L) (μ ν : Fin d) :
    S.plaquetteTrace (repLink Q D₀) x μ ν =
      diagonal fun q ↦ (D₀ ((hypercubicPlaquette x μ ν).holonomy q.1)).trace := by
  have h0 : ∀ g, D₀ g⁻¹ = (D₀ g)ᴴ := fun g ↦ by
    refine (left_inv_eq_right_inv (mem_unitaryGroup_iff'.mp (hD g)) ?_).symm
    rw [← map_mul, mul_inv_cancel, map_one]
  have h1 : ∀ e, S.linkMatrixObs (repLink Q D₀) e =
      Matrix.of fun a b ↦ diagonal fun q ↦ D₀ (q.1 e) a b := fun e ↦
    Matrix.ext fun a b ↦ linkEmb_repLink hQ D₀ e a b
  have h2 : ∀ e, (S.linkMatrixObs (repLink Q D₀) e)ᴴ =
      Matrix.of fun a b ↦ diagonal fun q ↦ D₀ (q.1 e)⁻¹ a b := fun e ↦ by
    rw [h1]
    refine Matrix.ext fun a b ↦ ?_
    rw [conjTranspose_apply, of_apply, of_apply, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    ext q
    rw [h0, conjTranspose_apply, Pi.star_apply]
  have h3 : ∀ F F' : ((Fin d → ZMod L) × Fin d → G) × M → Matrix c c ℂ,
      (Matrix.of fun a b ↦ diagonal fun q ↦ F q a b) *
        (Matrix.of fun a b ↦ diagonal fun q ↦ F' q a b) =
          Matrix.of fun a b ↦ diagonal fun q ↦ (F q * F' q) a b := fun F F' ↦ by
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.mul_apply, of_apply, diagonal_mul_diagonal]
    ext q q'
    by_cases h : q = q'
    · subst h
      simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, h]
  rw [plaquetteTrace, h1, h1, h2, h2, h3, h3, h3]
  simp only [holonomy_hypercubicPlaquette, map_mul]
  ext q q'
  by_cases h : q = q'
  · subst h
    simp [trace, Matrix.sum_apply]
  · simp [trace, Matrix.sum_apply, h]

end Plaquette

end FiniteGroupFermion

end LGT
