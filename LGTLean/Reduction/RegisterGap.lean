/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterMatrixGap
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.ShiftRegister

/-!
# The gap at strong coupling on a finite register

Let every site `e` of a finite set carry a variable `l_e` with values in a finite subset `R ∋ 0` of
a commutative group `G`: all of `G = ℤ_N`, or the fluxes `|l| ≤ Λ` of a truncated `U(1)` theory. The
Hamiltonian

`H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})`,

where `T_w` translates `l` by `w` if this does not leave the register and is zero otherwise, is a
sum of Hermitian terms on single sites and on the supports of the `w_k`
(`LGT.FluxTail.registerInteraction`), of norm at most `max_R |φ|` and `2 c`. Let `φ(0) = 0` and
`φ ≥ Δ` elsewhere, let every `w_k` act on at most `k₀` sites and every site belong to at most `n` of
them. If `4 (k₀ + 2) e n c < Δ`, then

* `H` has a unique ground state among all states, with a gap of at least `Δ - 4 e n c`, whatever the
  number of sites and the register;
* the ground state does not vanish at `l = 0`, so that it belongs to the sector of `l = 0` of every
  quantity that the translations `w_k` conserve, such as the static charges of Gauss' law.

(`LGT.FluxTail.exists_isGapped_registerInteraction`.) This is the matrix form of the theorems of
`LGTLean/Reduction/StrongCouplingGap.lean`, for the use with statements on finite systems. The
first step is a statement on every weakly coupled system
(`LGT.ClusterAlgebra.IsClusterSystem.exists_isGapped`, `LGTLean/Reduction/ClusterMatrixGap.lean`).
The bounds are the library's own.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FluxTail

open ClusterAlgebra

variable {E G K H : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  [AddCommGroup H] {R : Finset G}

/-! ### The Hamiltonian as a sum of local terms -/

variable (R) in
/-- **The Hamiltonian `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` on a register** as a sum of local
terms: the shifts have the constant coefficient `-c`. -/
def registerInteraction (φ : G → ℝ) (c : ℝ) (w : K → E → G) :
    Interaction (fun _ : E ↦ R)
      (Sum.elim (fun e ↦ {e}) fun k ↦ univ.filter fun e ↦ w k e ≠ 0 : E ⊕ K → Finset E) :=
  shiftInteraction R (fun _ ↦ φ) (a := fun _ _ ↦ ((-c : ℝ) : ℂ)) (w := w) (fun _ _ _ _ ↦ rfl)
    fun _ e he ↦ mem_filter.2 ⟨mem_univ e, he⟩

omit [Fintype K] in
theorem isHermitian_registerInteraction (φ : G → ℝ) (c : ℝ) (w : K → E → G) (j : E ⊕ K) :
    ((registerInteraction R φ c w).term j).IsHermitian :=
  isHermitian_shiftInteraction _ _ j

omit [Fintype K] in
/-- The terms have norm at most `J` if `|φ| ≤ J` on the register and `2 c ≤ J`. -/
theorem norm_registerInteraction_le {φ : G → ℝ} {c J : ℝ} (hc : 0 ≤ c) (hφ : ∀ b ∈ R, |φ b| ≤ J)
    (hcJ : 2 * c ≤ J) (w : K → E → G) (j : E ⊕ K) :
    ‖(registerInteraction R φ c w).term j‖ ≤ J :=
  norm_shiftInteraction_le _ _ (by linarith) (fun _ ↦ hφ) hc (fun _ _ ↦ by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hc]) hcJ j

/-- **The Hamiltonian on a register is the matrix of the Hamiltonian on all configurations** between
the configurations of the register. -/
theorem IsFluxSystem.boxMatrix_eq {𝓗 : HopData (E → G) K} {φ : G → ℝ} {c : ℝ} {w : K → E → G}
    (h : IsFluxSystem 𝓗 φ c w) :
    boxMatrix ⟨lift, lift_injective⟩ 𝓗.diag (hoppingPart 𝓗) =
      (registerInteraction R φ c w).hamiltonian := by
  ext l l'
  rw [boxMatrix_hoppingPart_apply, registerInteraction, hamiltonian_shiftInteraction,
    Matrix.add_apply, diagonal_apply, Matrix.sum_apply]
  refine congrArg₂ _ (if_congr Iff.rfl ?_ rfl) (sum_congr rfl fun k _ ↦ ?_)
  · exact congrArg _ (h.diag _)
  · rw [hopMatrix_apply]
    simp only [h.perm, h.coeff]
    exact congrArg₂ _ (if_congr eq_comm rfl rfl) (if_congr eq_comm rfl rfl)

/-- The Hamiltonian connects only configurations with the same conserved quantity. -/
theorem eq_of_hamiltonian_registerInteraction_ne_zero {φ : G → ℝ} {c : ℝ} {w : K → E → G}
    (D : (E → G) →+ H) (hD : ∀ k, D (w k) = 0) {l l' : E → R}
    (h : (registerInteraction R φ c w).hamiltonian l l' ≠ 0) : D (lift l) = D (lift l') :=
  eq_of_hamiltonian_shiftInteraction_ne_zero _ _ (σ := D)
    (fun k x _ ↦ by rw [map_add, hD, add_zero]) h

/-- **The gap at strong coupling on a finite register.** Let `φ(0) = 0` and `φ ≥ Δ > 0` elsewhere,
let every translation act on at most `k₀` sites and every site belong to at most `n` of them, and
let `4 (k₀ + 2) e n c < Δ`. Then `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` has a unique ground state
among all states of the register, with a gap of at least `Δ - 4 e n c`, and the ground state does
not vanish at `l = 0`. -/
theorem exists_isGapped_registerInteraction [Fact ((0 : G) ∈ R)] {φ : G → ℝ} {c Δ : ℝ}
    {w : K → E → G} {n k₀ : ℕ} (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    0 < Δ - 4 * Real.exp 1 * n * c ∧ ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (E → R)),
      ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧
        IsGapped (registerInteraction R φ c w).hamiltonian E₀ (Δ - 4 * Real.exp 1 * n * c) ∧
          groundSpace (registerInteraction R φ c w).hamiltonian E₀ = Submodule.span ℂ {Ω} := by
  have hsys := isClusterSystem_register (R := R) (D := (0 : (E → G) →+ ℤ)) hc hφ0 hφ hΔ hk₀ hk hn
    hsmall fun _ ↦ rfl
  have h0 : (fun l : E → R ↦ (0 : (E → G) →+ ℤ) (lift l) = 0) = fun _ ↦ True :=
    funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  rw [h0] at hsys
  have hx : 0 ≤ Real.exp 1 * n * c := by positivity
  have hm0 : 0 < Δ - 4 * Real.exp 1 * n * c := by
    have h1 : 4 * (k₀ + 2) * Real.exp 1 * n * c =
      4 * Real.exp 1 * n * c + (4 * k₀ + 4) * (Real.exp 1 * n * c) := by ring
    have h2 : 0 ≤ (4 * (k₀ : ℝ) + 4) * (Real.exp 1 * n * c) := by positivity
    linarith
  refine ⟨hm0, hsys.exists_isGapped (isSelfAdjoint_sum _ fun j _ ↦
    isHermitian_registerInteraction φ c w j) (fun f ↦ ?_) hm0 fun l hl ↦ ?_⟩
  · exact (hamiltonian_shiftInteraction_mulVec _ _ f).trans
      (congrArg _ (sum_congr rfl fun k _ ↦ LinearMap.congr_fun (hopTerm_const (-c) (w k)) f))
  · have h1 : (1 : ℝ) ≤ size l := by
      obtain ⟨e, he⟩ := Function.ne_iff.1 hl
      exact Nat.one_le_cast.2 (card_pos.2 ⟨e, mem_excited.2 he⟩)
    have h2 := hsys.mul_size_le l trivial
    nlinarith

end FluxTail

end LGT
