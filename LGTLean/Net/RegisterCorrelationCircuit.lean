/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterCircuit
import LGTLean.Net.RegisterCorrelation
import QICLean.Analysis.Norm.ContractionChain

/-!
# Real-time correlation functions of a state from a circuit on a finite register

The correlation function `ω(A τ_t(B))` of `LGTLean.Net.RegisterCorrelation` is written with vectors
and matrices of the register. Let the approximate state `Φ` have the components `φ` on the register
and the configuration `o` on the other sites. If `W` is a contraction that differs by at most `δ`
from `e^{-itH_reg}`, then

`ω(A τ_t(B)) = ⟨W A_reg† φ, B_reg W φ⟩ + O(‖A‖ ‖B‖ (3 δ₁ + 2 δ₂ + η + 2 δ))`

(`ManyBody.IsFiniteRange.norm_correlation_sub_matrix_le`). The matrix `W` is the circuit of
`LGTLean.Net.RegisterCircuit` or the evolution with an imperfect Hamiltonian.

The circuit is a product of gates, one for each term of the Hamiltonian in each step
(`ManyBody.registerGates`). If every gate is replaced by a contraction at a distance of at most `δ`,
the product changes by at most `δ` times the number of the gates
(`ManyBody.norm_registerCircuit_sub_prod_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped InnerProductSpace lp Matrix Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

section Vector

variable {𝔼 κ : Type*} {f : 𝔼 → κ → ℕ} {Λ : Finset 𝔼} {M : ℕ} {o : 𝔼 → κ}
  [Fintype (RegisterConfig f Λ M)]

/-- A vector of small heights on `Λ`, with the configuration `o` outside, is a vector of the
register. -/
theorem finiteL2_registerEmb_eq {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ registerSpace f Λ M)
    (hψo : ∀ x ∉ Λ, ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ k x = o x) :
    finiteL2 (registerEmb f Λ M o) (fun a ↦ ψ (registerEmb f Λ M o a)) = ψ := by
  refine lp.ext (funext fun k ↦ ?_)
  by_cases hk : ∃ a, registerEmb f Λ M o a = k
  · obtain ⟨a, rfl⟩ := hk
    rw [finiteL2_apply]
  · push Not at hk
    rw [finiteL2_apply_of_notMem _ _ hk]
    rcases exists_of_forall_registerEmb_ne hk with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · exact (hψ k fun h' ↦ h (h' x hx)).symm
    · exact (hψo x hx k h).symm

theorem finiteL2_registerEmb_mem_cutoffSpace (φ : RegisterConfig f Λ M → ℂ) {x : 𝔼} (hx : x ∉ Λ) :
    finiteL2 (registerEmb f Λ M o) φ ∈ cutoffSpace fun k : 𝔼 → κ ↦ k x = o x := fun _ hk ↦
  finiteL2_apply_of_notMem _ _ fun _ ha ↦ hk (ha ▸ registerEmb_apply_of_notMem _ hx)

/-- An operator on sites of `Λ` that maps a vector of the register to small heights acts by its
matrix. -/
theorem finiteL2_compressMatrix_mulVec {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region Λ) {φ : RegisterConfig f Λ M → ℂ}
    (hXφ : X (finiteL2 (registerEmb f Λ M o) φ) ∈ registerSpace f Λ M) :
    finiteL2 (registerEmb f Λ M o) ((compressMatrix (registerEmb f Λ M o) X).mulVec φ) =
      X (finiteL2 (registerEmb f Λ M o) φ) := by
  rw [← starProjection_apply_finiteL2 hX, Submodule.starProjection_eq_self_iff.2 hXφ]

end Vector

/-! ### The gates and their errors -/

section Gates

/-- **Errors of the factors of a product** of contractions add up. -/
theorem norm_prod_sub_prod_le {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) {δ : ℝ}
    {l l' : List R}
    (hl : ∀ B ∈ l, ‖B‖ ≤ 1) (hl' : ∀ B ∈ l', ‖B‖ ≤ 1)
    (h : List.Forall₂ (fun B B' ↦ ‖B - B'‖ ≤ δ) l l') :
    ‖l.prod‖ ≤ 1 ∧ ‖l'.prod‖ ≤ 1 ∧ ‖l.prod - l'.prod‖ ≤ l.length * δ := by
  induction h with
  | nil => simpa using h1
  | @cons B B' l l' hB _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun C hC ↦ hl C (List.mem_cons_of_mem _ hC))
      fun C hC ↦ hl' C (List.mem_cons_of_mem _ hC)
    have b1 := hl B List.mem_cons_self
    have b2 := hl' B' List.mem_cons_self
    have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
    rw [List.prod_cons, List.prod_cons, List.length_cons]
    refine ⟨(norm_mul_le _ _).trans
        ((mul_le_mul b1 i1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)),
      (norm_mul_le _ _).trans
        ((mul_le_mul b2 i2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)), ?_⟩
    calc ‖B * l.prod - B' * l'.prod‖ = ‖(B - B') * l.prod + B' * (l.prod - l'.prod)‖ := by
          congr 1; noncomm_ring
      _ ≤ ‖B - B'‖ * ‖l.prod‖ + ‖B'‖ * ‖l.prod - l'.prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ δ * 1 + 1 * (l.length * δ) := by gcongr
      _ = _ := by push_cast; ring

variable {𝔼 κ : Type*} (f : 𝔼 → κ → ℕ) (Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
  (Λ : Finset 𝔼) (M : ℕ) (o : 𝔼 → κ) [Fintype (RegisterConfig f Λ M)]
  [DecidableEq (RegisterConfig f Λ M)]

/-- **The gates of the circuit on the register**: in each of the `N` steps one gate `e^{-i h t/N}`
for every term `h` of the Hamiltonian. -/
def registerGates (E : 𝔼 → κ → ℝ) (t : ℝ) (N : ℕ) :
    List (Matrix (RegisterConfig f Λ M) (RegisterConfig f Λ M) ℂ) :=
  (List.replicate N (List.ofFn fun j ↦ NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
    registerTerm f Φ Λ M o E ((Fintype.equivFin _).symm j)))).flatten

theorem prod_registerGates (E : 𝔼 → κ → ℝ) (t : ℝ) (N : ℕ) :
    (registerGates f Φ Λ M o E t N).prod = registerCircuit f Φ Λ M o E t N := by
  rw [registerGates, List.prod_flatten, List.map_replicate, List.prod_replicate]
  rfl

theorem length_registerGates (E : 𝔼 → κ → ℝ) (t : ℝ) (N : ℕ) :
    (registerGates f Φ Λ M o E t N).length = N * Fintype.card (Λ ⊕ activeRegions Φ Λ) := by
  simp [registerGates]

variable {f Φ Λ M o}

theorem norm_le_one_of_mem_registerGates (hΦs : star Φ = Φ) (E : 𝔼 → κ → ℝ) (t : ℝ) (N : ℕ) :
    ∀ B ∈ registerGates f Φ Λ M o E t N, ‖B‖ ≤ 1 := fun B hB ↦ by
  obtain ⟨l, hl, hBl⟩ := List.mem_flatten.1 hB
  rw [List.eq_of_mem_replicate hl] at hBl
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hBl
  exact norm_exp_neg_I_smul_matrix_le (isHermitian_registerTerm hΦs E _) _

/-- **Errors of the gates.** Contractions `G'` that differ by at most `δ` from the gates of the
circuit have a product that differs from the circuit by at most `δ` times the number of gates. -/
theorem norm_registerCircuit_sub_prod_le (hΦs : star Φ = Φ) (E : 𝔼 → κ → ℝ) (t : ℝ) (N : ℕ) {δ : ℝ}
    {G' : List (Matrix (RegisterConfig f Λ M) (RegisterConfig f Λ M) ℂ)}
    (hG' : ∀ B ∈ G', ‖B‖ ≤ 1)
    (h : List.Forall₂ (fun B B' ↦ ‖B - B'‖ ≤ δ) (registerGates f Φ Λ M o E t N) G') :
    ‖G'.prod‖ ≤ 1 ∧ ‖registerCircuit f Φ Λ M o E t N - G'.prod‖ ≤
      (registerGates f Φ Λ M o E t N).length * δ := by
  have h1 := norm_prod_sub_prod_le (IsStarProjection.one _).norm_le
    (norm_le_one_of_mem_registerGates hΦs E t N) hG' h
  rw [prod_registerGates] at h1
  exact h1.2

end Gates

namespace IsFiniteRange

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ} (h : IsFiniteRange Φ ρ s q χ K) {Λ : Finset 𝔼} {r ℓ : ℕ}
include h

/-- **Real-time correlation functions from a matrix on a finite register.** The hypotheses are those
of `ManyBody.IsFiniteRange.norm_correlation_sub_register_le`, for a state `ψ` with the
configuration `o` outside `Λ` and the components `φ` on the register. The contraction `W` differs by
at most `δ` from the evolution of the register. -/
theorem norm_correlation_sub_matrix_le {f : 𝔼 → κ → ℕ} (hf : IsHeightStep f Φ) (E : 𝔼 → κ → ℝ)
    {ω : (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → ℂ}
    (hω : ∀ X ∈ (configNet 𝔼 κ).quasiLocal, ‖ω X‖ ≤ ‖X‖)
    (hωadd : ∀ X ∈ (configNet 𝔼 κ).quasiLocal, ∀ Y ∈ (configNet 𝔼 κ).quasiLocal,
      ω (X + Y) = ω X + ω Y) (hΛ : h.ball ℓ ⊆ Λ) {ψ : ConfigL2 𝔼 κ} (hψ1 : ‖ψ‖ = 1) {k j : ℕ}
    (hψ : ψ ∈ registerSpace f Λ k) {o : 𝔼 → κ}
    (hψo : ∀ x ∉ Λ, ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ k x = o x) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ O ∈ (configNet 𝔼 κ).region (h.ball ℓ), ‖ω O - ⟪ψ, O ψ⟫_ℂ‖ ≤ η * ‖O‖) {S : Finset 𝔼}
    (hS : ∀ x ∈ S, ρ x ≤ r) (hrℓ : r ≤ ℓ) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ (configNet 𝔼 κ).region S) (hAstar : star A ∈ (configNet 𝔼 κ).region S)
    (hAψ : (star A) ψ ∈ registerSpace f Λ (k + j))
    {B : (configNet 𝔼 κ).quasiLocal}
    (hB : (B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S) (m : ℕ) (t : ℝ)
    [Fintype (RegisterConfig f Λ (k + j + m))] [DecidableEq (RegisterConfig f Λ (k + j + m))]
    {W : Matrix (RegisterConfig f Λ (k + j + m)) (RegisterConfig f Λ (k + j + m)) ℂ}
    (hW : ‖W‖ ≤ 1) {δ : ℝ}
    (hVW : ‖NormedSpace.exp (t • (-Complex.I • registerMatrix f Φ Λ (k + j + m) o E)) - W‖ ≤ δ) :
    ‖ω (A * (h.isDecayingPotential.dynamics E t B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) -
        star (W *ᵥ (compressMatrix (registerEmb f Λ (k + j + m) o) (star A) *ᵥ
          fun a ↦ ψ (registerEmb f Λ (k + j + m) o a))) ⬝ᵥ
        (compressMatrix (registerEmb f Λ (k + j + m) o) B *ᵥ
          (W *ᵥ fun a ↦ ψ (registerEmb f Λ (k + j + m) o a)))‖ ≤
      ‖A‖ * ‖(B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ *
        (3 * tailError s q χ K r ℓ t + 2 * cutoffError Λ.card (χ * |t|) m + η + 2 * δ) := by
  set φ : RegisterConfig f Λ (k + j + m) → ℂ := fun a ↦ ψ (registerEmb f Λ (k + j + m) o a)
    with hφdef
  have hle : k ≤ k + j + m := by omega
  have hφ : finiteL2 (registerEmb f Λ (k + j + m) o) φ = ψ :=
    finiteL2_registerEmb_eq (registerSpace_mono f Λ hle hψ) hψo
  have hSΛ : S ⊆ Λ := fun x hx ↦ hΛ (h.mem_ball.2 ((hS x hx).trans hrℓ))
  have hAφ : finiteL2 (registerEmb f Λ (k + j + m) o)
      (compressMatrix (registerEmb f Λ (k + j + m) o) (star A) *ᵥ φ) = (star A) ψ := by
    rw [finiteL2_compressMatrix_mulVec ((configNet 𝔼 κ).mono hSΛ hAstar) (by
      rw [hφ]; exact registerSpace_mono f Λ (Nat.le_add_right _ m) hAψ), hφ]
  have h1 := h.norm_correlation_sub_register_le hf E hω hωadd hΛ hψ1 hψ hη0 hη hS hrℓ hA hAψ hB m t
  have h2 := h.norm_inner_registerFlow_sub_matrix_le (o := o) hW hVW B.val
    (compressMatrix (registerEmb f Λ (k + j + m) o) (star A) *ᵥ φ) φ
  rw [hAφ, hφ, ← norm_finiteL2 (registerEmb f Λ (k + j + m) o),
    ← norm_finiteL2 (registerEmb f Λ (k + j + m) o), hAφ, hφ, hψ1, mul_one] at h2
  have h3 : ‖(star A) ψ‖ ≤ ‖A‖ := by
    refine ((star A).le_opNorm ψ).trans_eq ?_
    rw [hψ1, mul_one, norm_star]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hVW
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1
    (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))).trans (le_of_eq ?_))
  ring

end IsFiniteRange

end ManyBody

end
