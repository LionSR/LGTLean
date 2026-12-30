/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Fidelity
import LGTLean.Examples.AbelianFlow.LocalMatrices
import LGTLean.Examples.AbelianLocalOrder

/-!
# Macroscopic topological order in two fields for all finite abelian groups

This strengthens the local-order result in `AbelianLocalOrder` in the direction asked
for in `docs/conjectures/z2_two_fields.md`, §§9–10, and its finite abelian analogue.
The spectral input is `exists_twoFieldOrder` from this library. We close the rectangle
at the first-field axis and transport from the commuting model along its radii.

* `exists_twoFieldWindows` gives a uniform spectral rectangle, including both axes.
* `exists_twoFieldCodes` gives the same critical ratio and the same exponential
  level splitting. Every orthonormal choice of the low eigenstates has all the bounds
  in `HasUniformCodeBounds`. In particular, the old small-support estimate and
  the new macroscopic estimates apply to the same states at positive first field.
* `HasCodeLevels.macroscopic` expresses the almost exponential estimate in the
  original configuration coordinates. The small matrix can be any contraction.

The second-field threshold is existential. No statement at the critical ratio or for
negative fields of general groups is required.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {a b J h C c g e M : ℝ} {E : Fin (Fintype.card G ^ 2) → ℝ}
  {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}

/-- The complex matrix used for transport acts by the original two-field Hamiltonian. -/
theorem twoFieldMatrix_mulVec_eq_operator (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    twoFieldMatrix G L a b J h *ᵥ f = twoFieldOperator G L a b J h f :=
  funext (twoFieldMatrix_mulVec a b J h f)

theorem AreLowLevels.isLowFamily (hl : AreLowLevels G L a b J h C c g e E ψ)
    (ho : ∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) :
    IsLowFamily (twoFieldMatrix G L a b J h) ψ e (C * Real.exp (-(c * L))) g := by
  refine ⟨ho, ⟨E, fun i ↦ ?_⟩, ?_⟩
  · rw [twoFieldMatrix_mulVec_eq_operator]
    exact hl.2.1 i
  · simp only [twoFieldMatrix_mulVec_eq_operator]
    exact hl.2.2

theorem HasOrderedLevels.window (hl : HasOrderedLevels G L a b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) :
    HasFieldWindow G L a b J h (C * Real.exp (-(c * L))) g := by
  obtain ⟨_, _, _, ho, h1, _⟩ := hl
  exact (h1.isLowFamily ho).window (twoFieldMatrix_hermitian G L ..) hsmall

variable (G) in
/-- **A closed rectangle of spectral windows below the critical ratio.** The original
fixed-support bound continues to hold at positive first field. -/
theorem exists_twoFieldWindows [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ J a' : ℝ, 0 < J → 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧
      0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 * (C * Real.exp (-(c * L))) ≤ g ∧
        ∀ a ∈ Set.Icc 0 a', ∀ h ∈ Set.Icc 0 h₀,
          HasFieldWindow G L a b J h (C * Real.exp (-(c * L))) g ∧
          (0 < a → HasOrderedLevels G L a b J h C c g) := by
  obtain ⟨lam, hlam, H⟩ := exists_twoFieldOrder G
  refine ⟨lam, hlam, fun b hb ↦ ⟨(H b hb).1, fun J a' hJ ha' hlt ↦ ?_⟩⟩
  obtain ⟨h₀, C, c, g, hh₀, hC, hc, hg, L₀, h0⟩ := (H b hb).2 J a' hJ ha' hlt
  obtain ⟨L₁, h1⟩ := exists_mul_exp_lt (C := 8 * C) hc hg
  refine ⟨h₀, C, c, g, hh₀, hC, hc, hg, max L₀ L₁, fun L _ hL ↦ ?_⟩
  have h2 := h0 L ((le_max_left ..).trans hL)
  refine ⟨by rw [← mul_assoc]; exact (h1 L ((le_max_right ..).trans hL)).le,
    fun a ha h hh ↦ ⟨?_, fun hpos ↦ h2.2 a ⟨hpos, ha.2⟩ h hh⟩⟩
  exact HasFieldWindow.close_left ha' (fun u hu ↦ (h2.2 u hu h hh).window h2.1) _ ha

variable (G L) in
/-- Orthonormal low eigenstates exist, and the code estimates hold for every such choice. -/
def HasCodeLevels (a b J h C c g M : ℝ) : Prop :=
  (∃ e E ψ, (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) ∧
    AreLowLevels G L a b J h C c g e E ψ) ∧
  ∀ e E ψ, (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) →
    AreLowLevels G L a b J h C c g e E ψ →
      HasDressedCode (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i))) a b J h g M

variable (G) in
/-- **Uniform codes along the entire ordered part of the first-field axis.** Below
any fixed subcritical cutoff, the second-field interval, splitting, gap and locality
constants are uniform in both fields and in volume. -/
theorem exists_twoFieldCodes [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ J a' : ℝ, 0 < J → 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧
      0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 * (C * Real.exp (-(c * L))) ≤ g ∧
        ∀ a ∈ Set.Icc 0 a', ∀ h ∈ Set.Icc 0 h₀,
          HasCodeLevels G L a b J h C c g (a' + |b| + |J| + h₀) ∧
          (0 < a → HasOrderedLevels G L a b J h C c g) := by
  obtain ⟨lam, hlam, H⟩ := exists_twoFieldWindows G
  refine ⟨lam, hlam, fun b hb ↦ ⟨(H b hb).1, fun J a' hJ ha' hlt ↦ ?_⟩⟩
  obtain ⟨h₀, C, c, g, hh₀, hC, hc, hg, L₀, h0⟩ := (H b hb).2 J a' hJ ha' hlt
  refine ⟨h₀, C, c, g, hh₀, hC, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨hsmall, hw⟩ := h0 L hL
  refine ⟨hsmall, fun a ha h hh ↦ ⟨⟨?_, ?_⟩, (hw a ha h hh).2⟩⟩
  · obtain ⟨e, ψ, hf⟩ := HasLowWindow.exists_family (hw a ha h hh).1
    have hi := hf.linearIndependent
    obtain ⟨ho, ⟨E, hE⟩, he⟩ := hf
    simp only [twoFieldMatrix_mulVec_eq_operator] at hE he
    exact ⟨e, E, ψ, ho, hi, hE, he⟩
  · intro e E ψ ho hl
    exact dressedCode_of_rectangle (hl.isLowFamily ho) (by positivity) hsmall hg
      (fun u hu v hv ↦ (hw u hu v hv).1) ha hh

/-- Macroscopic order with the norm of the original local operator. -/
theorem HasCodeLevels.macroscopic (H : HasCodeLevels G L a b J h C c g M)
    (hl : AreLowLevels G L a b J h C c g e E ψ)
    (ho : ∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hL : 8 ≤ η * L) (v : ZMod L × ZMod L)
    {k : ℕ} (hk : (k : ℝ) + η * L ≤ L) {R : Finset (TorusLink L L)}
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (A : Matrix (R → G) (R → G) ℂ) :
    ∃ m : ℂ, ∀ i j,
      ‖dot (ψ i) (localOperator R A (ψ j)) - if i = j then m else 0‖ ≤
        regionCost (g / 4) M η * Real.exp (-(regionRate (g / 4) M η * nearLinear L)) * ‖A‖ :=
  (H.2 e E ψ ho hl).toHasUniformCodeBounds.localOperator ho hη hη' hL v hk hR A

end LGT.AbelianFields

end
