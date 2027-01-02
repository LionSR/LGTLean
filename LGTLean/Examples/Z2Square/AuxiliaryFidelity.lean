/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AuxiliaryFidelity
import LGTLean.Examples.Z2Square.GateProduct
import LGTLean.Examples.Z2Square.LinearDepth
import LGTLean.Net.SpectralFlow.CommutingCircuits

/-!
# Linear preparation depth with auxiliary qubits

This extends Theorem G′ of §9 of `docs/conjectures/z2_two_fields.md`.
Put an arbitrary finite register at each link. A circuit on the enlarged
links starts from a product over links. Each layer is a product of commuting
unitaries on squares of side `s`. After the circuit, discard all the registers.

At any fixed positive squared fidelity with a pure state of the low band,
depth times side is at least a constant times `L` on both signed rectangles.
The constant and the size threshold are uniform in the register dimensions,
which may grow arbitrarily with `L`.
-/

open Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M ε : ℝ} {D s : ℕ}

variable {Y Z : TorusLink L L → Type} [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  (e : ∀ v, Z v ≃ ℤˣ × Y v)
  {ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {χ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {z : EuclideanSpace ℂ (Config Z)}

/-- **Finite-size bound for a single pure test.** The same estimate holds
for every normalized superposition, even if the output is mixed on the links. -/
theorem HasToricCode.fidelity_aux (H : HasToricCode L κ b J h C c g M)
    (hL : 2 ≤ L) (hψ : IsLowStates L κ b J h C c g ψ)
    (hp : PreparedByCommutingLayers (X := Z) (squareCells L s) D z)
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1) :
    fidelityAfterDiscard e z (WithLp.toLp 2 (linkFun χ)) ≤
      4 * Real.exp (-(L / (80 * (4 * ((D : ℝ) * s) + depthOffset (g / 4) M L)))) := by
  let : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  obtain ⟨hz, hc⟩ := hp.clustersAt (squareCells_diameter L s)
  have he := (H.2 ψ hψ).fidelity_aux e hL hz (mem_linkCode hχ) (link_norm hn) hc
  norm_num [show Fintype.card ℤˣ = 2 from rfl] at he
  convert he using 1
  ring_nf

/-- **Necessary depth with auxiliary registers** at arbitrary positive fidelity. -/
theorem HasToricCode.depth_aux (H : HasToricCode L κ b J h C c g M)
    (hL : 2 ≤ L) (hψ : IsLowStates L κ b J h C c g ψ)
    (hp : PreparedByCommutingLayers (X := Z) (squareCells L s) D z)
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1)
    (hε : 0 < ε) (he : ε ≤ fidelityAfterDiscard e z (WithLp.toLp 2 (linkFun χ))) :
    (L : ℝ) ≤ 80 * Real.log (4 / ε) *
      (4 * ((D : ℝ) * s) + depthOffset (g / 4) M L) := by
  have hc := (H.2 ψ hψ).toHasUniformCodeBounds
  have hd := depthOffset_pos hc.scale_pos hc.coupling_nonneg L
  have h1 := he.trans (H.fidelity_aux e hL hψ hp hχ hn)
  have h2 := range_of_fidelity (d := 0)
    (show 0 < 4 * ((D : ℝ) * s) + depthOffset (g / 4) M L by positivity) hε
    (q := 4) (L := L) (by simpa using h1)
  simpa using h2

/-- All sufficiently shallow circuits have physical fidelity below `ε` with
each pure state of the four levels. The registers are chosen after the size. -/
def HasAuxiliaryBound (L : ℕ) [NeZero L] (κ b J h C c g ε : ℝ) : Prop :=
  (∃ ψ, IsLowStates L κ b J h C c g ψ) ∧
  ∀ ψ, IsLowStates L κ b J h C c g ψ →
    ∀ (Y Z : TorusLink L L → Type) [∀ v, Fintype (Y v)]
      [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)] (e : ∀ v, Z v ≃ ℤˣ × Y v)
      (D s : ℕ), (D : ℝ) * s ≤ depthFraction ε * L →
        ∀ z, PreparedByCommutingLayers (X := Z) (squareCells L s) D z →
          ∀ χ ∈ Submodule.span ℂ (Set.range ψ), ∑ u, ‖linkFun χ u‖ ^ 2 = 1 →
            fidelityAfterDiscard e z (WithLp.toLp 2 (linkFun χ)) < ε

theorem HasToricCode.auxiliary_bound (H : HasToricCode L κ b J h C c g M)
    (hL : 2 ≤ L) (hε : 0 < ε)
    (hf : ∀ d : ℝ, 0 ≤ d → d ≤ depthFraction ε * L →
      80 * Real.log (4 / ε) * (4 * d + depthOffset (g / 4) M L) < L) :
    HasAuxiliaryBound L κ b J h C c g ε := by
  refine ⟨H.1, fun ψ hψ Y Z _ _ _ e D s hD z hp χ hχ hn ↦ lt_of_not_ge fun he ↦ ?_⟩
  exact (hf _ (by positivity) hD).not_ge (H.depth_aux e hL hψ hp hχ hn hε he)

/-- **Theorem G′ with auxiliary qubits on both rectangles.** The same critical
ratio, constants and size threshold work for the two choices of axis. -/
theorem exists_linearDepth_aux : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
            HasAuxiliaryBound L κ b J h C c g ε ∧ HasAuxiliaryBound L h J b κ C c g ε := by
  obtain ⟨l, hl, hcrit, H⟩ := exists_codeRectangle
  refine ⟨l, hl, hcrit, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  obtain ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, h0⟩ := H hb hJ hκ₀
  refine ⟨h₀, C, c, g, hh₀, hC, hc, hg, fun ε hε ↦ ?_⟩
  obtain ⟨L₁, h1⟩ := depth_cutoff hg hM ε
  refine ⟨max 2 (max L₀ L₁), fun L _ hL κ h hκ hh ↦ ?_⟩
  obtain ⟨ha, hb'⟩ := (h0 L (by omega)).2 κ h hκ hh
  have hf := h1 L (by omega)
  exact ⟨ha.auxiliary_bound (by omega) hε hf, hb'.auxiliary_bound (by omega) hε hf⟩

end LGT.Z2

end
