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
# The depth needed to prepare low states with the help of auxiliary systems

Consider the toric code in two fields on the `L × L` torus, `L ≥ 2`, at a point where
`LGT.Z2.HasToricCode` holds: there are four orthonormal eigenstates, the low states, with energies
within `C e^{-cL}` of a number `E₀`, all other energies are at least `E₀ + g`, and the span
satisfies the estimates `LGT.AbelianFields.HasDressedCode` with the bound `M` for the couplings. To
every link add an auxiliary system of arbitrary finite dimension. A circuit acts on the enlarged
links and starts from a product vector over the links; each of its `D` layers is a product of
commuting unitaries on squares of side `s`. At the end the auxiliary systems are discarded, which
leaves in general a mixed state of the links. Its squared fidelity with a unit vector `χ` of the
span of the low states is at most

`4 exp (-L / (80 (4 D s + q(L))))`,

where `q(L) = depthOffset (g/4) M L` is of order `(log L)²`. Hence for every `ε > 0` and all large
`L` the fidelity is less than `ε` if `D s ≤ depthFraction ε · L`, where
`depthFraction ε = 1 / (16 (1 + |80 log (4/ε)|))`. The fraction and the threshold
for `L` do not depend on the dimensions of the auxiliary systems. This holds in a rectangle of
fields below the critical value and for the exchanged couplings. It extends Theorem G′ of §9 of
`docs/conjectures/z2_two_fields.md`.

## Main definitions

* `LGT.Z2.HasAuxiliaryBound`: the bound for all circuits with auxiliary systems.

## Main results

* `LGT.Z2.HasToricCode.fidelity_aux`, `LGT.Z2.HasToricCode.depth_aux`,
  `LGT.Z2.exists_linearDepth_aux`.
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

/-- Let `HasToricCode` hold and let `z` be the output of a circuit of depth `D` with commuting
gates on squares of side `s` on the links with auxiliary systems. After discarding the auxiliary
systems, the squared fidelity with every unit vector in the span of four low states is at most
`4 exp (-L / (80 (4 D s + depthOffset (g/4) M L)))`. -/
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

/-- If the squared fidelity after discarding the auxiliary systems is at least `ε > 0`, then
`L ≤ 80 log (4/ε) (4 D s + depthOffset (g/4) M L)`. -/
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

/-- There are four low states, and for every such family, all finite auxiliary systems and every
circuit with `D s ≤ depthFraction ε · L` the squared fidelity of the output, after discarding the
auxiliary systems, with every unit vector in the span of the four states is less than `ε`. -/
def HasAuxiliaryBound (L : ℕ) [NeZero L] (κ b J h C c g ε : ℝ) : Prop :=
  (∃ ψ, IsLowStates L κ b J h C c g ψ) ∧
  ∀ ψ, IsLowStates L κ b J h C c g ψ →
    ∀ (Y Z : TorusLink L L → Type) [∀ v, Fintype (Y v)]
      [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)] (e : ∀ v, Z v ≃ ℤˣ × Y v)
      (D s : ℕ), (D : ℝ) * s ≤ depthFraction ε * L →
        ∀ z, PreparedByCommutingLayers (X := Z) (squareCells L s) D z →
          ∀ χ ∈ Submodule.span ℂ (Set.range ψ), ∑ u, ‖linkFun χ u‖ ^ 2 = 1 →
            fidelityAfterDiscard e z (WithLp.toLp 2 (linkFun χ)) < ε

/-- The estimates `HasToricCode` imply `HasAuxiliaryBound` for `ε > 0` if `L ≥ 2` is so large that
the numerical hypothesis on `depthOffset` holds. -/
theorem HasToricCode.auxiliary_bound (H : HasToricCode L κ b J h C c g M)
    (hL : 2 ≤ L) (hε : 0 < ε)
    (hf : ∀ d : ℝ, 0 ≤ d → d ≤ depthFraction ε * L →
      80 * Real.log (4 / ε) * (4 * d + depthOffset (g / 4) M L) < L) :
    HasAuxiliaryBound L κ b J h C c g ε := by
  refine ⟨H.1, fun ψ hψ Y Z _ _ _ e D s hD z hp χ hχ hn ↦ lt_of_not_ge fun he ↦ ?_⟩
  exact (hf _ (by positivity) hD).not_ge (H.depth_aux e hL hψ hp hχ hn hε he)

/-- Let `l` be the critical value of the `ℤ₂` gauge theory and `κ₀ < l b / 2`, `b, J > 0`. There
are `h₀ > 0` and constants such that for every `ε > 0`, all large `L` and all `|κ| ≤ κ₀`,
`|h| ≤ h₀` the bound `HasAuxiliaryBound` holds at `(κ, b, J, h)` and at the exchanged couplings
`(h, J, b, κ)`. The threshold for `L` does not depend on the auxiliary systems. -/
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
