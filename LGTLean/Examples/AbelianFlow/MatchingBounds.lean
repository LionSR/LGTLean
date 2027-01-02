/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DepthCutoff
import LGTLean.Examples.AbelianFlow.OptimalPreparation

/-!
# Matching bounds for the preparation of the states of a band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main result. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). `PreparedWithin x t d n ε` says that `x` is approximated, with the error
`ε ‖x‖`, by a vector of the same norm obtained from a product vector by a unitary circuit with gates
of diameter at most `t`, of depth at most `d` with at most `n` gates.

Fix `G`, `g > 0`, `M ≥ 0`, a largest error `E` with `E ^ 2 < 2`, and `θ` with
`160 log (|G| ^ 2 / (1 - E ^ 2 / 2) ^ 2) θ < 1`. There is an `L₀` such that for all `L ≥ L₀`, every
`W` with `HasDressedCode W a b J h g M`, every unit vector `x ∈ W`, every `0 < ε ≤ E` and every
`encodingDiameter (g / 4) M ε L ≤ t ≤ L`:

* `x` is prepared within `ε` by a circuit with `d t ≤ 34 L` and `n t ^ 2 ≤ 212 L ^ 2`;
* every circuit that prepares `x` within `ε` satisfies `θ L < d t` and `L ^ 2 < 32 n t ^ 2`.

So the depth is of order `L / t`, and the number of gates of order `(L / t) ^ 2`. The gap and the
couplings enter only `L₀` and the least diameter.

## Main definitions

* `LGT.AbelianFields.encodingDiameter`: the least diameter of the gates.
* `LGT.AbelianFields.MatchesPreparation`: the two properties for one subspace.

## Main results

* `LGT.AbelianFields.exists_matching_bounds`: the statement above.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality QuantumDouble.TreeRegisters FourierTree
open QuantumCircuit.UnitaryCircuit

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M ε e : ℝ} {r t d n : ℕ}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)
local notation "𝓘" => EuclideanSpace ℂ (RegionConfig (fun _ : TorusLink L L ↦ G) (controls L))

/-- The diameter `min L (max (1 + testRadius s M) (44 · dressingRadius s M ε L))`, from which on
both the upper and the lower bounds hold. -/
def encodingDiameter (s M ε : ℝ) (L : ℕ) : ℕ :=
  min L (max (1 + testRadius s M) (44 * dressingRadius s M ε L))

/-- For every unit vector `x ∈ W`, every `0 < ε ≤ E` and every `encodingDiameter s M ε L ≤ t ≤ L`:
some circuit with gates of diameter at most `t` prepares `x` within `ε` with depth `d` and number of
gates `n` satisfying `d t ≤ 34 L` and `n t ^ 2 ≤ 212 L ^ 2`, and every such circuit satisfies
`θ L < d t` and `L ^ 2 < 32 n t ^ 2`. -/
def MatchesPreparation (W : Submodule ℂ 𝓚) (s M θ E : ℝ) : Prop :=
  ∀ (x : 𝓚), x ∈ W → ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ E →
    ∀ t : ℕ, encodingDiameter s M ε L ≤ t → t ≤ L →
      (∃ d n, PreparedWithin x t d n ε ∧ d * t ≤ 34 * L ∧ n * t ^ 2 ≤ 212 * L ^ 2) ∧
      ∀ d n, PreparedWithin x t d n ε → θ * L < d * (t : ℝ) ∧ L ^ 2 < 32 * n * t ^ 2

omit [CommGroup G] in
/-- The error `ε` may be increased. -/
theorem PreparedWithin.mono_error {x : 𝓚} (h : PreparedWithin x t d n ε)
    (he : ε ≤ e) : PreparedWithin x t d n e := by
  obtain ⟨c, hd, hn, p, hy, h1⟩ := h
  exact ⟨c, hd, hn, p, hy, h1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

/-- **Matching upper and lower bounds.** Let `G` be nontrivial, `g > 0`, `M ≥ 0`, `e ^ 2 < 2` and
`160 log (|G| ^ 2 / (1 - e ^ 2 / 2) ^ 2) θ < 1`. There is an `L₀` such that for all `L ≥ L₀` every
subspace `W` with `HasDressedCode W a b J h g M`, for any couplings, satisfies
`MatchesPreparation W (g / 4) M θ e`. The hypothesis on `W` holds for the bands of
`LGT.AbelianFields.exists_twoFieldCodes`. -/
theorem exists_matching_bounds (G : Type) [CommGroup G] [Nontrivial G]
    [Fintype G] [DecidableEq G] (hg : 0 < g) (hM : 0 ≤ M) {θ : ℝ} (he : e ^ 2 < 2)
    (hθ : 160 * Real.log ((Fintype.card G : ℝ) ^ 2 / (1 - e ^ 2 / 2) ^ 2) * θ < 1) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))) (a b J h : ℝ),
        HasDressedCode W a b J h g M → MatchesPreparation W (g / 4) M θ e := by
  let r := testRadius (g / 4) M
  let q := Fintype.card G
  let B := purityBudget q (g / 4) M r ((1 - e ^ 2 / 2) ^ 2)
  let A := 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / (1 - e ^ 2 / 2) ^ 2)
  have hA : A * (2 * θ) < 1 := by unfold A; linarith
  obtain ⟨L₀, h0⟩ := exists_depth_cutoff (by positivity : 0 < g / 4) hM hA
  refine ⟨max (max L₀ B) (2 + r), fun L _ hL W a b J h H x hx hx' ε hε hε' t ht ht' ↦ ?_⟩
  have hl : 1 + r ≤ L := by omega
  unfold encodingDiameter at ht
  refine ⟨H.preparation_upper hx hε
    ((min_le_min le_rfl (le_max_right _ _)).trans ht) ht', fun d n hp ↦ ?_⟩
  have hp' := hp.mono_error hε'
  refine ⟨?_, hp'.gates_lower H hx hx' he
    (le_trans (le_min hl (le_max_left _ _)) ht) (by change B ≤ L; omega)⟩
  by_contra! hsmall
  exact (h0 L (by omega) (2 * d * (t : ℝ)) (by positivity) (by linarith)).not_ge
    (hp'.depth_lower H.toHasUniformCodeBounds hx hx' (by omega) he)

end LGT.AbelianFields

end
