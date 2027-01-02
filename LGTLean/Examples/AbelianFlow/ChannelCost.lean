/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ChannelScale
import LGTLean.Examples.AbelianFlow.OptimalPreparation
import LGTLean.Net.Visibility.Blocks

/-!
# The least depth for unitary circuits and for noisy protocols

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. `HasDressedCode W a b J h g M` means that `W` is the span of `|G| ^ 2` orthonormal
low-energy states of `twoFieldMatrix G L a b J h`, that along the whole ray `(t a, b, J, t h)`,
`0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval `[e, e + g / 4]` and all others
at least `e + g` (`HasRayGap` with `s = g / 4`), and that `|a| + |b| + |J| + |h| ≤ M`.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). `Achieves Γ X Y F d` means that some nonadaptive protocol of depth at most `d`
with gates in `Γ`, that is, a circuit of trace preserving local maps in which no gate depends on an
earlier outcome, maps some normalized mixture of product states to a state of weight at least `F` in
`Y`. The sites may carry additional registers of any finite dimension. `Attains Γ X Y F d` is the
same property with a unitary circuit on the original sites.

Let `HasDressedCode W u b J h g M`, let `Y ≠ 0` be a subspace of `W`, and let `F < 1`. Let `t ≤ L`
be at least `min L (44 · dressingRadius (g / 4) M (√(1 - F)) L)`. Then the least depth `d` of a
nonadaptive protocol and the least depth `v` of a unitary circuit that reach the weight `F` in `Y`
exist, and

    required L F ≤ 2 t d + gridWidth (g / 4) M L,    d ≤ v,    v t ≤ 34 L.

Here `required L F = ⌊(1 - √(1 - F)) L⌋`, and the width `gridWidth` is of order `log L log log L`.
For fixed `0 < F < 1` and large `L` both depths are therefore of order `L / t`.

## Main results

* `LGT.AbelianFields.PreparedWithin.attains`: a preparation of a vector gives a weight in `Y`.
* `LGT.AbelianFields.HasDressedCode.channel_depth`: the bounds on both depths.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W Y : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {g M ε s F : ℝ} {r n d t a : ℕ}
  {Γ : QuantumCircuit.Geometry (TorusLink L L)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

/-- The gates of the geometry `linkBlocks L t` have diameter at most `t`, and all of them have
positive cost. -/
theorem range_linkBlocks (L t : ℕ) [NeZero L] :
    RangeBound (linkBlocks L t) (linkGeometry L) t :=
  range_blocks _ _

/-- If a unit vector `x ∈ Y` is prepared within `ε` by a circuit of depth at most `d`, then a
unitary circuit of depth at most `d` reaches every weight `F ≤ 1 - ε ^ 2` in `Y`. -/
theorem PreparedWithin.attains {x : 𝓚} (hp : PreparedWithin x t d n ε)
    (hx : x ∈ Y) (hn : ‖x‖ = 1) (hF : F ≤ 1 - ε ^ 2) :
    Attains (linkBlocks L t) 𝕏 Y F d := by
  obtain ⟨y, hy, he, c, hd, _, p, hc⟩ := hp.overlap hn
  refine .of_projection (le_trans ?_ (he.trans (Visibility.overlap hx hn y))) hy c hd p hc
  rcases le_total 0 (1 - ε ^ 2 / 2) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (ε ^ 2)]
  exact (show F ≤ 0 by linarith).trans (sq_nonneg _)

variable [CommGroup G] {u b J h : ℝ}

/-- **Bounds for the least depths.** Let `HasDressedCode W u b J h g M`, `0 ≠ Y ⊆ W`, `F < 1` and
`min L (44 · dressingRadius (g / 4) M (√(1 - F)) L) ≤ t ≤ L`. Let gates have diameter at most `t`.
The least depth `d` of a nonadaptive protocol reaching the weight `F` in `Y` and the least depth `v`
of such a unitary circuit exist, and they satisfy `required L F ≤ 2 t d + gridWidth (g / 4) M L`,
`d ≤ v` and `v t ≤ 34 L`. -/
theorem HasDressedCode.channel_depth (H : HasDressedCode W u b J h g M)
    (hY : Y ≤ W) (hne : Y ≠ ⊥) (hF : F < 1)
    (ht : min L (44 * dressingRadius (g / 4) M (Real.sqrt (1 - F)) L) ≤ t)
    (ht' : t ≤ L) :
    ∃ d v, IsLeast {k | Achieves (linkBlocks L t) 𝕏 Y F k} d ∧
      IsLeast {k | Attains (linkBlocks L t) 𝕏 Y F k} v ∧
      required L F ≤ 2 * (t * d) + gridWidth (g / 4) M L ∧ d ≤ v ∧ v * t ≤ 34 * L := by
  obtain ⟨x, hx, hn⟩ := Y.exists_mem_ne_zero_of_ne_bot hne
  have hy := Y.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨D, _, hp, hd, _⟩ := H.preparation_upper (hY hy) (Real.sqrt_pos.2 (sub_pos.2 hF)) ht ht'
  have ha := hp.attains hy (by simp [norm_smul, hn])
    (F := F) (by rw [Real.sq_sqrt (sub_nonneg.2 hF.le), sub_sub_cancel])
  obtain ⟨d, v, h₁, h₂, h₃, h₄, h₅⟩ := depth_window ha
    (P := fun d ↦ required L F ≤ 2 * (t * d) + gridWidth (g / 4) M L)
    (fun _ hf ↦ H.minimum_reach hY hf (range_linkBlocks ..))
  exact ⟨d, v, h₁, h₂, h₃, h₄, (Nat.mul_le_mul_right _ h₅).trans hd⟩

end LGT.AbelianFields

end
