/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LinkNet
import LGTLean.Reduction.LocalDynamics

/-!
# The net of the links and the electric energy

The bounded operators on the links form a net on `ℓ²(X)`, `X` a group of fluxes on the links
(`LGT.FluxTail.fluxNet`). This file gives the two properties of this net that the dynamics in
infinite volume uses (`LGTLean/Reduction/InfiniteVolume.lean`).

* The region algebras are commutants closed under the adjoint (`LGT.FluxTail.isCommutantNet`).
* A sum over the links of functions of the flux of one link, as the electric energy
  `(g²/2) Σ_e l_e²`, is on-site: its evolution maps the operators localized in `Y` into themselves,
  although it is unbounded (`LGT.FluxTail.isOnSite_finsuppSum`).

## Main results

* `LGT.FluxTail.isCommutantNet` — the regions are commutants.
* `LGT.FluxTail.isOnSite_of_add`, `LGT.FluxTail.isOnSite_finsuppSum` — **the electric energy is
  on-site**.
-/

open scoped lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X E F : Type*} [AddCommGroup X] [AddCommGroup F] {c : FluxConfig X E F}

variable (c) in
/-- **The algebras of the operators on the links are commutants**, closed under the adjoint. -/
theorem isCommutantNet : (fluxNet c).IsCommutantNet :=
  .of_centralizer (M := linkOutside c)
    (fun _ _ ↦ Subalgebra.mem_centralizer_iff ℂ) fun Y C hC ↦ by
      rcases hC with ⟨G, C, hG, h1, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Or.inl ⟨G, C, hG, h1, isSelfAdjoint_mulOp G C hG⟩
      · refine Or.inr ⟨-v, fun e he ↦ by rw [map_neg, Pi.neg_apply, hv e he, neg_zero], ?_⟩
        rw [linkShift, ContinuousLinearMap.star_eq_adjoint, adjoint_hopOp]
        refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
        change starRingEnd ℂ 1 * ψ ((Equiv.addRight v).symm l) = 1 * ψ (l + -v)
        rw [map_one, Equiv.addRight_symm]
        rfl

/-- **A sum of a function of the fluxes in `Y` and one of the fluxes outside `Y`**, for every finite
set `Y` of links, is on-site. The functions may be unbounded. -/
theorem isOnSite_of_add {d : X → ℝ} (h : ∀ Y : Finset E, ∃ d₁ d₂ : X → ℝ, (∀ x, d x = d₁ x + d₂ x) ∧
    (∀ x y, (∀ e ∈ Y, c.flux x e = c.flux y e) → d₁ x = d₁ y) ∧
    ∀ x y, (∀ e ∉ Y, c.flux x e = c.flux y e) → d₂ x = d₂ y) : IsOnSite (fluxNet c) d :=
  .of_add fun Y ↦ by
    obtain ⟨d₁, d₂, hd, h1, h2⟩ := h Y
    exact ⟨d₁, d₂, hd, fun θ hθ ↦ mulOp_mem_linkRegion _ fun x y hxy ↦ congrArg θ (h1 x y hxy),
      fun θ hθ A hA ↦ (mem_linkRegion.1 hA).1 _ _ _ fun x y hxy ↦ congrArg θ (h2 x y hxy)⟩

/-- **A sum over the links of functions of one flux is on-site**, on the finitely supported fluxes
of an infinite lattice: for example the electric energy `(g²/2) Σ_e l_e²`. -/
theorem isOnSite_finsuppSum (φ : E → F → ℝ) :
    IsOnSite (fluxNet (FluxConfig.finsupp E F)) fun l ↦ l.sum φ :=
  isOnSite_of_add fun Y ↦ by
    classical
    refine ⟨fun l ↦ (l.filter (· ∈ Y)).sum φ, fun l ↦ (l.filter (· ∉ Y)).sum φ, fun l ↦ ?_,
      fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [Finsupp.sum, Finsupp.support_filter]
      rw [← Finset.sum_filter_add_sum_filter_not l.support (· ∈ Y)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he ↦ ?_)
        (Finset.sum_congr rfl fun e he ↦ ?_)
      · rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.1 he).2]
      · rw [Finsupp.filter_apply_pos (· ∉ Y) _ (Finset.mem_filter.1 he).2]
    · have : x.filter (· ∈ Y) = y.filter (· ∈ Y) := Finsupp.ext fun e ↦ by
        rw [Finsupp.filter_apply, Finsupp.filter_apply]
        split_ifs with he
        exacts [hxy e he, rfl]
      simp only [this]
    · have : x.filter (· ∉ Y) = y.filter (· ∉ Y) := Finsupp.ext fun e ↦ by
        rw [Finsupp.filter_apply, Finsupp.filter_apply]
        split_ifs with he
        exacts [rfl, hxy e he]
      simp only [this]

end FluxTail

end LGT
