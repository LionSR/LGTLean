/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticImplicit

/-!
# Analytic solutions of one equation with parameters

If `G(p, x)` is real analytic, `G(p, X(p)) = 0` near `p₀` for a function `X` continuous at `p₀`, and
`∂G/∂x ≠ 0` at `(p₀, X(p₀))`, then `X` is analytic at `p₀`
(`LGT.OneLink.analyticAt_of_implicit`). Continuity holds for the solution of an equation that is
strictly increasing in `x` (`LGT.OneLink.continuousAt_of_strictMonoOn`).

Nothing here mentions a gauge theory; it belongs in a general library.
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

export LGT (analyticAt_of_implicit)

/-- The solution of `G p x = c p` in an open set `I` is continuous if `G p` is strictly increasing
on `I` and `G`, `c` are continuous in `p`. -/
theorem continuousAt_of_strictMonoOn {P : Type*} [TopologicalSpace P] {G : P → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {f c : P → ℝ} {p₀ : P} (h0 : f p₀ ∈ I) (hf : ∀ᶠ p in 𝓝 p₀, f p ∈ I)
    (hG : ∀ᶠ p in 𝓝 p₀, StrictMonoOn (G p) I) (hc : ContinuousAt c p₀)
    (hGc : ∀ x ∈ I, ContinuousAt (fun p ↦ G p x) p₀) (he : ∀ᶠ p in 𝓝 p₀, G p (f p) = c p) :
    ContinuousAt f p₀ := by
  have hm := hG.self_of_nhds
  have h0e := he.self_of_nhds
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨a', ⟨h1, h2⟩, h3⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ha)
      (nhdsWithin_le_nhds (hI.mem_nhds h0)) : ∀ᶠ y in 𝓝[<] f p₀, y ∈ Ioo a (f p₀) ∧ y ∈ I).exists
    have h4 : G p₀ a' < c p₀ := h0e ▸ hm h3 h0 h2
    filter_upwards [(hGc a' h3).eventually_lt hc h4, hf, hG, he] with p b1 b2 b3 b4
    rw [← b4] at b1
    exact h1.trans ((b3.lt_iff_lt h3 b2).mp b1)
  · intro a ha
    obtain ⟨a', ⟨h1, h2⟩, h3⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha)
      (nhdsWithin_le_nhds (hI.mem_nhds h0)) : ∀ᶠ y in 𝓝[>] f p₀, y ∈ Ioo (f p₀) a ∧ y ∈ I).exists
    have h4 : c p₀ < G p₀ a' := h0e ▸ hm h0 h3 h1
    filter_upwards [hc.eventually_lt (hGc a' h3) h4, hf, hG, he] with p b1 b2 b3 b4
    rw [← b4] at b1
    exact ((b3.lt_iff_lt b2 h3).mp b1).trans h2

end LGT.OneLink
