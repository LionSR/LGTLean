/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Analytic solutions of one equation with parameters

If `G(p, x)` is real analytic, `G(p, X(p)) = 0` near `p₀` for a function `X` continuous at `p₀`, and
`∂G/∂x ≠ 0` at `(p₀, X(p₀))`, then `X` is analytic at `p₀`
(`LGT.OneLink.analyticAt_of_implicit`). Continuity holds for the solution of an equation that is
strictly increasing in `x` (`LGT.OneLink.continuousAt_of_strictMonoOn`).

Nothing here mentions a gauge theory; it belongs in a general library.
-/

open Filter Set

open scoped Topology ContDiff

namespace LGT.OneLink

/-- The analytic implicit function theorem for one real unknown and a given continuous solution. -/
theorem analyticAt_of_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E × ℝ → ℝ} {f : E → ℝ} {p₀ : E} (hG : AnalyticAt ℝ G (p₀, f p₀))
    {d : ℝ} (hd0 : d ≠ 0) (hd : HasDerivAt (fun x ↦ G (p₀, x)) d (f p₀))
    (hf : ContinuousAt f p₀) (h0 : ∀ᶠ p in 𝓝 p₀, G (p, f p) = 0) : AnalyticAt ℝ f p₀ := by
  let G' : E × ℝ →L[ℝ] ℝ := fderiv ℝ G (p₀, f p₀)
  have hG' : HasFDerivAt G G' (p₀, f p₀) := hG.differentiableAt.hasFDerivAt
  have hd1 : G' (0, 1) = d := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (p₀, x)) ((0 : E), (1 : ℝ)) (f p₀) :=
      HasDerivAt.prodMk (hasDerivAt_const (f p₀) p₀) (hasDerivAt_id (f p₀))
    exact (hG'.comp_hasDerivAt _ h1).unique hd
  have hsplit (z : E × ℝ) : G' z = G' (z.1, 0) + z.2 * d := by
    have : z = (z.1, 0) + z.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, hd1, smul_eq_mul]
  -- the map `(p, x) ↦ (p, G(p, x))`
  let L : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod G'
  let Li : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
    (d⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
      G'.comp ((ContinuousLinearMap.fst ℝ E ℝ).prod 0)))
  let e : (E × ℝ) ≃L[ℝ] E × ℝ := ContinuousLinearEquiv.ofContinuousLinearMap L Li
    (ContinuousLinearMap.ext fun z ↦ by
      refine Prod.ext rfl ?_
      change G' (z.1, d⁻¹ * (z.2 - G' (z.1, 0))) = z.2
      rw [hsplit]; field_simp; ring)
    (ContinuousLinearMap.ext fun z ↦ by
      refine Prod.ext rfl ?_
      change d⁻¹ * (G' z - G' (z.1, 0)) = z.2
      rw [hsplit z]; field_simp; ring)
  let Ψ : E × ℝ → E × ℝ := fun z ↦ (z.1, G z)
  have hΨ : ContDiffAt ℝ ω Ψ (p₀, f p₀) := (analyticAt_fst.prod hG).contDiffAt
  have hΨ' : HasFDerivAt Ψ (e : E × ℝ →L[ℝ] E × ℝ) (p₀, f p₀) := hasFDerivAt_fst.prodMk hG'
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := (hΨ.to_localInverse hΨ' hn).analyticAt
  have h2 : Ψ (p₀, f p₀) = (p₀, 0) := Prod.ext rfl h0.self_of_nhds
  rw [h2] at h1
  have hi : AnalyticAt ℝ (fun p : E ↦ (p, (0 : ℝ))) p₀ := analyticAt_id.prod analyticAt_const
  have h3 : AnalyticAt ℝ (fun p : E ↦ ((hΨ.localInverse hΨ' hn) (p, 0)).2) p₀ :=
    analyticAt_snd.comp (AnalyticAt.comp (g := hΨ.localInverse hΨ' hn) h1 hi)
  refine h3.congr ?_
  let φ := hΨ.toOpenPartialHomeomorph Ψ hΨ' hn
  have h4 : ∀ᶠ p in 𝓝 p₀, (p, f p) ∈ φ.source :=
    (continuousAt_id.prodMk hf).eventually
      (φ.open_source.mem_nhds (hΨ.mem_toOpenPartialHomeomorph_source hΨ' hn))
  filter_upwards [h4, h0] with p hp hp0
  have h5 : φ.symm (φ (p, f p)) = (p, f p) := φ.left_inv hp
  have h6 : φ (p, f p) = (p, 0) := Prod.ext rfl hp0
  rw [h6] at h5
  exact congrArg Prod.snd h5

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
