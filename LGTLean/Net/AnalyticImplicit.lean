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
(`LGT.analyticAt_of_implicit`).
-/

open Filter

open scoped Topology ContDiff

namespace LGT

/-- **The analytic implicit function theorem for one real unknown and a given continuous solution.**
Let `G` be real analytic at `(p₀, f p₀)` with `∂G/∂x ≠ 0` there, where `p` lies in a real Banach
space. If `f` is continuous at `p₀` and `G (p, f p) = 0` for all `p` near `p₀`, then `f` is real
analytic at `p₀`. -/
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

end LGT
