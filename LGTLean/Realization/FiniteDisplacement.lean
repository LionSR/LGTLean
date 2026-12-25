/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupDisplacement
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Finitely many elements of a compact group that move every vector

Let `L` be a unitary representation of a compact group `G` on an inner product space `M`, possibly
of infinite dimension, and let `q(f)` bound the infinitesimal motion of the vector `f`. If the
average of `L(g) f` over the group is orthogonal to `f` and `q(f) ≤ Q ‖f‖`, then `f` is moved by one
of finitely many elements `h` of the group, by a fixed amount:

`‖f‖² ≤ 32 Σ_h (‖f‖² - Re ⟨f, L(h) f⟩)`

(`LGT.RepFunctions.exists_finset_forall_norm_sq_le`). **The elements `h` depend on the group, on `Q`
and on the constant in the bound of the infinitesimal motion only, and not on the representation.**
The representations need not be known, and no statement on dense subgroups is used.

*Proof.* There is a neighbourhood `N` of the identity, the same for all representations, whose
elements move `f` by at most `‖f‖/4` (`LGT.RepFunctions.eventually_forall_norm_sub_le`). Finitely
many translates `h N` cover the group. If all `h` move `f` by less than `‖f‖/4`, then every element
moves `f` by less than `‖f‖/2`, so that `Re ⟨f, L(g) f⟩ > 0` for all `g`, and the average of
`⟨f, L(g) f⟩` is not zero.

## Main definitions

* `LGT.RepFunctions.IsSlowRep` — the hypotheses on a representation.
-/

open Matrix Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace RepFunctions

universe u

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]

open scoped Matrix.Norms.L2Operator in
/-- The representation `L` is isometric, with continuous orbits, trivial where `D` is, and the
one-parameter groups `D(γ(s)) = exp(isX)` move `f` at most with the speed `K ‖X‖ q(f)`. -/
structure IsSlowRep (D : G →* Matrix n n ℂ) (K : ℝ) {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] (L : G →* Module.End ℂ M) (q : M → ℝ) : Prop where
  nonneg : ∀ f, 0 ≤ q f
  norm_apply : ∀ g f, ‖L g f‖ = ‖f‖
  continuous_apply : ∀ f, Continuous fun g ↦ L g f
  eq_one : ∀ g, D g = 1 → L g = 1
  flow : ∀ X γ, IsOneParameter D X γ → ∀ (s : ℝ) (f : M), ‖L (γ s) f - f‖ ≤ K * |s| * ‖X‖ * q f

variable [CompactSpace G] [IsTopologicalGroup G]

open scoped Matrix.Norms.L2Operator in
/-- **The elements near the identity move every vector `f` of every representation by at most
`ε q(f)`**: the neighbourhood does not depend on the representation. -/
theorem eventually_forall_norm_sub_le (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ (M : Type u) [NormedAddCommGroup M] [NormedSpace ℂ M]
      (L : G →* Module.End ℂ M) (q : M → ℝ), IsSlowRep D K L q → ∀ f, ‖L g f - f‖ ≤ ε * q f := by
  let B : ℝ → Set G := fun r ↦ {g | ∀ (M : Type u) [NormedAddCommGroup M] [NormedSpace ℂ M]
    (L : G →* Module.End ℂ M) (q : M → ℝ), IsSlowRep D K L q →
      g ∈ smallMotions L (fun f ↦ ε * q f) r}
  have hq : ∀ {M : Type u} [NormedAddCommGroup M] [NormedSpace ℂ M]
      {L : G →* Module.End ℂ M} {q : M → ℝ}, IsSlowRep D K L q → ∀ f, 0 ≤ ε * q f :=
    fun h f ↦ mul_nonneg hε.le (h.nonneg f)
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_mem_of_isOneParameter hD hU (B := B) (K := K / ε)
    (fun r s hrs g hg M _ _ L q h ↦ smallMotions_mono (hq h) hrs (hg M L q h))
    (fun hg hh M _ _ L q h ↦ mul_mem_smallMotions h.norm_apply (hg M L q h) (hh M L q h))
    (by
      have h1 : {p : ℝ × G | p.2 ∈ B p.1} = ⋂ (M : Type u) (_ : NormedAddCommGroup M)
          (_ : NormedSpace ℂ M) (L : G →* Module.End ℂ M) (q : M → ℝ) (_ : IsSlowRep D K L q),
          {p : ℝ × G | p.2 ∈ smallMotions L (fun f ↦ ε * q f) p.1} := by
        ext p
        simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [h1]
      exact isClosed_iInter fun M ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun L ↦ isClosed_iInter fun q ↦ isClosed_iInter fun h ↦
          isClosed_smallMotions h.continuous_apply)
    (fun g hg M _ _ L q h ↦ mem_smallMotions_zero (h.eq_one g hg)) (div_nonneg hK hε.le)
    (fun X γ hγ s M _ _ L q h f ↦ by
      refine (h.flow X γ hγ s f).trans (le_of_eq ?_)
      field_simp)
  have h1 : ∀ᶠ g in 𝓝 (1 : G), ‖D g - 1‖ < δ :=
    (hD.sub continuous_const).norm.continuousAt.eventually_lt_const (by simpa using hδ)
  filter_upwards [h1] with g hg M _ _ L q h f
  simpa using hsmall g hg M L q h f

/-- **Finitely many elements of the group move every vector**: for all `K` and `Q` there is a finite
set `s ⊆ G` with

`‖f‖² ≤ 32 Σ_{h ∈ s} (‖f‖² - Re ⟨f, L(h) f⟩)`

for every isometric representation `L` on an inner product space with infinitesimal motion bounded
by `K` and `q`, and every `f` with `q(f) ≤ Q ‖f‖` and `∫ ⟨f, L(g) f⟩ dg = 0`. -/
theorem exists_finset_forall_norm_sq_le [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {K : ℝ}
    (hK : 0 ≤ K) (Q : ℝ) :
    ∃ s : Finset G, ∀ (M : Type u) [NormedAddCommGroup M] [InnerProductSpace ℂ M]
      (L : G →* Module.End ℂ M) (q : M → ℝ), IsSlowRep D K L q → ∀ f, q f ≤ Q * ‖f‖ →
        ∫ g, ⟪f, L g f⟫_ℂ ∂μ = 0 →
          ‖f‖ ^ 2 ≤ 32 * ∑ h ∈ s, (‖f‖ ^ 2 - (⟪f, L h f⟫_ℂ).re) := by
  set ε := (4 * (|Q| + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨N, hN, hNo, hN1⟩ := mem_nhds_iff.1 (eventually_forall_norm_sub_le.{u} hD hU hK hε0)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun h : G ↦ (h⁻¹ * ·) ⁻¹' N)
    (fun h ↦ hNo.preimage (continuous_const_mul h⁻¹)) fun g _ ↦
      Set.mem_iUnion.2 ⟨g, by simpa using hN1⟩
  refine ⟨s, fun M _ _ L q h f hf hint ↦ ?_⟩
  by_contra! hcon
  have hf0 : 0 < ‖f‖ := by
    refine (norm_nonneg f).lt_of_ne' fun h0 ↦ ?_
    rw [norm_eq_zero.1 h0] at hcon
    simp at hcon
  -- the motion and the inner product
  have h1 : ∀ g, ‖L g f - f‖ ^ 2 = 2 * (‖f‖ ^ 2 - (⟪f, L g f⟫_ℂ).re) := fun g ↦ by
    have h2 := norm_sub_sq (𝕜 := ℂ) f (L g f)
    rw [norm_sub_rev, h.norm_apply] at h2
    rw [h2]
    change _ - 2 * (⟪f, L g f⟫_ℂ).re + _ = _
    ring
  have h0 : ∀ g, 0 ≤ ‖f‖ ^ 2 - (⟪f, L g f⟫_ℂ).re := fun g ↦ by
    have := h1 g
    have := sq_nonneg ‖L g f - f‖
    linarith
  have h3 : ∀ g ∈ s, ‖L g f - f‖ ≤ ‖f‖ / 4 := fun g hg ↦ by
    have h4 := Finset.single_le_sum (f := fun g ↦ ‖f‖ ^ 2 - (⟪f, L g f⟫_ℂ).re)
      (fun g _ ↦ h0 g) hg
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h1, div_pow]
    norm_num
    linarith
  -- every element moves `f` by at most `‖f‖/2`
  have h5 : ∀ g, ‖f‖ ^ 2 / 2 ≤ (⟪f, L g f⟫_ℂ).re := fun g ↦ by
    obtain ⟨x, hx, hgx⟩ : ∃ x ∈ s, x⁻¹ * g ∈ N := by
      simpa using hs (Set.mem_univ g)
    have h6 : ‖L (x⁻¹ * g) f - f‖ ≤ ‖f‖ / 4 := by
      refine (hN hgx M L q h f).trans ?_
      calc ε * q f ≤ ε * ((|Q| + 1) * ‖f‖) := by
            refine mul_le_mul_of_nonneg_left (hf.trans ?_) hε0.le
            exact mul_le_mul_of_nonneg_right ((le_abs_self Q).trans (by linarith)) hf0.le
        _ = ‖f‖ / 4 := by
            rw [hε]
            field_simp
    have h7 : L g f - f = L x (L (x⁻¹ * g) f - f) + (L x f - f) := by
      rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left, sub_add_sub_cancel]
    have h8 : ‖L g f - f‖ ≤ ‖f‖ / 2 := by
      rw [h7]
      refine (norm_add_le _ _).trans ?_
      rw [h.norm_apply]
      linarith [h3 x hx]
    have h9 := pow_le_pow_left₀ (norm_nonneg _) h8 2
    rw [h1, div_pow] at h9
    linarith [sq_nonneg ‖f‖]
  have hcont : Continuous fun g ↦ ⟪f, L g f⟫_ℂ :=
    continuous_const.inner (h.continuous_apply f)
  have hi : Integrable (fun g ↦ ⟪f, L g f⟫_ℂ) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h10 : ∫ g, (⟪f, L g f⟫_ℂ).re ∂μ = 0 := by
    have := integral_re hi
    rw [hint] at this
    exact this
  have h11 : ∫ _ : G, ‖f‖ ^ 2 / 2 ∂μ ≤ ∫ g, (⟪f, L g f⟫_ℂ).re ∂μ :=
    integral_mono (integrable_const _) hi.re h5
  rw [h10, integral_const, probReal_univ, one_smul] at h11
  linarith [pow_pos hf0 2]

end RepFunctions

end LGT
