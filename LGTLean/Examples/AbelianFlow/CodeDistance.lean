/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CutAverage
import LGTLean.Examples.AbelianFlow.Preparation
import LGTLean.Net.SpectralFlow.Distance

/-!
# Two-sided bounds on the detection distance

At fixed accuracy the smallest support on which a contraction acts nonscalarly on the band
has size between a constant times `L` and a constant times `L log(L)^(1/α)`. The lower bound
is uniform over arbitrary supports. For the upper bound a thin winding strip suffices. At the
same time squares occupying any fixed fraction below one of the side are protected with
stretched-exponential accuracy. The same band also obeys a preparation bound for arbitrary
states of short correlation range.
-/

open Finset ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {A c α ε : ℝ}

/-- Detection, winding transitions and preparation using common locality constants. -/
structure HasCodeBounds (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop where
  prefactor_pos : 0 < A
  rate_pos : 0 < c
  exponent_pos : 0 < α
  buffered : HasBufferedOrder W A c α
  sparse : HasSparseOrder W A c α
  strip : HasStripTransition W A c α
  preparation : HasPreparationBound W A c α
  dyadic : HasDyadicPreparation W A c α

/-- Joint prefactor including the two localization errors in a connected correlation. -/
def codePrefactor (p : ℕ) (s M : ℝ) : ℝ := orderPrefactor s M + 40 * localizationCost p s 8 2 M

/-- **From a gap along the ray to both sides of the distance estimate.** -/
theorem HasRayGap.codeBounds [CommGroup G] [Nontrivial G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasCodeBounds (Submodule.span ℂ (Set.range w)) (codePrefactor p s M)
      (rate p s 8 2 M / 2) (kernelExponent p) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hc := rate_pos hp hs 8 2 hM0
  have hα := kernelExponent_pos hp
  have ho := orderPrefactor_pos s M
  have hl : 0 < localizationCost p s 8 2 M := mul_pos (by positivity)
    (weightMass_pos (by norm_num) _ (half_pos hc) hα)
  have hA : 0 < codePrefactor p s M := by unfold codePrefactor; positivity
  obtain ⟨hprep, hdy⟩ := hgap.preparation hp hs hM
  refine ⟨hA, half_pos hc, hα, ?_, ?_, ?_, ?_, ?_⟩
  · intro z r R hR O hO
    refine (hgap.bufferedOrder hp hs hM z r R hR O hO).mono ?_
    have h1 : orderPrefactor s M ≤ codePrefactor p s M := by unfold codePrefactor; linarith
    have h2 := half_le_self hc.le
    gcongr
  · intro R r hR O hO
    refine (hgap.sparseOrder hp hs hM R r hR O hO).mono ?_
    have h1 : 4 * localizationCost p s 8 2 M ≤ codePrefactor p s M := by
      unfold codePrefactor
      linarith
    gcongr
  · intro x r
    obtain ⟨O, hO, hn, v, hv, y, hy, hv1, hy1, horth, he⟩ := hgap.stripTransition hp hs hM x r
    refine ⟨O, hO, hn, v, hv, y, hy, hv1, hy1, horth, he.trans ?_⟩
    have h1 : localizationCost p s 8 2 M ≤ codePrefactor p s M := by unfold codePrefactor; linarith
    gcongr
  · exact hprep.mono (le_add_of_nonneg_left ho.le)
  · exact hdy.mono (by unfold codePrefactor; linarith)

namespace HasCodeBounds

/-- Every support of `m` links has compression error at most `A m / L`. -/
theorem linear (h : HasCodeBounds W A c α) (R : Finset (TorusLink L L))
    (O : LinkMatrix G L) (hO : O ∈ (linkNet G L).region R) (hn : ‖O‖ ≤ 1) :
    ScalarCompression W O (A / L * R.card) := by
  have h1 := h.sparse R 0 (by simp) O hO
  rw [Nat.cast_zero, Real.zero_rpow h.exponent_pos.ne', mul_zero, neg_zero,
    Real.exp_zero, mul_one] at h1
  have := h.prefactor_pos
  exact h1.mono ((mul_le_of_le_one_right (by positivity) hn).trans_eq (by ring))

/-- **An explicit two-sided estimate at any tolerance below one half.** The lower bound
is linear in the side length for each fixed tolerance. The upper bound is the area of a
strip with the explicit logarithmic-power buffer. -/
theorem distance (h : HasCodeBounds W A c α) (hε : 0 < ε) (hε' : 2 * ε < 1) :
    let d := detectionDistance (fun _ : TorusLink L L ↦ G) W ε
    ε / A * L < d ∧ d ≤ (2 * requiredBuffer A c α ε L - 1) * L * 2 := by
  let r := requiredBuffer A c α ε L
  obtain ⟨O, hO, hn, v, hv, w, hw, hv1, hw1, horth, he⟩ := h.strip 0 r
  have h1 := (requiredBuffer_le_iff h.prefactor_pos h.rate_pos h.exponent_pos hε L r).1 le_rfl
  have h2 : (windingStrip (0 : ZMod L) r).card ∈ failureSizes (fun _ : TorusLink L L ↦ G) W ε :=
    ⟨_, rfl, O, hO, hn, not_scalarCompression_of_transition hv hw hv1 hw1 horth
      (he.trans h1) (by linarith)⟩
  have h3 := detectionDistance_bounds (C := A / L) h.linear h2
  refine ⟨?_, h3.2.trans (card_windingStrip_le ..)⟩
  have hA := h.prefactor_pos
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have h4 := h3.1
  rw [div_mul_eq_mul_div, lt_div_iff₀ hL] at h4
  rw [div_mul_eq_mul_div, div_lt_iff₀ hA, mul_comm _ A]
  exact h4

end HasCodeBounds

end LGT.AbelianFields

end
