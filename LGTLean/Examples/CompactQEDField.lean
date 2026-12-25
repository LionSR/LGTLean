/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDGaussian
import LGTLean.Gauge.Lattices.SquareTorusPoisson

/-!
# The mean electric field of the periodic Gaussian states of compact QED

For the periodic Gaussian states on the `L × L` torus the source prints as the mean electric field
on the link above which the plaquette `p` lies, with `q = p - e₂` the plaquette below it,
`ε_p - ε_q + ⟨M_q - M_p⟩'`, where `⟨·⟩'` is the dual average
(`LGT.CompactQED.dualMean`). This is the curl of the function `ε_p - ⟨M_p⟩'` on the plaquettes
(`LGT.CompactQED.transversalField_horizontal`). It has therefore no divergence and is the
transversal part of the field only: in the presence of static charges it differs from every field
that satisfies the Gauss law (`LGT.CompactQED.exists_transversalField_ne`). The whole field is
obtained by adding the Coulomb field and the constant field of the string between the charges; the
sum is the integer flux `T` of the string plus the curl of the mean heights `-⟨M_p⟩'`
(`LGT.CompactQED.coulombField_add_transversalField`) and satisfies the Gauss law
(`LGT.CompactQED.divergence_coulombField_add_transversalField`).

**Local fix (static part of the field):** the source gives the expression as the expectation value
of the field itself. See `docs/paper-gaps/bezc20_electric_field_static_part.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 680–686 (the decomposition) and
842–846 (the expectation value).

## Main results

* `LGT.CompactQED.transversalField` — the printed expression on all links.
* `LGT.CompactQED.exists_transversalField_ne`,
  `LGT.CompactQED.divergence_coulombField_add_transversalField`.
-/

open Complex Finset

noncomputable section

namespace LGT

namespace CompactQED

open SquareTorus ConstrainedTheta

variable {L : ℕ} [NeZero L] {γ : ZMod L × ZMod L → ℝ}

/-- The dual average of the difference of two heights converges. -/
theorem summable_dualWeight_mul (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) :
    Summable fun M : Based (0 : ZMod L × ZMod L) ↦
      dualWeight γ ε M * ((M : ZMod L × ZMod L → ℤ) p : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_sums hγ h0
  let y : ZMod L × ZMod L → ℂ := Pi.single p 1 - Pi.single 0 1
  have hy : ∑ x, y x = 0 := by simp [y, sum_sub_distrib]
  have hy1 : ∀ x : ZMod L × ZMod L → ℂ, ∑ i, x i * y i = x p - x 0 := fun x ↦ by
    simp [y, mul_sub, sum_sub_distrib, Pi.single_apply]
  have h4 := ((h fun p ↦ (ε p : ℂ)).2.2 y hy).2
  simp only [low_ofReal hγ, hy1] at h4
  have h5 := h4.add ((Complex.summable_ofReal.mpr (summable_dualWeight hγ h0 ε)).mul_right
    ((ε p : ℂ) - ε 0))
  refine Complex.summable_ofReal.mp (h5.congr fun M ↦ ?_)
  have h6 : (M : ZMod L × ZMod L → ℤ) 0 = 0 := M.property
  rw [h6]
  push_cast
  ring

theorem dualMean_sub (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) (p q : ZMod L × ZMod L) :
    dualMean γ ε (fun M ↦ (M q : ℝ) - M p) =
      dualMean γ ε (fun M ↦ (M q : ℝ)) - dualMean γ ε fun M ↦ (M p : ℝ) := by
  simp only [dualMean, mul_sub]
  rw [(summable_dualWeight_mul hγ h0 ε q).tsum_sub (summable_dualWeight_mul hγ h0 ε p), sub_div]

/-- **The printed mean field** on all links: `ε_p - ε_q + ⟨M_q - M_p⟩'` for the two plaquettes `p`
and `q` at the link, `q = p - e₂` for a horizontal link. Source: arXiv:2006.10038v2, lines
842–846, with the vertical links "analogously". -/
def transversalField (γ ε : ZMod L × ZMod L → ℝ) : (ZMod L × ZMod L) × Bool → ℝ
  | (v, false) => ε v - ε (v.1, v.2 - 1) + dualMean γ ε fun M ↦ (M (v.1, v.2 - 1) : ℝ) - M v
  | (v, true) => ε (v.1 - 1, v.2) - ε v + dualMean γ ε fun M ↦ (M v : ℝ) - M (v.1 - 1, v.2)

/-- The printed field is a curl. -/
theorem transversalField_eq_curl (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) :
    transversalField γ ε = curl fun p ↦ ε p - dualMean γ ε fun M ↦ (M p : ℝ) := by
  funext ⟨v, b⟩
  cases b <;> simp only [transversalField, dualMean_sub hγ h0, curl_horizontal, curl_vertical] <;>
    ring

/-- **The printed field has no divergence.** -/
theorem isDivergenceFree_transversalField (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) : (squareTorus L).IsDivergenceFree (transversalField γ ε) := by
  rw [transversalField_eq_curl hγ h0]
  exact isDivergenceFree_curl _

/-- **The printed field is not the whole field**: in the presence of static charges it differs on
some link from every field with the divergence of the charges, in particular from the mean field of
every state that satisfies the Gauss law. -/
theorem exists_transversalField_ne (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) {Q : ZMod L × ZMod L → ℝ} (hQ : Q ≠ 0)
    {F : (ZMod L × ZMod L) × Bool → ℝ} (hF : ∀ v, (squareTorus L).divergence F v = Q v) :
    ∃ e, transversalField γ ε e ≠ F e := by
  by_contra! h
  refine hQ (funext fun v ↦ ?_)
  rw [← hF, ← funext h]
  exact isDivergenceFree_transversalField hγ h0 ε v

/-- **The whole mean field**: the Coulomb field, the constant field and the printed field add up to
the static flux `T` plus the curl of the mean heights `-⟨M⟩'`. Source: arXiv:2006.10038v2, lines
680–686. -/
theorem coulombField_add_transversalField (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    {T : (ZMod L × ZMod L) × Bool → ℝ} {φ ε : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) :
    coulombField φ + meanField (mean T) + transversalField γ ε =
      T + curl fun p ↦ -dualMean γ ε fun M ↦ (M p : ℝ) := by
  have h : (fun p ↦ ε p - dualMean γ ε fun M ↦ (M p : ℝ)) =
      ε + fun p ↦ -dualMean γ ε fun M ↦ (M p : ℝ) := by
    funext p
    simp only [Pi.add_apply, sub_eq_add_neg]
  rw [transversalField_eq_curl hγ h0, h, map_add]
  conv_rhs => rw [eq_coulombField_add_curl_add_meanField hφ hε]
  abel

/-- **The whole mean field satisfies the Gauss law.** -/
theorem divergence_coulombField_add_transversalField (hγ : ∀ k, γ (-k) = γ k)
    (h0 : ∀ k ≠ 0, 0 < γ k) {T : (ZMod L × ZMod L) × Bool → ℝ} {φ ε : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) (v : ZMod L × ZMod L) :
    (squareTorus L).divergence (coulombField φ + meanField (mean T) + transversalField γ ε) v =
      (squareTorus L).divergence T v := by
  have h1 := isDivergenceFree_curl (fun p ↦ -dualMean γ ε fun M ↦ (M p : ℝ)) v
  rw [coulombField_add_transversalField hγ h0 hφ hε]
  rw [divergence_apply] at h1 ⊢
  rw [divergence_apply]
  simp only [Pi.add_apply]
  linear_combination h1

end CompactQED

end LGT
