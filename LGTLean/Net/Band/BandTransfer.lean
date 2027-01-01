/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.Band.TransportStep
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Transport of an entire band

A bound on the error in transferring vectors between subspaces is
additive under composition. A spectral intertwiner between nearby
Hamiltonians gives such a bound, with no factor for the number of
levels. This is a finite-dimensional consequence of the spectral filter,
used here in place of differentiating the projection as in
arXiv:1102.0842, Proposition 2.4.
-/

open Matrix ManyBody SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT

variable {n : Type*} [Fintype n] [DecidableEq n]
  {W W' W'' : Submodule ℂ (EuclideanSpace ℂ n)}
  {U V H G : Matrix n n ℂ} {ε ε' : ℝ}

/-- Every vector in the first subspace goes within a relative error
`ε` of a vector of no larger norm in the second subspace. -/
def Transfers (U : Matrix n n ℂ) (W W' : Submodule ℂ (EuclideanSpace ℂ n))
    (ε : ℝ) : Prop :=
  ∀ x ∈ W, ∃ y ∈ W', ‖y‖ ≤ ‖x‖ ∧ ‖toEuclideanLin U x - y‖ ≤ ε * ‖x‖

theorem Transfers.one (W : Submodule ℂ (EuclideanSpace ℂ n)) : Transfers 1 W W 0 := by
  intro x hx
  exact ⟨x, hx, le_rfl, by simp⟩

theorem Transfers.mono (h : Transfers U W W' ε) (he : ε ≤ ε') : Transfers U W W' ε' := by
  intro x hx
  obtain ⟨y, hy, hn, hxy⟩ := h x hx
  exact ⟨y, hy, hn, hxy.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem norm_toEuclideanLin_le_of_contraction (hU : ‖U‖ ≤ 1) (x : EuclideanSpace ℂ n) :
    ‖toEuclideanLin U x‖ ≤ ‖x‖ :=
  (Matrix.norm_toEuclideanLin_apply_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)

theorem Transfers.comp (h : Transfers U W W' ε) (h' : Transfers V W' W'' ε')
    (hV : ‖V‖ ≤ 1) (he : 0 ≤ ε') : Transfers (V * U) W W'' (ε + ε') := by
  intro x hx
  obtain ⟨y, hy, hn, hxy⟩ := h x hx
  obtain ⟨z, hz, hm, hyz⟩ := h' y hy
  refine ⟨z, hz, hm.trans hn, ?_⟩
  rw [toEuclideanLin_mul_apply, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin V y) _).trans
    (add_le_add ?_ (hyz.trans (mul_le_mul_of_nonneg_left hn he)))
  rw [← map_sub]
  exact (norm_toEuclideanLin_le_of_contraction hV _).trans hxy

/-- Approximating a map into a subspace by a contraction suffices. Project
after applying the contraction to keep the norm from growing. -/
theorem transfers_of_mapsTo {K : Matrix n n ℂ}
    (hK : ∀ x ∈ W, toEuclideanLin K x ∈ W')
    (hU : ‖U‖ ≤ 1) (he : ‖K - U‖ ≤ ε) : Transfers U W W' ε := by
  intro x hx
  let z := toEuclideanLin U x
  refine ⟨W'.starProjection z, W'.starProjection_apply_mem z,
    (W'.norm_starProjection_apply_le z).trans (norm_toEuclideanLin_le_of_contraction hU x), ?_⟩
  rw [Submodule.starProjection_minimal]
  refine le_trans (ciInf_le ?_ (⟨toEuclideanLin K x, hK _ hx⟩ : W')) ?_
  · exact ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have h := (Matrix.norm_toEuclideanLin_apply_le (K - U) x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg x))
  rw [map_sub, LinearMap.sub_apply, norm_sub_rev] at h
  exact h


namespace IsGappedVacua

variable {J J' : Type*} [Nonempty J] {v : J → EuclideanSpace ℂ n}
  {v' : J' → EuclideanSpace ℂ n} {E E' δ Δ δ' Δ' s : ℝ} {p : ℕ}

local notation "L" => Submodule.span ℂ (Set.range v)
local notation "L'" => Submodule.span ℂ (Set.range v')

/-- Variation of the lower edge when only enclosing intervals are given. -/
theorem lowerEdge_le_add_norm (h : IsGappedVacua H v E δ Δ)
    (h' : IsGappedVacua G v' E' δ' Δ') (hΔ' : 0 ≤ Δ') :
    E' ≤ E + δ + ‖H - G‖ := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hn := h.orthonormal.norm_eq_one j
  have ha := h.energy_le (v j) (Submodule.subset_span (Set.mem_range_self _))
  have hb := h'.le_inner hΔ' (v j)
  have hc := (Complex.re_le_norm ⟪v j, toEuclideanLin (G - H) (v j)⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)))
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, norm_sub_rev G H] at hc
  rw [hn] at ha hb hc
  linarith

/-- A filter with compact Fourier support maps the whole upper argument
band into the first band. The two bands can have different ranks. -/
theorem filteredIntertwiner_maps_span (h : IsGappedVacua H v E δ Δ)
    (h' : IsGappedVacua G v' E' δ' Δ') (hδ : δ < Δ) (hΔ' : 0 ≤ Δ')
    (hp : 1 ≤ p) (hs : 0 < s) (hsep : δ + δ' + ‖H - G‖ + s ≤ Δ)
    (hv' : ∀ j, ∃ e : ℝ, toEuclideanLin G (v' j) = (e : ℂ) • v' j ∧ e ≤ E' + δ') :
    ∀ x ∈ L', toEuclideanLin (filteredIntertwiner p s H G) x ∈ L := by
  have hlow := h.lowerEdge_le_add_norm h' hΔ'
  suffices (L') ≤ (L).comap (toEuclideanLin (filteredIntertwiner p s H G)) from
    fun _ hx ↦ this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨e, he, he'⟩ := hv' j
  exact h.filteredIntertwiner_mem hδ hp hs h'.isHermitian he (by linarith)

end IsGappedVacua

end LGT
