/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.ZNLimitSpectrum

/-!
# Changes of basis labels and of the zero of energy

Consider operators on finitely supported vectors. A bijection of labels
can intertwine two operators up to a scalar on just one sector. Every
Rayleigh bound on that sector then moves by the same scalar. This also
describes what happens in an index beyond the dimension of a sector,
where the set of bounds is empty.

The argument applies to the sector min–max values of
`LGTLean/Examples/ZNLimitSpectrum.lean` and requires no lattice structure.
-/

open Finset ManyBody

namespace LGT.Compression

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {T : Module.End ℂ (X →₀ ℂ)} {T' : Module.End ℂ (Y →₀ ℂ)}
    {S : Set X} {S' : Set Y} {k : ℕ} {a c : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- Reindex the first argument of the algebraic inner product on finitely supported vectors. -/
theorem inner_reindex (e : X ≃ Y) (x : X →₀ ℂ) (z : Y →₀ ℂ) :
    basisInner Finsupp.basisSingleOne (x.equivMapDomain e) z =
      ∑ i ∈ x.support, star (x i) * z (e i) := by
  rw [basisInner_eq_sum _ (Finset.Subset.refl _)]
  change (∑ j ∈ x.support.map e.toEmbedding, star (x (e.symm j)) * z j) = _
  rw [sum_map]
  simp

/-- Transport a Rayleigh bound when the operator changes by a constant
on the sector spanned by the chosen labels. -/
theorem add_mem_minMaxBounds_of_reindex (e : X ≃ Y) (hS : Set.MapsTo e S S')
    (hT : ∀ x : X →₀ ℂ, (∀ i ∉ S, x i = 0) →
      ∀ i, T' (x.equivMapDomain e) (e i) = T x i + c * x i)
    (ha : a ∈ minMaxBounds T S k) : a + c ∈ minMaxBounds T' S' k := by
  rw [minMaxBounds_eq_minMaxBoundsOn] at ha ⊢
  obtain ⟨W, hW, hk, hr⟩ := ha
  let U : (X →₀ ℂ) ≃ₗ[ℂ] (Y →₀ ℂ) := Finsupp.domLCongr e
  refine ⟨W.map U.toLinearMap, ?_, (LinearEquiv.finrank_map_eq U W).trans hk, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Finsupp.mem_supported]
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (show j ∈ x.support.map e.toEmbedding from hj)
    exact hS ((Finsupp.mem_supported ℂ x).mp (hW hx) hi)
  · rintro _ ⟨x, hx, rfl⟩
    have hu : U.toLinearMap x = x.equivMapDomain e := rfl
    have hv (i : X) : (x.equivMapDomain e) (e i) = x i := congrArg x (e.symm_apply_apply i)
    have ht := hT x ((Finsupp.mem_supported' ℂ x).mp (hW hx))
    have h := hr x hx
    rw [basisInner_eq_sum _ (Finset.Subset.refl _), basisInner_eq_sum _ (Finset.Subset.refl _)] at h
    change (∑ i ∈ x.support, star (x i) * T x i).re ≤
      a * (∑ i ∈ x.support, star (x i) * x i).re at h
    rw [hu, inner_reindex, inner_reindex]
    simp_rw [ht, hv, mul_add, mul_left_comm (star _) (c : ℂ)]
    rw [sum_add_distrib, ← mul_sum, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_mul]
    exact add_le_add_left h _

/-- Transport any min–max value for which the source has trial spaces
of the required dimension and the target has a lower bound. -/
theorem minMaxValue_le_add_of_reindex (e : X ≃ Y) (hS : Set.MapsTo e S S')
    (hT : ∀ x : X →₀ ℂ, (∀ i ∉ S, x i = 0) →
      ∀ i, T' (x.equivMapDomain e) (e i) = T x i + c * x i)
    (hne : (minMaxBounds T S k).Nonempty) (hb : BddBelow (minMaxBounds T' S' k)) :
    minMaxValue T' S' k ≤ minMaxValue T S k + c := by
  refine sub_le_iff_le_add.mp (le_csInf hne fun a ha ↦ sub_le_iff_le_add.mpr ?_)
  exact csInf_le hb (add_mem_minMaxBounds_of_reindex e hS hT ha)

end LGT.Compression
