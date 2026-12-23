/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SpectralProjection
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The inverse of a commutator across a spectral gap

Let `H₀` be a self-adjoint element of a C*-algebra and `p₀` its spectral projection for a
separated part of the spectrum. On block-off-diagonal elements the commutator `[H₀, ·]` is
invertible. `ManyBody.IsGapInverse p₀ H₀ κ L` says that `L` is this inverse, extended by zero to
the block-diagonal elements, with the bound `‖L X‖ ≤ κ ‖X‖`; the Schrieffer–Wolff series is
constructed from such an `L` alone (`LGTLean.Net.SchriefferWolff.Series`), so that everything
proved there holds for any position of the two parts of the spectrum, with the constant `κ` that
is available.

This file constructs `L` with `κ = 1 / Δ` when one part of the spectrum lies in a ball and the
other outside the concentric ball of radius larger by `Δ` (`ManyBody.exists_isGapInverse`), in
particular for the part of the spectrum in any interval
(`ManyBody.exists_isGapInverse_of_ordConnected`). For two parts in general position the best
constant is not `1 / Δ` (`Matrix.InterlacedSylvester.counterexample` in QICLean is a
counterexample) but `π / (2 Δ)`; `ManyBody.exists_isGapInverse_of_hasSpectralGap`, in
`LGTLean.Net.SchriefferWolff.GeneralGapInverse`, gives `12 / (π Δ)`. If `H₀` generates a periodic
evolution, `π / (2 Δ)` is the constant of `LGT.PeriodicAverage`.

The proof solves `(H₀ - c) Y - Y (H₀ - c) = p₀ X (1 - p₀)` by the geometric series
`Y = -Σ_n ((H₀ - c) p₀)ⁿ p₀ X gⁿ⁺¹`, with `g` the inverse of `H₀ - c` on `1 - p₀`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `L0inv` (line 931) and `L0inv'` (line 943), where `L` is given by the matrix
elements `⟨i|𝒪(X)|j⟩ / (E_i - E_j)` in an eigenbasis of `H₀`. The source notes
`|E_i - E_j| ≥ Δ`, and states no bound on the norm of `L`.

## Main definitions

* `ManyBody.IsGapInverse` — `L` inverts `[H₀, ·]` on the block-off-diagonal elements.

## Main results

* `ManyBody.IsGapInverse.eq_iff` — `L X` is the only block-off-diagonal solution of
  `[H₀, Y] = 𝒪(X)`.
* `ManyBody.IsGapInverse.apply_star` — `L (X*) = -(L X)*`.
* `ManyBody.exists_isGapInverse`, `ManyBody.exists_isGapInverse_of_ordConnected` — existence,
  with `κ = 1 / Δ`.
-/

open Set

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] {p₀ H₀ X Y : A} {κ : ℝ} {L : A →L[ℂ] A}

/-- **The inverse of the commutator with `H₀` on the block-off-diagonal elements**, extended by
zero to the block-diagonal ones, with norm at most `κ`. Source: arXiv:1105.0675, `L0inv` and
`L0inv'`, lines 931–946. -/
structure IsGapInverse (p₀ H₀ : A) (κ : ℝ) (L : A →L[ℂ] A) : Prop where
  /-- The values are block-off-diagonal. -/
  isOffDiag (X : A) : IsOffDiag p₀ (L X)
  /-- `[H₀, L X] = 𝒪(X)`. -/
  lie_apply (X : A) : ⁅H₀, L X⁆ = offDiag p₀ X
  /-- `L [H₀, Y] = Y` for block-off-diagonal `Y`. -/
  apply_lie (Y : A) (hY : IsOffDiag p₀ Y) : L ⁅H₀, Y⁆ = Y
  /-- `‖L X‖ ≤ κ ‖X‖`. -/
  norm_le (X : A) : ‖L X‖ ≤ κ * ‖X‖

namespace IsGapInverse

variable (hL : IsGapInverse p₀ H₀ κ L)
include hL

/-- `L X` depends only on the block-off-diagonal part of `X`. -/
theorem apply_offDiag (X : A) : L (offDiag p₀ X) = L X := by
  rw [← hL.lie_apply, hL.apply_lie _ (hL.isOffDiag X)]

theorem apply_eq_zero (hp : IsIdempotentElem p₀) (hX : Commute p₀ X) : L X = 0 := by
  rw [← hL.apply_offDiag, offDiag_eq_zero hp hX, map_zero]

/-- `L X` is the only block-off-diagonal solution `Y` of `[H₀, Y] = 𝒪(X)`. -/
theorem eq_iff (hY : IsOffDiag p₀ Y) : L X = Y ↔ ⁅H₀, Y⁆ = offDiag p₀ X :=
  ⟨fun h ↦ h ▸ hL.lie_apply X, fun h ↦ by rw [← hL.apply_offDiag, ← h, hL.apply_lie Y hY]⟩

/-- `L` maps self-adjoint elements to antihermitian ones. Source: arXiv:1105.0675, line 947. -/
theorem apply_star (hp : IsSelfAdjoint p₀) (hH : IsSelfAdjoint H₀) (X : A) :
    L (star X) = -star (L X) := by
  have h1 : IsOffDiag p₀ (star (L X)) := by
    have := congrArg star (hL.isOffDiag X)
    rwa [star_add, star_mul, star_mul, hp.star_eq, add_comm] at this
  rw [hL.eq_iff h1.neg, ← star_offDiag hp, ← hL.lie_apply, Ring.lie_def, Ring.lie_def, star_sub,
    star_mul, star_mul, hH.star_eq]
  noncomm_ring

theorem mono {κ' : ℝ} (h : κ ≤ κ') : IsGapInverse p₀ H₀ κ' L :=
  { hL with norm_le := fun X ↦ (hL.norm_le X).trans (by gcongr) }

theorem one_sub : IsGapInverse (1 - p₀) H₀ κ L where
  isOffDiag X := (hL.isOffDiag X).one_sub
  lie_apply X := by
    rw [hL.lie_apply, offDiag, offDiag, sub_sub_cancel]
    exact add_comm _ _
  apply_lie Y hY := hL.apply_lie Y (by simpa using hY.one_sub)
  norm_le := hL.norm_le

end IsGapInverse

/-! ### Existence -/

/-- The equation `Y - u Y v = Z` for `‖u‖ ‖v‖ < 1`, by the geometric series. -/
private theorem exists_geometric (u v : A) (h : ‖u‖ * ‖v‖ < 1) :
    ∃ N : A →L[ℂ] A, ∀ Z, N Z - u * N Z * v = Z ∧ (1 - ‖u‖ * ‖v‖) * ‖N Z‖ ≤ ‖Z‖ := by
  set T : A →L[ℂ] A := ContinuousLinearMap.mulLeftRight ℂ A u v
  have hT : ‖T‖ < 1 := (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ A u v).trans_lt h
  refine ⟨∑' n : ℕ, T ^ n, fun Z ↦ ?_⟩
  have h1 : ((1 - T) * ∑' n : ℕ, T ^ n) Z = Z := by
    rw [mul_neg_geom_series T hT]
    rfl
  have h2 : ∀ W, T W = u * W * v := fun W ↦ ContinuousLinearMap.mulLeftRight_apply ℂ A u v W
  set N := ∑' n : ℕ, T ^ n
  have h3 : N Z - u * N Z * v = Z := by
    rw [← h2]
    exact h1
  refine ⟨h3, ?_⟩
  have h4 : ‖u * N Z * v‖ ≤ ‖u‖ * ‖v‖ * ‖N Z‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans_eq (by ring))
  have h5 : ‖N Z‖ ≤ ‖Z‖ + ‖u * N Z * v‖ := by
    nth_rw 1 [← sub_add_cancel (N Z) (u * N Z * v)]
    rw [h3]
    exact norm_add_le _ _
  linarith

/-- The construction for one configuration: `(H₀ - c) p₀` has norm at most `r`, and `H₀ - c` is
invertible on `1 - p₀` with an inverse of norm at most `1 / R`. -/
private theorem exists_aux (hp : IsStarProjection p₀) (hH : IsSelfAdjoint H₀)
    (hc : Commute p₀ H₀) {c r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (h1 : ‖(H₀ - algebraMap ℝ A c) * p₀‖ ≤ r) {g : A}
    (hg : (H₀ - algebraMap ℝ A c) * g = 1 - p₀) (hg' : g * (H₀ - algebraMap ℝ A c) = 1 - p₀)
    (hgn : ‖g‖ ≤ R⁻¹) : ∃ L : A →L[ℂ] A, IsGapInverse p₀ H₀ (R - r)⁻¹ L := by
  have hR : 0 < R := hr.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hcomm : ∀ Y : A, (H₀ - algebraMap ℝ A c) * Y - Y * (H₀ - algebraMap ℝ A c) = ⁅H₀, Y⁆ := by
    intro Y
    rw [sub_mul, mul_sub, Algebra.commutes c Y, Ring.lie_def]
    abel
  set b := H₀ - algebraMap ℝ A c with hb
  have hcb : Commute p₀ b := hc.sub_right (Algebra.commutes c p₀).symm
  set q := 1 - p₀ with hq
  have hpp : p₀ * p₀ = p₀ := hp.isIdempotentElem
  have hqq : q * q = q := hp.one_sub.isIdempotentElem
  have hpq : p₀ * q = 0 := hp.mul_one_sub_self
  have hqp : q * p₀ = 0 := hp.one_sub_mul_self
  have hbq : b * q = q * b := ((Commute.one_right b).sub_right hcb.symm).eq
  -- uniqueness
  have huniq : ∀ Z, IsOffDiag p₀ Z → ⁅H₀, Z⁆ = 0 → Z = 0 := by
    have hleft : ∀ Z, IsOffDiag p₀ Z → ⁅H₀, Z⁆ = 0 → p₀ * Z = 0 := by
      intro Z hZ h0
      have h2 := mul_norm_le_norm_sylvester (a := b) (b := b) (c := 0) (e := p₀) (f := q) (g := g)
        (x := p₀ * Z) (r := r) hR (by rwa [sub_zero]) (by rw [← mul_assoc, hpp])
        (by rw [hZ.mul_left_eq, mul_assoc, hqq]) (by rw [sub_zero, hg]) hgn (Commute.zero_left _)
      have h3 : b * (p₀ * Z) - p₀ * Z * b = p₀ * ⁅H₀, Z⁆ := by
        rw [← hcomm, ← mul_assoc, ← hcb.eq]
        noncomm_ring
      rw [h3, h0, mul_zero, norm_zero] at h2
      have h4 : ‖p₀ * Z‖ ≤ 0 := by
        by_contra! h5
        exact absurd h2 (not_le.mpr (mul_pos hRr h5))
      exact norm_le_zero_iff.mp h4
    intro Z hZ h0
    have hZs : IsOffDiag p₀ (star Z) := by
      have := congrArg star hZ
      rwa [star_add, star_mul, star_mul, hp.isSelfAdjoint.star_eq, add_comm] at this
    have h0s : ⁅H₀, star Z⁆ = 0 := by
      have := congrArg star h0
      rw [Ring.lie_def, star_sub, star_mul, star_mul, hH.star_eq, star_zero] at this
      rw [Ring.lie_def, ← neg_sub, this, neg_zero]
    have h2 := congrArg star (hleft _ hZs h0s)
    rw [star_mul, star_star, hp.isSelfAdjoint.star_eq, star_zero] at h2
    rw [← hZ, hleft Z hZ h0, h2, add_zero]
  -- the inverse on the block `1 - p₀`, compressed to it
  set g₁ := q * g * q with hg₁
  have hgn₁ : ‖g₁‖ ≤ R⁻¹ :=
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp.one_sub.norm_le).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.one_sub.norm_le)))).trans
      hgn
  have hbg : b * g₁ = q := by
    rw [hg₁, ← mul_assoc, ← mul_assoc, hbq, mul_assoc q b, hg, hqq, hqq]
  have hgb : g₁ * b = q := by
    rw [hg₁, mul_assoc, ← hbq, ← mul_assoc, mul_assoc q g b, hg', hqq, hqq]
  have hqg : q * g₁ = g₁ := by rw [hg₁, ← mul_assoc, ← mul_assoc, hqq]
  have hgq : g₁ * q = g₁ := by rw [hg₁, mul_assoc, hqq]
  have hprod : ‖b * p₀‖ * ‖g₁‖ ≤ r / R := by
    rw [div_eq_mul_inv]
    exact mul_le_mul h1 hgn₁ (norm_nonneg _) hr
  have hlt : r / R < 1 := (div_lt_one hR).mpr hrR
  obtain ⟨N₁, hN₁⟩ := exists_geometric (b * p₀) g₁ (hprod.trans_lt hlt)
  obtain ⟨N₂, hN₂⟩ := exists_geometric g₁ (b * p₀) ((mul_comm _ _).trans_lt (hprod.trans_lt hlt))
  -- the bound of a block
  have hbound : ∀ {y z w : A}, (1 - ‖b * p₀‖ * ‖g₁‖) * ‖y‖ ≤ ‖z‖ → ‖z‖ ≤ ‖w‖ * R⁻¹ →
      ‖y‖ ≤ (R - r)⁻¹ * ‖w‖ := by
    intro y z w h2 h3
    have h4 : (1 - r / R) * ‖y‖ ≤ ‖w‖ * R⁻¹ :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)).trans (h2.trans h3)
    have h5 : (1 - r / R) = (R - r) * R⁻¹ := by field_simp
    rw [h5, mul_right_comm] at h4
    have h6 := le_of_mul_le_mul_right h4 (inv_pos.mpr hR)
    rw [inv_mul_eq_div, le_div_iff₀ hRr, mul_comm]
    exact h6
  set F : A →L[ℂ] A := -(N₁.comp (ContinuousLinearMap.mulLeftRight ℂ A p₀ g₁)) with hF
  set G : A →L[ℂ] A := N₂.comp (ContinuousLinearMap.mulLeftRight ℂ A g₁ p₀) with hG
  have hFe : ∀ X, F X - b * p₀ * F X * g₁ = -(p₀ * X * g₁) := by
    intro X
    have h2 := (hN₁ (p₀ * X * g₁)).1
    have h3 : F X = -N₁ (p₀ * X * g₁) := rfl
    rw [h3, mul_neg, neg_mul, ← neg_sub', h2]
  have hGe : ∀ X, G X - g₁ * G X * (b * p₀) = g₁ * X * p₀ := fun X ↦ (hN₂ (g₁ * X * p₀)).1
  have hFp : ∀ X, p₀ * F X = F X := by
    intro X
    have h2 := eq_add_of_sub_eq (hFe X)
    rw [h2, mul_add, mul_neg, ← mul_assoc p₀ (b * p₀ * F X), ← mul_assoc p₀ (b * p₀),
      ← mul_assoc p₀ b, hcb.eq, mul_assoc b, hpp, ← mul_assoc p₀ (p₀ * X), ← mul_assoc p₀ p₀, hpp]
  have hFq : ∀ X, F X * q = F X := by
    intro X
    have h2 := eq_add_of_sub_eq (hFe X)
    rw [h2, add_mul, neg_mul, mul_assoc _ g₁ q, mul_assoc _ g₁ q, hgq]
  have hGq : ∀ X, q * G X = G X := by
    intro X
    have h2 := eq_add_of_sub_eq (hGe X)
    rw [h2, mul_add, ← mul_assoc q (g₁ * X), ← mul_assoc q g₁, ← mul_assoc q (g₁ * G X),
      ← mul_assoc q g₁, hqg]
  have hGp : ∀ X, G X * p₀ = G X := by
    intro X
    have h2 := eq_add_of_sub_eq (hGe X)
    rw [h2, add_mul, mul_assoc _ p₀ p₀, hpp, mul_assoc _ (b * p₀) p₀, mul_assoc b, hpp]
  have hFb : ∀ X, b * F X - F X * b = p₀ * X * q := by
    intro X
    have h2 := congrArg (· * b) (hFe X)
    simp only [sub_mul, neg_mul] at h2
    rw [mul_assoc _ g₁ b, mul_assoc _ g₁ b, hgb, mul_assoc _ (F X) q, hFq, mul_assoc b, hFp] at h2
    rw [← neg_sub, h2, neg_neg]
  have hGb : ∀ X, b * G X - G X * b = q * X * p₀ := by
    intro X
    have h2 := congrArg (b * ·) (hGe X)
    simp only [mul_sub] at h2
    rw [← mul_assoc b (g₁ * X), ← mul_assoc b g₁, ← mul_assoc b (g₁ * G X), ← mul_assoc b g₁,
      hbg, hGq, ← hcb.eq, ← mul_assoc, hGp] at h2
    exact h2
  refine ⟨F + G, ?_⟩
  have hLe : ∀ X, (F + G) X = F X + G X := fun _ ↦ rfl
  have hoff : ∀ X, IsOffDiag p₀ ((F + G) X) := by
    intro X
    have h2 : p₀ * G X = 0 := by rw [← hGq, ← mul_assoc, hpq, zero_mul]
    have h3 : F X * p₀ = 0 := by rw [← hFq, mul_assoc, hqp, mul_zero]
    rw [IsOffDiag, hLe, mul_add, add_mul, hFp, h2, h3, hGp, add_zero, zero_add]
  have hlie : ∀ X, ⁅H₀, (F + G) X⁆ = offDiag p₀ X := by
    intro X
    rw [← hcomm, hLe, mul_add, add_mul, add_sub_add_comm, hFb, hGb, offDiag]
  refine ⟨hoff, hlie, fun Y hY ↦ ?_, fun X ↦ ?_⟩
  · have h2 : IsOffDiag p₀ ⁅H₀, Y⁆ := hY.lie_left hc
    refine sub_eq_zero.mp (huniq _ ((hoff _).sub hY) ?_)
    have h3 : ∀ U W : A, ⁅H₀, U - W⁆ = ⁅H₀, U⁆ - ⁅H₀, W⁆ := fun U W ↦ by
      simp only [Ring.lie_def, mul_sub, sub_mul]
      abel
    rw [h3, hlie, h2.offDiag_eq hp.isIdempotentElem, sub_self]
  · have h2 : p₀ * (F + G) X * q = F X := by
      rw [hLe, mul_add, add_mul, hFp, hFq, ← hGq X, ← mul_assoc p₀, hpq, zero_mul, zero_mul,
        add_zero]
    have h3 : q * (F + G) X * p₀ = G X := by
      rw [hLe, mul_add, add_mul, hGq, hGp, ← hFp X, ← mul_assoc q, hqp, zero_mul, zero_mul,
        zero_add]
    have hκ : 0 ≤ (R - r)⁻¹ := (inv_pos.mpr hRr).le
    have h4 : ‖p₀ * X * g₁‖ ≤ ‖p₀ * X * q‖ * R⁻¹ := by
      have h5 : p₀ * X * g₁ = p₀ * X * q * g₁ := by rw [mul_assoc _ q, hqg]
      rw [h5]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hgn₁ (norm_nonneg _))
    have h5 : ‖g₁ * X * p₀‖ ≤ ‖q * X * p₀‖ * R⁻¹ := by
      have h6 : g₁ * X * p₀ = g₁ * (q * X * p₀) := by
        rw [← mul_assoc, ← mul_assoc, hgq]
      rw [h6, mul_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hgn₁ (norm_nonneg _))
    have hX : ‖offDiag p₀ X‖ ≤ ‖X‖ := norm_offDiag_le hp X
    rw [norm_offDiag hp, max_le_iff] at hX
    rw [← (hoff X).offDiag_eq hp.isIdempotentElem, norm_offDiag hp]
    change max ‖p₀ * (F + G) X * q‖ ‖q * (F + G) X * p₀‖ ≤ _
    rw [h2, h3]
    refine max_le ?_ ?_
    · have h6 : ‖F X‖ = ‖N₁ (p₀ * X * g₁)‖ := norm_neg _
      rw [h6]
      exact (hbound (hN₁ _).2 h4).trans (mul_le_mul_of_nonneg_left hX.1 hκ)
    · refine (hbound ?_ h5).trans (mul_le_mul_of_nonneg_left hX.2 hκ)
      rw [mul_comm ‖b * p₀‖]
      exact (hN₂ _).2

/-- **The inverse of the commutator across a gap, with norm at most `1 / Δ`**, when one part of
the spectrum lies in a ball and the other outside the concentric ball of radius larger by `Δ`.
Source: arXiv:1105.0675, `L0inv`, line 931. -/
theorem exists_isGapInverse {s : Set ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hH : IsSelfAdjoint H₀)
    (h : IsBallSeparated H₀ s Δ) :
    ∃ L : A →L[ℂ] A, IsGapInverse (spectralProj s H₀) H₀ Δ⁻¹ L := by
  have key : ∀ t : Set ℝ, HasSpectralGap H₀ t Δ → ∀ c r : ℝ, 0 ≤ r →
      (∀ x ∈ spectrum ℝ H₀ ∩ t, |x - c| ≤ r) → (∀ x ∈ spectrum ℝ H₀ \ t, r + Δ ≤ |x - c|) →
      ∃ L : A →L[ℂ] A, IsGapInverse (spectralProj t H₀) H₀ Δ⁻¹ L := by
    intro t ht c r hr h1 h2
    obtain ⟨g, -, hg, hg', hgn⟩ := exists_inverse_on_spectralProj hH (by linarith : 0 < r + Δ)
      (ht.compl.continuousOn hΔ) h2
    rw [spectralProj_compl hH ht hΔ] at hg hg'
    have := exists_aux (isStarProjection_spectralProj ht hΔ) hH (commute_spectralProj t H₀) hr
      (by linarith : r < r + Δ)
      (norm_sub_mul_spectralProj_le hH hr (ht.continuousOn hΔ) h1) hg hg' hgn
    rwa [add_sub_cancel_left] at this
  have hs := h.hasSpectralGap
  obtain ⟨c, r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact key s hs c r hr h1 h2
  · obtain ⟨L, hL⟩ := key sᶜ hs.compl c r hr h1 fun x hx ↦ h2 x ⟨hx.1, not_not.mp hx.2⟩
    refine ⟨L, ?_⟩
    have := hL.one_sub
    rwa [spectralProj_compl hH hs hΔ, sub_sub_cancel] at this

/-- The case of the source: the part of the spectrum in an interval, bounded or not. -/
theorem exists_isGapInverse_of_ordConnected {s : Set ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hH : IsSelfAdjoint H₀) (h : HasSpectralGap H₀ s Δ) (hs : s.OrdConnected) :
    ∃ L : A →L[ℂ] A, IsGapInverse (spectralProj s H₀) H₀ Δ⁻¹ L :=
  exists_isGapInverse hΔ hH (h.isBallSeparated_of_ordConnected hs)

end ManyBody
