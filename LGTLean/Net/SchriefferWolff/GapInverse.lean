/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.ClosedDerivation
import LGTLean.Net.SchriefferWolff.SpectralProjection
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The inverse of a commutator across a spectral gap

Let `H₀` be a self-adjoint operator and `p₀` its spectral projection for a separated part of the
spectrum. On block-off-diagonal elements the commutator `[H₀, ·]` is invertible.
`ManyBody.IsDerivationInverse p₀ δ κ L` says that `L` is this inverse for a derivation `δ` in place
of `[H₀, ·]`, extended by zero to the block-diagonal elements, with the bound `‖L X‖ ≤ κ ‖X‖`. The
Schrieffer–Wolff series is constructed from such an `L` alone
(`LGTLean.Net.SchriefferWolff.Series`), so that everything proved there holds for unbounded `H₀`,
and for any position of the two parts of the spectrum, with the constant `κ` that is available.
`ManyBody.IsGapInverse p₀ H₀ κ L` is the case `δ = [H₀, ·]` for an element `H₀` of the algebra.

This file constructs `L` with `κ = 1 / Δ` when one part of the spectrum lies in a ball and the
other outside the concentric ball of radius larger by `Δ`: from bounded data for a derivation
(`ManyBody.exists_isDerivationInverse`), and for an element `H₀` of a C*-algebra
(`ManyBody.exists_isGapInverse`), in particular for the part of the spectrum in any interval
(`ManyBody.exists_isGapInverse_of_ordConnected`). For two parts in general position the best
constant is not `1 / Δ` (`Matrix.InterlacedSylvester.counterexample` in QICLean is a
counterexample) but `π / (2 Δ)`, which `ManyBody.exists_isGapInverse_of_hasSpectralGap`, in
`LGTLean.Net.SchriefferWolff.GeneralGapInverse`, gives.

The proof solves `(H₀ - c) Y - Y (H₀ - c) = p₀ X (1 - p₀)` by the geometric series
`Y = -Σ_n aⁿ p₀ X gⁿ⁺¹`, with `a = (H₀ - c) p₀` and `g` the inverse of `H₀ - c` on `1 - p₀`. Both
are bounded also if `H₀` is not, provided that `p₀` belongs to the part of the spectrum in the
ball; the other case follows by exchanging `p₀` and `1 - p₀`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `L0inv` (line 928) and `L0inv'` (line 938), where `L` is given by the matrix
elements `⟨i|𝒪(X)|j⟩ / (E_i - E_j)` in an eigenbasis of `H₀`. The source notes
`|E_i - E_j| ≥ Δ`, and states no bound on the norm of `L`.

## Main definitions

* `ManyBody.IsDerivationInverse` — `L` inverts `δ` on the block-off-diagonal elements.
* `ManyBody.IsGapInverse` — `L` inverts `[H₀, ·]` on the block-off-diagonal elements.

## Main results

* `ManyBody.IsDerivationInverse.eq_iff` — `L X` is the only block-off-diagonal solution of
  `δ(Y) = 𝒪(X)`.
* `ManyBody.IsDerivationInverse.apply_star` — `L (X*) = -(L X)*`.
* `ManyBody.exists_isDerivationInverse` — existence for a derivation.
* `ManyBody.exists_isGapInverse`, `ManyBody.exists_isGapInverse_of_ordConnected` — existence,
  with `κ = 1 / Δ`.
-/

open Set

namespace ManyBody

section Def

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {p₀ H₀ X Y : A} {δ : A →ₗ.[ℂ] A} {κ : ℝ}
  {L : A →L[ℂ] A}

/-- **The inverse of the derivation `δ` on the block-off-diagonal elements**, extended by zero to
the block-diagonal ones, with norm at most `κ`. Source: arXiv:1105.0675, `L0inv` and `L0inv'`,
lines 927–942, for `δ = [H₀, ·]` in finite dimension. -/
structure IsDerivationInverse (p₀ : A) (δ : A →ₗ.[ℂ] A) (κ : ℝ) (L : A →L[ℂ] A) : Prop where
  /-- The values are block-off-diagonal. -/
  isOffDiag (X : A) : IsOffDiag p₀ (L X)
  /-- `L X` is in the domain, and `δ (L X) = 𝒪(X)`. -/
  mem_graph (X : A) : (L X, offDiag p₀ X) ∈ δ.graph
  /-- `L (δ Y) = Y` for block-off-diagonal `Y` in the domain. -/
  apply_eq {Y Z : A} (hY : IsOffDiag p₀ Y) (h : (Y, Z) ∈ δ.graph) : L Z = Y
  /-- `‖L X‖ ≤ κ ‖X‖`. -/
  norm_le (X : A) : ‖L X‖ ≤ κ * ‖X‖

/-- **The inverse of the commutator with an element `H₀`** on the block-off-diagonal elements.
Source: arXiv:1105.0675, `L0inv` and `L0inv'`, lines 927–942. -/
abbrev IsGapInverse (p₀ H₀ : A) (κ : ℝ) (L : A →L[ℂ] A) : Prop :=
  IsDerivationInverse p₀ (innerDerivation H₀) κ L

namespace IsDerivationInverse

variable (hL : IsDerivationInverse p₀ δ κ L)
include hL

/-- `L X` depends only on the block-off-diagonal part of `X`. -/
theorem apply_offDiag (X : A) : L (offDiag p₀ X) = L X :=
  hL.apply_eq (hL.isOffDiag X) (hL.mem_graph X)

theorem apply_eq_zero (hp : IsIdempotentElem p₀) (hX : Commute p₀ X) : L X = 0 := by
  rw [← hL.apply_offDiag, offDiag_eq_zero hp hX, map_zero]

/-- `L X` is the only block-off-diagonal solution `Y` of `δ(Y) = 𝒪(X)`. -/
theorem eq_iff (hY : IsOffDiag p₀ Y) : L X = Y ↔ (Y, offDiag p₀ X) ∈ δ.graph :=
  ⟨fun h ↦ h ▸ hL.mem_graph X, fun h ↦ by rw [← hL.apply_offDiag, hL.apply_eq hY h]⟩

theorem mono {κ' : ℝ} (h : κ ≤ κ') : IsDerivationInverse p₀ δ κ' L :=
  { hL with norm_le := fun X ↦ (hL.norm_le X).trans (by gcongr) }

theorem one_sub : IsDerivationInverse (1 - p₀) δ κ L where
  isOffDiag X := (hL.isOffDiag X).one_sub
  mem_graph X := by
    have h : offDiag (1 - p₀) X = offDiag p₀ X := by
      rw [offDiag, offDiag, sub_sub_cancel]
      exact add_comm _ _
    rw [h]
    exact hL.mem_graph X
  apply_eq hY h := hL.apply_eq (by simpa using hY.one_sub) h
  norm_le := hL.norm_le

end IsDerivationInverse

/-- `[H₀, L X] = 𝒪(X)`. -/
theorem IsGapInverse.lie_apply (hL : IsGapInverse p₀ H₀ κ L) (X : A) :
    ⁅H₀, L X⁆ = offDiag p₀ X :=
  mem_graph_innerDerivation.mp (hL.mem_graph X)

/-- A derivation that vanishes at `p₀` maps block-off-diagonal elements to block-off-diagonal
elements. -/
theorem IsClosedDerivation.isOffDiag (hδ : IsClosedDerivation δ) (hp₀ : (p₀, 0) ∈ δ.graph)
    {Y Z : A} (hY : IsOffDiag p₀ Y) (h : (Y, Z) ∈ δ.graph) : IsOffDiag p₀ Z := by
  have h1 := δ.graph.add_mem (hδ.mul_mem hp₀ h) (hδ.mul_mem h hp₀)
  have h2 := δ.mem_graph_snd_inj h1 h hY
  rwa [zero_mul, mul_zero, zero_add, add_zero] at h2

end Def

variable {A : Type*} [CStarAlgebra A] {p₀ H₀ X Y : A} {δ : A →ₗ.[ℂ] A} {κ : ℝ} {L : A →L[ℂ] A}

/-- `L` maps self-adjoint elements to antihermitian ones if `δ` is skew-symmetric. Source:
arXiv:1105.0675, lines 941–942. -/
theorem IsDerivationInverse.apply_star (hL : IsDerivationInverse p₀ δ κ L) (hp : IsSelfAdjoint p₀)
    (hδ : IsSkewSymmetric δ) (X : A) :
    L (star X) = -star (L X) := by
  have h1 : IsOffDiag p₀ (star (L X)) := by
    have := congrArg star (hL.isOffDiag X)
    rwa [star_add, star_mul, star_mul, hp.star_eq, add_comm] at this
  rw [hL.eq_iff h1.neg, ← star_offDiag hp]
  have h2 := δ.graph.neg_mem (hδ (hL.mem_graph X))
  rwa [Prod.neg_mk, neg_neg] at h2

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

/-- **The inverse of a derivation across a gap, from bounded data.** Formally `δ = [H₀, ·]`,
`a = (H₀ - c) p₀` and `g` is the inverse of `H₀ - c` on `1 - p₀`; the hypotheses state the
consequences for `δ`, so that `H₀` itself does not occur. If `‖a‖ ≤ r < R` and `‖g‖ ≤ 1 / R`, then
`δ` has on the block-off-diagonal elements an inverse of norm at most `1 / (R - r)`. -/
theorem exists_isDerivationInverse (hδ : IsClosedDerivation δ) (hp : IsStarProjection p₀)
    (hp₀ : (p₀, 0) ∈ δ.graph) {a g : A} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (ha : ‖a‖ ≤ r) (hpa : p₀ * a = a) (hap : a * p₀ = a) (hg : ‖g‖ ≤ R⁻¹) (hpg : p₀ * g = 0)
    (hgp : g * p₀ = 0)
    (h1 : ∀ X, (p₀ * X * g, a * X * g - p₀ * X * (1 - p₀)) ∈ δ.graph)
    (h2 : ∀ X, (g * X * p₀, (1 - p₀) * X * p₀ - g * X * a) ∈ δ.graph)
    (h3 : ∀ Y Z, (Y, Z) ∈ δ.graph → p₀ * Y = Y → Y * p₀ = 0 → a * Y * g - Y = Z * g)
    (h4 : ∀ Y Z, (Y, Z) ∈ δ.graph → Y * p₀ = Y → p₀ * Y = 0 → Y - g * Y * a = g * Z) :
    ∃ L : A →L[ℂ] A, IsDerivationInverse p₀ δ (R - r)⁻¹ L := by
  have hR : 0 < R := hr.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  set q := 1 - p₀ with hq
  have hpp : p₀ * p₀ = p₀ := hp.isIdempotentElem
  have hpq : p₀ * q = 0 := hp.mul_one_sub_self
  have hqp : q * p₀ = 0 := hp.one_sub_mul_self
  have hqg : q * g = g := by rw [hq, sub_mul, one_mul, hpg, sub_zero]
  have hgq : g * q = g := by rw [hq, mul_sub, mul_one, hgp, sub_zero]
  have hprod : ‖a‖ * ‖g‖ ≤ r / R := by
    rw [div_eq_mul_inv]
    exact mul_le_mul ha hg (norm_nonneg _) hr
  have hlt : r / R < 1 := (div_lt_one hR).mpr hrR
  -- uniqueness
  have hzero : ∀ {W : A}, ‖W‖ ≤ ‖a‖ * ‖g‖ * ‖W‖ → W = 0 := fun {W} h ↦ by
    by_contra h0
    have h5 : 0 < ‖W‖ := norm_pos_iff.mpr h0
    exact absurd (h.trans (mul_le_mul_of_nonneg_right hprod h5.le))
      (not_le.mpr (mul_lt_of_lt_one_left h5 hlt))
  have huniq : ∀ W, IsOffDiag p₀ W → (W, 0) ∈ δ.graph → W = 0 := by
    intro W hW h0
    have h5 := (isOffDiag_iff hp.isIdempotentElem).mp hW
    have h6 : p₀ * W = 0 := by
      have h7 := h3 (p₀ * W) 0 (by simpa using hδ.mul_mem hp₀ h0) (by rw [← mul_assoc, hpp]) h5.1
      rw [zero_mul, sub_eq_zero] at h7
      refine hzero ?_
      nth_rw 1 [← h7]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans_eq (by ring))
    have h8 : W * p₀ = 0 := by
      have h7 := h4 (W * p₀) 0 (by simpa using hδ.mul_mem h0 hp₀) (by rw [mul_assoc, hpp])
        (by rw [← mul_assoc]; exact h5.1)
      rw [mul_zero, sub_eq_zero] at h7
      refine hzero ?_
      nth_rw 1 [h7]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans_eq (by ring))
    rw [← hW, h6, h8, add_zero]
  obtain ⟨N₁, hN₁⟩ := exists_geometric a g (hprod.trans_lt hlt)
  obtain ⟨N₂, hN₂⟩ := exists_geometric g a ((mul_comm _ _).trans_lt (hprod.trans_lt hlt))
  -- the bound of a block
  have hbound : ∀ {y z w : A}, (1 - ‖a‖ * ‖g‖) * ‖y‖ ≤ ‖z‖ → ‖z‖ ≤ ‖w‖ * R⁻¹ →
      ‖y‖ ≤ (R - r)⁻¹ * ‖w‖ := by
    intro y z w h2 h3
    have h4 : (1 - r / R) * ‖y‖ ≤ ‖w‖ * R⁻¹ :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)).trans (h2.trans h3)
    have h5 : (1 - r / R) = (R - r) * R⁻¹ := by field_simp
    rw [h5, mul_right_comm] at h4
    have h6 := le_of_mul_le_mul_right h4 (inv_pos.mpr hR)
    rw [inv_mul_eq_div, le_div_iff₀ hRr, mul_comm]
    exact h6
  set F : A →L[ℂ] A := -(N₁.comp (ContinuousLinearMap.mulLeftRight ℂ A p₀ g)) with hF
  set G : A →L[ℂ] A := N₂.comp (ContinuousLinearMap.mulLeftRight ℂ A g p₀) with hG
  have hFe : ∀ X, F X = a * F X * g - p₀ * X * g := by
    intro X
    have h2 := (hN₁ (p₀ * X * g)).1
    have h3 : F X = -N₁ (p₀ * X * g) := rfl
    rw [h3, mul_neg, neg_mul]
    nth_rw 3 [← h2]
    abel
  have hGe : ∀ X, G X = g * G X * a + g * X * p₀ := fun X ↦
    eq_add_of_sub_eq' (hN₂ (g * X * p₀)).1
  have hFp : ∀ X, p₀ * F X = F X := by
    intro X
    rw [hFe X, mul_sub, ← mul_assoc p₀ (a * F X), ← mul_assoc p₀ a, hpa, ← mul_assoc p₀ (p₀ * X),
      ← mul_assoc p₀ p₀, hpp]
  have hFq : ∀ X, F X * q = F X := by
    intro X
    rw [hFe X, sub_mul, mul_assoc _ g q, mul_assoc _ g q, hgq]
  have hGq : ∀ X, q * G X = G X := by
    intro X
    rw [hGe X, mul_add, ← mul_assoc q (g * X), ← mul_assoc q g, ← mul_assoc q (g * G X),
      ← mul_assoc q g, hqg]
  have hGp : ∀ X, G X * p₀ = G X := by
    intro X
    rw [hGe X, add_mul, mul_assoc _ p₀ p₀, hpp, mul_assoc _ a p₀, hap]
  have hFb : ∀ X, (F X, p₀ * X * q) ∈ δ.graph := by
    intro X
    have h5 := δ.graph.sub_mem (h1 (a * F X)) (h1 X)
    rw [Prod.mk_sub_mk, ← mul_assoc p₀ a, hpa, ← hFe X] at h5
    convert h5 using 2
    have h6 : a * (a * F X) * g - a * X * g = a * F X := by
      nth_rw 2 [hFe X]
      rw [mul_sub, ← mul_assoc a (p₀ * X), ← mul_assoc a p₀, hap,
        ← mul_assoc a (a * F X)]
    rw [mul_assoc a (F X) q, hFq, sub_sub_sub_comm, h6]
    abel
  have hGb : ∀ X, (G X, q * X * p₀) ∈ δ.graph := by
    intro X
    have h5 := δ.graph.add_mem (h2 (G X * a)) (h2 X)
    rw [Prod.mk_add_mk, mul_assoc g (G X * a) p₀, mul_assoc (G X) a p₀, hap, ← mul_assoc g,
      ← hGe X] at h5
    convert h5 using 2
    have h6 : g * (G X * a) * a + g * X * a = G X * a := by
      nth_rw 2 [hGe X]
      rw [add_mul, mul_assoc _ p₀ a, hpa, ← mul_assoc g]
    rw [← mul_assoc q, hGq, mul_assoc (G X) a p₀, hap, ← h6, ← mul_assoc g (G X) a]
    abel
  refine ⟨F + G, ?_⟩
  have hLe : ∀ X, (F + G) X = F X + G X := fun _ ↦ rfl
  have hoff : ∀ X, IsOffDiag p₀ ((F + G) X) := by
    intro X
    have h2 : p₀ * G X = 0 := by rw [← hGq, ← mul_assoc, hpq, zero_mul]
    have h3 : F X * p₀ = 0 := by rw [← hFq, mul_assoc, hqp, mul_zero]
    rw [IsOffDiag, hLe, mul_add, add_mul, hFp, h2, h3, hGp, add_zero, zero_add]
  have hmem : ∀ X, ((F + G) X, offDiag p₀ X) ∈ δ.graph := fun X ↦
    δ.graph.add_mem (hFb X) (hGb X)
  refine ⟨hoff, hmem, fun {Y Z} hY h ↦ ?_, fun X ↦ ?_⟩
  · refine sub_eq_zero.mp (huniq _ ((hoff _).sub hY) ?_)
    have h5 := δ.graph.sub_mem (hmem Z) h
    rwa [Prod.mk_sub_mk, (hδ.isOffDiag hp₀ hY h).offDiag_eq hp.isIdempotentElem, sub_self] at h5
  · have h2 : p₀ * (F + G) X * q = F X := by
      rw [hLe, mul_add, add_mul, hFp, hFq, ← hGq X, ← mul_assoc p₀, hpq, zero_mul, zero_mul,
        add_zero]
    have h3 : q * (F + G) X * p₀ = G X := by
      rw [hLe, mul_add, add_mul, hGq, hGp, ← hFp X, ← mul_assoc q, hqp, zero_mul, zero_mul,
        zero_add]
    have hκ : 0 ≤ (R - r)⁻¹ := (inv_pos.mpr hRr).le
    have h4 : ‖p₀ * X * g‖ ≤ ‖p₀ * X * q‖ * R⁻¹ := by
      have h5 : p₀ * X * g = p₀ * X * q * g := by rw [mul_assoc _ q, hqg]
      rw [h5]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    have h5 : ‖g * X * p₀‖ ≤ ‖q * X * p₀‖ * R⁻¹ := by
      have h6 : g * X * p₀ = g * (q * X * p₀) := by
        rw [← mul_assoc, ← mul_assoc, hgq]
      rw [h6, mul_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    have hX : ‖offDiag p₀ X‖ ≤ ‖X‖ := norm_offDiag_le hp X
    rw [norm_offDiag hp, max_le_iff] at hX
    rw [← (hoff X).offDiag_eq hp.isIdempotentElem, norm_offDiag hp]
    change max ‖p₀ * (F + G) X * q‖ ‖q * (F + G) X * p₀‖ ≤ _
    rw [h2, h3]
    refine max_le ?_ ?_
    · have h6 : ‖F X‖ = ‖N₁ (p₀ * X * g)‖ := norm_neg _
      rw [h6]
      exact (hbound (hN₁ _).2 h4).trans (mul_le_mul_of_nonneg_left hX.1 hκ)
    · refine (hbound ?_ h5).trans (mul_le_mul_of_nonneg_left hX.2 hκ)
      rw [mul_comm ‖a‖]
      exact (hN₂ _).2

/-- The construction for an element: `(H₀ - c) p₀` has norm at most `r`, and `H₀ - c` is
invertible on `1 - p₀` with an inverse of norm at most `1 / R`. -/
private theorem exists_aux (hp : IsStarProjection p₀) (hc : Commute p₀ H₀) {c r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (h1 : ‖(H₀ - algebraMap ℝ A c) * p₀‖ ≤ r) {g : A}
    (hg : (H₀ - algebraMap ℝ A c) * g = 1 - p₀) (hg' : g * (H₀ - algebraMap ℝ A c) = 1 - p₀)
    (hgn : ‖g‖ ≤ R⁻¹) : ∃ L : A →L[ℂ] A, IsGapInverse p₀ H₀ (R - r)⁻¹ L := by
  have hcomm : ∀ Y : A, ⁅H₀, Y⁆ =
      (H₀ - algebraMap ℝ A c) * Y - Y * (H₀ - algebraMap ℝ A c) := by
    intro Y
    rw [sub_mul, mul_sub, Algebra.commutes c Y, Ring.lie_def]
    abel
  set b := H₀ - algebraMap ℝ A c with hb
  have hcb : p₀ * b = b * p₀ := (hc.sub_right (Algebra.commutes c p₀).symm).eq
  have hpp : p₀ * p₀ = p₀ := hp.isIdempotentElem
  clear_value b
  -- the inverse on the block `1 - p₀`, compressed to it
  have hqq : (1 - p₀) * (1 - p₀) = 1 - p₀ := hp.one_sub.isIdempotentElem
  have hbq : b * (1 - p₀) = (1 - p₀) * b := by rw [mul_sub, sub_mul, hcb, mul_one, one_mul]
  set g₁ := (1 - p₀) * g * (1 - p₀) with hg₁
  have hgn₁ : ‖g₁‖ ≤ R⁻¹ :=
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp.one_sub.norm_le).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.one_sub.norm_le)))).trans
      hgn
  have hbg : b * g₁ = 1 - p₀ := by
    rw [hg₁, ← mul_assoc, ← mul_assoc, hbq, mul_assoc _ b, hg, hqq, hqq]
  have hgb : g₁ * b = 1 - p₀ := by
    rw [hg₁, mul_assoc, ← hbq, ← mul_assoc, mul_assoc _ g b, hg', hqq, hqq]
  have hpg : p₀ * g₁ = 0 := by
    rw [hg₁, ← mul_assoc, ← mul_assoc, hp.mul_one_sub_self, zero_mul, zero_mul]
  have hgp : g₁ * p₀ = 0 := by rw [hg₁, mul_assoc, hp.one_sub_mul_self, mul_zero]
  clear_value g₁
  refine exists_isDerivationInverse (isClosedDerivation_inner H₀) hp
    (mem_graph_innerDerivation.mpr (by rw [Ring.lie_def, hc.eq, sub_self])) hr hrR h1
    (by rw [← mul_assoc, hcb, mul_assoc, hpp]) (by rw [mul_assoc, hpp]) hgn₁
    hpg hgp (fun X ↦ ?_) (fun X ↦ ?_)
    (fun Y Z h hY hY' ↦ ?_) fun Y Z h hY hY' ↦ ?_
  · rw [mem_graph_innerDerivation, hcomm, mul_assoc _ g₁ b, hgb]
    simp only [mul_assoc]
  · rw [mem_graph_innerDerivation, hcomm, mul_assoc _ p₀ b, hcb, ← mul_assoc b, ← mul_assoc b g₁,
      hbg]
  · rw [← mem_graph_innerDerivation.mp h, hcomm, sub_mul, mul_assoc Y b, hbg, mul_sub, mul_one,
      hY', sub_zero, mul_assoc b, hY]
  · rw [← mem_graph_innerDerivation.mp h, hcomm, mul_sub, ← mul_assoc g₁ b, hgb, sub_mul, one_mul,
      hY', sub_zero, ← hcb, ← mul_assoc g₁ Y b, ← mul_assoc _ p₀ b, mul_assoc g₁ Y p₀, hY]

/-- **The inverse of the commutator across a gap, with norm at most `1 / Δ`**, when one part of
the spectrum lies in a ball and the other outside the concentric ball of radius larger by `Δ`.
Source: arXiv:1105.0675, `L0inv`, line 928. -/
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
    have := exists_aux (isStarProjection_spectralProj ht hΔ) (commute_spectralProj t H₀) hr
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
