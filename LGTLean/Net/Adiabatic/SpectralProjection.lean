/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.GapInverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of a spectral projection that is separated by a gap

Let `δ_s = δ_0 + [B(s), ·]` be derivations of a C*-algebra with bounded `B(s)`, for example the
commutators with `H(s) = T + B(s)` for an unbounded self-adjoint `T`, and let `P(s)` be projections
with `δ_s(P(s)) = 0` such that `δ_s` has an inverse `L_s` of norm at most `1 / Δ(s)` on the elements
that are off-diagonal for `P(s)` (`ManyBody.IsGappedPath`). If `B` is differentiable, so is `P`,

  `P' = L([P, B'])`, `‖P'‖ ≤ ‖B'‖ / Δ`

(`ManyBody.IsGappedPath.hasDerivWithinAt_projection`). If `B` is twice differentiable, the element
`Z = (1 - P) L(P') P`, which solves `δ(Z) = (1 - P) P' P`, is differentiable, with

  `‖Z‖ ≤ ‖B'‖ / Δ²`, `‖(1 - P) Z'‖ ≤ ‖B''‖ / Δ² + 7 ‖B'‖² / Δ³`

(`ManyBody.IsGappedPath.exists_corrector`). The constants contain neither the rank of `P` nor
`δ_0`, and `B''` need not be continuous. These are the two estimates behind the adiabatic theorem of
`LGTLean.Net.Adiabatic.Evolution`.

The proof uses no contour integral: `X = L_s(Y)` is the solution of a linear equation in the
algebra, and the difference of the equations for two values of `s` is divided by `s - t`.

This file mentions no gauge theory and belongs in QICLean.

Source for bounded `H(s)`, `H'(s)`, `H''(s)`: Jansen, Ruskai and Seiler,
arXiv:quant-ph/0603175v3, `lemma-gap1` to `lemma-gap4`. There the constants contain powers of the
number `m` of the eigenvalues in the band, for example `‖P'‖ ≤ √m ‖H'‖ / g` for the gap `g`.
-/

open Filter Topology

namespace ManyBody

variable {A : Type*}

section Products

variable [NormedRing A] [NormedAlgebra ℝ A] {f g : ℝ → A} {f' : A} {S : Set ℝ} {t : ℝ}

/-- The product rule at a zero of the factor `f - f t`: the other factor need only be continuous. -/
theorem hasDerivWithinAt_sub_mul (hf : HasDerivWithinAt f f' S t) (hg : ContinuousWithinAt g S t) :
    HasDerivWithinAt (fun s ↦ (f s - f t) * g s) (f' * g t) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  refine (hf.mul (hg.mono_left (nhdsWithin_mono _ Set.sdiff_subset))).congr fun s ↦ ?_
  simp [slope_def_module]

theorem hasDerivWithinAt_mul_sub (hf : HasDerivWithinAt f f' S t) (hg : ContinuousWithinAt g S t) :
    HasDerivWithinAt (fun s ↦ g s * (f s - f t)) (g t * f') S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  refine ((hg.mono_left (nhdsWithin_mono _ Set.sdiff_subset)).mul hf).congr fun s ↦ ?_
  simp [slope_def_module]

theorem hasDerivWithinAt_lie_sub (hf : HasDerivWithinAt f f' S t) (hg : ContinuousWithinAt g S t) :
    HasDerivWithinAt (fun s ↦ ⁅f s - f t, g s⁆) ⁅f', g t⁆ S t := by
  simp only [Ring.lie_def]
  exact (hasDerivWithinAt_sub_mul hf hg).sub (hasDerivWithinAt_mul_sub hf hg)

end Products

variable [CStarAlgebra A]

/-! ### Two projections -/

/-- The corner of a projection `e` in the complement of `p` is of second order in the off-diagonal
part. -/
theorem mul_norm_corner_le {p e : A} (hp : IsStarProjection p) (he : IsStarProjection e)
    {ρ : ℝ} (hρ : ‖(1 - p) * e‖ ≤ ρ) :
    (1 - ρ) * ‖(1 - p) * e * (1 - p)‖ ≤ ‖offDiag p e‖ ^ 2 := by
  have hee : e * e = e := he.isIdempotentElem
  have hpp : p * p = p := hp.isIdempotentElem
  set X := (1 - p) * e * (1 - p) with hX
  have h1 : X = X * X + (1 - p) * e * p * (p * e * (1 - p)) := by
    have h2 : X * X + (1 - p) * e * p * (p * e * (1 - p)) =
        (1 - p) * (e * ((1 - p) * (1 - p) + p * p) * e) * (1 - p) := by
      rw [hX]; noncomm_ring
    have h3 : (1 - p) * (1 - p) + p * p = 1 := by
      rw [hp.one_sub.isIdempotentElem.eq, hpp, sub_add_cancel]
    rw [h2, h3, mul_one, hee]
  have h2 : ‖X‖ ≤ ρ :=
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp.one_sub.norm_le)).trans hρ
  have h3 := norm_offDiag hp e
  have h4 : ‖X‖ ≤ ‖X‖ * ‖X‖ + ‖offDiag p e‖ * ‖offDiag p e‖ := by
    nth_rw 1 [h1]
    refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans ?_))
    rw [h3]
    exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_left _ _))
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg X)]

/-- **The diagonal part of the difference of two projections is of second order** in the
off-diagonal part, if none of the projections contains a vector orthogonal to the other. -/
theorem norm_sub_sub_offDiag_le {p e : A} (hp : IsStarProjection p) (he : IsStarProjection e)
    {ρ : ℝ} (hρ1 : ρ < 1) (h1 : ‖(1 - p) * e‖ ≤ ρ) (h2 : ‖(1 - e) * p‖ ≤ ρ) :
    ‖e - p - offDiag p e‖ ≤ 2 / (1 - ρ) * ‖offDiag p e‖ ^ 2 := by
  have hpp : p * p = p := hp.isIdempotentElem
  have h3 := mul_norm_corner_le hp he h1
  have h4 := mul_norm_corner_le (ρ := ρ) hp.one_sub he.one_sub (by
    rw [sub_sub_cancel, ← norm_star, star_mul, star_sub, star_one, he.isSelfAdjoint.star_eq,
      hp.isSelfAdjoint.star_eq]
    exact h2)
  have h5 : offDiag (1 - p) (1 - e) = -offDiag p e := by
    have h6 : p * (1 - p) = 0 := hp.mul_one_sub_self
    have h7 : (1 - p) * p = 0 := hp.one_sub_mul_self
    have h8 : (1 - p) * (1 - e) * p = (1 - p) * p - (1 - p) * e * p := by noncomm_ring
    have h9 : p * (1 - e) * (1 - p) = p * (1 - p) - p * e * (1 - p) := by noncomm_ring
    rw [offDiag, offDiag, sub_sub_cancel, h8, h9, h6, h7]
    abel
  rw [h5, norm_neg, sub_sub_cancel] at h4
  have h6 : e - p - offDiag p e = (1 - p) * e * (1 - p) - p * (1 - e) * p := by
    have h7 : p * (1 - e) * p = p - p * e * p := by rw [mul_sub, sub_mul, mul_one, hpp]
    rw [h7, offDiag]
    noncomm_ring
  have h7 : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [h6, div_mul_eq_mul_div, le_div_iff₀ h7, mul_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h7.le).trans ?_
  rw [mul_add]
  linarith

theorem isOffDiag_lie {p : A} (hp : IsIdempotentElem p) (x : A) : IsOffDiag p ⁅x, p⁆ := by
  have hpp : p * p = p := hp
  rw [IsOffDiag, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc p p, hpp, mul_assoc x, hpp,
    mul_assoc p x]
  abel

/-- The commutator with a projection has norm at most `‖x‖`, not only `2 ‖x‖`. -/
theorem norm_lie_projection_le {p : A} (hp : IsStarProjection p) (x : A) : ‖⁅x, p⁆‖ ≤ ‖x‖ := by
  have h1 : (2 : ℂ) • ⁅x, p⁆ = x * (2 * p - 1) - (2 * p - 1) * x := by
    rw [two_smul, Ring.lie_def]
    noncomm_ring
  have hu := hp.two_mul_sub_one_mem_unitary
  have h2 : ‖(2 : ℂ) • ⁅x, p⁆‖ ≤ ‖x‖ + ‖x‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [CStarRing.norm_mul_mem_unitary _ hu, CStarRing.norm_mem_unitary_mul _ hu]
  rw [norm_smul, Complex.norm_ofNat] at h2
  linarith

theorem norm_corner_le {p : A} (hp : IsStarProjection p) (x : A) :
    ‖(1 - p) * x * p‖ ≤ ‖x‖ :=
  (le_max_right _ _).trans ((norm_offDiag hp x).symm.trans_le (norm_offDiag_le hp x))

private theorem norm_lie_le_two (x y : A) : ‖⁅x, y⁆‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le x y, norm_mul_le y x, mul_comm ‖x‖ ‖y‖]

/-! ### Paths of derivations with a gap -/

/-- **A path of derivations `δ_s = δ_0 + [B(s), ·]` with a gap**, on a set `S` of parameters: the
projections `P(s)` are in the kernel of `δ_s`, and `L_s` inverts `δ_s` on the elements off-diagonal
for `P(s)`, with norm at most `1 / Δ(s)`. Near every parameter the gaps are bounded below, and
neighbouring projections contain no vector orthogonal to the other. The operators themselves do
not occur. -/
structure IsGappedPath (δ₀ : A →ₗ.[ℂ] A) (δ : ℝ → A →ₗ.[ℂ] A) (B P : ℝ → A) (L : ℝ → A →L[ℂ] A)
    (Δ : ℝ → ℝ) (S : Set ℝ) : Prop where
  /-- `δ_s = δ_0 + [B(s), ·]` on the domain of `δ_0`. -/
  mem_graph_iff {s : ℝ} (hs : s ∈ S) {X Y : A} :
    (X, Y) ∈ (δ s).graph ↔ (X, Y - ⁅B s, X⁆) ∈ δ₀.graph
  /-- The `δ_s` are closed derivations. -/
  isClosedDerivation {s : ℝ} (hs : s ∈ S) : IsClosedDerivation (δ s)
  /-- The `P(s)` are projections. -/
  isStarProjection {s : ℝ} (hs : s ∈ S) : IsStarProjection (P s)
  /-- `δ_s(P(s)) = 0`. -/
  projection_mem {s : ℝ} (hs : s ∈ S) : (P s, 0) ∈ (δ s).graph
  /-- The gaps are positive. -/
  gap_pos {s : ℝ} (hs : s ∈ S) : 0 < Δ s
  /-- The inverse of `δ_s` on the off-diagonal elements. -/
  inverse {s : ℝ} (hs : s ∈ S) : IsDerivationInverse (P s) (δ s) (Δ s)⁻¹ (L s)
  /-- The gaps are locally bounded below. -/
  exists_gap_le {t : ℝ} (ht : t ∈ S) : ∃ m > 0, ∀ᶠ s in 𝓝[S] t, m ≤ Δ s
  /-- Neighbouring projections contain no vector orthogonal to the other. -/
  exists_norm_le {t : ℝ} (ht : t ∈ S) : ∃ ρ < 1, ∀ᶠ s in 𝓝[S] t,
    ‖(1 - P t) * P s‖ ≤ ρ ∧ ‖(1 - P s) * P t‖ ≤ ρ

namespace IsGappedPath

variable {δ₀ : A →ₗ.[ℂ] A} {δ : ℝ → A →ₗ.[ℂ] A} {B B' B'' P : ℝ → A} {L : ℝ → A →L[ℂ] A}
  {Δ : ℝ → ℝ} {S : Set ℝ} {s t : ℝ} (h : IsGappedPath δ₀ δ B P L Δ S)
include h

theorem norm_inverse_le (ht : t ∈ S) (X : A) : ‖L t X‖ ≤ ‖X‖ / Δ t := by
  rw [div_eq_inv_mul]
  exact (h.inverse ht).norm_le X

/-- The off-diagonal part, for `P(t)`, of an element of the domain of `δ_s`. -/
theorem offDiag_eq (hs : s ∈ S) (ht : t ∈ S) {X Y : A} (hX : (X, Y) ∈ (δ s).graph) :
    offDiag (P t) X = L t (Y - ⁅B s - B t, X⁆) := by
  have hp := (h.isStarProjection ht).isIdempotentElem
  have hδ := h.isClosedDerivation ht
  have hP := h.projection_mem ht
  have h1 : (X, Y - ⁅B s - B t, X⁆) ∈ (δ t).graph := by
    rw [h.mem_graph_iff ht]
    convert (h.mem_graph_iff hs).mp hX using 2
    simp only [Ring.lie_def]
    noncomm_ring
  set Z := Y - ⁅B s - B t, X⁆
  have hQ : (1 - P t, (0 : A)) ∈ (δ t).graph := by
    simpa using (δ t).graph.sub_mem hδ.one_mem hP
  have h2 : (offDiag (P t) X, offDiag (P t) Z) ∈ (δ t).graph := by
    have h3 := (δ t).graph.add_mem (hδ.mul_mem (hδ.mul_mem hP h1) hQ)
      (hδ.mul_mem (hδ.mul_mem hQ h1) hP)
    simpa [offDiag] using h3
  rw [← (h.inverse ht).apply_offDiag]
  exact ((h.inverse ht).apply_eq (isOffDiag_offDiag hp X) h2).symm

theorem offDiag_projection (hs : s ∈ S) (ht : t ∈ S) :
    offDiag (P t) (P s) = -L t ⁅B s - B t, P s⁆ := by
  rw [h.offDiag_eq hs ht (h.projection_mem hs), zero_sub, map_neg]

private theorem norm_offDiag_projection_le (hs : s ∈ S) (ht : t ∈ S) :
    ‖offDiag (P t) (P s)‖ ≤ ‖B s - B t‖ / Δ t := by
  rw [h.offDiag_projection hs ht, norm_neg]
  exact (h.norm_inverse_le ht _).trans
    (div_le_div_of_nonneg_right (norm_lie_projection_le (h.isStarProjection hs) _)
      (h.gap_pos ht).le)

/-- The projections differ from their first-order change by a term of second order. -/
private theorem exists_norm_projection_sub_le (ht : t ∈ S) : ∃ C, ∀ᶠ s in 𝓝[S] t,
    ‖P s - P t - offDiag (P t) (P s)‖ ≤ C * ‖B s - B t‖ ^ 2 := by
  obtain ⟨ρ, hρ1, hρ⟩ := h.exists_norm_le ht
  refine ⟨2 / (1 - ρ) * ((Δ t)⁻¹) ^ 2, ?_⟩
  filter_upwards [hρ, self_mem_nhdsWithin] with s h1 hs
  refine (norm_sub_sub_offDiag_le (h.isStarProjection ht) (h.isStarProjection hs) hρ1 h1.1
    h1.2).trans ?_
  have h2 : 0 ≤ 2 / (1 - ρ) := div_nonneg zero_le_two (sub_pos.mpr hρ1).le
  rw [mul_assoc, ← mul_pow, ← div_eq_inv_mul]
  gcongr
  exact h.norm_offDiag_projection_le hs ht

theorem continuousWithinAt_projection (ht : t ∈ S) (hB : ContinuousWithinAt B S t) :
    ContinuousWithinAt P S t := by
  obtain ⟨C, hC⟩ := h.exists_norm_projection_sub_le ht
  have h1 : Tendsto (fun s ↦ ‖B s - B t‖) (𝓝[S] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hB
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (g := fun s ↦ C * ‖B s - B t‖ ^ 2 + ‖B s - B t‖ / Δ t)
      (.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using ((h1.pow 2).const_mul C).add (h1.div_const (Δ t))))
  filter_upwards [hC, self_mem_nhdsWithin] with s h2 hs
  have h3 := norm_add_le (P s - P t - offDiag (P t) (P s)) (offDiag (P t) (P s))
  rw [sub_add_cancel] at h3
  exact h3.trans (add_le_add h2 (h.norm_offDiag_projection_le hs ht))

/-- **The derivative of the spectral projection**, `P' = L([P, B'])`. -/
theorem hasDerivWithinAt_projection (ht : t ∈ S) (hB : HasDerivWithinAt B (B' t) S t) :
    HasDerivWithinAt P (-L t ⁅B' t, P t⁆) S t := by
  have hP := h.continuousWithinAt_projection ht hB.continuousWithinAt
  obtain ⟨C, hC⟩ := h.exists_norm_projection_sub_le ht
  have h1 : HasDerivWithinAt (fun s ↦ -L t ⁅B s - B t, P s⁆) (-L t ⁅B' t, P t⁆) S t :=
    (((L t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_lie_sub hB hP)).neg
  have h2 : HasDerivWithinAt (fun s ↦ P s - P t - offDiag (P t) (P s)) 0 S t := by
    have h3 : (fun s ↦ B s - B t) =O[𝓝[S] t] fun s ↦ s - t := hB.differentiableWithinAt.isBigO_sub
    have h4 : (fun s ↦ P s - P t - offDiag (P t) (P s)) =O[𝓝[S] t] fun s ↦ ‖s - t‖ ^ 2 :=
      (Asymptotics.IsBigO.of_bound C (hC.mono fun s hs ↦ by
        simpa using hs : ∀ᶠ s in 𝓝[S] t, _ ≤ C * ‖‖B s - B t‖ ^ 2‖)).trans (h3.norm_norm.pow 2)
    have h5 : offDiag (P t) (P t) = 0 :=
      offDiag_eq_zero (h.isStarProjection ht).isIdempotentElem (Commute.refl _)
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [h5, sub_self, smul_zero, sub_zero]
    refine h4.trans_isLittleO ?_
    have h6 : (fun s : ℝ ↦ ‖s - t‖ ^ 2) =o[𝓝 t] fun s ↦ s - t := by
      simpa using Asymptotics.isLittleO_pow_sub_sub t one_lt_two
    exact h6.mono nhdsWithin_le_nhds
  have h3 := (h2.add h1).add_const (P t)
  rw [zero_add] at h3
  refine h3.congr_of_mem (fun s hs ↦ ?_) ht
  rw [Pi.add_apply, ← h.offDiag_projection hs ht]
  abel

/-- **The derivative of `L_s(X(s))`** for a differentiable curve of off-diagonal elements. -/
theorem hasDerivWithinAt_inverse (ht : t ∈ S) (hB : HasDerivWithinAt B (B' t) S t) {X : ℝ → A}
    {X' P' : A} (hX : ∀ s ∈ S, IsOffDiag (P s) (X s)) (hX' : HasDerivWithinAt X X' S t)
    (hP' : HasDerivWithinAt P P' S t) :
    HasDerivWithinAt (fun s ↦ L s (X s)) (L t (X' - ⁅B' t, L t (X t)⁆) +
      ((P' * (L t (X t) * (1 - P t)) + (1 - P t) * L t (X t) * P') -
        (P' * (L t (X t) * P t) + P t * L t (X t) * P'))) S t := by
  set Y : ℝ → A := fun s ↦ L s (X s) with hY
  have hYo : ∀ s ∈ S, IsOffDiag (P s) (Y s) := fun s hs ↦ (h.inverse hs).isOffDiag _
  -- the three parts of `Y(s)` for `P(t)`
  have hpart : ∀ s ∈ S, Y s = L t (X s - ⁅B s - B t, Y s⁆) +
      (((P s - P t) * (Y s * (1 - P t)) + (1 - P s) * Y s * (P s - P t)) -
        ((P s - P t) * (Y s * P t) + P s * Y s * (P s - P t))) := by
    intro s hs
    have h1 : (Y s, X s) ∈ (δ s).graph := by
      have h2 := (h.inverse hs).mem_graph (X s)
      rwa [(hX s hs).offDiag_eq (h.isStarProjection hs).isIdempotentElem] at h2
    obtain ⟨h3, h4⟩ := (isOffDiag_iff (h.isStarProjection hs).isIdempotentElem).mp (hYo s hs)
    rw [← h.offDiag_eq hs ht h1]
    have h5 : P t * Y s * P t =
        -((P s - P t) * (Y s * P t) + P s * Y s * (P s - P t)) := by
      have h6 : P t * Y s * P t = P s * Y s * P s -
          ((P s - P t) * (Y s * P t) + P s * Y s * (P s - P t)) := by noncomm_ring
      rw [h6, h3, zero_sub]
    have h7 : (1 - P t) * Y s * (1 - P t) =
        (P s - P t) * (Y s * (1 - P t)) + (1 - P s) * Y s * (P s - P t) := by
      have h6 : (1 - P t) * Y s * (1 - P t) = (1 - P s) * Y s * (1 - P s) +
          ((P s - P t) * (Y s * (1 - P t)) + (1 - P s) * Y s * (P s - P t)) := by noncomm_ring
      rw [h6, h4, zero_add]
    nth_rw 1 [← diag_add_offDiag (P t) (Y s), diag, h5, h7]
    abel
  -- continuity
  have hBc := hB.continuousWithinAt
  have hPc := hP'.continuousWithinAt
  have hXc := hX'.continuousWithinAt
  have hYb : IsBoundedUnder (· ≤ ·) (𝓝[S] t) fun s ↦ ‖Y s‖ := by
    obtain ⟨m, hm, hm'⟩ := h.exists_gap_le ht
    refine isBoundedUnder_of_eventually_le (a := (‖X t‖ + 1) / m) ?_
    have h1 : ∀ᶠ s in 𝓝[S] t, ‖X s‖ < ‖X t‖ + 1 :=
      hXc.norm.eventually_lt_const (lt_add_one _)
    filter_upwards [hm', h1, self_mem_nhdsWithin] with s h2 h3 hs
    exact (h.norm_inverse_le hs _).trans (div_le_div₀ (by positivity) h3.le hm h2)
  have hBz : Tendsto (fun s ↦ B s - B t) (𝓝[S] t) (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hBc
  have hPz : Tendsto (fun s ↦ P s - P t) (𝓝[S] t) (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hPc
  have hYc : ContinuousWithinAt Y S t := by
    have hYb' : ∀ c : A, IsBoundedUnder (· ≤ ·) (𝓝[S] t) fun s ↦ ‖Y s * c‖ := fun c ↦ by
      obtain ⟨M, hM⟩ := hYb
      refine isBoundedUnder_of_eventually_le (a := M * ‖c‖) ((eventually_map.mp hM).mono
        fun s hs ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
    have hPb : ∀ s ∈ S, ‖P s‖ ≤ 1 := fun s hs ↦ (h.isStarProjection hs).norm_le
    have hPb' : ∀ s ∈ S, ‖1 - P s‖ ≤ 1 := fun s hs ↦ (h.isStarProjection hs).one_sub.norm_le
    have hleft : ∀ R : ℝ → A, (∀ s ∈ S, ‖R s‖ ≤ 1) →
        IsBoundedUnder (· ≤ ·) (𝓝[S] t) fun s ↦ ‖R s * Y s‖ := fun R hR ↦ by
      obtain ⟨M, hM⟩ := hYb
      refine isBoundedUnder_of_eventually_le (a := M) ?_
      filter_upwards [eventually_map.mp hM, self_mem_nhdsWithin] with s hs hsS
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hR s hsS)).trans hs)
    have h1 : Tendsto (fun s ↦ ⁅B s - B t, Y s⁆) (𝓝[S] t) (𝓝 0) := by
      simp only [Ring.lie_def]
      simpa using (hBz.zero_mul_isBoundedUnder_le hYb).sub
        (isBoundedUnder_le_mul_tendsto_zero hYb hBz)
    have h2 := (((L t).continuous.tendsto _).comp (hXc.tendsto.sub h1)).add
      (((hPz.zero_mul_isBoundedUnder_le (hYb' (1 - P t))).add
        (isBoundedUnder_le_mul_tendsto_zero (hleft _ hPb') hPz)).sub
        ((hPz.zero_mul_isBoundedUnder_le (hYb' (P t))).add
          (isBoundedUnder_le_mul_tendsto_zero (hleft _ hPb) hPz)))
    simp only [sub_zero, add_zero] at h2
    exact h2.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ (hpart s hs).symm)
  -- the derivatives of the three parts
  have h1 : HasDerivWithinAt (fun s ↦ L t (X s - ⁅B s - B t, Y s⁆)) (L t (X' - ⁅B' t, Y t⁆)) S t :=
    ((L t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hX'.sub (hasDerivWithinAt_lie_sub hB hYc))
  have h2 := ((hasDerivWithinAt_sub_mul hP' (hYc.mul_const (1 - P t))).add
    (hasDerivWithinAt_mul_sub hP' ((hPc.const_sub 1).mul hYc))).sub
    ((hasDerivWithinAt_sub_mul hP' (hYc.mul_const (P t))).add
      (hasDerivWithinAt_mul_sub hP' (hPc.mul hYc)))
  exact (h1.add h2).congr_of_mem (fun s hs ↦ hpart s hs) ht

/-- **The corrector of the adiabatic theorem.** For a twice differentiable `B` there are
derivatives `P'` of the projections and differentiable solutions `Z = (1 - P) Z P` of
`δ_s(Z) = (1 - P) P' P`, with the bounds of the file header. -/
theorem exists_corrector (hB : ∀ t ∈ S, HasDerivWithinAt B (B' t) S t)
    (hB' : ∀ t ∈ S, HasDerivWithinAt B' (B'' t) S t) :
    ∃ P' Z Z' : ℝ → A, ∀ t ∈ S, HasDerivWithinAt P (P' t) S t ∧ HasDerivWithinAt Z (Z' t) S t ∧
      (Z t, (1 - P t) * P' t * P t) ∈ (δ t).graph ∧ P t * Z t = 0 ∧ IsOffDiag (P t) (P' t) ∧
      ‖P' t‖ ≤ ‖B' t‖ / Δ t ∧ ‖Z t‖ ≤ ‖B' t‖ / Δ t ^ 2 ∧
      ‖(1 - P t) * Z' t‖ ≤ ‖B'' t‖ / Δ t ^ 2 + 7 * ‖B' t‖ ^ 2 / Δ t ^ 3 := by
  set X : ℝ → A := fun s ↦ -⁅B' s, P s⁆ with hX
  set P' : ℝ → A := fun s ↦ L s (X s) with hP'
  set W : ℝ → A := fun s ↦ L s (P' s) with hW
  -- `D Q Y` is the derivative of the diagonal part of `L_s(X(s))`
  set D : ℝ → A → A := fun t Y ↦ (P' t * (Y * (1 - P t)) + (1 - P t) * Y * P' t) -
    (P' t * (Y * P t) + P t * Y * P' t) with hD
  set X' : ℝ → A := fun t ↦ -(⁅B'' t, P t⁆ + ⁅B' t, P' t⁆) with hX'
  set P'' : ℝ → A := fun t ↦ L t (X' t - ⁅B' t, P' t⁆) + D t (P' t) with hP''
  set W' : ℝ → A := fun t ↦ L t (P'' t - ⁅B' t, W t⁆) + D t (W t) with hW'
  have hidem : ∀ s ∈ S, IsIdempotentElem (P s) := fun s hs ↦
    (h.isStarProjection hs).isIdempotentElem
  have hXo : ∀ s ∈ S, IsOffDiag (P s) (X s) := fun s hs ↦ (isOffDiag_lie (hidem s hs) _).neg
  have hP'o : ∀ s ∈ S, IsOffDiag (P s) (P' s) := fun s hs ↦ (h.inverse hs).isOffDiag _
  have hWo : ∀ s ∈ S, IsOffDiag (P s) (W s) := fun s hs ↦ (h.inverse hs).isOffDiag _
  have hPd : ∀ t ∈ S, HasDerivWithinAt P (P' t) S t := fun t ht ↦ by
    have h1 := h.hasDerivWithinAt_projection ht (hB t ht)
    rwa [← map_neg] at h1
  have hXd : ∀ t ∈ S, HasDerivWithinAt X (X' t) S t := fun t ht ↦ by
    have h1 := (((hB' t ht).mul (hPd t ht)).sub ((hPd t ht).mul (hB' t ht))).neg
    refine h1.congr_deriv ?_
    simp only [hX', Ring.lie_def]
    abel
  have hP'd : ∀ t ∈ S, HasDerivWithinAt P' (P'' t) S t := fun t ht ↦
    h.hasDerivWithinAt_inverse ht (hB t ht) hXo (hXd t ht) (hPd t ht)
  have hWd : ∀ t ∈ S, HasDerivWithinAt W (W' t) S t := fun t ht ↦
    h.hasDerivWithinAt_inverse ht (hB t ht) hP'o (hP'd t ht) (hPd t ht)
  refine ⟨P', fun s ↦ (1 - P s) * W s * P s, fun t ↦
    (-P' t * W t + (1 - P t) * W' t) * P t + (1 - P t) * W t * P' t, fun t ht ↦ ?_⟩
  have hp := h.isStarProjection ht
  have hδ := h.isClosedDerivation ht
  have hΔ := h.gap_pos ht
  have hPm := h.projection_mem ht
  have hqp : (1 - P t) * P t = 0 := hp.one_sub_mul_self
  have hpq : P t * (1 - P t) = 0 := hp.mul_one_sub_self
  have hQ : (1 - P t, (0 : A)) ∈ (δ t).graph := by
    simpa using (δ t).graph.sub_mem hδ.one_mem hPm
  have hn1 : ‖P' t‖ ≤ ‖B' t‖ / Δ t := (h.norm_inverse_le ht _).trans
    (div_le_div_of_nonneg_right ((norm_neg _).trans_le (norm_lie_projection_le hp _)) hΔ.le)
  have hn2 : ‖W t‖ ≤ ‖B' t‖ / Δ t ^ 2 := by
    refine (h.norm_inverse_le ht _).trans ((div_le_div_of_nonneg_right hn1 hΔ.le).trans_eq ?_)
    rw [div_div, sq]
  refine ⟨hPd t ht, (((hPd t ht).const_sub 1).mul (hWd t ht)).mul (hPd t ht), ?_, ?_, hP'o t ht,
    hn1, (norm_corner_le hp _).trans hn2, ?_⟩
  · have h1 := (h.inverse ht).mem_graph (P' t)
    rw [(hP'o t ht).offDiag_eq (hidem t ht)] at h1
    simpa using hδ.mul_mem (hδ.mul_mem hQ h1) hPm
  · rw [← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul]
  · -- the diagonal parts do not contribute
    have hc1 : Commute (P t) (P' t * W t) := (hP'o t ht).commute_mul (hWo t ht)
    have hc2 : Commute (P t) (W t * P' t) := (hWo t ht).commute_mul (hP'o t ht)
    have hD1 : ∀ Y, Commute (P t) (P' t * Y) → Commute (P t) (Y * P' t) →
        Commute (P t) (D t Y) := fun Y h1 h2 ↦ by
      have h3 : D t Y = (P' t * Y * (1 - P t) + (1 - P t) * (Y * P' t)) -
          (P' t * Y * P t + P t * (Y * P' t)) := by simp only [hD, mul_assoc]
      have h4 : Commute (P t) (1 - P t) := (Commute.one_right _).sub_right (Commute.refl _)
      rw [h3]
      exact ((h1.mul_right h4).add_right (h4.mul_right h2)).sub_right
        ((h1.mul_right (Commute.refl _)).add_right ((Commute.refl _).mul_right h2))
    have hz : ∀ Y, Commute (P t) Y → (1 - P t) * Y * P t = 0 := fun Y h1 ↦ by
      rw [mul_assoc, ← h1.eq, ← mul_assoc, hqp, zero_mul]
    have hqq : (1 - P t) * (1 - P t) = 1 - P t := hp.one_sub.isIdempotentElem
    have h1 : (1 - P t) * ((-P' t * W t + (1 - P t) * W' t) * P t + (1 - P t) * W t * P' t) =
        (1 - P t) * L t (P'' t - ⁅B' t, W t⁆) * P t + (1 - P t) * (W t * P' t) := by
      have h2 : (1 - P t) * ((-P' t * W t + (1 - P t) * W' t) * P t + (1 - P t) * W t * P' t) =
          -((1 - P t) * (P' t * W t) * P t) + (1 - P t) * (1 - P t) * W' t * P t +
            (1 - P t) * (1 - P t) * (W t * P' t) := by noncomm_ring
      rw [h2, hqq, hz _ hc1, neg_zero, zero_add]
      simp only [hW']
      rw [mul_add, add_mul, hz _ (hD1 _ hc1 hc2), add_zero]
    have h2 : L t (P'' t) = L t (L t (X' t - ⁅B' t, P' t⁆)) := by
      have h3 := (hP'o t ht).commute_mul (hP'o t ht)
      simp only [hP'']
      rw [map_add, (h.inverse ht).apply_eq_zero (hidem t ht) (hD1 _ h3 h3), add_zero]
    have hb := norm_nonneg (B' t)
    have h3 : ‖L t (X' t - ⁅B' t, P' t⁆)‖ ≤ (‖B'' t‖ + 4 * ‖B' t‖ ^ 2 / Δ t) / Δ t := by
      refine (h.norm_inverse_le ht _).trans (div_le_div_of_nonneg_right ?_ hΔ.le)
      have h4 : ‖⁅B' t, P' t⁆‖ ≤ 2 * ‖B' t‖ * (‖B' t‖ / Δ t) :=
        (norm_lie_le_two _ _).trans (by gcongr)
      have h5 : ‖X' t‖ ≤ ‖B'' t‖ + 2 * ‖B' t‖ * (‖B' t‖ / Δ t) :=
        (norm_neg _).trans_le ((norm_add_le _ _).trans
          (add_le_add (norm_lie_projection_le hp _) h4))
      calc _ ≤ ‖B'' t‖ + 2 * ‖B' t‖ * (‖B' t‖ / Δ t) + 2 * ‖B' t‖ * (‖B' t‖ / Δ t) :=
            (norm_sub_le _ _).trans (add_le_add h5 h4)
        _ = _ := by ring
    have h4 : ‖⁅B' t, W t⁆‖ ≤ 2 * ‖B' t‖ * (‖B' t‖ / Δ t ^ 2) :=
      (norm_lie_le_two _ _).trans (by gcongr)
    have h5 : ‖L t (P'' t - ⁅B' t, W t⁆)‖ ≤ (‖B'' t‖ + 4 * ‖B' t‖ ^ 2 / Δ t) / Δ t / Δ t +
        2 * ‖B' t‖ * (‖B' t‖ / Δ t ^ 2) / Δ t := by
      rw [map_sub, h2]
      exact (norm_sub_le _ _).trans (add_le_add
        ((h.norm_inverse_le ht _).trans (div_le_div_of_nonneg_right h3 hΔ.le))
        ((h.norm_inverse_le ht _).trans (div_le_div_of_nonneg_right h4 hΔ.le)))
    have h6 : ‖(1 - P t) * (W t * P' t)‖ ≤ ‖B' t‖ / Δ t ^ 2 * (‖B' t‖ / Δ t) :=
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.one_sub.norm_le)).trans
        ((norm_mul_le _ _).trans (mul_le_mul hn2 hn1 (norm_nonneg _) (by positivity)))
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_corner_le hp _).trans h5) h6).trans_eq ?_)
    field_simp
    ring

end IsGappedPath

end ManyBody
