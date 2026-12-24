/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.PositiveSylvester
import LGTLean.Net.SchriefferWolff.RelativelyBounded
import LGTLean.Net.SchriefferWolff.ResolventOperator

/-!
# The Schrieffer–Wolff transformation for two unbounded blocks

Let `T` be self-adjoint and `p₀` a projection that commutes with `T`, with `T ≥ c + m` on the range
of `p₀` and `T ≤ c - m` on the kernel (`ManyBody.IsGapSplitting`). Both blocks may be unbounded, as
for the Dirac operator, where the transformation is the one of Foldy and Wouthuysen. Let `V` be
symmetric on the domain of `T` with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`, and let `v = a / m + b`. If
`15 v ≤ 1`, there are a bounded antihermitian block-off-diagonal `S` and a symmetric block-diagonal
`K` with `e^S (T + V) e^{-S} = T + K`, with equality of the domains, and

`‖S‖ ≤ 3 v`,  `‖K x‖ ≤ 2 v ‖(T - c) x‖`,  `‖(K - 𝒟 V) x‖ ≤ 30 v² ‖(T - c) x‖`

(`ManyBody.IsGapSplitting.exists_isBlockDiagonalization`). No growth of the levels and no
discreteness of the spectrum is needed.

**The point of the proof.** With `R = (T - c)⁻¹` and `A = (2 p₀ - 1) R = |T - c|⁻¹ ≥ 0`, the
equation `[S, T] = X` for a block-off-diagonal `X` is `A S + S A = - A Y` with `Y = X R`. In an
eigenbasis the solution has the entries `± Y_jk |t_k| / (|t_j| + |t_k|)`, `t = T - c`. This is not
bounded in terms of `‖Y‖ = ‖X R‖`, see `LGTLean.Net.SchriefferWolff.TriangularTruncation`, so the
operator norm from the domain to the space does not suffice, in contrast to
`LGTLean.Net.SchriefferWolff.RelativelyBounded`, where one block is bounded. For a symmetric `V` the
operator `R X` is bounded as well, and `2 ‖S‖ ≤ (‖X R‖ ‖R X‖)^{1/2}` by the arithmetic–geometric
mean inequality, `LGTLean.Net.SchriefferWolff.PositiveSylvester`. The transformation is therefore
bounded in the operator norm; no ideal norm is needed.

The file states no gauge theory and belongs in QICLean.

*Source.* The transformation that decouples the positive from the negative energies is that of
L. L. Foldy and S. A. Wouthuysen, Phys. Rev. 78 (1950) 29–36, as described in arXiv:1105.0675,
`longSWpaper_v5.tex`, line 207; the paper itself was not consulted. The convergence for relatively
bounded perturbations with these constants is not taken from a source.

## Main definitions

* `ManyBody.IsGapSplitting` — the hypothesis on `T` and `p₀`.
* `ManyBody.relativePinching` — the block-diagonal part on the bimodule.

## Main results

* `ManyBody.exists_anticommutator_inverse` — the inverse of the commutator, of norm at most `1 / 2`.
* `ManyBody.IsGapSplitting.exists_isBlockDiagonalization` — the transformation.
* `ManyBody.IsGapSplitting.le_norm_addOn_sub` — the gap that remains.
-/

open scoped ComplexOrder InnerProductSpace

namespace ManyBody

/-! ### The block-diagonal part of a relatively bounded operator -/

section Pinching

variable {𝓑 : Type*} [CStarAlgebra 𝓑] {R p : 𝓑}

private theorem commute_diag_offDiag (hpR : Commute p R) (x : 𝓑) :
    R * diag p x = diag p (R * x) ∧ diag p x * R = diag p (x * R) := by
  have h1 : Commute (1 - p) R := (Commute.one_left R).sub_left hpR
  constructor
  · rw [diag, diag, mul_add]
    simp only [← mul_assoc, ← hpR.eq, ← h1.eq]
  · rw [diag, diag, add_mul]
    simp only [mul_assoc, hpR.eq, h1.eq]

omit [CStarAlgebra 𝓑] in
private theorem diag_add' [Ring 𝓑] (p x y : 𝓑) : diag p (x + y) = diag p x + diag p y := by
  rw [diag, diag, diag]
  noncomm_ring

/-- **The block-diagonal part** of the relatively bounded operators, `(Y, Y') ↦ (𝒟 Y, 𝒟 Y')`, for a
projection that commutes with the resolvent. -/
noncomputable def relativePinching (hp : IsStarProjection p) (hpR : Commute p R) :
    relativeBimodule R →L[ℂ] relativeBimodule R :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ⟨(diag p X.val.1, diag p X.val.2), by
        change R * diag p X.val.1 = diag p X.val.2 * R
        rw [(commute_diag_offDiag hpR _).1, (commute_diag_offDiag hpR _).2]
        exact congrArg _ X.property⟩
      map_add' := fun X Y ↦ Subtype.ext (Prod.ext
        (diag_add' p X.val.1 Y.val.1) (diag_add' p X.val.2 Y.val.2))
      map_smul' := fun a X ↦ Subtype.ext (Prod.ext
        (by change diag p (a • X.val.1) = a • diag p X.val.1; simp only [diag, mul_smul_comm,
              smul_mul_assoc, smul_add])
        (by change diag p (a • X.val.2) = a • diag p X.val.2; simp only [diag, mul_smul_comm,
              smul_mul_assoc, smul_add])) } 1 fun X ↦ by
    rw [one_mul]
    exact max_le_max (norm_diag_le hp _) (norm_diag_le hp _)

variable (hp : IsStarProjection p) (hpR : Commute p R)

theorem relativePinching_val (X : relativeBimodule R) :
    (relativePinching hp hpR X).val = (diag p X.val.1, diag p X.val.2) := rfl

theorem norm_relativePinching_le (X : relativeBimodule R) : ‖relativePinching hp hpR X‖ ≤ ‖X‖ :=
  max_le_max (norm_diag_le hp _) (norm_diag_le hp _)

theorem sub_relativePinching_val (X : relativeBimodule R) :
    (X - relativePinching hp hpR X).val = (offDiag p X.val.1, offDiag p X.val.2) :=
  Prod.ext (sub_eq_of_eq_add (by
      rw [add_comm]; exact (diag_add_offDiag p X.val.1).symm))
    (sub_eq_of_eq_add (by rw [add_comm]; exact (diag_add_offDiag p X.val.2).symm))

theorem norm_sub_relativePinching_le (X : relativeBimodule R) :
    ‖X - relativePinching hp hpR X‖ ≤ ‖X‖ := by
  change ‖(X - relativePinching hp hpR X).val‖ ≤ _
  rw [sub_relativePinching_val]
  exact max_le_max (norm_offDiag_le hp _) (norm_offDiag_le hp _)

theorem relativePinching_mem_symmetricRelative {X : relativeBimodule R}
    (hX : X ∈ symmetricRelative R) : relativePinching hp hpR X ∈ symmetricRelative R := by
  change star (diag p X.val.1) = diag p X.val.2
  rw [star_diag hp.isSelfAdjoint, show star X.val.1 = X.val.2 from hX]

end Pinching

/-! ### The inverse of the commutator -/

section Solution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R p₀ : E →L[ℂ] E}

private theorem eq_of_anticommutator_eq {A S S' : E →L[ℂ] E} (hA : 0 ≤ A)
    (hi : Function.Injective A) (h : A * S + S * A = A * S' + S' * A) : S = S' := by
  have h1 : A * (S - S') + (S - S') * A = 0 := by
    rw [mul_sub, sub_mul, sub_add_sub_comm, h, sub_self]
  have h2 := mul_eq_zero_of_anticommute hA h1
  refine ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp (hi ?_)
  rw [map_zero]
  exact congrArg (fun B : E →L[ℂ] E ↦ B x) h2

/-- **The inverse of the commutator for two unbounded blocks.** Let the projection `p₀` commute with
the injective self-adjoint `R`, and let `(2 p₀ - 1) R ≥ 0`. Then there is a bounded linear `L₀` with
`(L₀ X) R - R (L₀ X) = R (X - 𝒟 X) R`, `2 ‖L₀ X‖ ≤ ‖X‖`, block-off-diagonal values, and
antihermitian values on the symmetric elements. -/
theorem exists_anticommutator_inverse (hp : IsStarProjection p₀) (hpR : Commute p₀ R)
    (hi : Function.Injective R) (hA : 0 ≤ (2 * p₀ - 1) * R) :
    ∃ L₀ : relativeBimodule R →L[ℂ] (E →L[ℂ] E),
      (∀ X, L₀ X * R - R * L₀ X = R * (X - relativePinching hp hpR X).val.1) ∧
      (∀ X, ‖L₀ X‖ ≤ 1 / 2 * ‖X‖) ∧ (∀ X, IsOffDiag p₀ (L₀ X)) ∧
      ∀ X ∈ symmetricRelative R, star (L₀ X) = -L₀ X := by
  have hpp : p₀ * p₀ = p₀ := hp.isIdempotentElem
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * p₀ - 1 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = J * R := ⟨_, rfl⟩
  rw [← hJ, ← hAdef] at hA
  have hJJ : J * J = 1 := by
    have : J * J = 4 * (p₀ * p₀) - 4 * p₀ + 1 := by rw [hJ]; noncomm_ring
    rw [this, hpp, sub_self, zero_add]
  have hJR : Commute J R :=
    hJ ▸ ((Commute.ofNat_left 2 R).mul_left hpR).sub_left (Commute.one_left R)
  have hpA : Commute p₀ A := by
    rw [hAdef, hJ]
    refine Commute.mul_right ?_ hpR
    exact ((Commute.ofNat_right p₀ 2).mul_right (Commute.refl _)).sub_right (Commute.one_right _)
  have hRA : R = A * J := by rw [hAdef, mul_assoc, ← hJR.eq, ← mul_assoc, hJJ, one_mul]
  have hRA' : R = J * A := by rw [hAdef, ← mul_assoc, hJJ, one_mul]
  have hAi : Function.Injective A := fun x y hxy ↦ hi (by
    rw [hRA']
    exact congrArg J hxy)
  have hJo : ∀ {Y : E →L[ℂ] E}, IsOffDiag p₀ Y → J * Y = -(Y * J) := fun {Y} hY ↦ by
    have h1 : p₀ * Y + Y * p₀ = Y := hY
    have h2 : J * Y + Y * J = 2 * (p₀ * Y + Y * p₀) - 2 * Y := by rw [hJ]; noncomm_ring
    rw [h1, sub_self] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hRo : ∀ {Y : E →L[ℂ] E}, IsOffDiag p₀ Y → R * Y = -(A * Y * J) := fun {Y} hY ↦ by
    rw [hRA, mul_assoc, hJo hY, mul_neg, mul_assoc]
  have hoff := fun Y : E →L[ℂ] E ↦ isOffDiag_offDiag hp.isIdempotentElem Y
  -- the two forms of the right-hand side
  have hM : ∀ X : relativeBimodule R,
      A * -offDiag p₀ X.val.1 = offDiag p₀ X.val.2 * A := fun X ↦ by
    have h1 : R * offDiag p₀ X.val.1 = offDiag p₀ X.val.2 * R := by
      have h2 := (X - relativePinching hp hpR X).property
      change R * (X - relativePinching hp hpR X).val.1 =
        (X - relativePinching hp hpR X).val.2 * R at h2
      rwa [sub_relativePinching_val] at h2
    have h3 : (A * -offDiag p₀ X.val.1) * J = (offDiag p₀ X.val.2 * A) * J := by
      rw [mul_neg, neg_mul, mul_assoc, ← mul_neg, ← hJo (hoff _), ← mul_assoc, ← hRA, h1, mul_assoc,
        ← hRA]
    have h4 := congrArg (· * J) h3
    simpa only [mul_assoc, hJJ, mul_one] using h4
  have hex : ∀ X : relativeBimodule R, ∃ S, A * S + S * A = A * -offDiag p₀ X.val.1 ∧
      ‖S‖ ≤ 1 / 2 * ‖X‖ := fun X ↦ by
    obtain ⟨S, h1, h2⟩ := exists_mul_add_mul_eq_of_nonneg hA (hM X)
    refine ⟨S, h1, ?_⟩
    rw [norm_neg] at h2
    have h3 := (norm_offDiag_le hp X.val.1).trans (norm_fst_le X.val)
    have h4 := (norm_offDiag_le hp X.val.2).trans (norm_snd_le X.val)
    have h5 : ‖offDiag p₀ X.val.2‖ * ‖offDiag p₀ X.val.1‖ ≤ ‖X‖ * ‖X‖ :=
      mul_le_mul h4 h3 (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg S, norm_nonneg X]
  choose L hL hLn using hex
  have huniq : ∀ {S S' : E →L[ℂ] E}, A * S + S * A = A * S' + S' * A → S = S' :=
    eq_of_anticommutator_eq hA hAi
  have hLo : ∀ X, IsOffDiag p₀ (L X) := fun X ↦ by
    refine .of_eq_offDiag hp.isIdempotentElem (huniq ?_)
    have h1 : ∀ S, A * offDiag p₀ S + offDiag p₀ S * A = offDiag p₀ (A * S + S * A) := fun S ↦ by
      have h2 : Commute (1 - p₀) A := (Commute.one_left A).sub_left hpA
      have h3 : A * offDiag p₀ S = offDiag p₀ (A * S) := by
        rw [offDiag, offDiag, mul_add]
        simp only [← mul_assoc, ← hpA.eq, ← h2.eq]
      have h4 : offDiag p₀ S * A = offDiag p₀ (S * A) := by
        rw [offDiag, offDiag, add_mul]
        simp only [mul_assoc, hpA.eq, h2.eq]
      rw [h3, h4, offDiag_add]
    rw [h1, hL]
    exact ((hoff _).neg.mul_of_commute_left hpA).offDiag_eq hp.isIdempotentElem
  refine ⟨LinearMap.mkContinuous
    { toFun := L
      map_add' := fun X Y ↦ huniq ?_
      map_smul' := fun a X ↦ huniq ?_ } (1 / 2) hLn, fun X ↦ ?_, hLn, hLo, fun X hX ↦ ?_⟩
  · rw [hL, mul_add, add_mul, add_add_add_comm, hL, hL, ← mul_add, ← neg_add, ← offDiag_add]
    rfl
  · rw [hL, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, hL, ← mul_smul_comm,
      smul_neg]
    congr 2
    change offDiag p₀ (a • X.val.1) = _
    simp only [offDiag, mul_smul_comm, smul_mul_assoc, smul_add]
  · change L X * R - R * L X = _
    rw [sub_relativePinching_val]
    have h1 : L X * R = L X * A * J := by rw [hRA, mul_assoc]
    rw [hRo (hLo X), hRo (hoff _), h1, sub_neg_eq_add, ← neg_mul, ← mul_neg, ← hL, add_mul,
      add_comm]
  · change star (L X) = -L X
    refine huniq ?_
    have h1 := congrArg star (hL X)
    have hAs : star A = A := hA.isSelfAdjoint
    rw [hM, star_add, star_mul, star_mul, star_mul, hAs,
      _root_.ManyBody.star_offDiag hp.isSelfAdjoint, ← show star X.val.1 = X.val.2 from hX,
      star_star] at h1
    rw [add_comm, h1, mul_neg, neg_mul, ← neg_add, hL, mul_neg, neg_neg]

end Solution

/-! ### Operators with a domain -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A projection onto the part of `T` above a gap.** The projection `p₀` commutes with `T`, the
operator `T` is at least `c + m` on the range of `p₀` and at most `c - m` on the kernel. Both blocks
may be unbounded, as for the Dirac operator with `c = 0` and `m` the mass. -/
structure IsGapSplitting (T : E →ₗ.[ℂ] E) (p₀ : E →L[ℂ] E) (c m : ℝ) : Prop where
  /-- `p₀` maps the domain to itself and commutes with `T`. -/
  map_mem {x y : E} (h : (x, y) ∈ T.graph) : (p₀ x, p₀ y) ∈ T.graph
  /-- `T ≥ c + m` on the range of `p₀`. -/
  le_inner {x y : E} (h : (x, y) ∈ T.graph) (hx : p₀ x = x) :
    m * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, y - (c : ℂ) • x⟫_ℂ
  /-- `T ≤ c - m` on the kernel of `p₀`. -/
  inner_le {x y : E} (h : (x, y) ∈ T.graph) (hx : p₀ x = 0) :
    RCLike.re ⟪x, y - (c : ℂ) • x⟫_ℂ ≤ -(m * ‖x‖ ^ 2)

namespace IsGapSplitting

variable [CompleteSpace E] {T : E →ₗ.[ℂ] E} {p₀ : E →L[ℂ] E} {c m : ℝ}
  (h : IsGapSplitting T p₀ c m) (hp : IsStarProjection p₀)
include h hp

/-- `(2 p₀ - 1) (T - c) ≥ m`. -/
theorem le_inner_reflection {x y : E} (hxy : (x, y) ∈ T.graph) :
    m * ‖x‖ ^ 2 ≤ RCLike.re ⟪(2 * p₀ - 1) x, y - (c : ℂ) • x⟫_ℂ := by
  have hpp : ∀ z, p₀ (p₀ z) = p₀ z := fun z ↦
    congrArg (fun A : E →L[ℂ] E ↦ A z) hp.isIdempotentElem
  have hps : ∀ z w, ⟪p₀ z, w⟫_ℂ = ⟪z, p₀ w⟫_ℂ := fun z w ↦ by
    conv_lhs => rw [← hp.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have h1 := h.le_inner (h.map_mem hxy) (hpp x)
  have h2 := h.inner_le (T.graph.sub_mem hxy (h.map_mem hxy))
    (by change p₀ (x - p₀ x) = 0; rw [map_sub, hpp, sub_self])
  set w := y - (c : ℂ) • x with hw
  have h3 : p₀ y - (c : ℂ) • p₀ x = p₀ w := by rw [hw, map_sub, map_smul]
  have h4 : (y - p₀ y) - (c : ℂ) • (x - p₀ x) = w - p₀ w := by
    rw [hw, map_sub, map_smul, smul_sub]
    abel
  have h5 : ⟪x - p₀ x, w - p₀ w⟫_ℂ = ⟪x, w⟫_ℂ - ⟪p₀ x, p₀ w⟫_ℂ := by
    have h6 : ⟪p₀ x, w - p₀ w⟫_ℂ = 0 := by
      rw [hps, map_sub, hpp, sub_self, inner_zero_right]
    have h7 : ⟪x, w - p₀ w⟫_ℂ = ⟪x, w⟫_ℂ - ⟪p₀ x, p₀ w⟫_ℂ := by
      rw [hps, hpp, inner_sub_right]
    rw [inner_sub_left, h6, h7, sub_zero]
  have h6 : ‖x‖ ^ 2 = ‖p₀ x‖ ^ 2 + ‖x - p₀ x‖ ^ 2 := by
    have h7 : ⟪p₀ x, x - p₀ x⟫_ℂ = 0 := by
      rw [hps, map_sub, hpp, sub_self, inner_zero_right]
    have h8 := norm_add_sq (𝕜 := ℂ) (p₀ x) (x - p₀ x)
    rw [h7, add_sub_cancel] at h8
    simpa using h8
  change m * ‖p₀ x‖ ^ 2 ≤ RCLike.re ⟪p₀ x, p₀ y - (c : ℂ) • p₀ x⟫_ℂ at h1
  change RCLike.re ⟪x - p₀ x, (y - p₀ y) - (c : ℂ) • (x - p₀ x)⟫_ℂ ≤
    -(m * ‖x - p₀ x‖ ^ 2) at h2
  rw [h3] at h1
  rw [h4, h5, map_sub] at h2
  have h9 : ⟪(2 * p₀ - 1) x, w⟫_ℂ = 2 * ⟪p₀ x, p₀ w⟫_ℂ - ⟪x, w⟫_ℂ := by
    have h10 : (2 * p₀ - 1) x = p₀ x + p₀ x - x := by rw [two_mul]; rfl
    rw [h10, inner_sub_left, inner_add_left, two_mul, ← hps (p₀ x) w, hpp]
  rw [h9, h6, map_sub, two_mul, map_add]
  linarith

/-- `‖(T - c) x‖ ≥ m ‖x‖`. -/
theorem le_norm_sub {x y : E} (hxy : (x, y) ∈ T.graph) : m * ‖x‖ ≤ ‖y - (c : ℂ) • x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, mul_zero]
    exact norm_nonneg _
  have h1 := (h.le_inner_reflection hp hxy).trans ((RCLike.re_le_norm _).trans
    (norm_inner_le_norm _ _))
  have h2 : ‖(2 * p₀ - 1) x‖ = ‖x‖ := by
    have hpp : ∀ z, p₀ (p₀ z) = p₀ z := fun z ↦
      congrArg (fun A : E →L[ℂ] E ↦ A z) hp.isIdempotentElem
    have h7 : ⟪p₀ x, x - p₀ x⟫_ℂ = 0 := by
      conv_lhs => rw [← hp.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hp.isSelfAdjoint.star_eq, map_sub, hpp, sub_self, inner_zero_right]
    have h8 := norm_add_sq (𝕜 := ℂ) (p₀ x) (x - p₀ x)
    have h9 := norm_sub_sq (𝕜 := ℂ) (p₀ x) (x - p₀ x)
    rw [h7, add_sub_cancel] at h8
    rw [h7] at h9
    have h10 : (2 * p₀ - 1) x = p₀ x - (x - p₀ x) := by
      rw [two_mul]
      change p₀ x + p₀ x - x = _
      abel
    rw [h10, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h9, h8, map_zero, mul_zero, sub_zero,
      add_zero]
  rw [h2, mul_comm ‖x‖, sq, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx)

/-- The resolvent at the middle of the gap, with the properties that the transformation needs. -/
theorem exists_resolvent (hT : IsSelfAdjoint T) (hm : 0 < m) :
    ∃ R : E →L[ℂ] E, IsResolventAt T c R ∧ star R = R ∧ ‖R‖ ≤ m⁻¹ ∧ Commute p₀ R ∧
      Function.Injective R ∧ 0 ≤ (2 * p₀ - 1) * R := by
  obtain ⟨R, hR, hRs, hRn⟩ := exists_isResolventAt hT hm fun x ↦ h.le_norm_sub hp (T.mem_graph x)
  have hc : Commute p₀ R := hR.commute h.map_mem
  refine ⟨R, hR, hRs, hRn, hc, hR.injective, ContinuousLinearMap.nonneg_iff_isPositive.mpr ?_⟩
  have hJ : Commute (2 * p₀ - 1) R :=
    ((Commute.ofNat_left 2 R).mul_left hc).sub_left (Commute.one_left R)
  have hs : star ((2 * p₀ - 1) * R) = (2 * p₀ - 1) * R := by
    rw [star_mul, hRs, star_sub, star_mul, hp.isSelfAdjoint.star_eq, star_one, star_ofNat,
      (Commute.ofNat_right p₀ 2).eq, hJ.eq]
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hs, fun w ↦ ?_⟩
  have h1 := h.le_inner_reflection hp (hR.mem_graph w)
  rw [add_sub_cancel_right] at h1
  exact le_trans (by positivity) h1

/-- **The Schrieffer–Wolff transformation for two unbounded blocks.** Let `T` be self-adjoint, `p₀`
a projection that commutes with `T`, with `T ≥ c + m` on the range and `T ≤ c - m` on the kernel,
and let `V` be a symmetric operator on the domain of `T` with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`. If
`v = a / m + b` satisfies `15 v ≤ 1`, there are a bounded antihermitian block-off-diagonal `S` and a
symmetric block-diagonal `K` on the domain of `T` with `e^S (T + V) e^{-S} = T + K`, see
`ManyBody.IsBlockDiagonalization`. The bounds are `‖S‖ ≤ 3 v` and `‖K x‖ ≤ 2 v ‖(T - c) x‖`, and `K`
differs from the block-diagonal part of `V` by at most `30 v² ‖(T - c) x‖`. -/
theorem exists_isBlockDiagonalization (hT : IsSelfAdjoint T) (hm : 0 < m)
    {V : T.domain →ₗ[ℂ] E} (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖)
    (hv : 15 * (a / m + b) ≤ 1) :
    ∃ (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E), IsBlockDiagonalization T p₀ V S K ∧
      ‖S‖ ≤ 3 * (a / m + b) ∧
      (∀ x, ‖K x‖ ≤ 2 * (a / m + b) * ‖T x - (c : ℂ) • (x : E)‖) ∧
      ∀ (x : T.domain) (hx : p₀ x ∈ T.domain),
        ‖K x - (p₀ (V ⟨p₀ x, hx⟩) + (V (x - ⟨p₀ x, hx⟩) - p₀ (V (x - ⟨p₀ x, hx⟩))))‖ ≤
          30 * (a / m + b) ^ 2 * ‖T x - (c : ℂ) • (x : E)‖ := by
  obtain ⟨R, hR, hRs, hRn, hc, hi, hA⟩ := h.exists_resolvent hp hT hm
  obtain ⟨L₀, h1, h2, h3, h4⟩ := exists_anticommutator_inverse hp hc hi hA
  obtain ⟨X, hXs, rfl, hXn⟩ := exists_eq_mulSub hR hRs hs ha hb hV hRn
  rw [← div_eq_mul_inv] at hXn
  set v := a / m + b with hvdef
  obtain ⟨Z, hZ, h5, h6, h7⟩ := exists_isDomainConjugation hR hRs hT h1
    (fun Y hY ↦ relativePinching_mem_symmetricRelative hp hc hY) h4 (le_refl 1)
    (by norm_num) (fun Y ↦ by rw [one_mul]; exact norm_sub_relativePinching_le hp hc Y) h2
    (norm_relativePinching_le hp hc) hXs (by linarith)
  have hproj : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain),
      T ⟨p₀ x, hx⟩ - (c : ℂ) • p₀ x = p₀ (T x - (c : ℂ) • (x : E)) := fun x hx ↦ by
    rw [map_sub, map_smul,
      T.mem_graph_snd_inj (T.mem_graph ⟨p₀ x, hx⟩) (h.map_mem (T.mem_graph x)) rfl]
  refine ⟨L₀ Z, _, ⟨hZ, h3 Z, fun x hx ↦ ?_⟩, by linarith, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mulSub_apply, mulSub_apply, hproj]
    exact (congrArg (fun B : E →L[ℂ] E ↦ B (T x - (c : ℂ) • (x : E)))
      (commute_diag hp.isIdempotentElem Z.val.1).eq).symm
  · refine (norm_mulSub_le _ x).trans ?_
    gcongr
    exact ((norm_fst_le _).trans h6).trans (by linarith)
  · have h8 : p₀ (mulSub T c X.val.1 ⟨p₀ x, hx⟩) + (mulSub T c X.val.1 (x - ⟨p₀ x, hx⟩) -
        p₀ (mulSub T c X.val.1 (x - ⟨p₀ x, hx⟩))) =
        mulSub T c (relativePinching hp hc X).val.1 x := by
      rw [map_sub, mulSub_apply, mulSub_apply, mulSub_apply, hproj, ← map_sub]
      rfl
    rw [h8, mulSub_apply, mulSub_apply, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    refine (norm_fst_le (relativePinching hp hc Z - relativePinching hp hc X).val).trans
      (h7.trans ?_)
    calc 2 * ‖X‖ * (5 * (1 + 1) * (1 / 2 + 1) * ‖X‖) = 30 * ‖X‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

omit hp in
/-- The gap of the transformed operator: `‖(T + K - c) x‖ ≥ (1 - κ) m ‖x‖` for an operator `K` with
`‖K x‖ ≤ κ ‖(T - c) x‖`, such as that of `exists_isBlockDiagonalization` with `κ = 2 v`. -/
theorem le_norm_addOn_sub (hp : IsStarProjection p₀) {K : T.domain →ₗ[ℂ] E} {κ : ℝ} (hκ : κ ≤ 1)
    (hK : ∀ x, ‖K x‖ ≤ κ * ‖T x - (c : ℂ) • (x : E)‖) {x y : E}
    (hxy : (x, y) ∈ (addOn T K).graph) : (1 - κ) * m * ‖x‖ ≤ ‖y - (c : ℂ) • x‖ := by
  obtain ⟨hx, rfl⟩ := mem_graph_addOn.mp hxy
  have h1 := h.le_norm_sub hp (T.mem_graph ⟨x, hx⟩)
  have h2 := _root_.norm_sub_le (T ⟨x, hx⟩ + K ⟨x, hx⟩ - (c : ℂ) • x) (K ⟨x, hx⟩)
  rw [show T ⟨x, hx⟩ + K ⟨x, hx⟩ - (c : ℂ) • x - K ⟨x, hx⟩ = T ⟨x, hx⟩ - (c : ℂ) • x by abel] at h2
  have h3 := hK ⟨x, hx⟩
  change m * ‖x‖ ≤ ‖T ⟨x, hx⟩ - (c : ℂ) • x‖ at h1
  change ‖K ⟨x, hx⟩‖ ≤ κ * ‖T ⟨x, hx⟩ - (c : ℂ) • x‖ at h3
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hκ)]

end IsGapSplitting

end Domain

end ManyBody
