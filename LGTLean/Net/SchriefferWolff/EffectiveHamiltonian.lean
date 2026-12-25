/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.DirectRotation
import LGTLean.Net.SchriefferWolff.SpectralProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The effective Hamiltonian of a direct rotation

Let `p₀` and `p` be projections of a C*-algebra with `‖p - p₀‖ < 1`, let `U` be the direct
rotation from `p` to `p₀`, and let `H` be self-adjoint and commute with `p`. The effective
Hamiltonian is `H_eff = p₀ U H U* p₀`. This file proves the following exact statements.

* `U H U*` is block-diagonal with respect to `p₀`, and `H_eff = U (p H) U*`.
* If `p = χ_s(H)` is the spectral projection of a separated part of the spectrum, the spectrum of
  `H_eff + μ (1 - p₀)` is the image of the spectrum of `H` under the function equal to `x` for
  `x ∈ s` and to `μ` elsewhere. The number `μ` stands for the complementary block, on which
  `H_eff` vanishes; away from `μ` the spectrum is that of `H` in `s`.
* If `s` contains only spectrum of `H` between `x` and `y`, then `x p₀ ≤ H_eff ≤ y p₀`.
* On a Hilbert space, `U` maps the eigenspace of `H` for each eigenvalue in `s` onto that of
  `H_eff` in the range of `p₀`; the multiplicities agree.

There is no hypothesis on the dimension, nor on the size of `H`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 843–848 (the definition of `H_eff`) and 115–121 (its spectrum), in
finite dimension.

## Main definitions

* `ManyBody.DirectRotation.effective` — `H_eff`.

## Main results

* `ManyBody.DirectRotation.effective_eq` — `H_eff = U (p H) U*`.
* `ManyBody.DirectRotation.spectrum_effective_add` — the spectrum.
* `ManyBody.DirectRotation.map_eigenspace` and
  `ManyBody.DirectRotation.finrank_eigenspace` — eigenspaces and multiplicities.
-/

open Set

namespace ManyBody.DirectRotation

section CStar

variable {A : Type*} [CStarAlgebra A] {p₀ p H : A}

/-- **The effective Hamiltonian** `H_eff = p₀ U H U* p₀`, with `U` the direct rotation from `p`
to `p₀`. Source: arXiv:1105.0675, line 846. -/
noncomputable def effective (p₀ p H : A) : A :=
  p₀ * (rotation p₀ p * H * star (rotation p₀ p)) * p₀

theorem isSelfAdjoint_effective (hp₀ : IsStarProjection p₀) (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (effective p₀ p H) := by
  have h := (hH.conjugate (rotation p₀ p)).conjugate p₀
  rwa [hp₀.isSelfAdjoint.star_eq] at h

variable (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p) (h : ‖p - p₀‖ < 1)
include hp₀ hp h

theorem rotation_mul_eq : rotation p₀ p * p = p₀ * rotation p₀ p := by
  have h1 := rotation_mul_mul_star hp₀ hp h
  have h2 := (Unitary.mem_iff.mp (rotation_mem_unitary p₀ p)).1
  rw [← mul_one (rotation p₀ p * p), ← h2, ← mul_assoc, h1]

theorem star_rotation_mul_eq : star (rotation p₀ p) * p₀ = p * star (rotation p₀ p) := by
  have h1 := congrArg star (rotation_mul_eq hp₀ hp h)
  rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, hp₀.isSelfAdjoint.star_eq] at h1
  exact h1.symm

/-- The rotated operator is block-diagonal. Source: arXiv:1105.0675, lines 835–837. -/
theorem commute_rotation_conj (hc : Commute p H) :
    Commute p₀ (rotation p₀ p * H * star (rotation p₀ p)) := by
  rw [Commute, SemiconjBy, ← mul_assoc, ← mul_assoc, ← rotation_mul_eq hp₀ hp h,
    mul_assoc _ _ p₀, star_rotation_mul_eq hp₀ hp h, mul_assoc _ p H, hc.eq]
  simp only [mul_assoc]

/-- `H_eff = U (p H) U*`. -/
theorem effective_eq (hc : Commute p H) :
    effective p₀ p H = rotation p₀ p * (p * H) * star (rotation p₀ p) := by
  rw [effective, (commute_rotation_conj hp₀ hp h hc).eq, mul_assoc _ p₀ p₀,
    hp₀.isIdempotentElem, ← (commute_rotation_conj hp₀ hp h hc).eq, ← mul_assoc, ← mul_assoc,
    ← rotation_mul_eq hp₀ hp h, mul_assoc _ p H]

/-- `H_eff + μ (1 - p₀) = U (p H + μ (1 - p)) U*`. -/
theorem effective_add_smul (hc : Commute p H) (μ : ℝ) :
    effective p₀ p H + μ • (1 - p₀) =
      rotation p₀ p * (p * H + μ • (1 - p)) * star (rotation p₀ p) := by
  have h2 := (Unitary.mem_iff.mp (rotation_mem_unitary p₀ p)).2
  rw [mul_add, add_mul, ← effective_eq hp₀ hp h hc, mul_smul_comm, smul_mul_assoc, mul_sub,
    mul_one, sub_mul, h2, rotation_mul_mul_star hp₀ hp h]

end CStar

section Spectrum

variable {A : Type*} [CStarAlgebra A] {p₀ H : A} {s : Set ℝ} {Δ : ℝ}
  (hp₀ : IsStarProjection p₀) (hH : IsSelfAdjoint H) (hs : HasSpectralGap H s Δ) (hΔ : 0 < Δ)
  (h : ‖spectralProj s H - p₀‖ < 1)
include hp₀ hH hs hΔ h

/-- **The spectrum of the effective Hamiltonian.** The spectrum of `H_eff + μ (1 - p₀)` is the
image of the spectrum of `H` under the function equal to `x` in `s` and to `μ` elsewhere. Source:
arXiv:1105.0675, lines 115–121. -/
theorem spectrum_effective_add [DecidablePred (· ∈ s)] (μ : ℝ) :
    spectrum ℝ (effective p₀ (spectralProj s H) H + μ • (1 - p₀)) =
      (fun x ↦ if x ∈ s then x else μ) '' spectrum ℝ H := by
  have hc := hs.continuousOn hΔ
  have hg := continuousOn_indicator_of_gap hΔ hs (fun x ↦ x) (fun _ ↦ μ)
    (continuousOn_id' _) continuousOn_const
  have h1 : spectralProj s H * H + μ • (1 - spectralProj s H) =
      cfc (fun x ↦ if x ∈ s then x else μ) H := by
    have h2 : (1 : A) = cfc (fun _ : ℝ ↦ (1 : ℝ)) H := by rw [cfc_const 1 H hH, map_one]
    have h3 : spectralProj s H * H =
        cfc (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x * x) H := by
      rw [cfc_mul _ _ H hc (continuousOn_id' _), cfc_id' ℝ H, spectralProj]
    have hc2 : ContinuousOn (fun x ↦ (1 : ℝ) - s.indicator (fun _ ↦ (1 : ℝ)) x) (spectrum ℝ H) :=
      continuousOn_const.sub hc
    rw [h3, h2, spectralProj, ← cfc_sub _ _ H continuousOn_const hc, ← cfc_smul μ _ H hc2,
      ← cfc_add H (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x * x)
        (fun x ↦ μ • (1 - s.indicator (fun _ ↦ (1 : ℝ)) x)) (hc.mul (continuousOn_id' _))
        (hc2.const_smul μ)]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [effective_add_smul hp₀ (isStarProjection_spectralProj hs hΔ) h
    (commute_spectralProj s H), h1]
  have h2 : spectrum ℝ (rotation p₀ (spectralProj s H) * cfc (fun x ↦ if x ∈ s then x else μ) H *
      star (rotation p₀ (spectralProj s H))) =
        spectrum ℝ (cfc (fun x ↦ if x ∈ s then x else μ) H) :=
    Unitary.spectrum_star_right_conjugate
      (U := ⟨_, rotation_mem_unitary p₀ (spectralProj s H)⟩)
  rw [h2, cfc_map_spectrum _ _ hH hg]

/-- Away from the value `μ` given to the complementary block, the spectrum of `H_eff` is that of
`H` in `s`. -/
theorem spectrum_effective_add_sdiff (μ : ℝ) :
    spectrum ℝ (effective p₀ (spectralProj s H) H + μ • (1 - p₀)) \ {μ} =
      (spectrum ℝ H ∩ s) \ {μ} := by
  classical
  rw [spectrum_effective_add hp₀ hH hs hΔ h]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    by_cases hys : y ∈ s
    · simp only [hys, ite_true] at hx ⊢
      exact ⟨⟨hy, hys⟩, hx⟩
    · simp [hys] at hx
  · rintro ⟨⟨hy, hys⟩, hx⟩
    exact ⟨⟨x, hy, by simp [hys]⟩, hx⟩

/-- Every spectral value of `H` in `s` is one of `H_eff`. -/
theorem spectrum_inter_subset_spectrum_effective :
    spectrum ℝ H ∩ s ⊆ spectrum ℝ (effective p₀ (spectralProj s H) H) := by
  classical
  intro x hx
  have h1 := spectrum_effective_add hp₀ hH hs hΔ h 0
  rw [zero_smul, add_zero] at h1
  rw [h1]
  exact ⟨x, hx.1, by simp [hx.2]⟩

/-- **Order bounds**: if the spectrum of `H` in `s` lies in `[x, y]`, then
`x p₀ ≤ H_eff ≤ y p₀`. -/
theorem effective_mem_Icc [PartialOrder A] [StarOrderedRing A] {x y : ℝ}
    (hxy : spectrum ℝ H ∩ s ⊆ Icc x y) :
    x • p₀ ≤ effective p₀ (spectralProj s H) H ∧ effective p₀ (spectralProj s H) H ≤ y • p₀ := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hc := hs.continuousOn hΔ
  have key : ∀ c d : ℝ, (∀ t ∈ spectrum ℝ H ∩ s, 0 ≤ c * t + d) →
      0 ≤ c • effective p₀ (spectralProj s H) H + d • p₀ := by
    intro c d hcd
    have h1 : c • effective p₀ (spectralProj s H) H + d • p₀ =
        rotation p₀ (spectralProj s H) * (c • (spectralProj s H * H) + d • spectralProj s H) *
          star (rotation p₀ (spectralProj s H)) := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        ← effective_eq hp₀ hp h (commute_spectralProj s H), rotation_mul_mul_star hp₀ hp h]
    have h3 : c • (spectralProj s H * H) + d • spectralProj s H =
        cfc (fun t ↦ s.indicator (fun _ ↦ (1 : ℝ)) t * (c * t + d)) H := by
      have hl : ContinuousOn (fun t : ℝ ↦ c * t + d) (spectrum ℝ H) := by fun_prop
      have h4 : c • H + algebraMap ℝ A d = cfc (fun t : ℝ ↦ c * t + d) H := by
        rw [cfc_add_const d _ H (by fun_prop), cfc_const_mul_id c H]
      rw [cfc_mul _ _ H hc hl, ← h4, mul_add, mul_smul_comm, ← Algebra.commutes,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, spectralProj]
    rw [h1, h3]
    refine star_right_conjugate_nonneg (cfc_nonneg fun t ht ↦ ?_) _
    by_cases hts : t ∈ s
    · simpa [hts] using hcd t ⟨ht, hts⟩
    · simp [hts]
  have h1 := key 1 (-x) fun t ht ↦ by linarith [(hxy ht).1]
  have h2 := key (-1) y fun t ht ↦ by linarith [(hxy ht).2]
  rw [one_smul, neg_smul, ← sub_eq_add_neg] at h1
  rw [neg_smul, one_smul, neg_add_eq_sub] at h2
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

end Spectrum

/-! ### Eigenspaces -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {p₀ H : E →L[ℂ] E} {s : Set ℝ} {Δ : ℝ}

/-- The functional calculus on an eigenvector. -/
theorem cfc_apply_of_eigenvector (hH : IsSelfAdjoint H) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ H)) {t : ℝ} {x : E} (hx : H x = (t : ℂ) • x) :
    cfc f H x = (f t : ℂ) • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have : Nontrivial (E →L[ℂ] E) := by
    have : Nontrivial E := ⟨x, 0, hx0⟩
    infer_instance
  set r : E →L[ℂ] E := (innerSL ℂ x).smulRight x
  have hr : ∀ y, r y = inner ℂ x y • x := fun _ ↦ rfl
  have h1 : r * algebraMap ℝ (E →L[ℂ] E) t = H * r := by
    ext y
    rw [← Algebra.commutes]
    change (algebraMap ℝ (E →L[ℂ] E) t) (r y) = H (r y)
    rw [hr, map_smul, map_smul, hx, Algebra.algebraMap_eq_smul_one]
    simp
  have h2 := semiconjBy_cfc (.algebraMap _ (.all t)) hH h1 f
    (by rw [spectrum.scalar_eq]; exact continuousOn_singleton _ _) hf
  rw [cfc_algebraMap t f] at h2
  have h3 := congrArg (fun T : E →L[ℂ] E ↦ T x) h2
  have h4 : r x = ((‖x‖ : ℂ) ^ 2) • x := by rw [hr, inner_self_eq_norm_sq_to_K]; rfl
  have h5 : (algebraMap ℝ (E →L[ℂ] E) (f t)) (r x) = cfc f H (r x) := by
    rw [← Algebra.commutes] at h3
    exact h3
  rw [h4, map_smul, map_smul] at h5
  have h6 := smul_right_injective E (pow_ne_zero 2 (by simpa using hx0 : (‖x‖ : ℂ) ≠ 0)) h5
  rw [← h6, Algebra.algebraMap_eq_smul_one]
  simp

variable (hp₀ : IsStarProjection p₀) (hH : IsSelfAdjoint H) (hs : HasSpectralGap H s Δ)
  (hΔ : 0 < Δ) (h : ‖spectralProj s H - p₀‖ < 1)
include hp₀ hH hs hΔ h

/-- **Eigenspaces.** For an eigenvalue `t ∈ s` the direct rotation maps the eigenspace of `H`
onto the eigenspace of `H_eff` in the range of `p₀`. Source: arXiv:1105.0675, lines 115–121. -/
theorem map_eigenspace {t : ℝ} (ht : t ∈ s) :
    (Module.End.eigenspace (H : E →ₗ[ℂ] E) (t : ℂ)).map
        ((rotation p₀ (spectralProj s H) : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      Module.End.eigenspace ((effective p₀ (spectralProj s H) H : E →L[ℂ] E) : E →ₗ[ℂ] E) (t : ℂ) ⊓
        LinearMap.range (p₀ : E →ₗ[ℂ] E) := by
  have hp := isStarProjection_spectralProj hs hΔ
  set p := spectralProj s H with hpdef
  set U := rotation p₀ p
  have hU := Unitary.mem_iff.mp (rotation_mem_unitary p₀ p)
  have hU1 : ∀ x, star U (U x) = x := fun x ↦ congrArg (fun T : E →L[ℂ] E ↦ T x) hU.1
  have hU2 : ∀ x, U (star U x) = x := fun x ↦ congrArg (fun T : E →L[ℂ] E ↦ T x) hU.2
  have he : ∀ x, effective p₀ p H (U x) = U (p (H x)) := fun x ↦ by
    rw [effective_eq hp₀ hp h (commute_spectralProj s H)]
    change U (p (H (star U (U x)))) = _
    rw [hU1]
  have hUp : ∀ x, U (p x) = p₀ (U x) := fun x ↦
    congrArg (fun T : E →L[ℂ] E ↦ T x) (rotation_mul_eq hp₀ hp h)
  have hpx : ∀ x, H x = (t : ℂ) • x → p x = x := fun x hx ↦ by
    rw [hpdef, spectralProj, cfc_apply_of_eigenvector hH (hs.continuousOn hΔ) hx]
    simp [ht]
  have hcp : ∀ x, p (H x) = H (p x) := fun x ↦
    congrArg (fun T : E →L[ℂ] E ↦ T x) (commute_spectralProj s H).eq
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rw [he, hx, map_smul, hpx x hx, map_smul], U x, ?_⟩
    rw [← hUp, hpx x hx]
  · rintro ⟨hy, z, rfl⟩
    refine ⟨star U (p₀ z), ?_, hU2 _⟩
    have h1 : p (star U (p₀ z)) = star U (p₀ z) := by
      have h2 := congrArg (fun T : E →L[ℂ] E ↦ T (p₀ z)) (star_rotation_mul_eq hp₀ hp h)
      have h3 : p₀ (p₀ z) = p₀ z := congrArg (fun T : E →L[ℂ] E ↦ T z) hp₀.isIdempotentElem
      change star U (p₀ (p₀ z)) = p (star U (p₀ z)) at h2
      rw [← h2, h3]
    have h2 := he (star U (p₀ z))
    rw [hU2, hy, hcp, h1] at h2
    have h3 := congrArg (fun z ↦ (star U : E →L[ℂ] E) z) h2
    exact ((hU1 _).symm.trans h3.symm).trans (map_smul _ _ _)

/-- **Multiplicities.** An eigenvalue of `H` in `s` has the same multiplicity for `H_eff` in the
range of `p₀`. -/
theorem finrank_eigenspace {t : ℝ} (ht : t ∈ s) :
    Module.finrank ℂ (Module.End.eigenspace (H : E →ₗ[ℂ] E) (t : ℂ)) =
      Module.finrank ℂ ↥(Module.End.eigenspace
        ((effective p₀ (spectralProj s H) H : E →L[ℂ] E) : E →ₗ[ℂ] E) (t : ℂ) ⊓
          LinearMap.range (p₀ : E →ₗ[ℂ] E)) := by
  rw [← map_eigenspace hp₀ hH hs hΔ h ht]
  refine (Submodule.equivMapOfInjective _ (fun x y hxy ↦ ?_) _).finrank_eq
  have hU := (Unitary.mem_iff.mp (rotation_mem_unitary p₀ (spectralProj s H))).1
  have h1 : ∀ z, star (rotation p₀ (spectralProj s H)) (rotation p₀ (spectralProj s H) z) = z :=
    fun z ↦ congrArg (fun T : E →L[ℂ] E ↦ T z) hU
  rw [← h1 x, ← h1 y]
  exact congrArg _ hxy

end Hilbert

end ManyBody.DirectRotation
