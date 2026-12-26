/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GradedBasis
import LGTLean.Models.YangMills.PhaseLinks
import LGTLean.Realization.UnitaryGap
import LGTLean.Realization.WeightGap

/-!
# A link basis of definite abelian flux

For a compact group of matrices that contains the phases `e^{i θ} 1`, with a gap of the electric
energy of a link, there is an orthonormal basis of eigenfunctions of `E²` of definite abelian flux
(`LGT.YangMills.exists_isLinkBasis_charged`), and in particular for `U(N)`
(`LGT.YangMills.exists_isLinkBasis_charged_unitary`).

*Proof.* Every representative function is a finite sum of functions of integer flux, and the abelian
flux commutes with `E²` (`LGT.YangMills.exists_isLinkBasis_graded`).
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- **The functions of abelian flux `m`** on a link. -/
def fluxSpace (Q : lieAlgebra D) (z : ℝ → G) (m : ℤ) : Submodule ℂ (Space D) where
  carrier := {f | leftGen D Q f = (m : ℂ) • f ∧
    ∀ θ : ℝ, leftHom D (z θ) f = Complex.exp ((θ * m : ℝ) * Complex.I) • f}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
    ⟨by rw [map_add, h1, h3, smul_add], fun θ ↦ by rw [map_add, h2, h4, smul_add]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun θ ↦ by rw [map_zero, smul_zero]⟩
  smul_mem' := fun r f ⟨h1, h2⟩ ↦
    ⟨by rw [map_smul, h1, smul_comm], fun θ ↦ by rw [map_smul, h2, smul_comm]⟩

variable {Q : lieAlgebra D} {z : ℝ → G}

theorem mul_mem_fluxSpace {m m' : ℤ} {f f' : Space D} (hf : f ∈ fluxSpace Q z m)
    (hf' : f' ∈ fluxSpace Q z m') : f * f' ∈ fluxSpace Q z (m + m') := by
  refine ⟨?_, fun θ ↦ ?_⟩
  · rw [leftGen_mul, hf.1, hf'.1]
    push_cast
    rw [mul_smul_comm, mul_smul_comm, mul_comm f' f, ← add_smul, add_comm]
  · have h1 : leftHom D (z θ) (f * f') = leftHom D (z θ) f * leftHom D (z θ) f' :=
      RepFunctions.ext fun u ↦ rfl
    rw [h1, hf.2, hf'.2, smul_mul_smul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

variable (hQ : Q.val = 1) (hz : ∀ θ, D (z θ) = Complex.exp ((θ : ℂ) * Complex.I) • 1)
  (hinj : Function.Injective D)

include hQ hz hinj in
/-- **Every representative function is a sum of functions of integer flux.** -/
theorem iSup_fluxSpace : ⨆ m, fluxSpace Q z m = ⊤ := by
  have h1 : ∀ θ, (z θ)⁻¹ = z (-θ) := fun θ ↦ inv_eq_of_mul_eq_one_right (hinj (by
    rw [map_mul, hz, hz, map_one, Matrix.smul_mul, one_mul, smul_smul, ← Complex.exp_add]
    push_cast
    rw [neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]))
  refine eq_top_iff.2 fun f h0 ↦ ?_
  clear h0
  induction f using RepFunctions.induction with
  | coeff i j =>
    refine Submodule.mem_iSup_of_mem (-1) ⟨?_, fun θ ↦ ?_⟩
    · rw [leftGen_apply, (isLeftGen_leftDer Q).coeff, hQ]
      simp [Matrix.one_apply]
    · rw [leftHom_apply, leftTranslate_coeff, h1, hz]
      simp [Matrix.one_apply, Matrix.smul_apply]
  | coeffInv i j =>
    refine Submodule.mem_iSup_of_mem 1 ⟨?_, fun θ ↦ ?_⟩
    · rw [leftGen_apply, (isLeftGen_leftDer Q).coeffInv, hQ]
      simp [Matrix.one_apply]
    · rw [leftHom_apply, leftTranslate_coeffInv, hz]
      simp [Matrix.one_apply, Matrix.smul_apply]
  | algebraMap r =>
    refine Submodule.mem_iSup_of_mem 0 ⟨?_, fun θ ↦ ?_⟩
    · rw [leftGen_algebraMap, Int.cast_zero, zero_smul]
    · have h2 : leftHom D (z θ) (algebraMap ℂ (Space D) r) = algebraMap ℂ (Space D) r :=
        RepFunctions.ext fun u ↦ rfl
      rw [h2]
      simp
  | add f f' hf hf' => exact Submodule.add_mem _ hf hf'
  | mul f f' hf hf' =>
    refine Submodule.iSup_induction _ (motive := fun f ↦ f * f' ∈ ⨆ m, fluxSpace Q z m) hf
      (fun m f hf ↦ ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
      fun f g hf hg ↦ by rw [add_mul]; exact Submodule.add_mem _ hf hg
    refine Submodule.iSup_induction _ (motive := fun f' ↦ f * f' ∈ ⨆ m, fluxSpace Q z m) hf'
      (fun m' f' hf' ↦ Submodule.mem_iSup_of_mem _ (mul_mem_fluxSpace hf hf'))
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      fun f g hf hg ↦ by rw [mul_add]; exact Submodule.add_mem _ hf hg

/-! ### The basis -/

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

include hQ hz hinj in
/-- **A link basis of definite abelian flux.** For a compact group of matrices that contains the
phases `e^{i θ} 1`, with a gap `c` of the electric energy of a link, there is an orthonormal
basis of eigenfunctions of `E²` that is charged. -/
theorem exists_isLinkBasis_charged (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (q : κ → ℝ),
      IsLinkBasis μ hD hU T b ev o c ∧ IsChargedBasis b Q z q := by
  have hQh : Q.val.IsHermitian := by rw [hQ]; exact isHermitian_one
  -- the flux commutes with the electric energy
  have hcomm : ∀ (X : lieAlgebra D) (f : Space D),
      leftGen D X (leftGen D Q f) = leftGen D Q (leftGen D X f) := fun X f ↦ by
    have h1 : ⁅X, Q⁆ = 0 := Subtype.ext (by
      change X.val * Q.val - Q.val * X.val = 0
      rw [hQ, mul_one, one_mul, sub_self])
    have h2 := leftGen_lie X Q
    rw [h1] at h2
    have h3 := LinearMap.congr_fun h2 f
    have h4 : leftGen D (0 : lieAlgebra D) = 0 := by rw [← leftGenₗ_apply, map_zero]
    rw [h4] at h3
    simp only [LinearMap.zero_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h3
    exact sub_eq_zero.1 h3
  have hCQ : Commute (casimir T) (leftGen D Q) := LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, casimir_apply, casimir_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hcomm, hcomm]
  have hsup := iSup_fluxSpace hQ hz hinj
  obtain ⟨κ, b, ev, o, m, hb, hm⟩ := exists_isLinkBasis_graded μ hD hU hT hc
    (fun f f' ↦ haarInner_leftGen μ hD hU hQh f f') hCQ
    (eq_top_iff.2 (hsup ▸ iSup_mono fun m f hf ↦ Module.End.mem_eigenspace_iff.2 hf.1))
  have hmem : ∀ k, b k ∈ fluxSpace Q z (m k) := fun k ↦
    mem_of_apply_eq_smul (F := fluxSpace Q z) (c := fun m : ℤ ↦ (m : ℂ)) Int.cast_injective
      (fun _ _ hf ↦ hf.1) hsup (hm k)
  refine ⟨κ, b, ev, o, fun k ↦ m k, hb, ⟨hQ, hz, fun k ↦ ?_, fun θ k ↦ (hmem k).2 θ⟩⟩
  rw [hm]
  push_cast
  rfl

/-! ### The unitary group -/

/-- The phases as elements of the unitary group. -/
def unitaryPhase (n : Type*) [Fintype n] [DecidableEq n] (θ : ℝ) : unitaryGroup n ℂ :=
  ⟨Complex.exp ((θ : ℂ) * Complex.I) • 1, by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    simp⟩

/-- **A charged link basis for `U(N)`**, `N ≥ 1`, with the gap `N/2`. -/
theorem exists_isLinkBasis_charged_unitary [Nonempty n] [MeasurableSpace (unitaryGroup n ℂ)]
    [BorelSpace (unitaryGroup n ℂ)] (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T) :
    ∃ (Q : lieAlgebra (unitaryHom n)) (κ : Type) (b : Module.Basis κ ℂ (Space (unitaryHom n)))
      (ev : κ → ℝ) (o : κ) (q : κ → ℝ),
      IsLinkBasis μ continuous_unitaryHom unitaryHom_mem_unitaryGroup T b ev o
        ((Fintype.card n : ℝ) / 2) ∧ IsChargedBasis b Q (unitaryPhase n) q := by
  exact ⟨⟨1, mem_lieAlgebra_unitary 1⟩, exists_isLinkBasis_charged rfl (fun θ ↦ rfl)
    Subtype.val_injective μ
    continuous_unitaryHom unitaryHom_mem_unitaryGroup hT (hasLinkGap_unitary hT)⟩

end YangMills

end LGT
