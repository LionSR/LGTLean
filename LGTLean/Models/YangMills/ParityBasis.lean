/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumState

/-!
# A link basis of eigenvectors of a parity

Let `z` be an element of a compact matrix group with `z² = 1`. The translation `P` by `z` is a
self-adjoint involution of the states of a link that commutes with the electric energy `E²`. So
there is an orthonormal basis of common eigenvectors (`LGT.YangMills.exists_isLinkBasis_parity`): an
eigenbasis of the symmetric operator `P (E² + 1)`, whose eigenvalues `± (ev + 1)` determine both.
-/

open ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A link basis of eigenvectors of the parity** `P`, the translation by an element `z` with
`z² = 1`, for every compact matrix group with a gap of the electric energy of a link. -/
theorem exists_isLinkBasis_parity (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) {c : ℝ} (hc : HasLinkGap T c) {z : G} (hz : z * z = 1) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (s : κ → ℂ),
      IsLinkBasis μ hD hU T b ev o c ∧ ∀ k, leftHom D z (b k) = s k • b k := by
  classical
  set P := leftHom D z with hP
  set H := casimir T + 1 with hH
  have hP2 : P * P = 1 := by rw [hP, ← map_mul, hz, map_one]
  have hPH : Commute P H :=
    ((commute_casimir_leftHom hT z).symm).add_right (Commute.one_right _)
  have hPs : ∀ f f', haarInner μ hD hU (P f) f' = haarInner μ hD hU f (P f') := fun f f' ↦ by
    rw [← haarInner_leftHom μ hD hU z f (P f')]
    change _ = haarInner μ hD hU (P f) ((P * P) f')
    rw [hP2]
    rfl
  -- the inner product as a sesquilinear form
  obtain ⟨κ₀, b₀, -, hb₀, -⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hHs : ∀ f f', haarInner μ hD hU (H f) f' = haarInner μ hD hU f (H f') := fun f f' ↦ by
    have h1 := haarInner_casimir_comm μ hD hU hTh f f'
    rw [hb₀, hb₀] at h1 ⊢
    change basisInner b₀ (casimir T f + f) f' = basisInner b₀ f (casimir T f' + f')
    rw [map_add, map_add, LinearMap.add_apply, h1]
  have hHpos : ∀ f, (haarInner μ hD hU f f).re ≤ (haarInner μ hD hU f (H f)).re := fun f ↦ by
    have h1 := haarInner_casimir_nonneg μ hD hU hTh f
    rw [hb₀] at h1
    rw [hb₀, hb₀]
    change _ ≤ (basisInner b₀ f (casimir T f + f)).re
    rw [map_add, Complex.add_re]
    linarith
  -- a vector with `H f = - r f`, `r ≥ 0`, vanishes
  have hzero : ∀ (f : Space D) (r : ℝ), 0 ≤ r → H f = ((-r : ℝ) : ℂ) • f → f = 0 := by
    intro f r hr h
    have h1 := hHpos f
    have h2 := haarInner_self_nonneg μ hD hU f
    have h3 : (haarInner μ hD hU f f).im = 0 := by rw [haarInner_self]; exact Complex.ofReal_im _
    rw [h] at h1
    refine (haarInner_self_eq_zero μ hD hU).1 (Complex.ext ?_ h3)
    rw [hb₀] at h1 h2 ⊢
    rw [hb₀, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
    rw [Complex.zero_re]
    nlinarith
  obtain ⟨κ, b, ν, hb, hν⟩ := exists_haar_eigenbasis_of_symmetric μ hD hU (A := P * H)
    (fun f f' ↦ by
      change haarInner μ hD hU (P (H f)) f' = haarInner μ hD hU f ((P * H) f')
      rw [hPs, hHs, hPH.eq]
      rfl)
    fun f ↦ by
      obtain ⟨W, hW, hf⟩ := exists_isCutoff_mem f
      exact ⟨W, hW.finite, hf, fun g hg ↦ hW.leftHom_mem z _
        (W.add_mem (hW.casimir_mem T hg) hg)⟩
  have hν' : ∀ k, P (H (b k)) = (ν k : ℂ) • b k := hν
  have hHP : ∀ f, H (P f) = P (H f) := fun f ↦ (LinearMap.congr_fun hPH.eq f).symm
  have hPP : ∀ f, P (P f) = f := fun f ↦ LinearMap.congr_fun hP2 f
  -- `H` on the eigenvectors
  have h1 : ∀ k, H (b k) = ((|ν k| : ℝ) : ℂ) • b k := fun k ↦ by
    have h2 : H (H (b k)) = ((|ν k| * |ν k| : ℝ) : ℂ) • b k := by
      have h3 : H (H (b k)) = P (H (P (H (b k)))) := by rw [hHP, hPP]
      rw [h3, hν', map_smul, map_smul, hν', smul_smul, abs_mul_abs_self]
      push_cast
      rfl
    refine sub_eq_zero.1 (hzero _ |ν k| (abs_nonneg _) ?_)
    rw [map_sub, map_smul, h2, smul_sub, smul_smul]
    push_cast
    module
  have h2 : ∀ k, ν k ≠ 0 := fun k h0 ↦ by
    refine b.ne_zero k (hzero _ 0 le_rfl ?_)
    rw [h1, h0, abs_zero, neg_zero]
  have hcas : ∀ k, casimir T (b k) = ((|ν k| - 1 : ℝ) : ℂ) • b k := fun k ↦ by
    have h3 : casimir T (b k) = H (b k) - b k := by
      rw [hH, LinearMap.add_apply, one_apply_eq_self, add_sub_cancel_right]
    rw [h3, h1]
    push_cast
    module
  have hpar : ∀ k, P (b k) = ((ν k / |ν k| : ℝ) : ℂ) • b k := fun k ↦ by
    have h3 := hν' k
    have h4 : ((|ν k| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 (h2 k)
    rw [h1, map_smul] at h3
    have h5 := congrArg (fun x ↦ ((|ν k| : ℝ) : ℂ)⁻¹ • x) h3
    simp only [smul_smul, inv_mul_cancel₀ h4, one_smul] at h5
    rw [h5]
    push_cast
    rw [div_eq_inv_mul]
  -- the vacuum
  have hone : casimir T (1 : Space D) = 0 := by
    have := casimir_algebraMap T (D := D) (1 : ℂ)
    rwa [map_one] at this
  have hrepr0 : b.repr (0 : Space D) = 0 := LinearEquiv.map_zero b.repr
  obtain ⟨o, ho⟩ : ∃ o, b.repr 1 o ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h3 : (1 : Space D) = 0 := b.repr.injective
      ((Finsupp.ext hcon : b.repr 1 = 0).trans hrepr0.symm)
    have h4 := congrArg (fun f : Space D ↦ f.val 1) h3
    exact one_ne_zero h4
  have ho1 : |ν o| - 1 = 0 := by
    have h3 := repr_apply_of_eigenbasis b hcas (1 : Space D) o
    rw [hone, hrepr0, Finsupp.zero_apply, eq_comm] at h3
    exact_mod_cast (mul_eq_zero.1 h3).resolve_right ho
  have hvac : ∃ r, b o = algebraMap ℂ (Space D) r :=
    (hc.le_of_apply_eq _ _ (hcas o)).resolve_right fun h3 ↦ by
      rw [ho1] at h3
      exact h3.not_gt hc.pos
  refine ⟨κ, b, fun k ↦ |ν k| - 1, o, fun k ↦ ((ν k / |ν k| : ℝ) : ℂ),
    ⟨hb, hcas, hvac, ho1, fun k hk ↦ (hc.le_of_apply_eq _ _ (hcas k)).resolve_left ?_,
      finite_setOf_casimir_le hD hU hT hcas⟩, hpar⟩
  rintro ⟨r', hr'⟩
  obtain ⟨r, hr⟩ := hvac
  have h3 : r • b k = r' • b o := by
    rw [hr, hr', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
      smul_smul, mul_comm]
  have h4 : r = 0 := by
    have h5 := congrArg (fun x ↦ b.repr x k) h3
    simpa [Finsupp.single_apply, Ne.symm hk] using h5
  exact b.ne_zero o (by rw [hr, h4, map_zero])

end YangMills

end LGT

end
