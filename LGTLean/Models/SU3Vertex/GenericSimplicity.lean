/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.GenericCyclicity
import LGTLean.Models.SU3Vertex.BandCharpoly

/-!
# Simplicity off a uniformly bounded exceptional set

For the seventh Casimir of Kadam, Naskar, Raychowdhury and Stryker,
arXiv:2407.19181v2, Eq. (67), fix all link powers of a starting ket.
Increasing the triple power leaves the dimension `n` unchanged. At most
`9 * n.choose 2` values of that power can fail the conjecture immediately
before Eq. (76), simultaneously for all spectral values. This bound holds
in arbitrary dimension and for either sign of the triple number.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

open Matrix

theorem IsCasimirBand.finrank_le_one_of_cyclic {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A) (h0 : a * b * c = 0)
    {z : ℂ} (hdet : (powerTable (z • A.map (algebraMap ℚ ℂ))ᵀ 0).det ≠ 0) (μ : ℂ) :
    Module.finrank ℂ ↥(sector (label (quanta a b c d e f) s t) ⊓
      Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  let W := sector (label (quanta a b c d e f) s t)
  let R := W ⊓ Module.End.eigenspace seventhCasimir μ
  let E := chainEquiv s t d e f h0
  let L : R →ₗ[ℂ] ℂ := (LinearMap.proj 0).comp <|
    E.symm.toLinearMap.comp (Submodule.inclusion (show R ≤ W from inf_le_left))
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    let v : W := ⟨y.val, y.property.1⟩
    have hv : E.symm v 0 = 0 := LinearMap.mem_ker.mp hy
    have he : sectorCasimir (label (quanta a b c d e f) s t) v = μ • v := by
      rw [← Module.End.mem_eigenspace_iff, sectorCasimir, Module.End.eigenspace,
        Module.End.genEigenspace_restrict]
      exact y.property.2
    rw [← hA.conj h0, LinearEquiv.conj_apply] at he
    have he' : (z • A.map (algebraMap ℚ ℂ)) *ᵥ E.symm v = (z * μ) • E.symm v := by
      rw [Matrix.smul_mulVec, ← smul_smul]
      congr 1
      apply E.injective
      rw [map_smul, E.apply_symm_apply]
      exact he
    have hz := eq_zero_of_powerTable hdet he' hv
    have hv0 : v = 0 := E.symm.injective (hz.trans (map_zero _).symm)
    have hz0 := congrArg Subtype.val hv0
    exact Subtype.ext hz0
  simpa using LinearMap.finrank_le_finrank_of_injective hL

/-- **Generic simplicity of the seventh Casimir**. With all six link powers fixed,
there are at most `9 * n.choose 2` exceptional triple powers in a sector family of
dimension `n`. The conjecture of arXiv:2407.19181v2 before Eq. (76) predicts none. -/
theorem exists_finite_exceptions_seventhCasimir (s : Bool) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) :
    ∃ S : Finset ℕ, S.card ≤ 9 * (chainLength d e f + 1).choose 2 ∧
      ∀ t ∉ S, ∀ μ : ℂ, Module.finrank ℂ ↥(sector (label (quanta a b c d e f) s t) ⊓
        Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  by_cases hd : 0 < chainLength d e f
  · choose P hP using fun j ↦ exists_ratSample s (samplePoint_ne_zero j)
    obtain ⟨S, hS, hs⟩ := cyclic_casimir_except hP a b c hd
    refine ⟨S, hS, fun t ht μ ↦ ?_⟩
    obtain ⟨A, hA⟩ := exists_casimirBand s t d e f h0
    rw [hA.eq_bandMatrix h0 hP] at hA
    exact hA.finrank_le_one_of_cyclic h0 (hs t ht) μ
  refine ⟨∅, by simp, fun t _ μ ↦ ?_⟩
  apply (Submodule.finrank_mono inf_le_left).trans
  have hw : Module.finrank ℂ (sector (label (quanta a b c d e f) s t)) =
      chainLength d e f + 1 := finrank_sector s t d e f h0
  exact hw.le.trans (by omega)

/-- In a simple sector the six labels and `C_T` give a complete orthonormal labeling. -/
theorem exists_orthonormal_seventhCasimir_of_simple {w : Bool × Fin 3 → ℕ}
    (h : ∀ μ : ℂ, Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1) :
    ∃ (n : ℕ) (b : Fin n → Fock) (μ : Fin n → ℝ), Orthonormal ℂ b ∧
      Submodule.span ℂ (Set.range b) = sector w ∧ Function.Injective μ ∧
        ∀ i, seventhCasimir (b i) = (μ i : ℂ) • b i := by
  apply exists_orthonormal_of_nondegenerate (sector w) seventhCasimir
    (fun _ ↦ seventhCasimir_mem_sector) (fun _ hx _ hy ↦ symmetric_seventhCasimir hx hy)
  intro μ x hx y hy hx0 hμx hμy
  let W := sector w ⊓ Module.End.eigenspace seventhCasimir μ
  let u : W := ⟨x, hx, Module.End.mem_eigenspace_iff.mpr hμx⟩
  let v : W := ⟨y, hy, Module.End.mem_eigenspace_iff.mpr hμy⟩
  have hu : u ≠ 0 := fun he ↦ hx0 (congrArg Subtype.val he)
  have : Nontrivial W := ⟨u, 0, hu⟩
  have h1 : Module.finrank ℂ W = 1 := le_antisymm (h μ) (Module.finrank_pos (R := ℂ))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 hu v
  exact ⟨c, congrArg Subtype.val hc.symm⟩

end LGT.SU3Vertex

end
