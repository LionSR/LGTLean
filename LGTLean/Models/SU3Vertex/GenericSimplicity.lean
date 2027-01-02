/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.GenericCyclicity
import LGTLean.Models.SU3Vertex.BandCharpoly

/-!
# Simple spectrum of the seventh Casimir operator for all but finitely many numbers of determinants

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent
`SU(3)` vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

For the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` of Kadam, Naskar, Raychowdhury and
Stryker, arXiv:2407.19181v2, Eq. (67), fix the numbers `a, …, f` and let the number `t` of
determinants vary. The dimension `n` of the sector does not depend on `t`. The main result is that
for at most

  `9 * n.choose 2`

values of `t` some eigenspace of `C_T` in the sector has dimension greater than one. The
conjecture immediately before Eq. (76) says that there are no exceptions; it is proved in
`SeventhSpectrum.lean` by a different method, which does not use this file's main result.

The proof: for all but this many `t` the first coordinate vector is cyclic for the transpose of
the matrix `A` of `C_T` in the kets (`GenericCyclicity.lean`). Then an eigenvector of `A` whose
first coordinate vanishes is zero, so eigenspaces have dimension at most one.

The file also contains the general deduction that a sector with simple spectrum has an orthonormal
basis of eigenvectors of `C_T` with distinct real eigenvalues. It uses that `C_T` is symmetric and
preserves the sector.

## Main results

* `LGT.SU3Vertex.exists_finite_exceptions_seventhCasimir` — the bound for the number of
  exceptions.
* `LGT.SU3Vertex.exists_orthonormal_seventhCasimir_of_simple` — the orthonormal eigenbasis under
  the hypothesis of simplicity.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

open Matrix

/-- Let `A` be the matrix of the seventh Casimir operator in the kets of a sector and `z` a
number. If the first coordinate vector is cyclic for the transpose of `z A`, then every eigenspace
of the operator in the sector has dimension at most one. -/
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

/-- **Generic simplicity of the seventh Casimir operator.** With the six link powers of the first
ket fixed, there are at most `9 * n.choose 2` numbers `t` of determinants for which some
eigenspace has dimension greater than one, where `n` is the dimension of the sector. The
conjecture of arXiv:2407.19181v2 before Eq. (76) predicts none. -/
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

/-- If every eigenspace of the seventh Casimir operator in the sector `w` has dimension at most
one, then the sector has an orthonormal basis of eigenvectors with pairwise distinct real
eigenvalues. -/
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
