/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.WeightedEnergy

/-!
# No eigenspace has dimension greater than two

This addresses the nondegeneracy conjecture before Eq. (76) in
arXiv:2407.19181v2. Here the energy estimate reduces the possibilities to singlets and
doublets. The shooting argument in `SingleObservation` excludes
the latter.
The argument works uniformly in all representation labels.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

def realLevel (r : ℝ) :=
  Module.End.eigenspace ((Q.product n t).map Complex.ofRealHom).mulVecLin (r : ℂ)

/-- Two samples, one of the state and one after the passive factor. -/
def boundaryMap : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.proj 0).prod
    ((LinearMap.proj 0).comp ((Q.mat true n t).map Complex.ofRealHom).mulVecLin)

theorem boundary_injective (pf : PerronFor (Fin (n + 1))) (r : ℝ) :
    Function.Injective ((Q.boundaryMap n t).comp (Q.realLevel n t r).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have he := Module.End.mem_eigenspace_iff.mp v.property
  have hb := LinearMap.mem_ker.mp hv
  exact Subtype.ext (Q.two_boundary n t pf he (congrArg Prod.fst hb) (congrArg Prod.snd hb))

theorem rank_realLevel (pf : PerronFor (Fin (n + 1))) (r : ℝ) :
    Module.finrank ℂ (Q.realLevel n t r) ≤ 2 := by
  simpa [Module.finrank_prod] using
    LinearMap.finrank_le_finrank_of_injective (Q.boundary_injective n t pf r)

/-- Transfer a positive-level multiplicity bound to the full sector. -/
theorem rank_transfer {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ r : ℝ, 0 < r → Module.finrank ℂ (Q.realLevel n t r) ≤ d) (μ : ℂ) :
    Module.finrank ℂ ↥(sector (Q.weight (n + 1) t s) ⊓
      Module.End.eigenspace seventhCasimir μ) ≤ d := by
  let W := sector (Q.weight (n + 1) t s)
  by_cases h₀ : μ = 0
  · have hW : W ≠ ⊥ := by
      intro h
      have hd : Module.finrank ℂ W = n + 2 := Q.dimension _ _ _
      rw [h, finrank_bot] at hd
      omega
    rw [h₀, Module.End.eigenspace_zero, finrank_sector_inf_ker hW]
    exact hd
  by_cases hn : W ⊓ Module.End.eigenspace seventhCasimir μ = ⊥
  · rw [hn, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨p, hp, hp'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨r, hr, rfl⟩ := nonneg_of_seventhCasimir_eq_smul (sector_le_harmonic _ hp.1)
    hp' (Module.End.mem_eigenspace_iff.mp hp.2)
  have hp₀ : 0 < r := lt_of_le_of_ne hr (fun e ↦ h₀ (by rw [← e, Complex.ofReal_zero]))
  apply le_trans _ (h _ (mul_pos (Q.totalScale_pos n t) hp₀))
  apply le_trans _ (Submodule.finrank_map_le (Q.lift s n t) _)
  apply Submodule.finrank_mono
  intro z hz
  have he := Module.End.mem_eigenspace_iff.mp hz.2
  obtain ⟨v, rfl⟩ := Q.exists_lift_of_eigen s n t hz.1 h₀ he
  exact ⟨v, Module.End.mem_eigenspace_iff.mpr ((Q.scaled_eigen_iff _ _ _ _ _).mp he), rfl⟩

theorem rank_le_two (pf : PerronFor (Fin (n + 1))) (μ : ℂ) :
    Module.finrank ℂ ↥(sector (Q.weight (n + 1) t s) ⊓
      Module.End.eigenspace seventhCasimir μ) ≤ 2 :=
  Q.rank_transfer s n t (by decide) (fun r _ ↦ Q.rank_realLevel n t pf r) μ

end LoopChain

end LGT.SU3Vertex.LoopChart

end
