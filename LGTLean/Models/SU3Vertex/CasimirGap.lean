/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.FactorSpectrum
import LGTLean.Net.InversePositive.NextLevel

/-!
# Transferring consecutive levels to the Casimir spectrum

This transfer includes the multiplicity in the complex Fock space.
All sign and order comparisons take place on the shorter real chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

/-- The least eigenvalue strictly above a threshold, with multiplicity one. -/
structure IsSimpleLevel (w : Bool × Fin 3 → ℕ) (a r : ℝ) : Prop where
  lt : a < r
  simple : Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir (r : ℂ)) = 1
  least : ∀ (u : ℝ), a < u → ∀ v ∈ sector w, v ≠ 0 → seventhCasimir v = (u : ℂ) • v → r ≤ u

/-- The least strictly positive level of the sector is simple. -/
abbrev IsSimpleGap (w : Bool × Fin 3 → ℕ) (r : ℝ) := IsSimpleLevel w 0 r

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem scaled_eigen_iff (v : Fin (n + 1) → ℂ) (r : ℝ) :
    seventhCasimir (Q.lift s n t v) = (r : ℂ) • Q.lift s n t v ↔
      (Q.product n t).map Complex.ofRealHom *ᵥ v =
        ((Q.totalScale n t * r : ℝ) : ℂ) • v := by
  rw [lift_eigen_iff, Q.map_product, Complex.ofReal_mul,
    ← Q.map_totalScale n t Complex.ofRealHom]
  rfl

variable {Q n t} {a l : ℝ} {v : Fin (n + 1) → ℝ}

theorem level_lift (h : IsNext (Q.product n t) a l v) :
    seventhCasimir (Q.lift s n t (fun i ↦ (v i : ℂ))) =
      ((l / Q.totalScale n t : ℝ) : ℂ) • Q.lift s n t (fun i ↦ (v i : ℂ)) := by
  rw [scaled_eigen_iff, mul_div_cancel₀ l (Q.totalScale_pos n t).ne']
  exact complex_eigen h.eigen

theorem level_lift_ne_zero (h : IsNext (Q.product n t) a l v) :
    Q.lift s n t (fun i ↦ (v i : ℂ)) ≠ 0 := by
  exact fun hz ↦ complex_ne_zero h.nonzero (Q.lift_injective s n t (hz.trans (map_zero _).symm))

theorem level_eigenspace (ha : 0 ≤ a) (h : IsNext (Q.product n t) a l v) :
    sector (Q.weight (n + 1) t s) ⊓
      Module.End.eigenspace seventhCasimir ((l / Q.totalScale n t : ℝ) : ℂ) =
      Submodule.span ℂ {Q.lift s n t (fun i ↦ (v i : ℂ))} := by
  have hD := Q.totalScale_pos n t
  apply le_antisymm
  · intro p hp
    have he := Module.End.mem_eigenspace_iff.mp hp.2
    have hn : ((l / Q.totalScale n t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (ha.trans_lt h.lt) hD).ne'
    obtain ⟨x, rfl⟩ := Q.exists_lift_of_eigen s n t hp.1 hn he
    rw [Q.scaled_eigen_iff, mul_div_cancel₀ l hD.ne'] at he
    obtain ⟨z, rfl⟩ := simple_complex h.simple he
    exact Submodule.mem_span_singleton.mpr ⟨z, (map_smul _ _ _).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Q.lift_mem _ _ _ _, Module.End.mem_eigenspace_iff.mpr (level_lift s h)⟩

theorem simpleLevel (ha : 0 ≤ a) (h : IsNext (Q.product n t) a l v) :
    IsSimpleLevel (Q.weight (n + 1) t s) (a / Q.totalScale n t) (l / Q.totalScale n t) := by
  have hD := Q.totalScale_pos n t
  refine ⟨(div_lt_div_iff_of_pos_right hD).mpr h.lt, ?_, ?_⟩
  · rw [level_eigenspace s ha h, finrank_span_singleton (level_lift_ne_zero s h)]
  · intro r hr p hp hn he
    have hp' := (div_nonneg ha hD.le).trans_lt hr
    obtain ⟨x, rfl⟩ := Q.exists_lift_of_eigen s n t hp (Complex.ofReal_ne_zero.mpr hp'.ne') he
    rw [Q.scaled_eigen_iff] at he
    apply (div_le_iff₀' hD).mpr
    exact least_complex (h.least _ ((div_lt_iff₀' hD).mp hr))
      (fun hz ↦ hn (by rw [hz, map_zero])) he

theorem firstLevel (h : IsBottom (Q.product n t) l v) : IsNext (Q.product n t) 0 l v :=
  ⟨h.pos, fun e ↦ (h.strict 0).ne' (congrFun e 0), h.eigen, h.least, h.simple⟩

theorem simpleGap (h : IsBottom (Q.product n t) l v) :
    IsSimpleGap (Q.weight (n + 1) t s) (l / Q.totalScale n t) := by
  simpa only [zero_div] using simpleLevel s le_rfl (firstLevel h)

end LoopChain

end LGT.SU3Vertex.LoopChart

end
