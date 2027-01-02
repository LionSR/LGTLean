/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTwoFieldDuality

/-!
# The links of the plaquettes and of the stars of the torus

* `LGT.AbelianFields.termSupport`: the four links of a plaquette, and the four links with an end at
  a vertex. Every link is in at most four of these sets
  (`LGT.AbelianFields.card_termSupport_filter_le`).
* `LGT.AbelianFields.norm_insMatrix_le`, `LGT.AbelianFields.insMatrix_mem_supported`: for an
  abelian group, the multiplication of the configurations by one that is trivial outside of `D` is
  an operator on the links in `D` with norm at most one.

The theorem that there is one ground state in strong fields, which was in this file for abelian
groups, is `LGT.GroupElement.IsStrong.hasOneLevel` for every finite group
(`LGTLean/Examples/StrongFieldTorus.lean`).
-/

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The links of a plaquette. -/
def plaquetteSupport (v : ZMod L × ZMod L) : Finset (TorusLink L L) :=
  {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}

/-- The links with an end at a vertex. -/
def starSupport (v : ZMod L × ZMod L) : Finset (TorusLink L L) :=
  {(v, false), (v, true), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)}

variable (L) in
/-- The links of the terms. -/
def termSupport : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) → Finset (TorusLink L L) :=
  Sum.elim plaquetteSupport starSupport

theorem card_termSupport_le (i : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) :
    (termSupport L i).card ≤ 4 := by
  rcases i with v | v <;> exact card_le_four

theorem card_termSupport_filter_le (e : TorusLink L L) :
    (univ.filter fun i ↦ e ∈ termSupport L i).card ≤ 4 := by
  obtain ⟨w, d⟩ := e
  have h1 : (univ.filter fun i ↦ (w, d) ∈ termSupport L i) ⊆
      ({.inl w, .inl (if d then (w.1 - 1, w.2) else (w.1, w.2 - 1)), .inr w,
        .inr (if d then (w.1, w.2 + 1) else (w.1 + 1, w.2))} :
          Finset ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L))) := fun i hi ↦ by
    have h2 := (mem_filter.1 hi).2
    rcases i with v | v <;>
      simp only [termSupport, Sum.elim_inl, Sum.elim_inr, plaquetteSupport, starSupport,
        mem_insert, mem_singleton] at h2 <;>
      cases d <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false,
        false_or, or_false] at h2 <;>
      rcases h2 with rfl | rfl <;> simp
  exact (card_le_card h1).trans card_le_four

theorem norm_insMatrix_le (f : TorusLink L L → G) :
    ‖insMatrix (1 : TorusLink L L → Dual G) f‖ ≤ 1 := by
  have h1 : (insMatrix (1 : TorusLink L L → Dual G) f)ᴴ *
      insMatrix (1 : TorusLink L L → Dual G) f = 1 := by
    rw [conjTranspose_insMatrix, linkPhase_one, one_smul, inv_one]
    ext g g'
    rw [insMatrix_mul_apply, linkPhase_one, one_mul, insMatrix, of_apply, linkPhase_one,
      inv_mul_cancel_right, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  have h2 := CStarRing.norm_star_mul_self (x := insMatrix (1 : TorusLink L L → Dual G) f)
  rw [star_eq_conjTranspose, h1] at h2
  have h3 : ‖(1 : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ)‖ = 1 := norm_one
  rw [h3] at h2
  nlinarith [norm_nonneg (insMatrix (1 : TorusLink L L → Dual G) f)]

theorem insMatrix_mem_supported {D : Finset (TorusLink L L)} {f : TorusLink L L → G}
    (hf : ∀ e ∉ D, f e = 1) : insMatrix (1 : TorusLink L L → Dual G) f ∈
      supportedOperators (fun _ : TorusLink L L ↦ G) D := by
  refine ⟨fun σ τ ⟨e, he, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · refine ite_eq_right fun h ↦ hne ?_
    rw [h, Pi.mul_apply, hf e he, mul_one]
  · simp only [insMatrix, of_apply, linkPhase_one]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · funext e
      by_cases he : e ∈ D
      · rw [← h2 e he, h, Pi.mul_apply, Pi.mul_apply, h1 e he]
      · rw [← h4 e he, Pi.mul_apply, hf e he, mul_one]
    · funext e
      by_cases he : e ∈ D
      · rw [h2 e he, h, Pi.mul_apply, Pi.mul_apply, h1 e he]
      · rw [← h3 e he, Pi.mul_apply, hf e he, mul_one]

end LGT.AbelianFields

end
