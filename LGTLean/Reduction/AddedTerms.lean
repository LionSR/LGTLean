/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CoarseHeight
import LGTLean.Reduction.SiteTerms

/-!
# A planar Hamiltonian with additional terms

A Hamiltonian in the plane (`LGT.LocalCutoff.IsPlanarHamiltonian`) stays one if bounded local terms
are added: the bounds of the norms, of the number of terms at a site and of the diameters are the
only ones that change (`LGT.LocalCutoff.IsPlanarHamiltonian.sumElim`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-- The bounds with additional terms of norm at most `τ'`, at most `n'` of them at a site and with
diameters of at most `R'`. -/
def PlanarBounds.addTerms (D : PlanarBounds) (τ' : ℝ) (n' R' : ℕ) : PlanarBounds :=
  { D with
    τ := max D.τ τ'
    n := D.n + n'
    R := max D.R R'
    τ_nonneg := D.τ_nonneg.trans (le_max_left _ _) }

/-- A term made of operators on single sites, for the coarser height `⌊f / (K + 1)⌋`. -/
theorem IsSiteTerm.coarsen {𝔼 κ : Type*} [Fintype 𝔼] {f : κ → ℕ} {S : Finset 𝔼}
    {X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ} {N : ℕ} (h : IsSiteTerm f S X X' C N) (K : ℕ) :
    IsSiteTerm (fun l ↦ f l / (K + 1)) S X X' C N :=
  have key : ∀ {x y : ℕ}, x ≤ y + 1 → x / (K + 1) ≤ y / (K + 1) + 1 := fun {x y} hxy ↦ by
    rw [← Nat.add_div_right y K.succ_pos]
    exact Nat.div_le_div_right (hxy.trans (by omega))
  { h with
    raisesBy := fun s k j hj ↦ key (h.raisesBy s k j hj)
    raisesBy_adjoint := fun s k j hj ↦ key (h.raisesBy_adjoint s k j hj) }

/-- **Additional bounded local terms.** -/
theorem IsPlanarHamiltonian.sumElim {𝔼 κ P P' : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
    [Fintype P'] {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
    {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
    {o : κ} (h : IsPlanarHamiltonian D pos T S f u o)
    {T' : P' → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S' : P' → Finset 𝔼} {τ' : ℝ} {n' R' : ℕ}
    (h' : IsLocalInteraction T' S' f τ' n')
    (hdist : ∀ p, ∀ e ∈ S' p, ∀ e' ∈ S' p,
      (planeDomainGraph Λ).edist (pos e) (pos e') ≤ (R' : ℕ)) :
    IsPlanarHamiltonian (D.addTerms τ' n' R') pos (Sum.elim T T') (Sum.elim S S') f u o where
  mem := by rintro (p | p); exacts [h.mem p, h'.mem p]
  isSelfAdjoint := by rintro (p | p); exacts [h.isSelfAdjoint p, h'.isSelfAdjoint p]
  norm_le := by
    rintro (p | p)
    exacts [(h.norm_le p).trans (le_max_left _ _), (h'.norm_le p).trans (le_max_right _ _)]
  card_le e := by
    classical
    have h1 := h.card_le e
    have h2 := h'.card_le e
    rw [Finset.card_filter] at h1 h2 ⊢
    rw [Fintype.sum_sum_type]
    exact Nat.add_le_add h1 h2
  raises := by rintro (p | p); exacts [h.raises p, h'.raises p]
  card_pos_le := h.card_pos_le
  edist_le := by
    rintro (p | p) e he e' he'
    · exact (h.edist_le p e he e' he').trans (by exact_mod_cast le_max_left D.R R')
    · exact (hdist p e he e' he').trans (by exact_mod_cast le_max_right D.R R')
  energy_nonneg := h.energy_nonneg
  energy_vacuum := h.energy_vacuum
  growth_le := h.growth_le
  energy_le := h.energy_le
  sum_exp_le := h.sum_exp_le

end LocalCutoff

end LGT

end
