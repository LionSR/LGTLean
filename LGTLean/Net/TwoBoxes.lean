/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxMeans

/-!
# Correlations of two disjoint boxes

Two boxes in a ferromagnetic system with fields (`LGT.SpinClusters.IsBox`) that have no spin in
common. `LGT.SpinClusters.coupledMean_union_le`: the mean of a product of spins in the two boxes is
at most the product of the two means with fixed spins at the boundaries. With the second inequality
of Griffiths, the correlation of the two products lies between the products of the means with free
and with fixed boundaries.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E V₁ E₁ V₂ E₂ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype V₁] [DecidableEq V₁] [Fintype E₁] [DecidableEq E₁]
  [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
  {S : E → Finset V} {S₁ : E₁ → Finset V₁} {S₂ : E₂ → Finset V₂}

/-- The sets of two systems side by side. -/
def sumSets (S₁ : E₁ → Finset V₁) (S₂ : E₂ → Finset V₂) : E₁ ⊕ E₂ → Finset (V₁ ⊕ V₂)
  | .inl e => (S₁ e).map .inl
  | .inr e => (S₂ e).map .inr

/-- **Two independent systems.** -/
theorem coupledMean_sumSets (t₁ : E₁ → ℝ) (t₂ : E₂ → ℝ) (A₁ : Finset V₁) (A₂ : Finset V₂) :
    coupledMean (sumSets S₁ S₂) (Sum.elim t₁ t₂) (spin (A₁.disjSum A₂)) =
      coupledMean S₁ t₁ (spin A₁) * coupledMean S₂ t₂ (spin A₂) := by
  have hl : ∀ (A : Finset V₁) (σ : V₁ ⊕ V₂ → ℤˣ),
      spin (A.map .inl) σ = spin A fun v ↦ σ (.inl v) := fun A σ ↦ by
    rw [spin, spin, prod_map]; rfl
  have hr : ∀ (A : Finset V₂) (σ : V₁ ⊕ V₂ → ℤˣ),
      spin (A.map .inr) σ = spin A fun v ↦ σ (.inr v) := fun A σ ↦ by
    rw [spin, spin, prod_map]; rfl
  have hw : ∀ σ : V₁ ⊕ V₂ → ℤˣ, coupledWeight (sumSets S₁ S₂) (Sum.elim t₁ t₂) σ =
      coupledWeight S₁ t₁ (fun v ↦ σ (.inl v)) * coupledWeight S₂ t₂ fun v ↦ σ (.inr v) :=
    fun σ ↦ by
      rw [coupledWeight, Fintype.prod_sum_type, coupledWeight, coupledWeight]
      congr 1
      · exact prod_congr rfl fun e _ ↦ by rw [← hl]; rfl
      · exact prod_congr rfl fun e _ ↦ by rw [← hr]; rfl
  have hs : ∀ σ : V₁ ⊕ V₂ → ℤˣ, spin (A₁.disjSum A₂) σ =
      spin A₁ (fun v ↦ σ (.inl v)) * spin A₂ fun v ↦ σ (.inr v) := fun σ ↦ by
    rw [spin, prod_disjSum]; rfl
  have hsum : ∀ (f : (V₁ → ℤˣ) → ℝ) (g : (V₂ → ℤˣ) → ℝ),
      ∑ σ : V₁ ⊕ V₂ → ℤˣ, f (fun v ↦ σ (.inl v)) * g (fun v ↦ σ (.inr v)) =
        (∑ σ, f σ) * ∑ σ, g σ := fun f g ↦ by
    rw [sum_mul_sum, ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _)]
    rfl
  rw [coupledMean, coupledMean, coupledMean, div_mul_div_comm, ← hsum, ← hsum]
  congr 1
  · refine sum_congr rfl fun σ _ ↦ ?_
    rw [hw, hs]
    ring
  · exact sum_congr rfl fun σ _ ↦ hw σ

variable {ι₁ : V₁ ↪ V} {j₁ : E₁ ↪ E} {ι₂ : V₂ ↪ V} {j₂ : E₂ ↪ E} {t : E → ℝ}

/-- **The correlation of two boxes** is at most the product of the means with fixed boundaries. -/
theorem coupledMean_union_le (h₁ : IsBox S₁ S ι₁ j₁) (h₂ : IsBox S₂ S ι₂ j₂)
    (hι : ∀ v v', ι₁ v ≠ ι₂ v') (hj : ∀ e e', j₁ e ≠ j₂ e') (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e ≤ 1) {u₁ : E₁ → ℝ} {u₂ : E₂ → ℝ} (hu₁ : ∀ e, t (j₁ e) ≤ u₁ e)
    (hu₁' : ∀ e, u₁ e ≤ 1) (hu₂ : ∀ e, t (j₂ e) ≤ u₂ e) (hu₂' : ∀ e, u₂ e ≤ 1)
    (hfix : ∀ v, ∃ e, S e = {v})
    (hout₁ : ∀ e, (∀ e', j₁ e' ≠ e) → ∀ v', ι₁ v' ∈ S e → ∃ e', S₁ e' = {v'} ∧ u₁ e' = 1)
    (hout₂ : ∀ e, (∀ e', j₂ e' ≠ e) → ∀ v', ι₂ v' ∈ S e → ∃ e', S₂ e' = {v'} ∧ u₂ e' = 1)
    (A₁ : Finset V₁) (A₂ : Finset V₂) :
    coupledMean S t (spin (A₁.map ι₁ ∪ A₂.map ι₂)) ≤
      coupledMean S₁ u₁ (spin A₁) * coupledMean S₂ u₂ (spin A₂) := by
  let ι : V₁ ⊕ V₂ ↪ V := ⟨Sum.elim ι₁ ι₂, ι₁.injective.sumElim ι₂.injective hι⟩
  let j : E₁ ⊕ E₂ ↪ E := ⟨Sum.elim j₁ j₂, j₁.injective.sumElim j₂.injective hj⟩
  have hmap₁ : ∀ A : Finset V₁, (A.map .inl).map ι = A.map ι₁ := fun A ↦ by
    rw [map_map]; rfl
  have hmap₂ : ∀ A : Finset V₂, (A.map .inr).map ι = A.map ι₂ := fun A ↦ by
    rw [map_map]; rfl
  have hbox : IsBox (sumSets S₁ S₂) S ι j := ⟨fun e ↦ by
    rcases e with e | e
    · exact (h₁.map_eq e).trans (hmap₁ _).symm
    · exact (h₂.map_eq e).trans (hmap₂ _).symm⟩
  have h := (hbox.coupledMean_mem_Icc ht ht1 (u' := Sum.elim u₁ u₂)
    (fun e ↦ by rcases e with e | e; exacts [hu₁ e, hu₂ e])
    (fun e ↦ by rcases e with e | e; exacts [hu₁' e, hu₂' e]) (fun v _ ↦ hfix v)
    (fun e he v hv ↦ by
      rcases v with v | v
      · obtain ⟨e', h3, h4⟩ := hout₁ e (fun e' ↦ he (.inl e')) v hv
        exact ⟨.inl e', by rw [sumSets, h3, map_singleton]; rfl, h4⟩
      · obtain ⟨e', h3, h4⟩ := hout₂ e (fun e' ↦ he (.inr e')) v hv
        exact ⟨.inr e', by rw [sumSets, h3, map_singleton]; rfl, h4⟩) (A₁.disjSum A₂)).2
  rw [coupledMean_sumSets] at h
  have h5 : (A₁.disjSum A₂).map ι = A₁.map ι₁ ∪ A₂.map ι₂ := by
    ext v
    simp only [mem_map, mem_union, Sum.exists, inl_mem_disjSum, inr_mem_disjSum]
    rfl
  rwa [h5] at h

end LGT.SpinClusters

end
