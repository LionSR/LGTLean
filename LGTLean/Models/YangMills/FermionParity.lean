/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PositionTerms

/-!
# The states with a given parity of the number of the fermions

The parity of the number of all fermions is the product of the parities at the vertices. The
functions with the parity `s = ±1` are `LGT.YangMills.MatterSites.fermionParity`.

An auxiliary `ℤ₂` field on a graph of positions exists for a state if its Gauss law has a solution
(`LGT.PositionParity.sector`). **On a connected graph this is a condition on the total parity
only** (`LGT.YangMills.MatterSites.sector_positionParity`): signs at the vertices of a connected
graph are the boundary of a set of edges if and only if their product is one
(`LGT.YangMills.MatterSites.exists_vertexSign_eq`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

section Defs

variable (κ : Type*) {m V E : Type*} [Fintype V]

/-- **The functions with the parity `s` of the number of the fermions**: they vanish on the
configurations for which the product of the parities `q_v` over all vertices is not `s`. -/
def fermionParity (q : V → m → ℂ) (s : ℂ) : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m)) where
  carrier := {ψ | ∀ k, ∏ v, q v (k (.inr v)).2 ≠ s → ψ k = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' k hk := by rw [lp.coeFn_add, Pi.add_apply, h k hk, h' k hk, add_zero]
  smul_mem' c ψ h k hk := by rw [lp.coeFn_smul, Pi.smul_apply, h k hk, smul_zero]

end Defs

variable {κ m V E P F : Type*} [Fintype F] [DecidableEq F]

/-- **Signs on a connected graph are the boundary of a set of edges if their product is one.** -/
theorem exists_vertexSign_eq [Fintype P] [DecidableEq P] {Γ : Lattice P F}
    (hconn : ∀ x y, Nonempty (Γ.Path x y)) {w : P → ℂ} (hw : ∀ x, w x * w x = 1)
    (hprod : ∏ x, w x = 1) : ∃ ε, ∀ x, vertexSign Γ ε x = w x := by
  rcases isEmpty_or_nonempty P with hP | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ false, fun x ↦ hP.elim x⟩
  -- a path to `x₀` from every vertex with the sign `-1`
  have key : ∀ s : Finset P, ∃ ε, ∀ x, x ≠ x₀ → vertexSign Γ ε x = if x ∈ s then w x else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ false, fun x _ ↦ by rw [vertexSign_zero]; simp⟩
    | insert a s ha ih =>
      obtain ⟨ε, hε⟩ := ih
      rcases mul_self_eq_one_iff.1 (hw a) with h1 | h1
      · refine ⟨ε, fun x hx ↦ (hε x hx).trans ?_⟩
        by_cases hxa : x = a
        · subst hxa
          simp [ha, h1]
        · simp [hxa]
      · obtain ⟨p⟩ := hconn a x₀
        refine ⟨addBits ε (pathBits p), fun x hx ↦ ?_⟩
        rw [vertexSign_addBits, hε x hx, vertexSign_pathBits]
        by_cases hxa : x = a
        · subst hxa
          simp [ha, h1, hx, bitSign]
        · simp [hxa, hx, bitSign]
  obtain ⟨ε, hε⟩ := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at hε
  refine ⟨ε, fun x ↦ ?_⟩
  by_cases hx : x = x₀
  · -- the product over all vertices gives the sign of the last one
    subst hx
    have h1 := prod_vertexSign (Λ := Γ) (A := Finset.univ) (fun _ ↦ by simp) ε
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)] at h1 hprod
    rw [Finset.prod_congr rfl fun y hy ↦ hε y (Finset.ne_of_mem_erase hy)] at h1
    linear_combination w x * h1 - vertexSign Γ ε x * hprod
  · exact hε x hx

variable [Fintype V] [Fintype E] [Fintype P]

/-- The product of the parities at the positions. -/
theorem prod_positionParity_univ [LinearOrder P] (σ : P → ℂ) (pos : E ⊕ V → P) (q : V → m → ℂ)
    (k : E ⊕ V → κ × m) :
    ∏ x, positionParity κ σ pos q x k = (∏ x, σ x) * ∏ v, q v (k (.inr v)).2 := by
  simp only [positionParity, PositionParity.siteParity]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  congr 1
  simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.prod_sum_type]
  simp [siteSign]

/-- **The sector of a field on a connected graph** is given by the parity of the number of all
fermions. -/
theorem sector_positionParity [LinearOrder P] {Γ : Lattice P F}
    (hconn : ∀ x y, Nonempty (Γ.Path x y)) {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    (pos : E ⊕ V → P) {q : V → m → ℂ} (hq : ∀ v μ, q v μ * q v μ = 1) :
    PositionParity.sector Γ (positionParity κ σ pos q) = fermionParity κ q (∏ x, σ x) := by
  have hs : (∏ x, σ x) * ∏ x, σ x = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ hσ x
  have hw : ∀ x k, positionParity κ σ pos q x k * positionParity κ σ pos q x k = 1 := by
    intro x k
    simp only [positionParity, PositionParity.siteParity]
    rw [mul_mul_mul_comm, hσ, one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    split_ifs
    · rcases s with e | v
      exacts [one_mul 1, hq v _]
    · exact one_mul 1
  have key : ∀ k : E ⊕ V → κ × m,
      (∃ ε, PositionParity.IsSolution Γ (positionParity κ σ pos q) ε k) ↔
        ∏ v, q v (k (.inr v)).2 = ∏ x, σ x := by
    intro k
    constructor
    · rintro ⟨ε, hε⟩
      have h1 := prod_vertexSign (Λ := Γ) (A := Finset.univ) (fun _ ↦ by simp) ε
      rw [Finset.prod_congr rfl fun x _ ↦ hε x, prod_positionParity_univ] at h1
      linear_combination (∏ x, σ x) * h1 - (∏ v, q v (k (.inr v)).2) * hs
    · intro h
      exact exists_vertexSign_eq hconn (fun x ↦ hw x k) (by rw [prod_positionParity_univ, h, hs])
  ext ψ
  refine forall_congr' fun k ↦ ?_
  rw [← not_exists, key k]

end MatterSites

end YangMills

end LGT

end
