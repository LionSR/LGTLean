/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ForestGauge
import LGTLean.Models.YangMills.GaugeRemoval

/-!
# Physical wave functions on a forest

A wave function fixed by the gauge action of arXiv:1409.3085v2,
lines 356–362, is determined by its value at the identity if it
depends only on a forest of links. This value is fixed by the
diagonal action on the matter.
-/

open Matrix ManyBody LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {V E G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
  {s : Finset E}

variable [Fintype E]

/-- Varying links outside `s` leaves the matter-valued function unchanged. -/
def DependsOnLinks (s : Finset E) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) : Prop :=
  ∀ u v : E → G, (∀ e ∈ s, u e = v e) → value u ψ = value v ψ

variable [DecidableEq V] [DecidableEq E] [Fintype V]

/-- The diagonal vertex transformations fix the value at identity. -/
theorem gauge_value_one (hψ : ψ ∈ (system Λ matter).physical) (a : G) :
    ((matterSystem matter).gauge (fun _ ↦ a)).val (value (1 : E → G) ψ) =
      value (1 : E → G) ψ := by
  have hh := ((system Λ matter).mem_physical_iff _).mp hψ (fun _ ↦ a)
  have he := congrArg (value (1 : E → G)) hh
  rw [value_gauge] at he
  simp only [Pi.one_apply, mul_one, inv_mul_cancel] at he
  exact he

/-- Evaluation at the identity is injective on physical states
depending on a fixed forest, also when the lattice is disconnected. -/
theorem eq_smul_of_value_one_of_isForest (hf : (Λ.sublattice s id).IsForest)
    (hψ : ψ ∈ (system Λ matter).physical) (hφ : φ ∈ (system Λ matter).physical)
    (hs : DependsOnLinks s ψ) (ht : DependsOnLinks s φ) {c : ℂ}
    (hv : value (1 : E → G) ψ = c • value (1 : E → G) φ) : ψ = c • φ := by
  refine value_ext fun u ↦ ?_
  obtain ⟨g, hg⟩ := Lattice.exists_gauge_one_of_isForest hf u
  have ha := ((system Λ matter).mem_physical_iff _).mp hψ g
  have hb := ((system Λ matter).mem_physical_iff _).mp hφ g
  rw [map_smul, ← ha, ← hb, value_gauge, value_gauge, hs _ 1 hg, ht _ 1 hg, hv, map_smul]

end LGT.YangMills
