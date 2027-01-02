/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ForestGauge
import LGTLean.Models.YangMills.GaugeRemoval

/-!
# Gauge-invariant wave functions that depend on a forest of links

*Setting.* For a compact group `G` with the defining representation `D` the states are the vectors
of `(⨂_v MM v) ⊗ (⨂_e Space D)`: static matter at the vertices and representative functions on the
links. Such a vector `ψ` has at a configuration `u : E → G` the value `value u ψ` in the matter
space. The gauge-invariant vectors are `(system Λ matter).physical`, and `casimir T` is the electric
energy `E²` of a link (`Models/YangMills/Defs.lean`).

Let `ψ` be fixed by the gauge action of arXiv:1409.3085v2, lines 356–362, and depend only on the
links of a set `s` without cycles, a forest. Every configuration on `s` can be transformed to
`u = 1` by a gauge transformation, so that `ψ` is determined by its value at `u = 1`. This value is
invariant under the constant gauge transformations, which act on the matter only. The lattice need
not be connected.

## Main definitions

* `LGT.YangMills.DependsOnLinks`: a wave function depends only on the links of `s`.

## Main results

* `LGT.YangMills.gauge_value_one`: the value at `u = 1` is fixed by constant transformations.
* `LGT.YangMills.eq_smul_of_value_one_of_isForest`: the value at `u = 1` determines the vector.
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

/-- The value of `ψ` at a configuration depends only on the links in `s`: it is the same for two
configurations that agree on `s`. -/
def DependsOnLinks (s : Finset E) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) : Prop :=
  ∀ u v : E → G, (∀ e ∈ s, u e = v e) → value u ψ = value v ψ

variable [DecidableEq V] [DecidableEq E] [Fintype V]

/-- The value of a gauge-invariant vector at the configuration `u = 1` is fixed by the gauge
transformations that are constant on the vertices. -/
theorem gauge_value_one (hψ : ψ ∈ (system Λ matter).physical) (a : G) :
    ((matterSystem matter).gauge (fun _ ↦ a)).val (value (1 : E → G) ψ) =
      value (1 : E → G) ψ := by
  have hh := ((system Λ matter).mem_physical_iff _).mp hψ (fun _ ↦ a)
  have he := congrArg (value (1 : E → G)) hh
  rw [value_gauge] at he
  simp only [Pi.one_apply, mul_one, inv_mul_cancel] at he
  exact he

/-- Let `ψ` and `φ` be gauge invariant and depend only on the links of a forest `s`. If `ψ = c φ` at
the configuration `u = 1`, then `ψ = c φ`. -/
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
