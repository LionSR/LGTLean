/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Checks

/-!
# Invariance under gauge transformations from the averages at single vertices

Let `G` be a finite group and `z` a complex function of the configurations `E → G` of the links of a
lattice. The operator `LGT.GroupElement.vertexAverage Λ v` averages `z` over the gauge
transformations that are `1` at all vertices except `v`. If `z` is fixed by the averages at all
vertices of a finite set `D`, then `z` is invariant under all gauge transformations that are `1`
outside `D`.

Similarly, if `z` is fixed by the projection `LGT.GroupElement.flatPart Λ p` onto trivial holonomy
along the closed path `p`, then `z` vanishes on the configurations with nontrivial holonomy along
`p`.

## Main results

* `LGT.QuantumDouble.gauge_fixed`: invariance under gauge transformations supported in `D`.
* `LGT.QuantumDouble.flat_fixed`: support on trivial holonomy.
-/

open Matrix Finset LGT.GroupElement ManyBody.Syndrome

noncomputable section

namespace LGT.QuantumDouble

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {D : Finset V}
  {z : EuclideanSpace ℂ (E → G)}

local notation "ℋ" => EuclideanSpace ℂ (E → G)

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq G] in
/-- If `z` is fixed by the average at the vertex `v`, then `z` is invariant under the gauge
transformation with the value `g` at `v` and `1` elsewhere. -/
theorem vertex_fixed (hz : vertexAverage Λ v z = z) (g : G) (x : E → G) :
    z (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x) = z x := by
  rw [← hz]
  let f (h : G) := z (gaugeAct (Λ := Λ) (Pi.mulSingle v h) x)
  change (Fintype.card G : ℂ)⁻¹ * ∑ h, z (gaugeAct (Λ := Λ)
    (Pi.mulSingle v h) (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ h, f h
  simp only [gaugeAct_gaugeAct, ← Pi.mulSingle_mul]
  rw [← Equiv.sum_comp (Equiv.mulRight g) f]
  rfl

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq G] in
/-- If `z` is fixed by the averages at all vertices of `D`, then `z` is invariant under the gauge
transformations that are `1` outside `D`. -/
theorem gauge_fixed (hz : ∀ v ∈ D, vertexAverage Λ v z = z)
    (k : V → G) (hk : ∀ v ∉ D, k v = 1) (x : E → G) :
    z (gaugeAct (Λ := Λ) k x) = z x := by
  induction D using Finset.induction_on generalizing k with
  | empty =>
    rw [show k = 1 from funext fun v ↦ hk _ (notMem_empty _), gaugeAct_one]
  | @insert v D hv ih =>
    let u : V → G := Pi.mulSingle v (k v)
    have hu (i : V) (hi : i ∉ D) : (u⁻¹ * k) i = 1 := by
      by_cases h : i = v
      · subst i
        simp [u]
      simp [u, Pi.mulSingle_eq_of_ne h, hk i (by simp [h, hi])]
    rw [← mul_inv_cancel_left u k, ← gaugeAct_gaugeAct,
      vertex_fixed (hz v (mem_insert_self _ _))]
    exact ih (fun w hw ↦ hz w (mem_insert_of_mem hw)) _ hu

omit [Fintype V] [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq V] in
/-- If `z` is fixed by the projection onto trivial holonomy along `p`, then `p` has trivial
holonomy in every configuration `x` with `z x ≠ 0`. -/
theorem flat_fixed {p : Λ.Path v v} (hz : flatPart Λ p z = z) (x : E → G)
    (hx : z x ≠ 0) : p.holonomy x = 1 := by
  by_contra ne
  apply hx
  rw [← hz]
  exact ite_eq_right ne

end LGT.QuantumDouble

end
