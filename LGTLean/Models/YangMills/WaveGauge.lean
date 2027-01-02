/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Diamagnetic
import LGTLean.Models.YangMills.GaugeRemoval
import LGTLean.Realization.GroupElementGauge

/-!
# Gauge transformations of the wave functions of a pure gauge theory

Setting: a lattice `Λ` with vertices `V` and links `E`, a gauge group `G` with a matrix
representation `D`, and no matter (`noMatter`). A state `φ` of the algebraic theory is an element
of a tensor product over the links of spaces of representative functions of `G`; its wave function
`wave φ : (E → G) → ℂ` is the function of the link variables that it represents. A gauge
transformation `g : V → G` acts on the states by `(system Λ (noMatter V D)).gauge g` and on the
link variables by `(g · u)_e = g(src e) u_e g(dst e)⁻¹` (`GroupElement.gaugeAct`).

## Main results

* `LGT.YangMills.wave_gauge`: the two actions agree, `(g φ)(u) = φ(g⁻¹ · u)`.
-/

open Matrix
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT.YangMills

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}

/-- **A gauge transformation acts on wave functions by substitution of the link variables**:
`(g φ)(u) = φ(g⁻¹ · u)`, where `(g · u)_e = g(src e) u_e g(dst e)⁻¹`. -/
theorem wave_gauge (g : V → G) (φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (u : E → G) :
    wave (((system Λ (noMatter V D)).gauge g).val φ) u =
      wave φ (GroupElement.gaugeAct (Λ := Λ) g⁻¹ u) := by
  have h : GroupElement.gaugeAct (Λ := Λ) g⁻¹ u =
      fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := by
    funext e
    rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
  rw [h, wave_eq, wave_eq, value_gauge, coe_gauge_matterSystem]
  congr 1
  exact LinearMap.congr_fun (PiTensorProduct.map_id (R := ℂ) (s := fun _ : V ↦ ℂ)) _

end LGT.YangMills

end
