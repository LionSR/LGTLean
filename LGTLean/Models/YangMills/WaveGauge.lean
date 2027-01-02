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

A gauge transformation acts on the states of the pure gauge theory by the substitution of the link
variables in the wave function (`LGT.YangMills.wave_gauge`).
-/

open Matrix
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT.YangMills

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}

/-- **The gauge transformations translate the wave functions**: `(g φ)(u) = φ(g⁻¹ u)`. -/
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
