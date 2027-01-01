/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Witnesses
import LGTLean.Realization.GroupElementGauging

/-!
# A family of partially gauged vacua

Pin the gauge to the identity on a set of vertices. The remaining
variables act freely on a connected graph with a nonempty pin set.
A final pin makes no difference, even for a noncommutative group.
-/

open Matrix Finset LGT.GroupElement ManyBody

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}

/-- Vacuum orbit under gauges trivial at all pins. -/
def Allows (Λ : Lattice V E) (S : Finset V) (x : E → G) :=
  ∃ k : V → G, (∀ v ∈ S, k v = 1) ∧ gaugeAct (Λ := Λ) k 1 = x

theorem Allows.vacuum (hx : Allows Λ S x) : InVacuumOrbit Λ x := by
  obtain ⟨k, _, h⟩ := hx
  exact ⟨k, h⟩

theorem Allows.restrict (hx : Allows Λ S x) (h : R ⊆ S) : Allows Λ R x := by
  obtain ⟨k, hk, he⟩ := hx
  exact ⟨k, fun v hv ↦ hk v (h hv), he⟩

theorem Allows.act (hx : Allows Λ S x) (hk : ∀ v ∈ S, k v = 1) :
    Allows Λ S (gaugeAct (Λ := Λ) k x) := by
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨k * l, fun v hv ↦ by simp [hk v hv, hl v hv], (gaugeAct_gaugeAct ..).symm⟩

theorem act_iff (hk : ∀ v ∈ S, k v = 1) :
    Allows Λ S (gaugeAct (Λ := Λ) k x) ↔ Allows Λ S x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.act hk⟩
  have := h.act (k := k⁻¹) fun v hv ↦ by simp [hk v hv]
  rwa [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one] at this

theorem empty : Allows Λ ∅ x ↔ InVacuumOrbit Λ x := by
  simp [Allows, InVacuumOrbit]

theorem singleton : Allows Λ {v} x ↔ InVacuumOrbit Λ x := by
  refine ⟨Allows.vacuum, ?_⟩
  rintro ⟨k, rfl⟩
  refine ⟨fun u ↦ k u * (k v)⁻¹, by simp, ?_⟩
  funext e
  simp [gaugeAct, mul_assoc]

/-- Equality of two gradients with one common anchor fixes the gauges. -/
theorem unique (hΛ : ∀ u v, Nonempty (Λ.Path u v)) (hv : k v = l v)
    (he : gaugeAct (Λ := Λ) k 1 = gaugeAct (Λ := Λ) l 1) : k = l := by
  have hc : gaugeAct (Λ := Λ) (l⁻¹ * k) 1 = 1 := by
    rw [← gaugeAct_gaugeAct, he, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  funext u
  have := (gaugeAct_one_eq_one_iff Λ hΛ _).mp hc u v
  simpa [hv, inv_mul_eq_one, eq_comm] using this

variable [DecidableEq V]

theorem single_off (hv : v ∉ S) (g : G) :
    Allows Λ S (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x) ↔ Allows Λ S x :=
  act_iff fun u hu ↦ Pi.mulSingle_eq_of_ne (fun he : u = v ↦ hv (he ▸ hu)) _

theorem insert_iff (hΛ : ∀ u v, Nonempty (Λ.Path u v))
    (hs : S.Nonempty) (hk : ∀ i ∈ S, k i = 1) :
    Allows Λ (insert v S) (gaugeAct (Λ := Λ) k 1) ↔ k v = 1 := by
  refine ⟨?_, fun h ↦ ⟨k, (forall_mem_insert ..).2 ⟨h, hk⟩, rfl⟩⟩
  rintro ⟨l, hl, he⟩
  obtain ⟨w, hw⟩ := hs
  have hn := (hl w (mem_insert_of_mem hw)).trans (hk w hw).symm
  rw [← unique hΛ hn he]
  exact hl v (mem_insert_self ..)

end LGT.QuantumDouble.Pinned

end
