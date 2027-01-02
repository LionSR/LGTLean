/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Witnesses
import LGTLean.Realization.GroupElementGauging

/-!
# Gauge transformations that are trivial at given vertices

Let `Λ` be a lattice with vertices `V` and links `E`, `G` an arbitrary group, and `S` a finite set
of vertices, called pins. A gauge transformation `k : V → G` maps a configuration `x : E → G` to
`k (src e) * x e * (k (dst e))⁻¹`. The set `Allows Λ S` consists of the configurations that arise
from the constant configuration `1` by a gauge transformation equal to `1` on `S`.

For `S` empty this is the gauge orbit of `1`, and it is the same set if `S` has one element, since
multiplying `k` on the right by a constant does not change the image of `1`. If any two vertices are
joined by a path in `Λ`, then two gauge transformations which agree at one vertex and have the same
image of `1` are equal. So for nonempty `S` the gauge transformation is determined by the
configuration, and adding a pin `v` leaves only the configurations whose gauge transformation is `1`
at `v`.

## Main definitions

* `LGT.QuantumDouble.Pinned.Allows`.

## Main results

* `LGT.QuantumDouble.Pinned.singleton`: one pin gives the whole orbit.
* `LGT.QuantumDouble.Pinned.unique`: uniqueness of the gauge transformation.
* `LGT.QuantumDouble.Pinned.insert_iff`: the effect of one more pin.
-/

open Matrix Finset LGT.GroupElement ManyBody

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}

/-- The configuration `x` is the image of the constant configuration `1` under a gauge
transformation that is `1` at all vertices of `S`. -/
def Allows (Λ : Lattice V E) (S : Finset V) (x : E → G) :=
  ∃ k : V → G, (∀ v ∈ S, k v = 1) ∧ gaugeAct (Λ := Λ) k 1 = x

/-- An allowed configuration is gauge equivalent to the constant configuration `1`. -/
theorem Allows.vacuum (hx : Allows Λ S x) : InVacuumOrbit Λ x := by
  obtain ⟨k, _, h⟩ := hx
  exact ⟨k, h⟩

/-- A configuration allowed for the pins `S` is allowed for every subset of `S`. -/
theorem Allows.restrict (hx : Allows Λ S x) (h : R ⊆ S) : Allows Λ R x := by
  obtain ⟨k, hk, he⟩ := hx
  exact ⟨k, fun v hv ↦ hk v (h hv), he⟩

/-- The gauge transform of an allowed configuration by a transformation that is `1` on `S` is
allowed. -/
theorem Allows.act (hx : Allows Λ S x) (hk : ∀ v ∈ S, k v = 1) :
    Allows Λ S (gaugeAct (Λ := Λ) k x) := by
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨k * l, fun v hv ↦ by simp [hk v hv, hl v hv], (gaugeAct_gaugeAct ..).symm⟩

/-- For a gauge transformation `k` that is `1` on `S`, the gauge transform of `x` by `k` is
allowed if and only if `x` is. -/
theorem act_iff (hk : ∀ v ∈ S, k v = 1) :
    Allows Λ S (gaugeAct (Λ := Λ) k x) ↔ Allows Λ S x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.act hk⟩
  have := h.act (k := k⁻¹) fun v hv ↦ by simp [hk v hv]
  rwa [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one] at this

/-- Without pins the allowed configurations are those that are gauge equivalent to `1`. -/
theorem empty : Allows Λ ∅ x ↔ InVacuumOrbit Λ x := by
  simp [Allows, InVacuumOrbit]

/-- With one pin the allowed configurations are all those that are gauge equivalent to `1`. -/
theorem singleton : Allows Λ {v} x ↔ InVacuumOrbit Λ x := by
  refine ⟨Allows.vacuum, ?_⟩
  rintro ⟨k, rfl⟩
  refine ⟨fun u ↦ k u * (k v)⁻¹, by simp, ?_⟩
  funext e
  simp [gaugeAct, mul_assoc]

/-- Suppose that any two vertices are joined by a path. Two gauge transformations with the same
value at one vertex and the same image of the constant configuration `1` are equal. -/
theorem unique (hΛ : ∀ u v, Nonempty (Λ.Path u v)) (hv : k v = l v)
    (he : gaugeAct (Λ := Λ) k 1 = gaugeAct (Λ := Λ) l 1) : k = l := by
  have hc : gaugeAct (Λ := Λ) (l⁻¹ * k) 1 = 1 := by
    rw [← gaugeAct_gaugeAct, he, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  funext u
  have := (gaugeAct_one_eq_one_iff Λ hΛ _).mp hc u v
  simpa [hv, inv_mul_eq_one, eq_comm] using this

variable [DecidableEq V]

/-- A gauge transformation at a single vertex `v ∉ S` maps the allowed configurations to allowed
ones, and the others to configurations that are not allowed. -/
theorem single_off (hv : v ∉ S) (g : G) :
    Allows Λ S (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x) ↔ Allows Λ S x :=
  act_iff fun u hu ↦ Pi.mulSingle_eq_of_ne (fun he : u = v ↦ hv (he ▸ hu)) _

/-- Suppose that any two vertices are joined by a path, that `S` is not empty, and that `k` is
`1` on `S`. The image of `1` under `k` is allowed for the pins `S ∪ {v}` if and only if
`k v = 1`. -/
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
