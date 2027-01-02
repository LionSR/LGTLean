/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Unpack
import LGTLean.Models.PureGauge.Double.Pinned.Orbit

/-!
# The configurations that are encoded as pure gauge configurations

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

If `x` is `1` outside the forest, then `encode r x` is the gauge transform of the constant
configuration `1` by the gauges on the forest, which are arbitrary except that they are `1` at the
roots. If `encode r` is injective, these are the only ones: `encode r x` arises from `1` by a gauge
transformation equal to `1` at all roots (`LGT.QuantumDouble.Pinned.Allows`) if and only if `x` is
`1` outside the forest. Therefore the uniform superposition of these configurations is prepared by
applying `encode r` to a product vector.

## Main definitions

* `LGT.QuantumDouble.Forest.loadGauge`: a gauge transformation stored on the forest.

## Main results

* `LGT.QuantumDouble.Forest.allowed_iff`, `LGT.QuantumDouble.Forest.clear_iff`: the characterization
  of `x`.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- The configuration with the value `k v` on the outgoing forest link of each vertex `v` that
is not a root, and `1` outside the forest. -/
def loadGauge (r : ℕ) (k : 𝒱 → G) (e : ℰ) := if e ∈ forest L r then k e.1 else 1

/-- The configuration `loadGauge r k` is `1` outside the forest. -/
theorem residual_load (r : ℕ) (k : 𝒱 → G) : residual r (loadGauge r k) = 1 := by
  funext e
  by_cases he : e ∈ forest L r <;> simp [residual, loadGauge, he]

/-- If `k` is `1` at the roots, then the gauges stored in `loadGauge r k` are `k`. -/
theorem key_load {k : 𝒱 → G} (hk : ∀ v ∈ roots L r, k v = 1) :
    key r (loadGauge r k) = k := by
  funext v
  by_cases hv : v ∈ roots L r
  · simp [key, hv, hk _ hv]
  rw [key, ite_eq_right hv, loadGauge, ite_eq_left (reg_mem.2 hv)]
  rfl

/-- If `k` is `1` at the roots, then `encode r (loadGauge r k)` is the gauge transform of the
constant configuration `1` by `k`. -/
theorem encode_load {k : 𝒱 → G} (hk : ∀ v ∈ roots L r, k v = 1) :
    encode r (loadGauge r k) = gaugeAct (Λ := squareTorus L) k 1 := by
  rw [encode, key_load hk, residual_load]

/-- If `encode r` is injective, then `encode r x` is the image of `1` under a gauge
transformation equal to `1` at all roots if and only if `residual r x = 1`. -/
theorem allowed_iff (hi : Function.Injective (encode (G := G) (L := L) r)) (x : ℰ → G) :
    Pinned.Allows (squareTorus L) (roots L r) (encode r x) ↔ residual r x = 1 := by
  constructor
  · rintro ⟨k, hk, h⟩
    rw [← hi ((encode_load hk).trans h), residual_load]
  intro h
  exact ⟨key r x, fun _ hv ↦ ite_eq_left hv, by rw [encode, h]⟩

/-- The configuration `residual r x` is `1` if and only if `x` is `1` outside the forest. -/
theorem clear_iff (x : ℰ → G) :
    residual r x = 1 ↔ ∀ e : ℰ, e ∈ forest L r ∨ x e = 1 := by
  constructor
  · intro h e
    by_cases he : e ∈ forest L r
    · exact .inl he
    exact .inr ((ite_eq_right he).symm.trans (congrFun h e))
  intro h
  funext e
  rcases h e with he | he
  · exact ite_eq_left he
  simp [residual, he]

end LGT.QuantumDouble.Forest

end
