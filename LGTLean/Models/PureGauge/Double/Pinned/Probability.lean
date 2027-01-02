/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Project
import LGTLean.Net.Syndrome.Pure
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# The weight of a pinned state in the ground space of the quantum double

Let `Λ` be a lattice with finitely many vertices and links in which any two vertices are joined by a
path, `plaq` any family of closed paths, the plaquettes, and `G` a finite group. For a set `S` of
vertices, the pins, `Pinned.state G Λ S` is the normalized uniform superposition of the
configurations that arise from the constant `1` by a gauge transformation equal to `1` on `S`, and
`Pinned.density G Λ S` the projection onto it.

The weight of this state in the ground space of the quantum double, the space of the functions of
the configurations that are gauge invariant and vanish unless the holonomies around all plaquettes
are `1`, is

    |G| ^ (-(|S| - 1)),

and `1` for `S = ∅`. More generally, let `S = T ∪ R` be a disjoint union, and let `W` be a subspace
that contains the vector of the pins `R` and whose vectors are fixed by the averages over the gauge
transformations at the vertices of `T`. Then the weight in `W` is `|G| ^ (-n)` with `n = |T|` if `R`
is not empty, and `n = |T| - 1`, or `0` for `T = ∅`, otherwise (`LGT.QuantumDouble.Pinned.debit`).

## Main results

* `LGT.QuantumDouble.Pinned.probability`: the weight in `W`.
* `LGT.QuantumDouble.Pinned.ground`, `LGT.QuantumDouble.Pinned.weight`: the weight in the ground
  space, as a trace and as a squared norm.
-/

open Matrix Finset LGT.GroupElement ManyBody ManyBody.Syndrome
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}
variable [DecidableEq V] [DecidableEq E] [Fintype E]
  [Fintype G] {z : EuclideanSpace ℂ (E → G)}
  {W : Submodule ℂ (EuclideanSpace ℂ (E → G))}

local notation "ℋ" => EuclideanSpace ℂ (E → G)
local notation "q" => Fintype.card G

/-- Let any two vertices be joined by a path, let `T` and `R` be disjoint, and let `W` be a subspace
that contains `wave G Λ R` and whose vectors are fixed by the averages at the vertices of `T`. The
weight of the state with the pins `T ∪ R` in `W` is `|G| ^ (-debit R T)`. -/
theorem probability [DecidableEq G] [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j))
    (hd : Disjoint T R)
    (hW : ∀ v ∈ T, ∀ u ∈ W, vertexAverage Λ v u = u) (hw : wave G Λ R ∈ W) :
    (W.starProjectionMatrix * density G Λ (T ∪ R)).trace.re =
      (q : ℝ)⁻¹ ^ debit R T := by
  have he : (W.starProjectionMatrix * density G Λ (T ∪ R)).trace =
      (q : ℂ)⁻¹ ^ debit R T * (density G Λ (T ∪ R)).trace := by
    rw [density, pure_trace, trace_vecMulVec]
    change _ = _ * ⟪state G Λ (T ∪ R), state G Λ (T ∪ R)⟫_ℂ
    rw [state, map_smul, project hΛ hd hW hw, inner_smul_right, inner_smul_right,
      inner_smul_left, nested (subset_union_right (s₁ := T) (s₂ := R)),
      inner_smul_right, inner_smul_left]
    ring
  rw [he, trace_density, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.ofReal_re]

variable [DecidableEq G] [Fintype V]

/-- The vector without pins is in the ground space of the quantum double. -/
theorem ground_wave (plaq : P → Σ v : V, Λ.Path v v) : wave G Λ ∅ ∈ doubleCode G plaq := by
  rw [mem_doubleCode]
  simpa only [wave, WithLp.ofLp_toLp, funext (fun x : E → G ↦ propext
    (empty (Λ := Λ) (x := x)))] using vacuum_ground G plaq

/-- Every ground state is fixed by the average over the gauge transformations at each vertex. -/
theorem ground_star (hz : z ∈ doubleCode G plaq) (v : V) : vertexAverage Λ v z = z := by
  ext x
  rw [vertexAverage_apply]
  have he := (mem_doubleCode.1 hz).gauge
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := G)) _

/-- If any two vertices are joined by a path, then the weight of the state with the pins `S` in the
ground space of the quantum double is `|G| ^ (-(|S| - 1))`, and `1` for `S = ∅`, for every family of
plaquettes. -/
theorem ground (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (S : Finset V) :
    ((doubleCode G plaq).starProjectionMatrix * density G Λ S).trace.re =
      (q : ℝ)⁻¹ ^ (S.card - 1) := by
  have h := probability hΛ (disjoint_empty_right S) (fun v _ _ hz ↦ ground_star hz v)
    (ground_wave (G := G) plaq)
  simpa [debit] using h

/-- If any two vertices are joined by a path, then the squared norm of the projection of
`state G Λ S` onto the ground space is `|G| ^ (-(|S| - 1))`, and `1` for `S = ∅`. -/
theorem weight (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (S : Finset V) :
    ‖(doubleCode G plaq).starProjection (state G Λ S)‖ ^ 2 =
      (q : ℝ)⁻¹ ^ (S.card - 1) := by
  rw [← pure_weight]
  exact ground hΛ S

end LGT.QuantumDouble.Pinned

end
