/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDouble
import LGTLean.Gauge.ForestGradient
import LGTLean.Net.UniformMarginal.Transition

/-!
# Uniform marginals of the ground states of a quantum double

Let `Λ` be a lattice with vertices `V` and links `E`, `plaq` a family of closed paths in `Λ`, the
plaquettes, and `G` a group. A configuration `x : links → G` is changed by a gauge transformation
`k : vertices → G` to `k (src e) * x e * (k (dst e))⁻¹` (`LGT.GroupElement.gaugeAct`). It is flat if
its product around every plaquette is `1` (`LGT.GroupElement.IsFlat`).

The ground space of the quantum double consists of the functions `u : (E → G) → ℂ` that are gauge
invariant and vanish off the flat configurations (`GroundWave plaq u`).

Let `D` be a set of links such that

* `D` contains no cycle of `Λ` (`Λ.ForestOn D`), and
* two flat configurations that agree outside `D` are equal (`UniqueCompletion plaq G D`).

For finite `G` and two ground functions `u`, `w`, the partial trace of `|u⟩⟨w|` over the links
outside `D` is then

    Tr_{Dᶜ} |u⟩⟨w| = (⟨w, u⟩ / |G| ^ |D|) · 1 ,

which is `ManyBody.UniformTransition`. In particular the reduced state on `D` of every normalized
ground state is maximally mixed. The group need not be commutative.

Proof. As `D` is a forest, for any two configurations `a`, `b` on `D` some gauge transformation maps
`(a, c)` to `(b, σ c)` for all outside configurations `c`, with a fixed permutation `σ`
(`gauge_cut`). Hence all diagonal entries of the partial trace are equal. An entry with `a ≠ b` is a
sum over `c` of products in which `(a, c)` and `(b, c)` would both have to be flat, which the second
condition excludes.

## Main results

* `LGT.GroupElement.GroundWave.transition`: the formula for the partial trace.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.GroupElement

variable {V E P G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {D : Finset E}
  {u w : (E → G) → ℂ}

/-- The functions in the ground space of the quantum double: gauge invariant, and zero on the
configurations that are not flat. -/
structure GroundWave (plaq : P → Σ v : V, Λ.Path v v) (u : (E → G) → ℂ) : Prop where
  /-- The function vanishes on configurations with nontrivial holonomy around some plaquette. -/
  flat : ∀ x, u x ≠ 0 → IsFlat plaq x
  /-- The function is invariant under gauge transformations. -/
  gauge : ∀ k x, u (gaugeAct (Λ := Λ) k x) = u x

/-- Two flat configurations with values in `G` that agree on all links outside `D` are equal. -/
def UniqueCompletion (plaq : P → Σ v : V, Λ.Path v v) (G : Type*) [Group G]
    (D : Finset E) : Prop :=
  ∀ x y : E → G, IsFlat plaq x → IsFlat plaq y → (∀ e ∉ D, x e = y e) → x = y

variable [DecidableEq E]

/-- The action of the gauge transformation `k` on the configurations of the links outside `D`, as a
permutation: `c e` goes to `k (src e) * c e * (k (dst e))⁻¹`. -/
def outsideGauge (Λ : Lattice V E) (D : Finset E) (k : V → G) :
    Equiv.Perm (ComplConfig (fun _ : E ↦ G) D) :=
  Equiv.piCongrRight fun e ↦ (Equiv.mulLeft (k (Λ.src e))).trans
    (Equiv.mulRight (k (Λ.dst e))⁻¹)

local notation "𝕏" => (fun _ : E ↦ G)

variable [Finite V]

/-- If `D` is a forest, then for any two configurations `a` and `b` on `D` there is a gauge
transformation `k` that maps `(a, c)` to `(b, c')` for every configuration `c` outside `D`, where
`c'` is the gauge transform of `c` by `k`. -/
theorem gauge_cut (h : Λ.ForestOn D) (a b : RegionConfig 𝕏 D) :
    ∃ k : V → G, ∀ c : ComplConfig 𝕏 D,
      gaugeAct (Λ := Λ) k ((cutEquiv 𝕏 D).symm (a, c)) =
        (cutEquiv 𝕏 D).symm (b, outsideGauge Λ D k c) := by
  let i := fun a : RegionConfig 𝕏 D ↦ fun e ↦ if he : e ∈ D then a ⟨e, he⟩ else 1
  obtain ⟨k, hk⟩ := h.transport (i a) (i b)
  refine ⟨k, fun c ↦ ?_⟩
  funext e
  by_cases he : e ∈ D
  · rw [gaugeAct, cutEquiv_symm_apply_mem _ _ he, cutEquiv_symm_apply_mem _ _ he]
    simpa only [i, dite_eq_left he] using hk e he
  rw [gaugeAct, cutEquiv_symm_apply_not_mem _ _ he, cutEquiv_symm_apply_not_mem _ _ he]
  rfl

variable [Fintype E] [Fintype G] [DecidableEq G]

/-- If `D` is a forest and flat configurations are determined by their values outside `D`, then
for all ground functions `u` and `w` the partial trace of `|u⟩⟨w|` over the links outside
`D` is `⟨w, u⟩ / |G| ^ |D|` times the identity. -/
theorem GroundWave.transition (hu : GroundWave plaq u) (hw : GroundWave plaq w)
    (hD : Λ.ForestOn D) (hc : UniqueCompletion plaq G D) :
    UniformTransition 𝕏 D u w := by
  apply uniformTransition_of_entries
  · intro a b
    obtain ⟨k, hk⟩ := gauge_cut hD a b
    rw [regionMatrix_apply, regionMatrix_apply]
    conv_rhs => rw [← Equiv.sum_comp (outsideGauge Λ D k)]
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [vecMulVec_apply, Pi.star_apply, ← hk, hu.gauge, hw.gauge]
  · intro a b hab
    rw [regionMatrix_apply]
    refine sum_eq_zero fun c _ ↦ ?_
    simp only [vecMulVec_apply, Pi.star_apply]
    by_contra hn
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hn
    have he := hc _ _ (hu.flat _ ha) (hw.flat _ (star_ne_zero.1 hb))
      (fun e he ↦ by rw [cutEquiv_symm_apply_not_mem _ _ he, cutEquiv_symm_apply_not_mem _ _ he])
    exact hab (Prod.mk.inj ((cutEquiv 𝕏 D).symm.injective he)).1

end LGT.GroupElement

end
