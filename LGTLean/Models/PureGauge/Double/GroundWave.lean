/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDouble
import LGTLean.Gauge.ForestGradient
import LGTLean.Net.UniformMarginal.Transition

/-!
# Flatness and gauge symmetry as a test of exact erasure

On a forest the gauge action permutes all regional labels transitively
and independently of the complementary labels. If flat configurations
are uniquely determined by their complement, every cross term between
two different regional labels vanishes. This gives the partial trace
of all transition operators, with no commutativity hypothesis on the
finite group. The complex wave functions are the coordinates in
`mem_quantumDoubleGroundSpace_iff`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.GroupElement

variable {V E P G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {D : Finset E}
  {u w : (E → G) → ℂ}

/-- Complex amplitudes in the quantum-double ground space. -/
structure GroundWave (plaq : P → Σ v : V, Λ.Path v v) (u : (E → G) → ℂ) : Prop where
  flat : ∀ x, u x ≠ 0 → IsFlat plaq x
  gauge : ∀ k x, u (gaugeAct (Λ := Λ) k x) = u x

/-- Unique extension across a set of erased links, among the flat configurations. -/
def UniqueCompletion (plaq : P → Σ v : V, Λ.Path v v) (G : Type*) [Group G]
    (D : Finset E) : Prop :=
  ∀ x y : E → G, IsFlat plaq x → IsFlat plaq y → (∀ e ∉ D, x e = y e) → x = y

variable [DecidableEq E]

/-- Complementary action, written separately because it preserves the
counting measure in each sum over the erased variables' complement. -/
def outsideGauge (Λ : Lattice V E) (D : Finset E) (k : V → G) :
    Equiv.Perm (ComplConfig (fun _ : E ↦ G) D) :=
  Equiv.piCongrRight fun e ↦ (Equiv.mulLeft (k (Λ.src e))).trans
    (Equiv.mulRight (k (Λ.dst e))⁻¹)

local notation "𝕏" => (fun _ : E ↦ G)

variable [Finite V]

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
