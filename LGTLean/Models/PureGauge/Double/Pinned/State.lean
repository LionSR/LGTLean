/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Orbit

/-!
# Unit vector of a pinned vacuum orbit

Nested supports let us compute all the needed inner products
without enumerating the orbit.
-/

open Matrix Finset LGT.GroupElement ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}

/-- Unnormalized sum of the allowed configurations. -/
def wave (G : Type*) [Group G] (Λ : Lattice V E) (S : Finset V) :
    EuclideanSpace ℂ (E → G) :=
  WithLp.toLp 2 (indicatorWave (Allows Λ S))

theorem wave_eq (hx : Allows Λ S x) : wave G Λ S x = 1 := by
  classical
  exact ite_eq_left hx

theorem wave_zero (hx : ¬ Allows Λ S x) : wave G Λ S x = 0 := by
  classical
  exact ite_eq_right hx

theorem wave_one (S : Finset V) : wave G Λ S 1 = 1 :=
  wave_eq ⟨1, fun _ _ ↦ rfl, gaugeAct_one _⟩

theorem wave_ne (S : Finset V) : wave G Λ S ≠ 0 := by
  intro h
  have ht := wave_one (G := G) (Λ := Λ) S
  rw [h] at ht
  exact zero_ne_one ht

theorem wave_singleton (v : V) : wave G Λ {v} = wave G Λ ∅ := by
  classical
  ext x
  simp [wave, indicatorWave, singleton, empty]

local notation "ℋ" => EuclideanSpace ℂ (E → G)

variable [Fintype E] [Fintype G] [DecidableEq E]

theorem nested (h : R ⊆ S) :
    ⟪wave G Λ S, wave G Λ R⟫_ℂ = ⟪wave G Λ S, wave G Λ S⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Allows Λ S x
  · rw [wave_eq hx, wave_eq (hx.restrict h)]
  rw [wave_zero hx, inner_zero_left, inner_zero_left]

/-- Uniform superposition over the pinned orbit. -/
def state (G : Type*) [Group G] [Fintype G]
    (Λ : Lattice V E) (S : Finset V) :
    EuclideanSpace ℂ (E → G) :=
  (‖wave G Λ S‖ : ℂ)⁻¹ • wave G Λ S

@[simp] theorem norm_state : ‖state G Λ S‖ = 1 := by
  rw [state, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (wave_ne _))]

/-- Its density matrix on the physical links. -/
def density (G : Type*) [Group G] [Fintype G]
    (Λ : Lattice V E) (S : Finset V) :=
  vecMulVec (state G Λ S).ofLp (star (state G Λ S).ofLp)

@[simp] theorem trace_density : (density G Λ S).trace = 1 := by
  rw [density, trace_vecMulVec]
  change ⟪state G Λ S, state G Λ S⟫_ℂ = _
  simp [inner_self_eq_norm_sq_to_K]

end LGT.QuantumDouble.Pinned

end
