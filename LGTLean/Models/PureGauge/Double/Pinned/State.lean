/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Orbit

/-!
# The uniform superposition of the configurations allowed by a set of pins

Let `Λ` be a lattice with vertices `V` and links `E`, and `G` a group. For a finite set `S` of
vertices, the pins, `LGT.QuantumDouble.Pinned.Allows Λ S` is the set of configurations `E → G` that
arise from the constant configuration `1` by a gauge transformation equal to `1` on `S`.

The vector `wave G Λ S` is the indicator function of this set, `state G Λ S` the normalized vector,
and `density G Λ S` the projection onto it, for a finite group and finitely many links. For `R ⊆ S`
the allowed set for `S` is contained in the one for `R`, and therefore

    ⟨wave S, wave R⟩ = ⟨wave S, wave S⟩.

## Main definitions

* `LGT.QuantumDouble.Pinned.wave`, `LGT.QuantumDouble.Pinned.state`,
  `LGT.QuantumDouble.Pinned.density`.

## Main results

* `LGT.QuantumDouble.Pinned.nested`: the inner product for nested sets of pins.
* `LGT.QuantumDouble.Pinned.norm_state`, `LGT.QuantumDouble.Pinned.trace_density`: the
  normalization.
-/

open Matrix Finset LGT.GroupElement ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}

/-- The indicator function of the configurations allowed by the pins `S`, as a vector that is not
normalized. -/
def wave (G : Type*) [Group G] (Λ : Lattice V E) (S : Finset V) :
    EuclideanSpace ℂ (E → G) :=
  WithLp.toLp 2 (indicatorWave (Allows Λ S))

/-- The vector `wave G Λ S` is `1` at an allowed configuration. -/
theorem wave_eq (hx : Allows Λ S x) : wave G Λ S x = 1 := by
  classical
  exact ite_eq_left hx

/-- The vector `wave G Λ S` is `0` at a configuration that is not allowed. -/
theorem wave_zero (hx : ¬ Allows Λ S x) : wave G Λ S x = 0 := by
  classical
  exact ite_eq_right hx

/-- The vector `wave G Λ S` is `1` at the constant configuration `1`. -/
theorem wave_one (S : Finset V) : wave G Λ S 1 = 1 :=
  wave_eq ⟨1, fun _ _ ↦ rfl, gaugeAct_one _⟩

/-- The vector `wave G Λ S` is not zero. -/
theorem wave_ne (S : Finset V) : wave G Λ S ≠ 0 := by
  intro h
  have ht := wave_one (G := G) (Λ := Λ) S
  rw [h] at ht
  exact zero_ne_one ht

/-- One pin gives the same vector as no pin. -/
theorem wave_singleton (v : V) : wave G Λ {v} = wave G Λ ∅ := by
  classical
  ext x
  simp [wave, indicatorWave, singleton, empty]

local notation "ℋ" => EuclideanSpace ℂ (E → G)

variable [Fintype E] [Fintype G] [DecidableEq E]

/-- For `R ⊆ S` the inner product of `wave G Λ S` with `wave G Λ R` equals the one of
`wave G Λ S` with itself. -/
theorem nested (h : R ⊆ S) :
    ⟪wave G Λ S, wave G Λ R⟫_ℂ = ⟪wave G Λ S, wave G Λ S⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Allows Λ S x
  · rw [wave_eq hx, wave_eq (hx.restrict h)]
  rw [wave_zero hx, inner_zero_left, inner_zero_left]

/-- The normalized superposition, with equal coefficients, of the configurations allowed by the pins
`S`. -/
def state (G : Type*) [Group G] [Fintype G]
    (Λ : Lattice V E) (S : Finset V) :
    EuclideanSpace ℂ (E → G) :=
  (‖wave G Λ S‖ : ℂ)⁻¹ • wave G Λ S

/-- The vector `state G Λ S` has norm `1`. -/
@[simp] theorem norm_state : ‖state G Λ S‖ = 1 := by
  rw [state, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (wave_ne _))]

/-- The matrix `|ψ⟩⟨ψ|` for the vector `ψ = state G Λ S`. -/
def density (G : Type*) [Group G] [Fintype G]
    (Λ : Lattice V E) (S : Finset V) :=
  vecMulVec (state G Λ S).ofLp (star (state G Λ S).ofLp)

/-- The matrix `density G Λ S` has trace `1`. -/
@[simp] theorem trace_density : (density G Λ S).trace = 1 := by
  rw [density, trace_vecMulVec]
  change ⟪state G Λ S, state G Λ S⟫_ℂ = _
  simp [inner_self_eq_norm_sq_to_K]

end LGT.QuantumDouble.Pinned

end
