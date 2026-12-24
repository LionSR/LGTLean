/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuasiLocalDynamics

/-!
# Time-dependent dynamics on a quasi-local algebra

Let `𝔄` be a net of local algebras in a C*-algebra over an arbitrary set of sites, with the
quasi-local algebra `𝔏`, and let `U_Λ(t)` be unitaries, the evolutions of a time-dependent
Hamiltonian in the finite regions `Λ`. If for all times `s`, `t` the evolutions
```
X ↦ (U_Λ(t) U_Λ(s)*)* X U_Λ(t) U_Λ(s)*
```
of quasi-local observables from the time `s` to the time `t` converge as `Λ` increases
(`ManyBody.HasPropagator`), the limits `α_{s,t}` are isometric automorphisms of `𝔏` with
`α_{r,s} ∘ α_{s,t} = α_{r,t}` and `α_{s,s} = 1`. If the Hamiltonian does not depend on time,
`α_{s,t} = τ_{t-s}` for the dynamics `τ` of `LGTLean.Net.QuasiLocalDynamics`.

A change of frame by unitaries `Y_Λ(t)`, `W_Λ(t) = Y_Λ(t) U_Λ(t) Y_Λ(0)*`, relates the two dynamics
by `η_s ∘ α_{s,t} = β_{s,t} ∘ η_t`, if the conjugations with `Y_Λ(t)` converge to `η_t`.

Drives given by potentials with a finite norm are an example; see
`LGTLean.Net.LocalSchriefferWolff.DrivenDynamics`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.HasPropagator`, `ManyBody.HasPropagator.propagator`.

## Main results

* `ManyBody.HasPropagator.propagator_propagator`, `ManyBody.HasPropagator.propagator_self` — the
  composition law.
* `ManyBody.HasPropagator.propagator_eq_dynamics` — Hamiltonians that do not depend on time.
* `ManyBody.HasPropagator.propagator_add_period` — periodic families.
* `ManyBody.HasPropagator.norm_propagator_sub_dynamics_le` — bounds in finite regions pass to the
  limit.
* `ManyBody.HasPropagator.algEquiv_propagator` — changes of frame.
-/

open Finset Filter Topology NormedSpace LGT.PeriodicAverage

namespace ManyBody

variable {V A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}

/-- **Evolutions in finite regions with a time-dependent dynamics in infinite volume**: unitaries
`U_Λ(t)` such that the conjugations with `U_Λ(s) U_Λ(t)*` converge on the quasi-local algebra for
all times `s`, `t`, as the finite region `Λ` increases. -/
structure HasPropagator (𝔄 : LocalNet ℂ V A) (U : Finset V → ℝ → A) : Prop where
  /-- The evolutions are unitary. -/
  mem_unitary : ∀ Λ t, U Λ t ∈ unitary A
  /-- The evolutions of the observables converge. -/
  conjConverges : ∀ s t, ConjConverges 𝔄.quasiLocal (fun Λ ↦ U Λ s * star (U Λ t)) atTop

namespace HasPropagator

variable {U W : Finset V → ℝ → A}

theorem mul_star_mem_unitary (h : HasPropagator 𝔄 U) (s t : ℝ) (Λ : Finset V) :
    U Λ s * star (U Λ t) ∈ unitary A :=
  mul_mem (h.mem_unitary Λ s) (Unitary.star_mem (h.mem_unitary Λ t))

/-- **The time-dependent dynamics of an infinite system**: the automorphism
`α_{s,t}(X) = lim_Λ (U_Λ(t) U_Λ(s)*)* X U_Λ(t) U_Λ(s)*`, the evolution of the observable `X` from
the time `s` to the time `t`. -/
noncomputable def propagator (h : HasPropagator 𝔄 U) (s t : ℝ) :
    𝔄.quasiLocal ≃ₐ[ℂ] 𝔄.quasiLocal :=
  (h.conjConverges s t).algEquiv (h.mul_star_mem_unitary s t) <| by
    simpa only [star_mul, star_star] using h.conjConverges t s

variable (h : HasPropagator 𝔄 U)

/-- **The dynamics is the limit of the evolutions in the finite regions.** -/
theorem tendsto_propagator (s t : ℝ) (X : 𝔄.quasiLocal) :
    Tendsto (fun Λ ↦ U Λ s * star (U Λ t) * (X : A) * star (U Λ s * star (U Λ t))) atTop
      (𝓝 (h.propagator s t X : A)) :=
  (h.conjConverges s t).tendsto_algHom (h.mul_star_mem_unitary s t) X

/-- The evolution from the time `0` on, for `U_Λ(0) = 1`. -/
theorem tendsto_propagator_zero (h0 : ∀ Λ, U Λ 0 = 1) (t : ℝ) (X : 𝔄.quasiLocal) :
    Tendsto (fun Λ ↦ star (U Λ t) * (X : A) * U Λ t) atTop (𝓝 (h.propagator 0 t X : A)) := by
  simpa only [h0, one_mul, star_star] using h.tendsto_propagator 0 t X

theorem propagator_eq {s t : ℝ} {X : 𝔄.quasiLocal} {Y : A}
    (hY : Tendsto (fun Λ ↦ U Λ s * star (U Λ t) * (X : A) * star (U Λ s * star (U Λ t))) atTop
      (𝓝 Y)) : (h.propagator s t X : A) = Y :=
  tendsto_nhds_unique (h.tendsto_propagator s t X) hY

/-- **Finite systems**: on a finite set of sites the dynamics is the evolution in the region of all
sites. -/
theorem propagator_eq_conj [Fintype V] (s t : ℝ) (X : 𝔄.quasiLocal) :
    (h.propagator s t X : A) =
      U univ s * star (U univ t) * (X : A) * star (U univ s * star (U univ t)) := by
  refine h.propagator_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop univ] with Λ hΛ
  rw [univ_subset_iff.mp hΛ]

theorem norm_propagator (s t : ℝ) (X : 𝔄.quasiLocal) : ‖(h.propagator s t X : A)‖ = ‖(X : A)‖ :=
  (h.conjConverges s t).norm_algEquiv _ _ X

theorem propagator_star (s t : ℝ) {X X' : 𝔄.quasiLocal} (hX : (X' : A) = star (X : A)) :
    (h.propagator s t X' : A) = star (h.propagator s t X : A) :=
  (h.conjConverges s t).algEquiv_star _ _ hX

@[simp]
theorem propagator_self (t : ℝ) (X : 𝔄.quasiLocal) : h.propagator t t X = X :=
  Subtype.ext <| h.propagator_eq <| tendsto_const_nhds.congr fun Λ ↦ by
    rw [(Unitary.mem_iff.mp (h.mem_unitary Λ t)).2, one_mul, star_one, mul_one]

/-- **The composition law** `α_{r,s} ∘ α_{s,t} = α_{r,t}`. -/
theorem propagator_propagator (r s t : ℝ) (X : 𝔄.quasiLocal) :
    h.propagator r s (h.propagator s t X) = h.propagator r t X := by
  refine Subtype.ext (h.propagator_eq ?_).symm
  refine (ConjConverges.tendsto_mul (h.mul_star_mem_unitary r s) (h.tendsto_propagator s t X)
    (h.tendsto_propagator r s (h.propagator s t X))).congr fun Λ ↦ ?_
  have h1 : U Λ r * star (U Λ s) * (U Λ s * star (U Λ t)) = U Λ r * star (U Λ t) := by
    rw [mul_assoc, ← mul_assoc (star (U Λ s)), (Unitary.mem_iff.mp (h.mem_unitary Λ s)).1, one_mul]
  rw [h1]

theorem propagator_symm (s t : ℝ) : (h.propagator s t).symm = h.propagator t s :=
  AlgEquiv.ext fun X ↦ (h.propagator s t).injective <| by
    rw [AlgEquiv.apply_symm_apply, h.propagator_propagator, h.propagator_self]

/-- **Periodic families**: if `U_Λ(t + T) = U_Λ(t) U_Λ(T)`, then `α_{s+T,t+T} = α_{s,t}`. -/
theorem propagator_add_period {T : ℝ} (hT : ∀ Λ t, U Λ (t + T) = U Λ t * U Λ T) (s t : ℝ) :
    h.propagator (s + T) (t + T) = h.propagator s t :=
  AlgEquiv.ext fun X ↦ Subtype.ext <| h.propagator_eq <| (h.tendsto_propagator s t X).congr
    fun Λ ↦ by
      have h1 : U Λ (s + T) * star (U Λ (t + T)) = U Λ s * star (U Λ t) := by
        rw [hT, hT, star_mul, mul_assoc, ← mul_assoc (U Λ T),
          (Unitary.mem_iff.mp (h.mem_unitary Λ T)).2, one_mul]
      rw [h1]

/-- **The stroboscopic dynamics of a periodic family** is given by the powers of the automorphism of
one period: `α_{0,kT} = (α_{0,T})^k`. -/
theorem propagator_zero_nat_mul {T : ℝ} (hT : ∀ Λ t, U Λ (t + T) = U Λ t * U Λ T) (k : ℕ)
    (X : 𝔄.quasiLocal) : h.propagator 0 (k * T) X = (h.propagator 0 T)^[k] X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := congrArg (fun α ↦ α X) (h.propagator_add_period hT 0 (k * T))
    simp only [zero_add] at h1
    rw [Function.iterate_succ_apply', ← ih, ← h1, h.propagator_propagator, Nat.cast_succ, add_mul,
      one_mul]

/-! ### Comparison with a dynamics in the sense of `ManyBody.HasDynamics` -/

/-- **Hamiltonians that do not depend on time**: `α_{s,t} = τ_{t-s}`. -/
theorem propagator_eq_dynamics {G : Finset V → A} (hG : HasDynamics 𝔄 G)
    (hUG : ∀ Λ (t : ℝ), U Λ t = exp ((-t) • (Complex.I • G Λ))) (s t : ℝ) :
    h.propagator s t = hG.dynamics (t - s) :=
  AlgEquiv.ext fun X ↦ Subtype.ext <| h.propagator_eq <|
    (hG.tendsto_flow (t - s) X).congr fun Λ ↦ by
      let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
      have h1 : U Λ s * star (U Λ t) = exp ((t - s) • (Complex.I • G Λ)) := by
        rw [hUG, hUG, star_exp_smul (hG.isSelfAdjoint Λ), neg_neg,
          ← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
          neg_add_eq_sub]
      rw [h1, star_exp_smul (hG.isSelfAdjoint Λ), flow]

/-- **Bounds in finite regions pass to the limit**: a bound on the difference of the evolution of
`X` and the evolution under Hamiltonians `G_Λ` that holds for all large finite regions holds in
infinite volume. -/
theorem norm_propagator_sub_dynamics_le {G : Finset V → A} (hG : HasDynamics 𝔄 G)
    (h0 : ∀ Λ, U Λ 0 = 1) {t : ℝ} {X : 𝔄.quasiLocal} {b : ℝ}
    (hb : ∀ᶠ Λ in atTop, ‖star (U Λ t) * (X : A) * U Λ t - flow (G Λ) t (X : A)‖ ≤ b) :
    ‖(h.propagator 0 t X : A) - hG.dynamics t X‖ ≤ b :=
  le_of_tendsto ((h.tendsto_propagator_zero h0 t X).sub (hG.tendsto_flow t X)).norm hb

/-! ### Transformations -/

/-- **A change of frame intertwines the two dynamics.** Let conjugation with the unitaries `Y_Λ` and
`Y'_Λ`, the frames at the times `s` and `t`, converge to the automorphisms `η_s` and `η_t`, and let
the evolutions `U_Λ` and `W_Λ` be related by `W_Λ(s) W_Λ(t)* Y'_Λ = Y_Λ U_Λ(s) U_Λ(t)*`. Then
`η_s ∘ α_{s,t} = β_{s,t} ∘ η_t` for the dynamics `α` of `U` and `β` of `W`. For a frame `Y_Λ(t)`
that depends on time the hypothesis holds with `W_Λ(t) = Y_Λ(t) U_Λ(t) Y_Λ(0)*`. -/
theorem algEquiv_propagator (h' : HasPropagator 𝔄 W) {Y Y' : Finset V → A}
    (hY : ∀ Λ, Y Λ ∈ unitary A) (hY' : ∀ Λ, Y' Λ ∈ unitary A)
    (hc : ConjConverges 𝔄.quasiLocal Y atTop)
    (hcs : ConjConverges 𝔄.quasiLocal (fun Λ ↦ star (Y Λ)) atTop)
    (hc' : ConjConverges 𝔄.quasiLocal Y' atTop)
    (hcs' : ConjConverges 𝔄.quasiLocal (fun Λ ↦ star (Y' Λ)) atTop) {s t : ℝ}
    (hW : ∀ Λ, W Λ s * star (W Λ t) * Y' Λ = Y Λ * (U Λ s * star (U Λ t))) (X : 𝔄.quasiLocal) :
    hc.algEquiv hY hcs (h.propagator s t X) =
      h'.propagator s t (hc'.algEquiv hY' hcs' X) := by
  refine Subtype.ext (tendsto_nhds_unique (ConjConverges.tendsto_mul hY
    (h.tendsto_propagator s t X) (hc.tendsto_algEquiv hY hcs (h.propagator s t X))) ?_)
  refine (ConjConverges.tendsto_mul (h'.mul_star_mem_unitary s t)
    (hc'.tendsto_algEquiv hY' hcs' X)
    (h'.tendsto_propagator s t (hc'.algEquiv hY' hcs' X))).congr fun Λ ↦ ?_
  rw [hW]

end HasPropagator

end ManyBody
