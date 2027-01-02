/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Tests
import LGTLean.Net.Visibility.Attains

/-!
# Weights after discarding the environment

Let `V` be a finite set of sites, where the site `i` carries a system label in `X i` and an
environment label in `F i`. A joint pure state `u` has components `u_r` along the environment
basis, and for a subspace `Y` of the system `mass (pair X F) Y u = ∑ r, ‖P_Y u_r‖ ^ 2`. The
circuit `traceCircuit Γ X F` discards the environment at every site. The main identity is

    Re tr (P_Y tr_F |u⟩⟨u|) = mass (pair X F) Y u.

The file also treats the preparation of inputs. The matrix `atom a = |e_a⟩⟨e_a|` is the pure state
of a basis vector, and the circuit `prepareCircuit Γ e`, which adjoins the environment in the
basis configuration `e`, maps `atom a` to the pure state of the combined configuration.

## Main definitions

* `ManyBody.Visibility.Dilation.atom`: the projection onto a basis vector.

## Main results

* `ManyBody.Visibility.Dilation.mass_eq`: the weight of the reduced state.
* `ManyBody.Visibility.Dilation.mass_mono`: monotonicity in the subspace.
* `ManyBody.Visibility.Dilation.atom_prepare`: adjoining a basis state of the environment.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X F : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {S K : Finset V} {A : I → Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {ε : ℝ} {δ : I → ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)
local notation "𝕋" => Config (fun i ↦ X i × F i)

variable {Γ : QuantumCircuit.Geometry V} {B : V → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {m d : ℕ}

local notation "𝔹" => Config B
local notation "ℰ" => EuclideanSpace ℂ 𝕋
local notation "𝒟" => Circuit Γ KrausGate B (fun i ↦ X i × F i)

variable {Y : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
  {ρ : Matrix (Config B) (Config B) ℂ} {b f : ℝ}

/-- The projection `|e_a⟩⟨e_a|` onto the basis vector with label `a`. -/
def atom {T : Type} [DecidableEq T] (a : T) :=
  vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a (1 : ℂ)))

/-- Adjoining the environment in the configuration `e` maps the projection onto the basis vector
`a` to the projection onto the basis vector of the combined configuration. -/
theorem atom_prepare (Γ : QuantumCircuit.Geometry V) (e : Config F) (a : 𝓧) :
    (prepareCircuit Γ e).map KrausGate.ev (atom a) = atom (pair X F (a, e)) := by
  have he (x : 𝕋) : x = pair X F (a, e) ↔ (fun i ↦ (x i).2) = e ∧ (fun i ↦ (x i).1) = a := by
    change _ ↔ ((pair X F).symm x).2 = e ∧ ((pair X F).symm x).1 = a
    rw [← Equiv.symm_apply_eq, Prod.ext_iff, and_comm]
  ext x y
  rw [map_prepareCircuit_apply]
  simp only [atom, vecMulVec_apply, Pi.star_apply, Pi.single_apply, he]
  split_ifs <;> simp_all

omit [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (F i)] in
/-- If `Y ≤ W`, the weight of a joint vector in `Y` is at most its weight in `W`. -/
theorem mass_mono (hY : Y ≤ W) (u : ℰ) :
    mass (pair X F) Y u ≤ mass (pair X F) W u := by
  refine sum_le_sum fun i _ ↦ Crossing.projection_le_of_overlap (sq_nonneg _) ?_
  exact fun _ hv hn ↦ overlap (hY hv) hn _

/-- The weight of the subspace `Y` in the reduced state of the joint vector `u` on the system is
the sum of `‖P_Y u_r‖ ^ 2` over the components of `u` along the environment basis. -/
theorem mass_eq (Γ : QuantumCircuit.Geometry V) (Y : Submodule ℂ ℋ) (u : ℰ) :
    (Y.starProjectionMatrix * (traceCircuit Γ X F).map KrausGate.ev
      (vecMulVec u.ofLp (star u.ofLp))).trace.re = mass (pair X F) Y u := by
  let v := slice (pair X F) u
  have he : (traceCircuit Γ X F).map KrausGate.ev (vecMulVec u.ofLp (star u.ofLp)) =
      ∑ r, vecMulVec (v r).ofLp (star (v r).ofLp) := by
    ext x y
    rw [map_traceCircuit_apply, Matrix.sum_apply]
    rfl
  rw [he, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_vecMulVec, trace_vecMulVec]
  change (⟪v r, toEuclideanLin Y.starProjectionMatrix (v r)⟫_ℂ).re = _
  have h := Y.starProjection_inner_eq_zero (v r) _ (Y.starProjection_apply_mem (v r))
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe, h,
    ← RCLike.ofReal_pow]
  exact Complex.ofReal_re _

end ManyBody.Visibility.Dilation

end
