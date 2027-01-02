/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Tests
import LGTLean.Net.Visibility.Attains

/-!
# Reading the weight through partial trace

The projected mass of the joint pure state is exactly the Born
probability of the physical projection after discarding the environment.

These finite-register lemmas belong with site placement and channels in QICLean.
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

/-- Computational basis input. -/
def atom {T : Type} [DecidableEq T] (a : T) :=
  vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a (1 : ℂ)))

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
theorem mass_mono (hY : Y ≤ W) (u : ℰ) :
    mass (pair X F) Y u ≤ mass (pair X F) W u := by
  refine sum_le_sum fun i _ ↦ Crossing.projection_le_of_overlap (sq_nonneg _) ?_
  exact fun _ hv hn ↦ overlap (hY hv) hn _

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
