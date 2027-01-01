/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Mixture

/-!
# Depth at a prescribed code weight

Maximize over arbitrary separable mixtures of the physical inputs.
Terminal discarding of additional degrees of freedom is a separate
model.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow
open QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {Γ : QuantumCircuit.Geometry V} {B F : ℝ}
  {ρ : Matrix (Config X) (Config X) ℂ}
  {Y : Submodule ℂ (EuclideanSpace ℂ (Config X))}

/-- Feasibility at squared weight at least `F` on a subspace. -/
def Attains (Γ : QuantumCircuit.Geometry V) (X : V → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (Y : Submodule ℂ (EuclideanSpace ℂ (Config X)))
    (F : ℝ) (d : ℕ) : Prop :=
  ∃ (c : UnitaryCircuit Γ X) (_ : c.depth ≤ d) (ρ : Matrix (Config X) (Config X) ℂ),
    ProductMixture X ρ ∧ ρ.trace = 1 ∧
      F ≤ (Y.starProjectionMatrix * (c.op * ρ * c.opᴴ)).trace.re

theorem Attains.bound (hf : Attains Γ X Y F d) (hY : Y ≤ W) (hB : 0 ≤ B)
    (h : ∀ (c : UnitaryCircuit Γ X), c.depth ≤ d →
      ∀ (p : ∀ i, X i → ℂ) (α : ℂ) (u : ℋ),
      u.ofLp = α • (c.op *ᵥ productVector p) → ‖u‖ = 1 → ‖W.starProjection u‖ ^ 2 ≤ B) :
    F ≤ B := by
  obtain ⟨c, hc, _, hρ, ht, hF⟩ := hf
  exact hF.trans ((mixture hY c hρ hB (h c hc)).probability (output_trace c ht))

theorem Attains.of_projection (hF : F ≤ ‖Y.starProjection v‖ ^ 2) (hn : ‖v‖ = 1)
    (c : UnitaryCircuit Γ X) (hc : c.depth ≤ d)
    (p : ∀ i, X i → ℂ) (he : v.ofLp = c.op *ᵥ productVector p) :
    Attains Γ X Y F d := by
  let ρ := vecMulVec (productVector p) (star (productVector p))
  have he' : c.op * ρ * c.opᴴ = vecMulVec v.ofLp (star v.ofLp) := by
    unfold ρ
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, ← he]
  refine ⟨c, hc, ρ, ⟨1, fun _ ↦ 1, fun _ ↦ p, ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_unique, one_smul]
    rfl
  · have ht := congrArg Matrix.trace he'
    rw [trace_mul_cycle, c.conjTranspose_op_mul_op, Matrix.one_mul, trace_vecMulVec] at ht
    change _ = ⟪v, v⟫_ℂ at ht
    simpa [ρ, inner_self_eq_norm_sq_to_K, hn] using ht
  rw [he', mul_vecMulVec, trace_vecMulVec]
  change F ≤ (⟪v, toEuclideanLin Y.starProjectionMatrix v⟫_ℂ).re
  have h := Y.starProjection_inner_eq_zero v _ (Y.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe, h,
    ← RCLike.ofReal_pow]
  exact hF

theorem Attains.of_unitary (hF : F ≤ 1) (hv : v ∈ Y) (hn : ‖v‖ = 1)
    (c : UnitaryCircuit Γ X) (hc : c.depth ≤ d)
    (p : ∀ i, X i → ℂ) (he : v.ofLp = c.op *ᵥ productVector p) :
    Attains Γ X Y F d :=
  .of_projection (by rw [Y.starProjection_eq_self_iff.2 hv, hn, one_pow]; exact hF) hn c hc p he

theorem Attains.deficit (hf : Attains Γ X Y F d) (hY : Y ≤ W)
    {C K : ℝ} (hc : 0 < C) (hk : K ≤ C)
    (h : ∀ (c : UnitaryCircuit Γ X), c.depth ≤ d →
      ∀ (p : ∀ i, X i → ℂ) (α : ℂ) (u : ℋ),
      u.ofLp = α • (c.op *ᵥ productVector p) → ‖u‖ = 1 →
      K ≤ C * (1 - ‖W.starProjection u‖ ^ 2)) :
    K ≤ C * (1 - F) := by
  rw [mul_comm, ← div_le_iff₀ hc, le_sub_comm]
  refine hf.bound hY (sub_nonneg.mpr ((div_le_one hc).2 hk)) ?_
  intro c hd p α u he hn
  rw [le_sub_comm, div_le_iff₀ hc, mul_comm]
  exact h c hd p α u he hn

end ManyBody.Visibility

end
