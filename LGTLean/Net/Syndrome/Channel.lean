/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Concentration
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# Energy fluctuation estimates for channel outputs

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset Matrix QuantumCircuit ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

open LGT Visibility.Dilation
open scoped ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {B X : V → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
  {ρ : Matrix (Config B) (Config B) ℂ} {d : ℕ}

omit [∀ i, DecidableEq (X i)] in
theorem positive (h : IsProtocol Γ d Φ) (hp : ProductMixture B ρ) :
    (Φ ρ).PosSemidef := by
  obtain ⟨c, _, _, rfl, _⟩ := h
  have hr : ρ.PosSemidef := by
    obtain ⟨n, a, f, rfl⟩ := hp
    exact posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self_star _
  rw [← selectBranches_univ, selectBranches]
  exact posSemidef_sum _ fun _ _ ↦ hr.mul_mul_conjTranspose_same _

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {P : ι → Module.End ℂ (EuclideanSpace ℂ (Config X))} {D : J → Finset ι} {a : ℝ}

theorem Checks.channel [∀ i, Nonempty (B i)] (h : Checks P)
    {H : Module.End ℂ (EuclideanSpace ℂ (Config X))} (he : H = count P)
    (hΦ : IsProtocol Γ d Φ) (hp : ProductMixture B ρ) (ht : ρ.trace = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hc : ∀ (T : Finset J) (F : ℝ), Achieves Γ X (clean P (T.biUnion D)) F d →
      F ≤ a ^ T.card) :
    (1 - a) * Fintype.card J ≤ (toEuclideanLin.symm H * Φ ρ).trace.re ∧
      ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      z ^ k * ((spectralSubspace H (Set.Iic (k : ℝ))).starProjectionMatrix * Φ ρ).trace.re ≤
        ((1 - z) * a + z) ^ Fintype.card J :=
  h.concentration he (positive hΦ hp) ((trace_protocol hΦ ρ).trans ht) hd
    fun T ↦ hc T _ (.protocol hΦ hp ht le_rfl)

end ManyBody.Syndrome

end
