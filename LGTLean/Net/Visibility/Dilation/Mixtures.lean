/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Column
import LGTLean.Net.Routing.Terminal

/-!
# From basis states to mixtures of product states for protocols

Let `Γ` be a circuit geometry on a finite set of sites. A protocol of depth at most `d`
(`IsProtocol Γ d Φ`) is a circuit of trace preserving local maps in which no gate depends on an
earlier outcome. Let `Y` be a subspace of the output space, and suppose that
`Re tr (P_Y Ψ(|e_a⟩⟨e_a|)) ≤ b` for every protocol `Ψ` of depth at most `d` and every basis
configuration `a`.

Then `Re tr (P_Y Φ(ρ)) ≤ b` for every protocol `Φ` of depth at most `d` and every normalized
finite mixture `ρ` of product states (`ProductMixture B ρ`). Indeed a product vector is a multiple
of the image of a basis vector under single-site unitaries, which have depth zero and can be made
part of the protocol. The inequality `Re tr (P_Y σ) ≤ b Re tr σ` (`BandWeightLE Y b σ`) for each
summand is then added up.

## Main results

* `ManyBody.Visibility.Dilation.unitary_protocol`: a unitary circuit is a protocol.
* `ManyBody.Visibility.Dilation.basis_to_product`: the inequality for one product vector, which
  need not be normalized.
* `ManyBody.Visibility.Dilation.basis_to_mixture`: the statement for mixtures.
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

open ManyBody.Crossing

private theorem charge {ρ : Matrix 𝓧 𝓧 ℂ} (hb : BandWeightLE W b ρ) (z : ℂ) :
    BandWeightLE W b ((z * star z) • ρ) := by
  rw [BandWeightLE, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left hb (Complex.normSq_nonneg _)

/-- A unitary circuit of depth at most `d` defines a protocol of depth at most `d`. -/
theorem unitary_protocol (c : UnitaryCircuit Γ B) (hd : c.depth ≤ d) :
    IsProtocol Γ d (c.toCircuit.map KrausGate.ev) :=
  ⟨_, c.forall_isTP, hd, rfl, c.isUnbranched⟩

/-- Suppose that on the basis configuration `a` every protocol of depth at most `d` has output
weight at most `b` in `Y`. Then for a protocol `Φ` of depth at most `d` and a multiple `x` of a
product vector, `Re tr (P_Y Φ(|x⟩⟨x|)) ≤ b Re tr Φ(|x⟩⟨x|)`. -/
theorem basis_to_product (h : IsProtocol Γ d Φ) (a : 𝔹)
    (hh : ∀ Ψ : Matrix 𝔹 𝔹 ℂ →ₗ[ℂ] Matrix 𝓧 𝓧 ℂ, IsProtocol Γ d Ψ →
      (Y.starProjectionMatrix * Ψ (atom a)).trace.re ≤ b)
    (p : ∀ i, B i → ℂ) (α : ℂ) :
    BandWeightLE Y b (Φ (vecMulVec (α • productVector p) (star (α • productVector p)))) := by
  obtain ⟨c, hd, z, hz⟩ := realize (UnitaryCircuit.id Γ B) p a
  rw [UnitaryCircuit.op_id, one_mulVec] at hz
  rw [UnitaryCircuit.depth_id] at hd
  have ht := (unitary_protocol c hd.le).comp h
  rw [zero_add] at ht
  have hb : BandWeightLE Y b ((Φ ∘ₗ c.toCircuit.map KrausGate.ev) (atom a)) := by
    rw [BandWeightLE, trace_protocol ht, atom_trace, Complex.one_re, mul_one]
    exact hh _ ht
  rw [LinearMap.comp_apply, Routing.unitary_map, atom, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec] at hb
  rw [hz, smul_smul, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, map_smul]
  exact charge hb _

/-- If every protocol of depth at most `d` has output weight at most `b` in `Y` on every basis
state, then the same holds on every normalized finite mixture of product states. -/
theorem basis_to_mixture [∀ i, Nonempty (B i)] (h : IsProtocol Γ d Φ)
    (hp : ProductMixture B ρ) (hn : ρ.trace = 1)
    (hh : ∀ (Ψ : Matrix 𝔹 𝔹 ℂ →ₗ[ℂ] Matrix 𝓧 𝓧 ℂ), IsProtocol Γ d Ψ →
      ∀ a, (Y.starProjectionMatrix * Ψ (atom a)).trace.re ≤ b) :
    (Y.starProjectionMatrix * Φ ρ).trace.re ≤ b := by
  suffices BandWeightLE Y b (Φ ρ) from this.probability ((trace_protocol h ρ).trans hn)
  obtain ⟨n, c, p, rfl⟩ := hp
  rw [map_sum]
  let a : 𝔹 := Classical.arbitrary _
  exact BandWeightLE.sum fun j _ ↦ basis_to_product h a (fun Ψ hΨ ↦ hh Ψ hΨ a) (p j) (c j)

end ManyBody.Visibility.Dilation

end
