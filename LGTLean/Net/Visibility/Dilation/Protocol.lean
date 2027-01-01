/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Mixtures

/-!
# Depth lower bounds for nonadaptive quantum channels

The input can be any separable state with arbitrary finite local
alphabets. All gates may be noisy. Classical feedforward across
sites and conditioning on a successful branch are outside this model.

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

open ManyBody.Crossing

/-- A nonadaptive preparation reaching at least the specified
physical code weight. The ancillary dimensions are unrestricted. -/
inductive Achieves (Γ : QuantumCircuit.Geometry V) (X : V → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Y : Submodule ℂ (EuclideanSpace ℂ (Config X))) (f : ℝ) (d : ℕ) : Prop where
  | protocol {B : V → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
      {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
      {ρ : Matrix (Config B) (Config B) ℂ} (h : IsProtocol Γ d Φ)
      (hp : ProductMixture B ρ) (hn : ρ.trace = 1)
      (hf : f ≤ (Y.starProjectionMatrix * Φ ρ).trace.re) : Achieves Γ X Y f d

theorem Achieves.of_unitary [∀ i, Nonempty (X i)] (h : Attains Γ X Y f d) :
    Achieves Γ X Y f d := by
  obtain ⟨c, hd, ρ, hp, hn, hf⟩ := h
  exact .protocol (unitary_protocol c hd) hp hn (by rw [Routing.unitary_map]; exact hf)

/-- **Readout obstruction for quantum channels**, with a sum of
privacy errors independent of the input and discarded dimensions. -/
theorem Achieves.bound [Nonempty I] (h : Achieves Γ X Y f d)
    (hW : 1 < Module.finrank ℂ W) (hY : Y ≤ W)
    (hc : Coverage Γ A d m) (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, Private X W (A j) (δ j)) :
    (m : ℝ) ≤ Fintype.card I * (1 - f) + ∑ j, δ j := by
  cases h with
  | protocol h hp hn hf =>
    have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ hi, le_sub_comm]
    refine hf.trans (basis_to_mixture h hp hn ?_)
    intro Ψ hΨ a
    rw [le_sub_comm, div_le_iff₀ hi, mul_comm, sub_le_iff_le_add]
    exact hc.basis hW hY hδ ha hΨ a

theorem size_coverage (h : Fan Γ a) (hm : m ≤ Fintype.card I)
    (hA : ∀ S : Finset V, S.card ≤ a ^ d → m ≤ (missed A S).card) :
    Coverage Γ A d m := by
  refine ⟨hm, fun c hd p i ↦ hA _ ?_⟩
  have hh := forward_size h c p {i}
  rw [card_singleton, mul_one] at hh
  exact hh.trans (Nat.pow_le_pow_right h.pos hd)

theorem range_coverage {D : ℝ} {s t : ℕ} {g : ManyBody.SpectralFlow.Geometry V D s}
    (h : RangeBound Γ g t) (hm : m ≤ Fintype.card I)
    (hA : ∀ (i : V) (S : Finset V), (∀ x ∈ S, g.dist i x ≤ t * d) →
      m ≤ (missed A S).card) :
    Coverage Γ A d m := by
  refine ⟨hm, fun c hd p i ↦ hA i _ ?_⟩
  exact fun _ hx ↦ (forward_range h c p hx).trans (Nat.mul_le_mul_left _ hd)


/-- Sandwich both optima between any necessary channel depth
condition and any explicit physical unitary construction. -/
theorem depth_window [∀ i, Nonempty (X i)] (h : Attains Γ X Y f d) {P : ℕ → Prop}
    (lower : ∀ n, Achieves Γ X Y f n → P n) :
    ∃ n u, IsLeast {k | Achieves Γ X Y f k} n ∧ IsLeast {k | Attains Γ X Y f k} u ∧
      P n ∧ n ≤ u ∧ u ≤ d := by
  classical
  have ht : ∃ k, Attains Γ X Y f k := ⟨_, h⟩
  have hv : ∃ k, Achieves Γ X Y f k := ⟨_, .of_unitary h⟩
  have hu := Nat.find_spec ht
  have hn := Nat.find_spec hv
  exact ⟨_, _, ⟨hn, fun _ h ↦ Nat.find_min' hv h⟩, ⟨hu, fun _ h ↦ Nat.find_min' ht h⟩,
    lower _ hn, Nat.find_min' hv (.of_unitary hu), Nat.find_min' ht h⟩

end ManyBody.Visibility.Dilation

end
