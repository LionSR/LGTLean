/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Output

/-!
# Every nonadaptive channel protocol on a basis input

Apply the QICLean unitary dilation theorem at the given depth.
The only circuit-dependent quantity in the estimate is how many
readouts can be missed by one forward cone.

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

/-- Geometric hypotheses on the readouts, independent of the
local dimensions throughout the circuit. -/
structure Coverage (Γ : QuantumCircuit.Geometry V) (A : I → Finset V) (d m : ℕ) : Prop where
  size : m ≤ Fintype.card I
  misses : ∀ {B Z : V → Type} (c : Circuit Γ KrausGate B Z), c.depth ≤ d →
    ∀ (p : c.Index) (i : V), m ≤ (missed A (forward c p {i})).card

omit [∀ i, DecidableEq (X i)] in
theorem trace_protocol (h : IsProtocol Γ d Φ) (ρ : Matrix 𝔹 𝔹 ℂ) :
    (Φ ρ).trace = ρ.trace := by
  obtain ⟨c, hc, _, rfl, _⟩ := h
  exact c.trace_map _ hc ρ

theorem atom_trace (a : 𝔹) : (atom a).trace = 1 := by
  rw [atom, trace_vecMulVec]
  simp [dotProduct, Pi.single_apply]

theorem Coverage.basis [∀ i, Nonempty (B i)] (hc : Coverage Γ A d m)
    (hW : 1 < Module.finrank ℂ W) (hY : Y ≤ W)
    (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, Private X W (A j) (δ j))
    (h : IsProtocol Γ d Φ) (a : 𝔹) :
    (m : ℝ) ≤ Fintype.card I * (1 - (Y.starProjectionMatrix * Φ (atom a)).trace.re) +
      ∑ j, δ j := by
  obtain ⟨E, F, _, _, _, _, e, c, _, _, hu, _, hd, rfl⟩ := h.isUnitaryDilation
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ g ↦ g.1)
  let b := pair B E (a, e)
  let U := c.kraus KrausGate.ev default
  let v := toEuclideanLin U (EuclideanSpace.single b (1 : ℂ))
  have he : c.map KrausGate.ev (atom b) = vecMulVec v.ofLp (star v.ofLp) := by
    rw [Circuit.map_eq_of_subsingleton _ _ default, atom, mul_vecMulVec, vecMulVec_mul,
      ← star_mulVec]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, atom_prepare, he, mass_eq]
  refine (weight hW hc.size hδ ha c hu default (hc.misses c hd default) b).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (mass_mono hY v) _)
    (Nat.cast_nonneg _)) _

end ManyBody.Visibility.Dilation

end
