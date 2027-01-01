/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Column
import LGTLean.Net.Visibility.Cone

/-!
# Counting accessible readouts rather than dimensions

Each readout specifies a set of output sites. A local test is
correctable whenever its forward cone does not reach that set.
Counting all readouts that miss a single input site gives a uniform
bound for the overlap with the whole code.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow
open QuantumCircuit QuantumCircuit.UnitaryCircuit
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

variable {Γ : QuantumCircuit.Geometry V} {A : I → Finset V} {δ : I → ℝ}

/-- All observables away from a readout have nearly scalar compression. -/
def Family (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (A : I → Finset V) (δ : I → ℝ) :=
  ∀ j S, Disjoint S (A j) → ∀ O ∈ supportedOperators X S, ‖O‖ ≤ 1 →
    ScalarCompression W O (δ j)

open scoped Classical in
/-- Readouts inaccessible from the sites `S`. -/
def missed (A : I → Finset V) (S : Finset V) := univ.filter fun j ↦ Disjoint S (A j)

open scoped Classical in
/-- Input sites which can be tested without reaching a given readout. -/
def safe (c : UnitaryCircuit Γ X) (A : I → Finset V) (j : I) : Finset V :=
  univ.filter fun x ↦ Disjoint (cone c.adjoint.layers {x}) (A j)

theorem safe_count (c : UnitaryCircuit Γ X) (A : I → Finset V) (x : V) :
    (univ.filter fun j ↦ x ∈ safe c A j) = missed A (cone c.adjoint.layers {x}) := by
  ext
  simp [safe, missed]

omit [Fintype I] in
theorem Family.control (h : Family X W A δ) (c : UnitaryCircuit Γ X)
    (a : 𝒳) (j : I) :
    ScalarCompression W (c.op * reject a (safe c A j) * c.opᴴ) (δ j) := by
  have hd : Disjoint (cone c.adjoint.layers (safe c A j)) (A j) :=
    cone_disjoint _ fun _ hx ↦ (mem_filter.1 hx).2
  refine h j _ hd _ (propagate c (reject_mem _ _)) ?_
  rw [← star_eq_conjTranspose,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem c.op_mem_unitaryGroup),
    CStarRing.norm_mem_unitary_mul _ c.op_mem_unitaryGroup]
  exact reject_norm _ _

/-- If each input site misses at least `m` readouts, one minus
squared overlap with any normalized code vector pays at least the
missed fraction up to twice the mean compression error. -/
theorem Family.column (h : Family X W A δ) (hW : 1 < Module.finrank ℂ W)
    (c : UnitaryCircuit Γ X)
    (hc : ∀ i, m ≤ (missed A (cone c.adjoint.layers {i})).card)
    (hv : v ∈ W) (nv : ‖v‖ = 1) (a : 𝒳) :
    (m : ℝ) ≤ Fintype.card I * (1 - ‖(toEuclideanLin c.opᴴ v) a‖ ^ 2) + 2 * ∑ j, δ j := by
  exact Visibility.column c.op_mem_unitaryGroup hW hv nv a (safe c A)
    (fun i ↦ by rw [safe_count]; exact hc i) δ (h.control c a)

end ManyBody.Visibility

end
