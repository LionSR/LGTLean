/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Column
import LGTLean.Net.Visibility.Cone

/-!
# Overlap bounds from readouts outside a light cone

Let `V` be a finite set of sites with product basis `Config X`, and let `W` be a subspace of the
Hilbert space. Let `A j`, for `j` in a finite type `I`, be sets of sites, called readouts. The
hypothesis `Family X W A δ` says that no operator supported away from `A j` distinguishes the
vectors of `W`: if `O` has norm at most one and acts on sites disjoint from `A j`, then its
compression to `W` is a scalar up to the error `δ j`.

Let `c` be a unitary circuit, and suppose that for every input site `i` the forward light cone of
`i` is disjoint from at least `m` of the readouts. If `W` has dimension at least two, then for
every input configuration `a` and every unit vector `v ∈ W`

    m ≤ |I| (1 - ‖⟪c.op e_a, v⟫‖ ^ 2) + 2 ∑ j, δ j.

For the readout `j` one tests, on the input side, whether the configuration differs from `a` at
one of the sites `safe c A j`, those whose cone misses `A j`. Evolved through the circuit this
test is supported away from `A j`, and every input site is tested for at least `m` readouts. The
bound contains the number of readouts and no local dimension.

## Main definitions

* `ManyBody.Visibility.Family`: the hypothesis on `W` and the readouts.
* `ManyBody.Visibility.missed`: the readouts disjoint from a set of sites.
* `ManyBody.Visibility.safe`: the input sites whose light cone misses a given readout.

## Main results

* `ManyBody.Visibility.Family.control`: the evolved test has nearly scalar compression.
* `ManyBody.Visibility.Family.column`: the displayed bound.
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

/-- For every index `j`, every operator of norm at most one that acts on sites disjoint from `A j`
compresses on `W` to a scalar up to the error `δ j`. -/
def Family (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (A : I → Finset V) (δ : I → ℝ) :=
  ∀ j S, Disjoint S (A j) → ∀ O ∈ supportedOperators X S, ‖O‖ ≤ 1 →
    ScalarCompression W O (δ j)

open scoped Classical in
/-- The indices `j` for which the readout `A j` is disjoint from `S`. -/
def missed (A : I → Finset V) (S : Finset V) := univ.filter fun j ↦ Disjoint S (A j)

open scoped Classical in
/-- The input sites `x` whose forward light cone through the circuit `c` is disjoint from the
readout `A j`. -/
def safe (c : UnitaryCircuit Γ X) (A : I → Finset V) (j : I) : Finset V :=
  univ.filter fun x ↦ Disjoint (cone c.adjoint.layers {x}) (A j)

/-- The readouts for which the site `x` is safe are those missed by the light cone of `x`. -/
theorem safe_count (c : UnitaryCircuit Γ X) (A : I → Finset V) (x : V) :
    (univ.filter fun j ↦ x ∈ safe c A j) = missed A (cone c.adjoint.layers {x}) := by
  ext
  simp [safe, missed]

omit [Fintype I] in
/-- Let `a` be an input configuration. The test whether the input differs from `a` at a site whose
light cone misses `A j`, evolved through the circuit `c`, compresses on `W` to a scalar up to the
error `δ j`. -/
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

/-- Let `W` have dimension at least two and satisfy `Family X W A δ`. If the light cone of every
input site through the circuit `c` misses at least `m` of the readouts `A j`, `j ∈ I`, then every
unit vector `v ∈ W` and every input configuration `a` satisfy
`m ≤ |I| (1 - ‖(c.opᴴ v) a‖ ^ 2) + 2 ∑ j, δ j`. -/
theorem Family.column (h : Family X W A δ) (hW : 1 < Module.finrank ℂ W)
    (c : UnitaryCircuit Γ X)
    (hc : ∀ i, m ≤ (missed A (cone c.adjoint.layers {i})).card)
    (hv : v ∈ W) (nv : ‖v‖ = 1) (a : 𝒳) :
    (m : ℝ) ≤ Fintype.card I * (1 - ‖(toEuclideanLin c.opᴴ v) a‖ ^ 2) + 2 * ∑ j, δ j := by
  exact Visibility.column c.op_mem_unitaryGroup hW hv nv a (safe c A)
    (fun i ↦ by rw [safe_count]; exact hc i) δ (h.control c a)

end ManyBody.Visibility

end
