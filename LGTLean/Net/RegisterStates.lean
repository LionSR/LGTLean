/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockGates
import QICLean.Probability.Haar.Projection

/-!
# Preparing a state on a block with product states elsewhere

Consider a finite set `V` of sites with finite nonempty label sets `X v`, a nonempty set `S ⊆ V` and
a vector `p v : X v → ℂ` at each site. For a wave function `f` of the labels in `S`, `attach S p f`
is the wave function `f(x|_S) ∏_{i ∉ S} p_i(x_i)` on all sites. If a circuit geometry `Γ` has a gate
of cost at most one on `S`, then every vector `attach S p f` is obtained by one gate from a product
vector. The gate is a unitary that maps a multiple of a basis vector to `f`, and a basis vector is a
product. No normalization of `f` or `p` is assumed, and the product vector depends on both.

## Main definitions

* `ManyBody.Registers.attach`: the linear map `f ↦ f ⊗ ⨂_{i ∉ S} p_i`.

## Main results

* `ManyBody.Registers.unitary_column`: every vector is a unitary image of a multiple of a given
  basis vector.
* `ManyBody.Registers.prepare`: the circuit with one gate.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Registers

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Γ : QuantumCircuit.Geometry V} {S : Finset V} {P : Finset V → Prop}
  {p : ∀ v, X v → ℂ} {w : Config X → ℂ}

/-- The linear map that sends a wave function `f` of the labels in `S` to the wave function
`x ↦ f(x|_S) ∏_{i ∉ S} p_i(x_i)` on all sites. -/
def attach (S : Finset V) (p : ∀ v, X v → ℂ) :
    (RegionConfig X S → ℂ) →ₗ[ℂ] (Config X → ℂ) where
  toFun f x := f (fun i ↦ x i) * ∏ i ∈ Sᶜ, p i (x i)
  map_add' f g := by ext x; simp [add_mul]
  map_smul' a f := by ext x; simp [mul_assoc]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem attach_apply (f : RegionConfig X S → ℂ) (x : Config X) :
    attach S p f x = f (fun i ↦ x i) * ∏ i ∈ Sᶜ, p i (x i) := rfl

/-- A matrix `A` acting on the sites of `S` acts on `attach S p f` through `f`:
`(A ⊗ 1) (attach S p f) = attach S p (A f)`. -/
theorem place_attach (A : Matrix (RegionConfig X S) (RegionConfig X S) ℂ)
    (f : RegionConfig X S → ℂ) : place S A *ᵥ attach S p f = attach S p (A *ᵥ f) := by
  funext x
  rw [place_mulVec_apply, attach_apply, mulVec, dotProduct, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [attach_apply, mul_assoc]
  congr 1
  have h : (cutEquiv X S ((cutEquiv X S).symm (a, (cutEquiv X S x).2))).1 = a := by
    rw [Equiv.apply_symm_apply]
  change f (cutEquiv X S _).1 * _ = _
  rw [h]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [cutEquiv_symm_apply_not_mem _ _ (mem_compl.1 hi)]
  rfl

/-- For every vector `f` on a finite set and every index `a` there are a unitary matrix `U` and a
number `z` with `U (z e_a) = f`. The vector `f` may be zero. -/
theorem unitary_column {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℂ) :
    ∃ (U : Matrix ι ι ℂ) (_ : U ∈ unitaryGroup ι ℂ) (z : ℂ),
      U *ᵥ (z • Pi.single a 1) = f := by
  by_cases h : f = 0
  · exact ⟨1, one_mem _, 0, by simp [h]⟩
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 f
  let z : ℂ := ‖y‖
  have hz : z ≠ 0 := by simp [z, y, h]
  have hn : ‖z⁻¹ • y‖ = 1 := by simp [z, y, norm_smul, h]
  obtain ⟨U, hu⟩ := QICLean.HaarProjection.exists_unitary_mulVec_eq
    (x := EuclideanSpace.single a (1 : ℂ)) (by simp) hn
  change U.val *ᵥ Pi.single a (1 : ℂ) = z⁻¹ • f at hu
  exact ⟨U.val, U.property, z, by rw [mulVec_smul, hu, smul_inv_smul₀ hz]⟩

omit [∀ v, Fintype (X v)] in
private theorem product_column (hne : S.Nonempty) (a : RegionConfig X S) (z : ℂ) :
    ∃ u : ∀ i, X i → ℂ, attach S p (z • Pi.single a 1) = fun x ↦ ∏ i, u i (x i) := by
  obtain ⟨j, hj⟩ := hne
  let q := fun (i : V) (b : X i) ↦
    if h : i ∈ S then (if b = a ⟨i, h⟩ then (if i = j then z else 1) else 0) else p i b
  refine ⟨q, funext fun x ↦ ?_⟩
  rw [attach_apply, ← prod_mul_prod_compl S]
  congr 1
  · by_cases he : (fun i : S ↦ x i) = a
    · rw [Pi.smul_apply, he, Pi.single_eq_same, smul_eq_mul, mul_one, prod_eq_single_of_mem j hj]
      · simp [q, hj, ← he]
      · intro i hi hij
        simp [q, hi, hij, ← he]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne he, smul_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 he
      exact (prod_eq_zero i.property (by simp [q, i.property, hi])).symm
  · refine prod_congr rfl fun i hi ↦ ?_
    simp [q, mem_compl.1 hi]

variable [∀ v, Nonempty (X v)]

/-- **Preparation with one gate.** Let `S` be nonempty with the property `P`, and suppose that every
nonempty set with this property is a cell of `Γ` of cost at most one. Every vector `w` in the range
of `attach S p` is the image of a product vector `x ↦ ∏ i, u_i(x_i)` under a unitary circuit that
acts inside `S` and has depth at most one and at most one gate. -/
theorem prepare (hΓ : HasBlocks Γ P) (hS : P S) (hne : S.Nonempty)
    (hw : w ∈ LinearMap.range (attach S p)) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn S ∧ c.depth ≤ 1 ∧ c.gateCount ≤ 1 ∧
      ∃ u : ∀ i, X i → ℂ, w = c.op *ᵥ fun x ↦ ∏ i, u i (x i) := by
  obtain ⟨f, rfl⟩ := hw
  obtain ⟨a⟩ := (inferInstance : Nonempty (RegionConfig X S))
  obtain ⟨U, hU, z, hz⟩ := unitary_column a f
  obtain ⟨u, hu⟩ := product_column (p := p) hne a z
  obtain ⟨c, hc, hop, hd, hg⟩ := hΓ.single hS hne
    (place_mem_supportedOperators U) (place_mem_unitaryGroup_iff.2 hU)
  exact ⟨c, hc, hd, hg, u, by rw [hop, ← hu, place_attach, hz]⟩

end ManyBody.Registers

end
