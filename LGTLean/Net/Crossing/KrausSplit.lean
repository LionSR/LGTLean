/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Circuit.Core.Layer

/-!
# Product vectors and product kernels across a cut

Let `V` be the sites of a finite system and `D ⊆ V`; a configuration `x` is a pair `(x_D, x_D')`
of its restrictions to `D` and to the complement `D'`. A vector `u` factors across the cut if

    u(x) = f(x_D) g(x_D')

(`Factors X D u`), and a matrix `K` between two systems on the same sites splits if
`K(y, x) = A(y_D, x_D) B(y_D', x_D')` (`Splits X Y D K`). The functions `f`, `g`, `A`, `B` are
arbitrary: the two sides may be entangled internally, and nothing is normalized.

A matrix that splits maps vectors that factor to vectors that factor. An entrywise product of
kernels that split also splits, and a kernel depending only on the sites of a set `S` splits if
`S ⊆ D` or `S` is disjoint from `D`. So the Kraus matrix of a layer of gates splits when no gate
meets both sides.

## Main definitions

* `QuantumCircuit.Cut.Factors`, `QuantumCircuit.Cut.Splits`.

## Main results

* `QuantumCircuit.Cut.Splits.mulVec`: the image of a product vector is a product vector.
* `QuantumCircuit.Cut.splits_cell`, `QuantumCircuit.Cut.splits_prod`,
  `QuantumCircuit.Cut.factors_product`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

/-- The vector `u` is a product `f(x_D) g(x_D')` of a function of the configuration on `D` and one
of the configuration on the complement. It may be zero and need not be normalized. -/
def Factors (X : V → Type) (D : Finset V) (u : Config X → ℂ) : Prop :=
  ∃ f : RegionConfig X D → ℂ, ∃ g : ComplConfig X D → ℂ,
    ∀ x, u x = f (cutEquiv X D x).1 * g (cutEquiv X D x).2

/-- The kernel `K` is a product `A(y_D, x_D) B(y_D', x_D')` of a kernel on `D` and one on the
complement. -/
def Splits (X Y : V → Type) (D : Finset V) (K : Config Y → Config X → ℂ) : Prop :=
  ∃ A : RegionConfig Y D → RegionConfig X D → ℂ, ∃ B : ComplConfig Y D → ComplConfig X D → ℂ,
    ∀ y x, K y x = A (cutEquiv Y D y).1 (cutEquiv X D x).1 *
      B (cutEquiv Y D y).2 (cutEquiv X D x).2

omit [Fintype V] in
/-- Scalar multiples of a vector that factors across `D` factor across `D`. -/
theorem Factors.smul {u : Config X → ℂ} (hu : Factors X D u) (z : ℂ) :
    Factors X D (z • u) := by
  obtain ⟨f, g, h⟩ := hu
  exact ⟨z • f, g, fun x ↦ by simp [h, mul_assoc]⟩

omit [Fintype V] in
/-- The entrywise product of two kernels that split across `D` splits across `D`. -/
theorem Splits.mul {A B : Config Y → Config X → ℂ} (ha : Splits X Y D A)
    (hb : Splits X Y D B) : Splits X Y D (fun y x ↦ A y x * B y x) := by
  obtain ⟨F, H, hf⟩ := ha
  obtain ⟨K, L, hk⟩ := hb
  exact ⟨fun y x ↦ F y x * K y x, fun y x ↦ H y x * L y x,
    fun y x ↦ by dsimp only; rw [hf, hk, mul_mul_mul_comm]⟩

omit [Fintype V] in
/-- A finite entrywise product of kernels that split across `D` splits across `D`. -/
theorem splits_prod {ι : Type*} [Fintype ι] (A : ι → Config Y → Config X → ℂ)
    (h : ∀ i, Splits X Y D (A i)) : Splits X Y D (fun y x ↦ ∏ i, A i y x) := by
  choose F H hf using h
  refine ⟨fun y x ↦ ∏ i, F i y x, fun y x ↦ ∏ i, H i y x, fun y x ↦ ?_⟩
  simp only [hf, prod_mul_distrib]

omit [Fintype V] in
/-- A kernel depending only on the sites of `S` splits across `D` if `S ⊆ D` or `S` is disjoint
from `D`. -/
theorem splits_cell (K : RegionConfig Y S → RegionConfig X S → ℂ)
    (h : S ⊆ D ∨ Disjoint S D) :
    Splits X Y D (fun y x ↦ K (fun i ↦ y i) (fun i ↦ x i)) := by
  rcases h with h | h
  · exact ⟨fun y x ↦ K (fun i ↦ y ⟨i, h i.property⟩) (fun i ↦ x ⟨i, h i.property⟩),
      fun _ _ ↦ 1, fun _ _ ↦ (mul_one _).symm⟩
  · have h' (i : S) : i.val ∉ D := disjoint_left.1 h i.property
    exact ⟨fun _ _ ↦ 1, fun y x ↦ K (fun i ↦ y ⟨i, h' i⟩) (fun i ↦ x ⟨i, h' i⟩),
      fun _ _ ↦ (one_mul _).symm⟩

omit [Fintype V] in
/-- A kernel depending only on one site splits across every cut. -/
theorem splits_site (s : V) (K : Y s → X s → ℂ) :
    Splits X Y D (fun y x ↦ K (y s) (x s)) := by
  by_cases h : s ∈ D
  · exact ⟨fun y x ↦ K (y ⟨s, h⟩) (x ⟨s, h⟩), fun _ _ ↦ 1, fun _ _ ↦ (mul_one _).symm⟩
  · exact ⟨fun _ _ ↦ 1, fun y x ↦ K (y ⟨s, h⟩) (x ⟨s, h⟩), fun _ _ ↦ (one_mul _).symm⟩

/-- A product over the sites factors across every cut. -/
theorem factors_product (D : Finset V) (f : ∀ i, X i → ℂ) :
    Factors X D (fun x ↦ ∏ i, f i (x i)) := by
  refine ⟨fun x ↦ ∏ i : D, f i (x i), fun y ↦ ∏ i : {v // v ∉ D}, f i (y i), fun x ↦ ?_⟩
  dsimp only
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v ↦ v ∈ D) (fun v ↦ f v (x v))]
  congr 2
  ext i
  simp

/-- If `K` splits across `D` and `u` factors across `D`, then `K u` factors across `D`. -/
theorem Splits.mulVec [∀ v, Fintype (X v)] {K : Matrix (Config Y) (Config X) ℂ}
    (h : Splits X Y D K) {u : Config X → ℂ} (hu : Factors X D u) :
    Factors Y D (K *ᵥ u) := by
  obtain ⟨A, B, hK⟩ := h
  obtain ⟨f, g, he⟩ := hu
  refine ⟨fun y ↦ ∑ x, A y x * f x, fun y ↦ ∑ x, B y x * g x, fun y ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct, ← (cutEquiv X D).symm.sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [hK, he, Equiv.apply_symm_apply, mul_mul_mul_comm]

end QuantumCircuit.Cut

end
