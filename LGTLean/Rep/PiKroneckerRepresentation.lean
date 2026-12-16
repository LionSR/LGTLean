/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.MatrixRepresentation
import Mathlib.RepresentationTheory.Character
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Invariants of a product of matrix representations

Let `R_v : G →* M_{X_v}(ℂ)` be a finite family of matrix representations of a group `G`. The
product group `Π_v G` acts on the functions on `Π_v X_v` by the Kronecker product
`k ↦ ⊗_v R_v(k_v)` (`Matrix.piKroneckerHom`), each factor acting on its own variable. For a finite
group, the invariant vectors of this action are spanned by the product vectors
`b ↦ Π_v ι_v(b_v)` of invariant vectors `ι_v` of the factors, and their dimension is the product
of the dimensions of the invariants of the factors. In tensor language: the invariants of a
tensor product of representations of a product group acting factorwise are the tensor product of
the invariants.

The span is proved by averaging: the average of `⊗_v R_v(k_v)` over `Π_v G` is the Kronecker
product of the averages `P_v` of the factors, so an invariant vector `C` is
`Σ_b C(b) ⊗_v P_v e_{b_v}`, a combination of product vectors whose factors `P_v e_{b_v}` are
invariant. The dimension is the average of the character, which factorizes.

The file also names the contragredient `g ↦ D(g⁻¹)ᵀ` of a matrix representation
(`Matrix.dualHom`), the representation on the dual space written in the dual basis.

The statements mention no gauge theory. They live in this layer only until they move to QICLean
(`QICLean/Representation/`), together with `Matrix.mulVecRepresentation`
(`docs/plan.md`, Status).

## Main definitions

* `Matrix.dualHom` — the contragredient `g ↦ D(g⁻¹)ᵀ` of `D : G →* M_n(R)`.
* `Matrix.piKroneckerHom` — `k ↦ ⊗_v R_v(k_v)`, a representation of `Π_v G`.

## Main results

* `Matrix.prod_mem_invariants_piKroneckerHom` — a product of invariant vectors is invariant.
* `Matrix.invariants_piKroneckerHom_eq_span` — the invariants are spanned by such products.
* `Matrix.finrank_invariants_piKroneckerHom` — their dimension is the product of the dimensions
  of the invariants of the factors.
* `Representation.finrank_invariants_mulVecRepresentation` — the dimension of the invariants of a
  matrix representation of a finite group is the average of its trace.
-/

open scoped Matrix

noncomputable section

namespace Matrix

section Dual

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n] [DecidableEq n]

/-- **The contragredient** `g ↦ D(g⁻¹)ᵀ` of a matrix representation: the representation on the
dual space, written in the dual basis. -/
def dualHom (D : G →* Matrix n n R) : G →* Matrix n n R where
  toFun g := (D g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by
    change (D (g * h)⁻¹)ᵀ = (D g⁻¹)ᵀ * (D h⁻¹)ᵀ
    rw [_root_.mul_inv_rev, map_mul, transpose_mul]

@[simp]
theorem dualHom_apply (D : G →* Matrix n n R) (g : G) : dualHom D g = (D g⁻¹)ᵀ :=
  rfl

end Dual

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **The Kronecker product of a family of matrix representations**, a representation of the
product group: `k ↦ ⊗_v R_v(k_v)`, with entries `Π_v R_v(k_v)_{x_v y_v}`. -/
def piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    (V → G) →* Matrix (∀ v, X v) (∀ v, X v) ℂ where
  toFun k := piKronecker fun v ↦ R v (k v)
  map_one' := by simp
  map_mul' k k' := by simp [piKronecker_mul]

@[simp]
theorem piKroneckerHom_apply (R : ∀ v, G →* Matrix (X v) (X v) ℂ) (k : V → G) :
    piKroneckerHom R k = piKronecker fun v ↦ R v (k v) :=
  rfl

/-- **A product of invariant vectors is invariant** under the Kronecker product of the
representations. -/
theorem prod_mem_invariants_piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ)
    {T : ∀ v, X v → ℂ} (hT : ∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) :
    (fun b ↦ ∏ v, T v (b v)) ∈ (mulVecRepresentation (piKroneckerHom R)).invariants := by
  intro k
  rw [mulVecRepresentation_apply, piKroneckerHom_apply, piKronecker_mulVec_prod]
  funext b
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← mulVecRepresentation_apply, hT v (k v)]

/-- The average `|G|⁻¹ Σ_g R(g)` of a matrix representation. -/
private def average [Fintype G] {m : Type*} [Fintype m] [DecidableEq m]
    (R : G →* Matrix m m ℂ) :
    Matrix m m ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, R g

private theorem mul_average [Fintype G] {m : Type*} [Fintype m] [DecidableEq m]
    (R : G →* Matrix m m ℂ) (h : G) : R h * average R = average R := by
  rw [average, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl

/-- **The invariants of a Kronecker product of representations of a finite group are spanned by
the products of invariant vectors.** -/
theorem invariants_piKroneckerHom_eq_span [Finite G] (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    (mulVecRepresentation (piKroneckerHom R)).invariants =
      Submodule.span ℂ {C | ∃ T : ∀ v, X v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) ∧ C = fun b ↦ ∏ v, T v (b v)} := by
  have := Fintype.ofFinite G
  refine le_antisymm (fun C hC ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    -- the average of the product action is the Kronecker product of the averages
    have hsum : ∑ k : V → G, piKroneckerHom R k =
        (Fintype.card G : ℂ) ^ Fintype.card V • piKronecker fun v ↦ average (R v) := by
      rw [← piKronecker_smul]
      simp only [piKroneckerHom_apply, average, smul_smul, mul_inv_cancel₀ hcard, one_smul]
      exact sum_piKronecker fun v g ↦ R v g
    have hfix : piKronecker (fun v ↦ average (R v)) *ᵥ C = C := by
      have h1 : (∑ k : V → G, piKroneckerHom R k) *ᵥ C =
          (Fintype.card G : ℂ) ^ Fintype.card V • C := by
        rw [Matrix.sum_mulVec]
        simp_rw [← mulVecRepresentation_apply, hC _]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ← Nat.cast_smul_eq_nsmul ℂ]
        push_cast
        rfl
      rw [hsum, Matrix.smul_mulVec] at h1
      exact smul_right_injective _ (pow_ne_zero _ hcard) h1
    have hC' : C = ∑ b, C b • fun x ↦ ∏ v, average (R v) (x v) (b v) := by
      conv_lhs => rw [← hfix]
      funext x
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hC']
    refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun v y ↦ average (R v) y (b v), fun v h ↦ ?_, rfl⟩
    change (R v h *ᵥ fun y ↦ average (R v) y (b v)) = fun y ↦ average (R v) y (b v)
    funext y
    conv_rhs => rw [← mul_average (R v) h]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · rintro C ⟨T, hT, rfl⟩
    exact prod_mem_invariants_piKroneckerHom R hT

end Matrix

namespace Representation

variable {G : Type*} [Group G] [Fintype G] {m : Type*} [Fintype m] [DecidableEq m]

/-- **The dimension of the invariants of a matrix representation of a finite group is the
average of its trace**, `dim Inv = |G|⁻¹ Σ_g tr D(g)`. -/
theorem finrank_invariants_mulVecRepresentation (D : G →* Matrix m m ℂ) :
    (Module.finrank ℂ (Matrix.mulVecRepresentation D).invariants : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g, (D g).trace := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by rw [← Fintype.card_eq_nat_card]; exact_mod_cast Fintype.card_ne_zero)
  rw [← card_inv_mul_sum_char_eq_finrank, Fintype.card_eq_nat_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact Matrix.trace_toLin'_eq (D g)

end Representation

namespace Matrix

variable {G : Type*} [Group G] [Finite G] {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **The dimension of the invariants of a Kronecker product of representations of a finite
group is the product of the dimensions of the invariants of the factors**: the average of the
character of `⊗_v R_v` over `Π_v G` is the product of the averages of the characters. -/
theorem finrank_invariants_piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    Module.finrank ℂ (mulVecRepresentation (piKroneckerHom R)).invariants =
      ∏ v, Module.finrank ℂ (mulVecRepresentation (R v)).invariants := by
  have := Fintype.ofFinite G
  refine Nat.cast_injective (R := ℂ) ?_
  rw [Representation.finrank_invariants_mulVecRepresentation, Nat.cast_prod]
  simp_rw [Representation.finrank_invariants_mulVecRepresentation, piKroneckerHom_apply,
    trace_piKronecker]
  rw [← Fintype.prod_sum (fun v g ↦ (R v g).trace), Fintype.card_fun, Nat.cast_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, _root_.inv_pow]

end Matrix
