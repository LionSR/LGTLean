/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Flip Hamiltonians at and beyond the Rokhsar–Kivelson point

A partial flip on a set `X` of configurations is an involution of a subset of flippable
configurations (`ManyBody.PartialFlip`); its operator `f` exchanges the two configurations of every
pair and annihilates the others. For finitely many partial flips `f_p` and weights `w_p > 0` let
`H(λ) = Σ_p w_p (-f_p + λ f_p²)`.

* `H(1) ≥ 0`, and the kernel of `H(1)` consists of the functions that are constant on the classes of
  configurations connected by flips (`ManyBody.PartialFlip.hamiltonian_one_mulVec_eq_zero_iff`). Its
  dimension is the number of classes (`ManyBody.PartialFlip.finrank_ker_hamiltonian_one`). The
  ground state is unique exactly when there is one class; if a quantity with `n` values is conserved
  by all flips, there are at least `n` ground states (`ManyBody.PartialFlip.card_range_le_finrank`).
* For `λ > 1` still `H(λ) ≥ 0`, and the kernel consists of the functions supported on the
  configurations in which nothing can be flipped
  (`ManyBody.PartialFlip.hamiltonian_mulVec_eq_zero_iff`).

The statements are not taken from a source. They mention no gauge theory and belong in QICLean; the
plaquette flips of a quantum link model are in `LGTLean.Examples.QuantumLinkFlip`.
-/

open Matrix Module
open scoped ComplexOrder

namespace ManyBody

/-- A partial flip: an involution of the flippable configurations. -/
structure PartialFlip (X : Type*) where
  /-- The flipped configuration, relevant only for flippable ones. -/
  flip : X → X
  /-- The configurations that can be flipped. -/
  Flippable : X → Prop
  flippable_flip : ∀ {x}, Flippable x → Flippable (flip x)
  flip_flip : ∀ {x}, Flippable x → flip (flip x) = x

namespace PartialFlip

variable {X P : Type*}

/-- Two configurations are related if a flip of the family exchanges them. -/
def Rel (F : P → PartialFlip X) (x y : X) : Prop :=
  ∃ p, (F p).Flippable x ∧ (F p).flip x = y

open scoped Classical in
/-- The operator `f` of a partial flip. -/
noncomputable def op (F : PartialFlip X) : Matrix X X ℂ :=
  of fun x y ↦ if F.Flippable x ∧ F.flip x = y then 1 else 0

variable [Fintype X] [Fintype P]

open scoped Classical in
theorem op_mulVec (F : PartialFlip X) (ψ : X → ℂ) (x : X) :
    (F.op *ᵥ ψ) x = if F.Flippable x then ψ (F.flip x) else 0 := by
  simp [op, mulVec, dotProduct, ite_and]

/-- `H(λ) = Σ_p w_p (-f_p + λ f_p²)`. -/
noncomputable def hamiltonian (F : P → PartialFlip X) (w : P → ℝ) (lam : ℝ) : Matrix X X ℂ :=
  ∑ p, (w p : ℂ) • (-(F p).op + (lam : ℂ) • ((F p).op * (F p).op))

omit [Fintype X] in
private theorem conjTranspose_op (F : PartialFlip X) : (F.op)ᴴ = F.op := by
  classical
  ext x y
  have h : F.Flippable y ∧ F.flip y = x ↔ F.Flippable x ∧ F.flip x = y :=
    ⟨fun ⟨h, e⟩ ↦ e ▸ ⟨F.flippable_flip h, F.flip_flip h⟩,
      fun ⟨h, e⟩ ↦ e ▸ ⟨F.flippable_flip h, F.flip_flip h⟩⟩
  simp [op, h]

private theorem op_mul_op_mul_op (F : PartialFlip X) : F.op * (F.op * F.op) = F.op := by
  classical
  refine Matrix.ext_of_mulVec_single fun y ↦ funext fun x ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases h : F.Flippable x <;> simp only [op_mulVec, h, F.flippable_flip, F.flip_flip, ite_true,
    ite_false]

/-- **The energy as a sum of squares**: with `g = f² - f`, `⟨ψ, H(λ) ψ⟩` is the sum of
`w (‖g ψ‖² / 2 + (λ - 1) ‖f ψ‖²)` over the flips. -/
theorem dotProduct_hamiltonian (F : P → PartialFlip X) (w : P → ℝ) (lam : ℝ) (ψ : X → ℂ) :
    star ψ ⬝ᵥ (hamiltonian F w lam *ᵥ ψ) = ∑ p, (w p : ℂ) *
      (star (((F p).op * (F p).op - (F p).op) *ᵥ ψ) ⬝ᵥ
        (((F p).op * (F p).op - (F p).op) *ᵥ ψ) / 2 +
        (lam - 1) * (star ((F p).op *ᵥ ψ) ⬝ᵥ ((F p).op *ᵥ ψ))) := by
  rw [hamiltonian, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set f := (F p).op
  have hf : fᴴ = f := conjTranspose_op (F p)
  have h3 : f * (f * f) = f := op_mul_op_mul_op (F p)
  have hg : (f * f - f)ᴴ * (f * f - f) = (2 : ℂ) • (f * f - f) := by
    rw [conjTranspose_sub, conjTranspose_mul, hf, sub_mul, mul_sub, mul_sub, Matrix.mul_assoc, h3,
      Matrix.mul_assoc, h3, two_smul]
    abel
  rw [star_mulVec, star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, hg, hf, smul_mulVec, smul_mulVec, add_mulVec, sub_mulVec, neg_mulVec,
    smul_mulVec]
  simp only [dotProduct_smul, dotProduct_add, dotProduct_sub, dotProduct_neg, smul_eq_mul]
  ring

variable (F : P → PartialFlip X) {w : P → ℝ} (hw : ∀ p, 0 < w p) {lam : ℝ}
include hw

omit [Fintype P] in
private theorem term_nonneg (hl : 1 ≤ lam) (ψ : X → ℂ) (p : P) : 0 ≤ (w p : ℂ) *
    (star (((F p).op * (F p).op - (F p).op) *ᵥ ψ) ⬝ᵥ
      (((F p).op * (F p).op - (F p).op) *ᵥ ψ) / 2 +
      (lam - 1) * (star ((F p).op *ᵥ ψ) ⬝ᵥ ((F p).op *ᵥ ψ))) :=
  mul_nonneg (Complex.zero_le_real.mpr (hw p).le) (add_nonneg
    (div_nonneg (dotProduct_star_self_nonneg _) zero_le_two) (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast hl)) (dotProduct_star_self_nonneg _)))

/-- `H(λ) ≥ 0` for `λ ≥ 1`. -/
theorem hamiltonian_nonneg (hl : 1 ≤ lam) (ψ : X → ℂ) :
    0 ≤ star ψ ⬝ᵥ (hamiltonian F w lam *ᵥ ψ) := by
  rw [dotProduct_hamiltonian]
  exact Finset.sum_nonneg fun p _ ↦ term_nonneg F hw hl ψ p

private theorem mulVec_eq_zero_imp (hl : 1 ≤ lam) {ψ : X → ℂ}
    (h : hamiltonian F w lam *ᵥ ψ = 0) {p : P} {x : X} (hx : (F p).Flippable x) :
    ψ ((F p).flip x) = ψ x ∧ (1 < lam → ψ x = 0) := by
  classical
  have h1 := dotProduct_hamiltonian F w lam ψ
  have hl' : (0 : ℂ) ≤ lam - 1 := sub_nonneg.mpr (by exact_mod_cast hl)
  rw [h, dotProduct_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
    term_nonneg F hw hl ψ p] at h1
  have h2 := h1 p (Finset.mem_univ p)
  rw [mul_eq_zero_iff_left (Complex.ofReal_ne_zero.mpr (hw p).ne'), add_eq_zero_iff_of_nonneg
    (div_nonneg (dotProduct_star_self_nonneg _) zero_le_two)
    (mul_nonneg hl' (dotProduct_star_self_nonneg _)), div_eq_zero_iff, mul_eq_zero,
    dotProduct_star_self_eq_zero, dotProduct_star_self_eq_zero] at h2
  have h3 := congrFun (h2.1.resolve_right two_ne_zero) x
  simp only [sub_mulVec, ← mulVec_mulVec, Pi.sub_apply, op_mulVec, hx, (F p).flippable_flip hx,
    (F p).flip_flip hx, ite_true, Pi.zero_apply, sub_eq_zero] at h3
  refine ⟨h3.symm, fun hl1 ↦ h3.trans ?_⟩
  simpa [op_mulVec, hx] using
    congrFun (h2.2.resolve_left (sub_ne_zero.mpr (by exact_mod_cast hl1.ne'))) x

/-- **The ground states at `λ = 1`** are the functions that no flip changes. -/
theorem hamiltonian_one_mulVec_eq_zero_iff (ψ : X → ℂ) :
    hamiltonian F w 1 *ᵥ ψ = 0 ↔ ∀ x y, Rel F x y → ψ x = ψ y := by
  classical
  refine ⟨fun h x y ⟨p, hx, hy⟩ ↦ hy ▸ (mulVec_eq_zero_imp F hw le_rfl h hx).1.symm, fun h ↦ ?_⟩
  rw [hamiltonian, sum_mulVec]
  refine Finset.sum_eq_zero fun p _ ↦ funext fun x ↦ ?_
  by_cases hx : (F p).Flippable x
  · simp [add_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, op_mulVec, hx,
      (F p).flippable_flip hx, (F p).flip_flip hx, h x _ ⟨p, hx, rfl⟩]
  · simp [add_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, op_mulVec, hx]

/-- **The ground states for `λ > 1`** are the functions supported on the configurations without a
flip. -/
theorem hamiltonian_mulVec_eq_zero_iff (hl : 1 < lam) (ψ : X → ℂ) :
    hamiltonian F w lam *ᵥ ψ = 0 ↔ ∀ p x, (F p).Flippable x → ψ x = 0 := by
  classical
  refine ⟨fun h p x hx ↦ ?_, fun h ↦ ?_⟩
  · exact (mulVec_eq_zero_imp F hw hl.le h hx).2 hl
  · rw [hamiltonian, sum_mulVec]
    refine Finset.sum_eq_zero fun p _ ↦ funext fun x ↦ ?_
    by_cases hx : (F p).Flippable x
    · simp [add_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, op_mulVec, hx,
        (F p).flippable_flip hx, (F p).flip_flip hx, h p x hx, h p _ ((F p).flippable_flip hx)]
    · simp [add_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, op_mulVec, hx]

/-- **The number of ground states at `λ = 1`** is the number of classes of configurations connected
by flips. -/
theorem finrank_ker_hamiltonian_one :
    finrank ℂ (LinearMap.ker (Matrix.mulVecLin (hamiltonian F w 1))) = Nat.card (Quot (Rel F)) := by
  classical
  have : Finite (Quot (Rel F)) := Quot.finite _
  have := Fintype.ofFinite (Quot (Rel F))
  let e : (Quot (Rel F) → ℂ) ≃ₗ[ℂ] LinearMap.ker (Matrix.mulVecLin (hamiltonian F w 1)) :=
    { toFun := fun φ ↦ ⟨fun x ↦ φ (Quot.mk _ x),
        (hamiltonian_one_mulVec_eq_zero_iff F hw _).mpr fun x y h ↦ congrArg φ (Quot.sound h)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ψ ↦ Quot.lift ψ.val ((hamiltonian_one_mulVec_eq_zero_iff F hw _).mp ψ.property)
      left_inv := fun φ ↦ funext fun q ↦ Quot.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- Every value of a quantity that the flips conserve has a ground state at `λ = 1`. -/
theorem card_range_le_finrank {Q : Type*} (q : X → Q) (hq : ∀ x y, Rel F x y → q x = q y) :
    Nat.card (Set.range q) ≤ finrank ℂ (LinearMap.ker (Matrix.mulVecLin (hamiltonian F w 1))) := by
  have : Finite (Quot (Rel F)) := Quot.finite _
  rw [finrank_ker_hamiltonian_one F hw]
  refine Nat.card_le_card_of_surjective
    (Quot.lift (fun x ↦ ⟨q x, x, rfl⟩) fun x y h ↦ Subtype.ext (hq x y h)) ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨Quot.mk _ x, rfl⟩

end PartialFlip

end ManyBody
