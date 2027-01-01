/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionEmbedding
import LGTLean.Realization.FermionGaussian.PairingExpectation

/-!
# Renaming of fermion modes and embedding of Gaussian operators

A bijection of the modes is an isometry of the Fock spaces and carries an operator to its image
under the embedding of the modes. An embedding of the modes carries the pairing operator of two
families of modes, its adjoint and their exponentials to those of the images. A pairing operator of
one family with itself depends only on the antisymmetric part of its matrix.

This file mentions no gauge theory; it belongs in QICLean, with `LGTLean.Realization.FermionPairing`
and `LGTLean.Realization.FermionEmbedding`.

## Main results

* `LGT.FermionFock.fockInner_reindexFock`, `LGT.FermionFock.norm_reindexFock` — a bijection of the
  modes is an isometry.
* `LGT.FermionFock.embedModes_apply_reindexFock` — it carries operators to their images.
* `LGT.FermionFock.embedModes_exp_pairingOf`, `LGT.FermionFock.embedModes_exp_pairingOfAdj`.
* `LGT.FermionFock.pairingOf_eq_of_sub_transpose` — dependence on the antisymmetric part.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Bijections of the modes -/

/-- **A bijection of the modes preserves the inner product of the Fock spaces.** -/
theorem fockInner_reindexFock (e : m ≃ n) (u v : Fock m) :
    fockInner n (reindexFock e u) (reindexFock e v) = fockInner m u v := by
  classical
  induction u using cdag_induction generalizing v with
  | h1 =>
    rw [map_one (reindexFock e)]
    induction v using cdag_induction with
    | h1 => rw [map_one (reindexFock e), fockInner_one_one, fockInner_one_one]
    | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | hsmul r x hx => rw [map_smul, map_smul, map_smul, hx]
    | hcdag a x _ => rw [reindexFock_cdag, fockInner_one_cdag, fockInner_one_cdag]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, hx]
  | hcdag a x hx =>
    rw [reindexFock_cdag, fockInner_cdag_left, fockInner_cdag_left, ← reindexFock_c, hx]

open scoped FermionFock in
/-- A bijection of the modes preserves the norm. -/
theorem norm_reindexFock (e : m ≃ n) (v : Fock m) : ‖reindexFock e v‖ = ‖v‖ := by
  have h : ‖reindexFock e v‖ ^ 2 = ‖v‖ ^ 2 := by
    exact_mod_cast (coe_norm_sq_eq_fockInner (reindexFock e v)).trans
      ((fockInner_reindexFock e v v).trans (coe_norm_sq_eq_fockInner v).symm)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable [DecidableEq m] [DecidableEq n]

/-- **A bijection of the modes carries an operator to its image.** -/
theorem embedModes_apply_reindexFock (e : m ≃ n) (X : Module.End ℂ (Fock m)) (v : Fock m) :
    embedModes e.toEmbedding X (reindexFock e v) = reindexFock e (X v) := by
  have h : embedModes e.toEmbedding = ((reindexFock e).toLinearEquiv.conjAlgEquiv ℂ).toAlgHom := by
    refine algHom_ext_modes (fun a ↦ ?_) fun a ↦ ?_
    all_goals
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨w, rfl⟩ := (reindexFock e).surjective w
    · rw [embedModes_c]
      refine (reindexFock_c e a w).symm.trans ?_
      exact congrArg (fun x ↦ reindexFock e (c a x)) ((reindexFock e).symm_apply_apply w).symm
    · rw [embedModes_cdag]
      refine (reindexFock_cdag e a w).symm.trans ?_
      exact congrArg (fun x ↦ reindexFock e (cdag a x)) ((reindexFock e).symm_apply_apply w).symm
  rw [h]
  exact congrArg (fun x ↦ reindexFock e (X x)) ((reindexFock e).symm_apply_apply v)

/-! ### Images of pairing operators -/

section Embedding

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (f : m ↪ n) (a : ι → m) (b : κ → m)
  (T : Matrix ι κ ℂ)

theorem embedModes_pairingOf :
    embedModes f (pairingOf a b T) = pairingOf (f ∘ a) (f ∘ b) T := by
  simp only [pairingOf_apply, map_sum, map_smul, map_mul, embedModes_cdag, Function.comp_apply]

theorem embedModes_pairingOfAdj :
    embedModes f (pairingOfAdj a b T) = pairingOfAdj (f ∘ a) (f ∘ b) T := by
  simp only [pairingOfAdj, map_sum, map_smul, map_mul, embedModes_c, Function.comp_apply]

/-- **The image of the exponential of a pairing operator.** -/
theorem embedModes_exp_pairingOf :
    embedModes f (IsNilpotent.exp (pairingOf a b T)) =
      IsNilpotent.exp (pairingOf (f ∘ a) (f ∘ b) T) := by
  rw [IsNilpotent.map_exp (isNilpotent_pairingOf a b T), embedModes_pairingOf]

/-- **The image of the adjoint of the exponential of a pairing operator.** -/
theorem embedModes_exp_pairingOfAdj :
    embedModes f (IsNilpotent.exp (pairingOfAdj a b T)) =
      IsNilpotent.exp (pairingOfAdj (f ∘ a) (f ∘ b) T) := by
  rw [IsNilpotent.map_exp (isNilpotent_pairingOfAdj a b T), embedModes_pairingOfAdj]

end Embedding

section Reindex

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

omit [Fintype n] in
/-- A renaming of the two families of a pairing operator. -/
theorem pairingOf_submatrix (σ : ι ≃ ι') (τ : κ ≃ κ') (a : ι' → n) (b : κ' → n)
    (T : Matrix ι' κ' ℂ) : pairingOf (a ∘ σ) (b ∘ τ) (T.submatrix σ τ) = pairingOf a b T := by
  simp only [pairingOf_apply, submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ ↦
    Equiv.sum_comp τ fun j ↦ T (σ i) j • (cdag (a (σ i)) * cdag (b j))

omit [Fintype n] [DecidableEq n] in
/-- A renaming of the two families of the adjoint of a pairing operator. -/
theorem pairingOfAdj_submatrix (σ : ι ≃ ι') (τ : κ ≃ κ') (a : ι' → n) (b : κ' → n)
    (T : Matrix ι' κ' ℂ) :
    pairingOfAdj (a ∘ σ) (b ∘ τ) (T.submatrix σ τ) = pairingOfAdj a b T := by
  simp only [pairingOfAdj, submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ ↦
    Equiv.sum_comp τ fun j ↦ star (T (σ i) j) • (c (b j) * c (a (σ i)))

end Reindex

omit [Fintype n] in
/-- **The pairing operator of a family of modes with itself depends only on the antisymmetric part
of its matrix**, up to a renaming of the family. -/
theorem pairingOf_eq_of_sub_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {a : ι → n} {b : κ → n} (hab : ∀ i, b (e i) = a i) {T : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}
    (h : ∀ i j, (T - Tᵀ) i j = (S - Sᵀ) (e i) (e j)) : pairingOf a a T = pairingOf b b S := by
  have hS : pairingOf b b S = pairingOf a a (S.submatrix e e) := by
    rw [← pairingOf_submatrix e e b b S, show b ∘ e = a from funext hab]
  have hT : ∀ R : Matrix ι ι ℂ, pairingOf a a (R - Rᵀ) = (2 : ℂ) • pairingOf a a R := fun R ↦ by
    have h1 : pairingOf a a (-Rᵀ) = pairingOf a a R := by
      rw [pairingOf_neg_transpose]
    rw [sub_eq_add_neg, map_add, h1, two_smul]
  rw [hS]
  refine smul_right_injective _ (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← hT, ← hT]
  exact congrArg _ (Matrix.ext h)

/-- **The image of the exponential of a quadratic expression in the creation operators of a set of
modes** under an embedding that carries the modes with `p` onto those with `q` and the antisymmetric
parts of the matrices to each other. -/
theorem embedModes_exp_pairingOf_subtype (f : m ↪ n) {p : m → Prop} {q : n → Prop}
    [Fintype {i // p i}] [Fintype {j // q j}] (hf : ∀ j, q j ↔ ∃ i, p i ∧ f i = j)
    {T : Matrix {i // p i} {i // p i} ℂ} {S : Matrix {j // q j} {j // q j} ℂ}
    (h : ∀ (i j : {i // p i}) (i' j' : {j // q j}), f i.val = i'.val → f j.val = j'.val →
      (T - Tᵀ) i j = (S - Sᵀ) i' j') :
    embedModes f (IsNilpotent.exp (pairingOf Subtype.val Subtype.val T)) =
      IsNilpotent.exp (pairingOf Subtype.val Subtype.val S) := by
  have hbij : Function.Bijective fun i : {i // p i} ↦
      (⟨f i.val, (hf _).mpr ⟨i.val, i.property, rfl⟩⟩ : {j // q j}) := by
    refine ⟨fun i j hij ↦ Subtype.ext (f.injective (congrArg Subtype.val hij)), fun j ↦ ?_⟩
    obtain ⟨i, hi, hij⟩ := (hf j.val).mp j.property
    exact ⟨⟨i, hi⟩, Subtype.ext hij⟩
  rw [embedModes_exp_pairingOf]
  refine congrArg _ (pairingOf_eq_of_sub_transpose (Equiv.ofBijective _ hbij) (fun i ↦ ?_)
    fun i j ↦ h i j _ _ rfl rfl)
  rw [Equiv.ofBijective_apply, Function.comp_apply]

end FermionFock

end LGT

end
