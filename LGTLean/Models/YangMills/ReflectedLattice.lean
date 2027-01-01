/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BoxSites
import LGTLean.Realization.CutLinkDirection
import LGTLean.Realization.MirrorPhase

/-!
# A lattice with a reflection

A reflection of a lattice without fixed vertices divides it into two halves
(`LGT.YangMills.LatticeReflection`): the vertices `V` of the left half and their mirror images, the
links `E` of the left half and their mirror images, some of which are reversed, and the links `C`
that are cut, each between a vertex and its mirror image, in either direction.

The configurations below an energy cutoff are those of the left half, of the cut links and of the
right half (`LGT.YangMills.LatticeReflection.halves`). The fermions of the left half come first in
the order of the vertices. This file writes the hopping terms in this form:

* those of the left half act on the left half (`halves_hopBox_left`), and those of the right half
  on the right half only (`halves_hopBox_right`), since the parities of the left half cancel;
* those through the cut are sums of products of three operators, with the parity of the left half
  (`halves_hopBox_out`, `halves_hopBox_in`);
* the mirror image of a hopping term is the hopping term in the opposite direction on the mirror
  image of the link, with a minus sign and the phases of the vertices (`isReflected_hopBox`).
-/

open ManyBody Matrix LGT.RepFunctions LGT.FermionFock
open scoped Kronecker

noncomputable section

namespace LGT

namespace YangMills

/-- **A reflection of a lattice.** The left half has the vertices `V` and the links `E`; the links
`C` are cut. -/
structure LatticeReflection {VT ET : Type*} (Λ : Lattice VT ET) (V C E : Type*) where
  /-- The vertices of the left half and of the right half. -/
  vert : V ⊕ V ≃ VT
  /-- The links of the left half, the cut links and the links of the right half. -/
  link : E ⊕ (C ⊕ E) ≃ ET
  /-- The source of a link of the left half. -/
  src : E → V
  /-- The target of a link of the left half. -/
  dst : E → V
  /-- Whether the mirror image of a link is reversed. -/
  flip : E → Bool
  /-- The left end of a cut link. -/
  foot : C → V
  /-- Whether a cut link runs from right to left. -/
  dir : C → Bool
  src_left : ∀ e, Λ.src (link (.inl e)) = vert (.inl (src e))
  dst_left : ∀ e, Λ.dst (link (.inl e)) = vert (.inl (dst e))
  src_right : ∀ e, Λ.src (link (.inr (.inr e))) =
    vert (.inr (if flip e then dst e else src e))
  dst_right : ∀ e, Λ.dst (link (.inr (.inr e))) =
    vert (.inr (if flip e then src e else dst e))
  src_cut : ∀ c, Λ.src (link (.inr (.inl c))) =
    vert (if dir c then .inr (foot c) else .inl (foot c))
  dst_cut : ∀ c, Λ.dst (link (.inr (.inl c))) =
    vert (if dir c then .inl (foot c) else .inr (foot c))

namespace LatticeReflection

variable {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} (R : LatticeReflection Λ V C E)

/-- The configurations of the left half, of the cut links and of the right half. -/
def halvesConfig (F S : Type*) :
    (VT → F) × (ET → S) ≃ ((V → F) × (E → S)) × ((C → S) × ((V → F) × (E → S))) where
  toFun x := ((fun v ↦ x.1 (R.vert (.inl v)), fun e ↦ x.2 (R.link (.inl e))),
    (fun c ↦ x.2 (R.link (.inr (.inl c))),
      (fun v ↦ x.1 (R.vert (.inr v)), fun e ↦ x.2 (R.link (.inr (.inr e))))))
  invFun y := (fun v ↦ Sum.elim y.1.1 y.2.2.1 (R.vert.symm v),
    fun e ↦ Sum.elim y.1.2 (Sum.elim y.2.1 y.2.2.2) (R.link.symm e))
  left_inv x := by
    refine Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_)
    · obtain ⟨v | v, rfl⟩ := R.vert.surjective v <;> simp
    · obtain ⟨e | c | e, rfl⟩ := R.link.surjective e <;> simp
  right_inv y := by simp

variable [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [Fintype V] [Fintype C]
  [Fintype E] [DecidableEq V] [DecidableEq C] [DecidableEq E]
  {F S : Type*} [Fintype F] [Fintype S] [DecidableEq F] [DecidableEq S]

/-- **A matrix on the configurations of the lattice as one on the three parts.** -/
def halves : Matrix ((VT → F) × (ET → S)) ((VT → F) × (ET → S)) ℂ ≃ₐ[ℂ]
    Matrix (((V → F) × (E → S)) × ((C → S) × ((V → F) × (E → S))))
      (((V → F) × (E → S)) × ((C → S) × ((V → F) × (E → S)))) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (R.halvesConfig F S)

omit [DecidableEq F] [DecidableEq S] in
theorem halves_apply (N : Matrix ((VT → F) × (ET → S)) ((VT → F) × (ET → S)) ℂ) (x y) :
    R.halves N x y = N ((R.halvesConfig F S).symm x) ((R.halvesConfig F S).symm y) := rfl

omit [DecidableEq F] [DecidableEq S] in
/-- **A product over the sites.** -/
theorem halves_kronecker (A : VT → Matrix F F ℂ) (B : ET → Matrix S S ℂ) :
    R.halves (piKronecker A ⊗ₖ piKronecker B) =
      ((piKronecker fun v ↦ A (R.vert (.inl v))) ⊗ₖ (piKronecker fun e ↦ B (R.link (.inl e)))) ⊗ₖ
        ((piKronecker fun c ↦ B (R.link (.inr (.inl c)))) ⊗ₖ
          ((piKronecker fun v ↦ A (R.vert (.inr v))) ⊗ₖ
            (piKronecker fun e ↦ B (R.link (.inr (.inr e)))))) := by
  ext x y
  rw [halves_apply]
  simp only [kroneckerMap_apply, piKronecker_apply]
  rw [← Equiv.prod_comp R.vert, ← Equiv.prod_comp R.link, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [halvesConfig, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  ring

/-! ### The links -/

theorem halves_oneSite_left (e : E) (B : Matrix S S ℂ) :
    R.halves ((1 : Matrix (VT → F) (VT → F) ℂ) ⊗ₖ oneSite (R.link (.inl e)) B) =
      ((1 : Matrix (V → F) (V → F) ℂ) ⊗ₖ oneSite e B) ⊗ₖ 1 := by
  rw [← piKronecker_one, oneSite, halves_kronecker]
  simp only [R.link.injective.eq_iff, Sum.inl.injEq, reduceCtorEq, ite_false, piKronecker_one,
    one_kronecker_one]
  rfl

theorem halves_oneSite_right (e : E) (B : Matrix S S ℂ) :
    R.halves ((1 : Matrix (VT → F) (VT → F) ℂ) ⊗ₖ oneSite (R.link (.inr (.inr e))) B) =
      1 ⊗ₖ (1 ⊗ₖ ((1 : Matrix (V → F) (V → F) ℂ) ⊗ₖ oneSite e B)) := by
  rw [← piKronecker_one, oneSite, halves_kronecker]
  simp only [R.link.injective.eq_iff, Sum.inr.injEq, reduceCtorEq, ite_false, piKronecker_one,
    one_kronecker_one]
  rfl

theorem halves_oneSite_cut (c : C) (B : Matrix S S ℂ) :
    R.halves ((1 : Matrix (VT → F) (VT → F) ℂ) ⊗ₖ oneSite (R.link (.inr (.inl c))) B) =
      1 ⊗ₖ (oneSite c B ⊗ₖ 1) := by
  rw [← piKronecker_one, oneSite, halves_kronecker]
  simp only [R.link.injective.eq_iff, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ite_false,
    piKronecker_one, one_kronecker_one]
  rfl

/-! ### The fermions -/

section Fermions

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The order of the vertices is adapted to the reflection**: the left half comes first, and the
right half is ordered as the left one. -/
structure IsAdapted (rk : VT → ℕ) : Prop where
  left_lt_right : ∀ v w, rk (R.vert (.inl v)) < rk (R.vert (.inr w))
  right_lt_right : ∀ v w, rk (R.vert (.inr v)) < rk (R.vert (.inr w)) ↔
    rk (R.vert (.inl v)) < rk (R.vert (.inl w))

/-- The order of the vertices of one half. -/
def halfRank (rk : VT → ℕ) (v : V) : ℕ := rk (R.vert (.inl v))

variable {R} {rk : VT → ℕ} (hrk : R.IsAdapted rk)

include hrk

/-- An operator of the fermions of the left half with its string. -/
theorem halves_string_left (v : V) (A : Module.End ℂ (Fock n)) :
    R.halves (stringMatrix rk (R.vert (.inl v)) A ⊗ₖ (1 : Matrix (ET → S) (ET → S) ℂ)) =
      (stringMatrix (R.halfRank rk) v A ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ)) ⊗ₖ 1 := by
  rw [← piKronecker_one, stringMatrix, halves_kronecker]
  have h1 : ∀ u, ¬ rk (R.vert (.inr u)) < rk (R.vert (.inl v)) := fun u ↦
    (hrk.left_lt_right v u).le.not_gt
  simp only [R.vert.injective.eq_iff, Sum.inl.injEq, reduceCtorEq, ite_false, h1, map_one,
    piKronecker_one, one_kronecker_one]
  rfl

/-- An operator of the fermions of the right half with its string: the parity of the left half and
the string of the right half. -/
theorem halves_string_right (v : V) (A : Module.End ℂ (Fock n)) :
    R.halves (stringMatrix rk (R.vert (.inr v)) A ⊗ₖ (1 : Matrix (ET → S) (ET → S) ℂ)) =
      (parityMatrix n V ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ)) ⊗ₖ
        (1 ⊗ₖ (stringMatrix (R.halfRank rk) v A ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ))) := by
  rw [← piKronecker_one, stringMatrix, halves_kronecker]
  simp only [R.vert.injective.eq_iff, Sum.inr.injEq, reduceCtorEq, ite_false,
    hrk.left_lt_right _ v, ite_true, piKronecker_one, hrk.right_lt_right]
  rfl

/-! ### The hopping terms -/

omit hrk in
/-- **The hopping term** `Σ_{ij} ψ†_{x,i} U_{ij} ψ_{y,j}` with the variables `U` of the link `e`. -/
def hopBox {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (rk : V → ℕ)
    (x y : V) (e : E) (U : n → n → Matrix S S ℂ) :
    Matrix ((V → Finset n) × (E → S)) ((V → Finset n) × (E → S)) ℂ :=
  ∑ i, ∑ j, (stringMatrix rk x (cdag i) * stringMatrix rk y (c j)) ⊗ₖ oneSite e (U i j)

omit hrk [Fintype ET] [DecidableEq ET] [Fintype VT] [DecidableEq VT] [Fintype C]
  [DecidableEq C] in
/-- A summand of a hopping term as a product of three operators. -/
theorem hopBox_summand (rk : V → ℕ) (x y : V) (e : E) (A B : Module.End ℂ (Fock n))
    (U : Matrix S S ℂ) :
    (stringMatrix rk x A * stringMatrix rk y B) ⊗ₖ oneSite e U =
      (stringMatrix rk x A ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ)) *
        (stringMatrix rk y B ⊗ₖ 1) * (1 ⊗ₖ oneSite e U) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- **A hopping term of the left half.** -/
theorem halves_hopBox_left (x y : V) (e : E) (U : n → n → Matrix S S ℂ) :
    R.halves (hopBox rk (R.vert (.inl x)) (R.vert (.inl y)) (R.link (.inl e)) U) =
      hopBox (R.halfRank rk) x y e U ⊗ₖ 1 := by
  have h : ∀ (s : Finset n)
      (f : n → Matrix ((V → Finset n) × (E → S)) ((V → Finset n) × (E → S)) ℂ),
      (∑ i ∈ s, f i) ⊗ₖ (1 : Matrix ((C → S) × ((V → Finset n) × (E → S)))
        ((C → S) × ((V → Finset n) × (E → S))) ℂ) = ∑ i ∈ s, f i ⊗ₖ 1 := fun s f ↦ by
    ext a b
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hopBox, hopBox, map_sum, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hopBox_summand, map_mul, map_mul, halves_string_left hrk, halves_string_left hrk,
    halves_oneSite_left, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    hopBox_summand]

/-- **A hopping term of the right half.** The parities of the left half cancel. -/
theorem halves_hopBox_right (x y : V) (e : E) (U : n → n → Matrix S S ℂ) :
    R.halves (hopBox rk (R.vert (.inr x)) (R.vert (.inr y)) (R.link (.inr (.inr e))) U) =
      1 ⊗ₖ (1 ⊗ₖ hopBox (R.halfRank rk) x y e U) := by
  have h : ∀ (s : Finset n)
      (f : n → Matrix ((V → Finset n) × (E → S)) ((V → Finset n) × (E → S)) ℂ),
      (1 : Matrix ((V → Finset n) × (E → S)) ((V → Finset n) × (E → S)) ℂ) ⊗ₖ
        ((1 : Matrix (C → S) (C → S) ℂ) ⊗ₖ ∑ i ∈ s, f i) = ∑ i ∈ s, 1 ⊗ₖ (1 ⊗ₖ f i) := fun s f ↦ by
    ext a b
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hopBox, hopBox, map_sum, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hopBox_summand, map_mul, map_mul, halves_string_right hrk, halves_string_right hrk,
    halves_oneSite_right, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, parityMatrix_mul_self, Matrix.one_mul,
    Matrix.one_mul, Matrix.one_mul, one_kronecker_one, Matrix.mul_one, hopBox_summand]

omit hrk [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] in
private theorem cut_product {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    (a P b : Matrix X X ℂ) (k : Matrix K K ℂ) :
    (a ⊗ₖ (1 : Matrix (K × X) (K × X) ℂ)) * (P ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ b)) *
        ((1 : Matrix X X ℂ) ⊗ₖ (k ⊗ₖ (1 : Matrix X X ℂ))) = (a * P) ⊗ₖ (k ⊗ₖ b) ∧
      (P ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ b)) * (a ⊗ₖ (1 : Matrix (K × X) (K × X) ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ (k ⊗ₖ (1 : Matrix X X ℂ))) = (P * a) ⊗ₖ (k ⊗ₖ b) := by
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, and_self]

/-- **A hopping term through the cut, from right to left**: `ψ†` is on the left side. -/
theorem halves_hopBox_out (x y : V) (e : C) (U : n → n → Matrix S S ℂ) :
    R.halves (hopBox rk (R.vert (.inl x)) (R.vert (.inr y)) (R.link (.inr (.inl e))) U) =
      ∑ i, ∑ j, ((stringMatrix (R.halfRank rk) x (cdag i) ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ)) *
          (parityMatrix n V ⊗ₖ 1)) ⊗ₖ
        (oneSite e (U i j) ⊗ₖ
          (stringMatrix (R.halfRank rk) y (c j) ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ))) := by
  rw [hopBox, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hopBox_summand, map_mul, map_mul, halves_string_left hrk, halves_string_right hrk,
    halves_oneSite_cut, (cut_product _ _ _ _).1]

/-- **A hopping term through the cut, from left to right**: `ψ` is on the left side. The exchange
of the two fermions gives a minus sign. -/
theorem halves_hopBox_in (x y : V) (e : C) (U : n → n → Matrix S S ℂ) :
    R.halves (hopBox rk (R.vert (.inr x)) (R.vert (.inl y)) (R.link (.inr (.inl e))) U) =
      -∑ j, ∑ i, ((stringMatrix (R.halfRank rk) y (c j) ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ)) *
          (parityMatrix n V ⊗ₖ 1)) ⊗ₖ
        (oneSite e (U i j) ⊗ₖ
          (stringMatrix (R.halfRank rk) x (cdag i) ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ))) := by
  rw [Finset.sum_comm, hopBox, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (parityMatrix n V ⊗ₖ (1 : Matrix (E → S) (E → S) ℂ)) *
      (stringMatrix (R.halfRank rk) y (c j) ⊗ₖ 1) =
        -((stringMatrix (R.halfRank rk) y (c j) ⊗ₖ 1) * (parityMatrix n V ⊗ₖ 1)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul,
      parityMatrix_mul_stringMatrix _ (parity_anticomm_c j)]
    ext a b
    simp [kroneckerMap_apply]
  rw [hopBox_summand, map_mul, map_mul, halves_string_right hrk, halves_string_left hrk,
    halves_oneSite_cut, (cut_product _ _ _ _).2, h1]
  ext a b
  simp [kroneckerMap_apply]

end Fermions

/-! ### An adapted order of the vertices -/

section Order

variable {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} [Fintype V]
  (R : LatticeReflection Λ V C E)

/-- **An order of the vertices adapted to a reflection**: first the left half, and then the right
one in the order of the mirror images. -/
def adaptedRank : VT ↪ ℕ where
  toFun x := Sum.elim (fun v ↦ (Fintype.equivFin V v : ℕ))
    (fun v ↦ Fintype.card V + (Fintype.equivFin V v : ℕ)) (R.vert.symm x)
  inj' := by
    refine Function.Injective.comp (g := Sum.elim (fun v ↦ (Fintype.equivFin V v : ℕ))
      fun v ↦ Fintype.card V + (Fintype.equivFin V v : ℕ)) ?_ R.vert.symm.injective
    rintro (v | v) (w | w) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ ((Fintype.equivFin V).injective (Fin.ext h))
    · have := (Fintype.equivFin V v).isLt
      omega
    · have := (Fintype.equivFin V w).isLt
      omega
    · exact congrArg _ ((Fintype.equivFin V).injective (Fin.ext (by omega)))

theorem isAdapted_adaptedRank : R.IsAdapted R.adaptedRank where
  left_lt_right v w := by
    have := (Fintype.equivFin V v).isLt
    simp only [adaptedRank, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    omega
  right_lt_right v w := by
    simp only [adaptedRank, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    omega

end Order

end LatticeReflection

/-! ### The mirror image of a hopping term -/

section Mirror

open LatticeReflection

variable {n : Type*} [Fintype n] [LinearOrder n] {V E S : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

/-- Odd operators of different vertices anticommute. -/
theorem stringMatrix_anticomm {rk : V → ℕ} (hrk : Function.Injective rk) {x y : V} (hxy : x ≠ y)
    {A B : Module.End ℂ (Fock n)} (hA : parity * A = -(A * parity))
    (hB : parity * B = -(B * parity)) :
    stringMatrix rk x A * stringMatrix rk y B = -(stringMatrix rk y B * stringMatrix rk x A) := by
  -- the vertex that comes first in the order
  have key : ∀ {x y : V} {A B : Module.End ℂ (Fock n)}, parity * A = -(A * parity) →
      rk x < rk y → stringMatrix rk x A * stringMatrix rk y B =
        -(stringMatrix rk y B * stringMatrix rk x A) := by
    intro x y A B hA hlt
    have hne : x ≠ y := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    have h1 : ∀ u, (if u = x then A else if rk u < rk x then parity else 1) *
        (if u = y then B else if rk u < rk y then parity else 1) =
        (if u = x then (-1 : ℂ) else 1) •
          ((if u = y then B else if rk u < rk y then parity else 1) *
            (if u = x then A else if rk u < rk x then parity else 1)) := fun u ↦ by
      by_cases hu : u = x
      · subst hu
        simp only [ite_true, hne, ite_false, hlt]
        rw [hA, smul_neg, neg_one_smul, neg_neg]
      · by_cases hu' : u = y
        · subst hu'
          simp only [hu, ite_false, ite_true, hlt.le.not_gt, one_smul, mul_one, one_mul]
        · simp only [hu, hu', ite_false, one_smul]
          split_ifs <;> simp
    rw [stringMatrix, stringMatrix, piKronecker_mul, piKronecker_mul]
    simp only [← map_mul, h1, map_smul]
    ext a b
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true, Matrix.neg_apply, neg_one_mul]
  rcases lt_or_gt_of_ne (hrk.ne hxy) with h | h
  · exact key hA h
  · rw [key hB h, neg_neg]

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ev : κ → ℝ} {r : ℝ}
  {rk : V → ℕ} {σ : E → Bool} {ζ : V → ℂ} [Fintype {k // ev k ≤ r}]

/-- **The mirror image of a hopping term** is the hopping term in the opposite direction, with a
minus sign and the phases of the two vertices. -/
theorem isReflected_hopBox (hrk : Function.Injective rk) (hζ : ∀ v, star (ζ v) * ζ v = 1) {x y : V}
    (hxy : x ≠ y) {e e' : E} {U U' : n → n → Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ}
    (hUU : ∀ i j, IsReflected (mirrorHalf (V := V) b hU ev r rk σ) (linkPart ev r e (U i j))
      (linkPart ev r e' (U' j i))) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (hopBox rk x y e U)
      (-(ζ x * star (ζ y)) • hopBox rk y x e' U') := by
  have h : ∀ i j, IsReflected (mirrorHalfPhase b hU ev r rk σ ζ)
      ((stringMatrix rk x (cdag i) * stringMatrix rk y (c j)) ⊗ₖ oneSite e (U i j))
      (-(ζ x * star (ζ y)) •
        ((stringMatrix rk y (cdag j) * stringMatrix rk x (c i)) ⊗ₖ oneSite e' (U' j i))) := by
    intro i j
    have h1 := ((isReflected_c_phase (E := E) (b := b) (hU := hU) (ev := ev) (r := r) (rk := rk)
      (σ := σ) (ζ := ζ) x i).mul (isReflected_cdag_phase hζ y j)).mul
        (isReflected_linkPart_phase (ζ := ζ) (hUU i j))
    rw [hopBox_summand, hopBox_summand]
    refine Eq.trans h1 (congrArg _ ?_)
    have h2 : vertexPart (E := E) ev r (stringMatrix rk x (c i)) *
        vertexPart ev r (stringMatrix rk y (cdag j)) =
          -(vertexPart ev r (stringMatrix rk y (cdag j)) *
            vertexPart ev r (stringMatrix rk x (c i))) := by
      rw [← vertexPart_mul, ← vertexPart_mul,
        stringMatrix_anticomm hrk hxy (parity_anticomm_c i) (parity_anticomm_cdag j)]
      ext a b
      simp [vertexPart]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, Matrix.smul_mul, Matrix.neg_mul, smul_neg,
      neg_smul]
    rfl
  rw [hopBox, hopBox, Finset.sum_comm (f := fun i j ↦ (stringMatrix rk y (cdag i) *
    stringMatrix rk x (c j)) ⊗ₖ oneSite e' (U' i j)), Finset.smul_sum]
  refine .sum _ fun i _ ↦ ?_
  rw [Finset.smul_sum]
  exact .sum _ fun j _ ↦ h i j

end Mirror

end YangMills

end LGT

end
