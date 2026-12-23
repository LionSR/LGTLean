/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Vertex
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Elimination of fermionic matter: sign factors and products of transformed link variables

On the square lattice, with the links at every vertex ordered right, up, left, down (`h, v, h',
v'`), the transformation of Zohar and Cirac sends a link variable to
`𝒰 U_r 𝒰† = i ξ_r (1 - 2 f_r f_r†) c_x U_r c_y` (`Urtrans`), with the sign factors
`ξ_h = P_{x,2} P_{x,3} P_{x,4} P_{y,4}` and `ξ_v = P_{x,3} P_{x,4}` (`sgnfactors`), where
`P_ℓ = e^{iπ E_ℓ}`. This file prepares the transformation of products of link variables, the
plaquette and meson operators: it defines the sign factors, the relations of an operator on a
link, and the computations that move sign factors and fermionic factors through products.

The transformation enters only as a ring homomorphism `Φ` (the conjugation by `𝒰`) that acts on
the entries of a link variable as in `Urtrans`; `LGT.FermionElimination.conj_link_eq_urtrans`
shows that the conjugation computed in `LGT.FermionElimination.conj_link` has this form.

Source: Zohar and Cirac, arXiv:1805.05347, lines 244–255 (`Urtrans`, `sgnfactors`) and
lines 591–615 of appendix B.

## Main definitions

* `LGT.FermionElimination.xiHor`, `LGT.FermionElimination.xiVert` — the sign factors
  `sgnfactors` of a horizontal and a vertical link.
* `LGT.FermionElimination.IsParityFamily` — the operators `P_ℓ` commute and square to one.
* `LGT.FermionElimination.IsLinkOp` — an operator on the link `ℓ`: it anticommutes with `P_ℓ`
  (`PU`) and commutes with the operators `P` of the other links.
* `LGT.FermionElimination.Urtrans` — the transformation `Urtrans` of a link variable.

## Main results

* `LGT.FermionElimination.IsLinkOp.mul_prod` — moving a product of operators `P` through an
  operator on a link.
* `LGT.FermionElimination.Urtrans.mapMatrix` — `Urtrans` as an identity of matrices with
  entries in the algebra.
* `LGT.FermionElimination.conj_link_eq_urtrans` — the conjugation of `conj_link` has the form
  `Urtrans`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

section SignFactors

variable {ι M : Type*} [Monoid M]

/-- The sign factor `ξ_h = e^{iπ(E_{x,2} + E_{x,3} + E_{x,4} + E_{y,4})}` of a horizontal link
from `x` to `y`, as the product of the operators `P = e^{iπE}` of the links `x₂` (up at `x`),
`x₃` (left at `x`), `x₄` (down at `x`) and `y₄` (down at `y`). Source: arXiv:1805.05347,
`sgnfactors`, line 251, and Fig. 2c. -/
def xiHor (P : ι → M) (x₂ x₃ x₄ y₄ : ι) : M :=
  ([x₂, x₃, x₄, y₄].map P).prod

/-- The sign factor `ξ_v = e^{iπ(E_{x,3} + E_{x,4})}` of a vertical link from `x` to `y`, as the
product of the operators `P` of the links `x₃` (left at `x`) and `x₄` (down at `x`). Source:
arXiv:1805.05347, `sgnfactors`, line 252, and Fig. 2c. -/
def xiVert (P : ι → M) (x₃ x₄ : ι) : M :=
  ([x₃, x₄].map P).prod

theorem xiHor_eq (P : ι → M) (x₂ x₃ x₄ y₄ : ι) :
    xiHor P x₂ x₃ x₄ y₄ = P x₂ * P x₃ * P x₄ * P y₄ := by
  simp [xiHor, mul_assoc]

theorem xiVert_eq (P : ι → M) (x₃ x₄ : ι) : xiVert P x₃ x₄ = P x₃ * P x₄ := by
  simp [xiVert]

theorem map_xiHor {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (φ : F)
    (P : ι → M) (x₂ x₃ x₄ y₄ : ι) :
    φ (xiHor P x₂ x₃ x₄ y₄) = xiHor (fun ℓ ↦ φ (P ℓ)) x₂ x₃ x₄ y₄ := by
  simp [xiHor_eq]

theorem map_xiVert {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (φ : F)
    (P : ι → M) (x₃ x₄ : ι) : φ (xiVert P x₃ x₄) = xiVert (fun ℓ ↦ φ (P ℓ)) x₃ x₄ := by
  simp [xiVert_eq]

end SignFactors

section LinkRelations

variable {ι S : Type*} [Ring S]

/-- The operators `P_ℓ = e^{iπE_ℓ}` of the links commute with each other and square to one.
Source: arXiv:1805.05347, lines 143–151 (`PU`, `PE`) and line 236 (`V_i† = V_i`). -/
structure IsParityFamily (P : ι → S) : Prop where
  commute : ∀ ℓ ℓ', Commute (P ℓ) (P ℓ')
  mul_self : ∀ ℓ, P ℓ * P ℓ = 1

/-- `w` is an operator on the link `ℓ`: it anticommutes with `P_ℓ` (`PU`) and commutes with the
operators `P` of the other links, since operators on different links commute. The entries of a
link variable `U_ℓ` and of its adjoint are operators on `ℓ`. Source: arXiv:1805.05347,
line 144 (`PU`) and line 69. -/
structure IsLinkOp (P : ι → S) (ℓ : ι) (w : S) : Prop where
  anticomm : P ℓ * w = -(w * P ℓ)
  commute : ∀ ℓ', ℓ' ≠ ℓ → Commute (P ℓ') w

variable [Algebra ℂ S]

/-- **Moving a product of operators `P` through an operator on a link**: it picks up a sign for
every occurrence of its own link. -/
theorem IsLinkOp.mul_prod [DecidableEq ι] {P : ι → S} {ℓ : ι} {w : S} (h : IsLinkOp P ℓ w)
    (l : List ι) :
    w * (l.map P).prod = (-1 : ℂ) ^ l.count ℓ • ((l.map P).prod * w) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.count_cons, beq_iff_eq]
    by_cases hx : x = ℓ
    · subst hx
      have hw : w * P x = -(P x * w) := by rw [h.anticomm, neg_neg]
      rw [ite_eq_left rfl, ← mul_assoc, hw, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ,
        mul_neg_one, neg_smul, ← mul_assoc]
    · rw [ite_eq_right hx, add_zero, ← mul_assoc, ((h.commute x hx).eq).symm, mul_assoc, ih,
        mul_smul_comm, ← mul_assoc]

omit [Algebra ℂ S] in
/-- An operator on a link commutes with a product of operators `P` of other links. -/
theorem IsLinkOp.commute_prod {P : ι → S} {ℓ : ι} {w : S} (h : IsLinkOp P ℓ w) {l : List ι}
    (hl : ℓ ∉ l) : Commute w (l.map P).prod :=
  Commute.list_prod_right _ _ fun x hx ↦ by
    obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.mp hx
    exact (h.commute ℓ' fun e ↦ hl (e ▸ hℓ')).symm

omit [Algebra ℂ S] in
/-- An operator on a link anticommutes with a product of operators `P` in which its own link
occurs once. -/
theorem IsLinkOp.mul_prod_eq_neg {P : ι → S} {ℓ : ι} {w : S} (h : IsLinkOp P ℓ w)
    {l₁ l₂ : List ι} (h₁ : ℓ ∉ l₁) (h₂ : ℓ ∉ l₂) :
    w * ((l₁ ++ ℓ :: l₂).map P).prod = -(((l₁ ++ ℓ :: l₂).map P).prod * w) := by
  have hw : w * P ℓ = -(P ℓ * w) := by rw [h.anticomm, neg_neg]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← mul_assoc, (h.commute_prod h₁).eq, mul_assoc, ← mul_assoc w, hw, neg_mul, mul_assoc,
    (h.commute_prod h₂).eq]
  noncomm_ring

/-- Two factors that move through `ξ` with signs `t₁` and `t₂` move through it as their product
with the sign `t₁ t₂`. -/
theorem mul_mul_eq_smul {Y₁ Y₂ ξ : S} {t₁ t₂ : ℂ} (h₁ : Y₁ * ξ = t₁ • (ξ * Y₁))
    (h₂ : Y₂ * ξ = t₂ • (ξ * Y₂)) : Y₁ * Y₂ * ξ = (t₁ * t₂) • (ξ * (Y₁ * Y₂)) := by
  rw [mul_assoc, h₂, mul_smul_comm, ← mul_assoc, h₁, smul_mul_assoc, smul_smul, mul_comm t₂,
    mul_assoc]

/-- One step of collecting sign factors on the left of a product of transformed operators. -/
theorem smul_mul_mul_step {X Y ξ W : S} {s t : ℂ} (h : Y * ξ = t • (ξ * Y)) :
    s • (X * Y) * (ξ * W) = (s * t) • (X * ξ * (Y * W)) := by
  rw [smul_mul_assoc, show X * Y * (ξ * W) = X * (Y * ξ) * W by noncomm_ring, h, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  noncomm_ring

end LinkRelations

section Collect

variable {S : Type*} [Ring S]

/-- **Collecting the factors that commute to the right**: if every `k_i` commutes with every
later `x_j`, then `∏ (x_i k_i) = (∏ x_i)(∏ k_i)`. -/
theorem list_prod_map_mul (l : List (S × S)) (h : l.Pairwise fun p q ↦ Commute p.2 q.1) :
    (l.map fun p ↦ p.1 * p.2).prod = (l.map Prod.fst).prod * (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.pairwise_cons] at h
    have hc : Commute p.2 (l.map Prod.fst).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact h.1 q hq
    simp only [List.map_cons, List.prod_cons, ih h.2]
    rw [mul_assoc, ← mul_assoc p.2, hc.eq, mul_assoc, mul_assoc]

/-- The same over `List.range`: if `k_i` commutes with `x_j` for `i < j`, then
`∏_{j < N} (x_j k_j) = (∏_{j < N} x_j)(∏_{j < N} k_j)`. -/
theorem prod_range_mul (x k : ℕ → S) (N : ℕ) (h : ∀ i j, i < j → j < N → Commute (k i) (x j)) :
    ((List.range N).map fun j ↦ x j * k j).prod =
      ((List.range N).map x).prod * ((List.range N).map k).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hc : Commute ((List.range N).map k).prod (x N) :=
      Commute.list_prod_left _ _ fun y hy ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        exact h i N (List.mem_range.mp hi) (Nat.lt_succ_self N)
    rw [List.prod_range_succ, List.prod_range_succ, List.prod_range_succ,
      ih fun i j hij hj ↦ h i j hij (Nat.lt_succ_of_lt hj), mul_assoc, ← mul_assoc _ (x N),
      hc.eq, mul_assoc, mul_assoc]

end Collect

section Matrices

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

theorem scalar_mul_apply (a : R) (M : Matrix n n R) (i j : n) :
    (scalar n a * M) i j = a * M i j := by
  simp [scalar_apply, diagonal_mul]

theorem mul_scalar_apply (a : R) (M : Matrix n n R) (i j : n) :
    (M * scalar n a) i j = M i j * a := by
  simp [scalar_apply, mul_diagonal]

/-- A scalar matrix commutes with a matrix whose entries commute with its scalar. -/
theorem commute_scalar_of_forall {a : R} {M : Matrix n n R} (h : ∀ i j, Commute a (M i j)) :
    Commute (scalar n a) M := by
  ext i j
  rw [scalar_mul_apply, mul_scalar_apply, (h i j).eq]

/-- An element commutes with the entries of a matrix that its scalar matrix commutes with. -/
theorem Commute.of_scalar {a : R} {M : Matrix n n R} (h : Commute (scalar n a) M) (i j : n) :
    Commute a (M i j) := by
  have := congrFun (congrFun h.eq i) j
  rwa [scalar_mul_apply, mul_scalar_apply] at this

theorem IsParityFamily.map_scalar {ι : Type*} {P : ι → R} (h : IsParityFamily P) :
    IsParityFamily fun ℓ ↦ scalar n (P ℓ) where
  commute ℓ ℓ' := (h.commute ℓ ℓ').map (Matrix.scalar n)
  mul_self ℓ := by rw [← map_mul, h.mul_self, map_one]

/-- A matrix whose entries are operators on the link `ℓ` is an operator on `ℓ` in the matrix
algebra, for the scalar matrices of the operators `P`. -/
theorem isLinkOp_scalar {ι : Type*} {P : ι → R} {ℓ : ι} {M : Matrix n n R}
    (h : ∀ i j, IsLinkOp P ℓ (M i j)) : IsLinkOp (fun ℓ ↦ scalar n (P ℓ)) ℓ M where
  anticomm := by
    ext i j
    rw [scalar_mul_apply, Matrix.neg_apply, mul_scalar_apply, (h i j).anticomm]
  commute ℓ' hℓ' := commute_scalar_of_forall fun i j ↦ (h i j).commute ℓ' hℓ'

theorem trace_scalar_mul_mul_scalar (a b : R) (M : Matrix n n R) :
    trace (scalar n a * M * scalar n b) = a * trace M * b := by
  simp only [trace, diag, mul_scalar_apply, scalar_mul_apply, Finset.mul_sum, Finset.sum_mul]

variable [Algebra ℂ R]

/-- **The transformation of a link variable**, `Urtrans`: the homomorphism `Φ` (the conjugation by
`𝒰`) sends every entry of the link variable `U` on a link from `x` to `y` to
`i ξ (1 - 2 f f†) c_x U c_y`, with `F = 1 - 2 f f†`. Source: arXiv:1805.05347, `Urtrans`,
lines 244–247. -/
def Urtrans (Φ : R →+* R) (ξ F cx cy : R) (U : Matrix n n R) : Prop :=
  ∀ i j, Φ (U i j) = Complex.I • (ξ * F * cx * U i j * cy)

/-- `Urtrans` as an identity of matrices: `Φ(U) = ξ · i F c_x c_y · U`, with scalar matrices. -/
theorem Urtrans.mapMatrix {Φ : R →+* R} {ξ F cx cy : R} {U : Matrix n n R}
    (h : Urtrans Φ ξ F cx cy U) (hcy : ∀ i j, Commute cy (U i j)) :
    Φ.mapMatrix U = scalar n ξ * scalar n (Complex.I • (F * cx * cy)) * U := by
  ext i j
  rw [RingHom.mapMatrix_apply, map_apply, h i j, ← map_mul, scalar_mul_apply, mul_smul_comm,
    smul_mul_assoc, mul_assoc _ (U i j) cy, ← (hcy i j).eq]
  simp only [mul_assoc]

end Matrices

section Bridge

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The conjugation of `conj_link` has the form `Urtrans`**:
`(∏_{i > r} P_i) · i c_x ζ_x · (∏_{i > r'} P_i) · i c_y ζ_y · U = i ξ (1 - 2 f f†) c_x U c_y`
with `ξ` the product of the two products of operators `P` and `f f† = ½(1 + i ζ_x ζ_y)`, when
the operators `P` of `y` commute with the Majorana modes of `x` and `U` commutes with `c_y`.
Source: arXiv:1805.05347, `Urtrans`, lines 244–247, and lines 553–560 (`f f†`). -/
theorem conj_link_eq_urtrans {cx cy ζx ζy Px Py U : R} (hPy : Commute Py (cOp cx ζx))
    (hcxζy : cx * ζy = -(ζy * cx)) (hζxcy : ζx * cy = -(cy * ζx))
    (hcyζy : cy * ζy = -(ζy * cy)) (hcxζx : cx * ζx = -(ζx * cx)) (hU : Commute U cy) :
    Px * cOp cx ζx * (Py * cOp cy ζy * U) =
      Complex.I • (Px * Py * (1 - 2 * ((1 / 2 : ℂ) • (1 + Complex.I • (ζx * ζy)))) * cx * U *
        cy) := by
  have hF : (1 : R) - 2 * ((1 / 2 : ℂ) • (1 + Complex.I • (ζx * ζy))) =
      (-Complex.I) • (ζx * ζy) := by
    rw [mul_smul_comm, two_mul, smul_add, ← add_smul]
    norm_num
  have hcc := cOp_mul_cOp hcxζy hζxcy hcyζy hcxζx
  rw [show Px * cOp cx ζx * (Py * cOp cy ζy * U) = Px * Py * (cOp cx ζx * cOp cy ζy) * U by
      rw [show Px * cOp cx ζx * (Py * cOp cy ζy * U) = Px * (cOp cx ζx * Py) * cOp cy ζy * U by
        noncomm_ring, ← hPy.eq]
      noncomm_ring,
    cOp, cOp, hcc, hF, mul_assoc _ U cy, hU.eq]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

end Bridge

end FermionElimination

end LGT

end
