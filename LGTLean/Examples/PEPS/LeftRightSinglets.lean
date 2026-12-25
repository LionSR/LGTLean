/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Exchange of left and right transformations of the fiducial operator

Zohar, Wahl, Burrello and Cirac let `SU(2)` act on the fermions of a vertex by a right
transformation, `α†_m ↦ α†_n D_{nm}(g⁻¹)`, on some legs, and by a left transformation,
`α†_m ↦ D_{mn}(g) α†_n`, on the others. Statement 1 of the source: an operator is invariant under
all these transformations if and only if it is invariant under all those with left and right
exchanged.

**Local fix (proof of Statement 1):** the source argues that the singlets of the right and of the
left transformations are the same states. The reason is that the exchanged transformation of `g` is
the original transformation of the complex conjugate `ḡ`, and `SU(2)` contains `ḡ` with `g`. The
statement holds for every set of matrices closed under complex conjugation, in particular for `U(N)`
and `SU(N)`, and fails for some subgroups of `U(2)`. See
`docs/paper-gaps/zwbc16_left_right_singlets.tex`.

Source: arXiv:1607.08115 (`SU2PEPS.tex`), lines 333–361 (Statement 1 and its proof).

## Main definitions

* `LGT.LeftRightSinglets.transform` — the transformation of the source, `Θ̂_g`.
* `LGT.LeftRightSinglets.exchanged` — the transformation with left and right exchanged.

## Main results

* `LGT.LeftRightSinglets.exchanged_eq` — the exchanged transformation of `g` is that of `ḡ`.
* `LGT.LeftRightSinglets.commute_transform_iff_of_closed` — **Statement 1 for a set of matrices
  closed under complex conjugation**; `LGT.LeftRightSinglets.commute_transform_iff` — for `SU(N)`.
* `LGT.LeftRightSinglets.exists_subgroup_commute_transform_not_exchanged` — a subgroup of `U(2)` for
  which it fails.
-/

open Matrix

noncomputable section

namespace LGT

namespace LeftRightSinglets

open FermionFock

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q]

variable (p q) in
/-- The transformation `Θ̂_g` of the fermions `α†_m` of the legs `p` by `α†_m ↦ α†_n D_{nm}(g⁻¹)`
and of the legs `q` by `α†_m ↦ D_{mn}(g) α†_n`; for a unitary matrix `g⁻¹ = g†`. Source:
arXiv:1607.08115, lines 333–338. -/
def transform (g : Matrix n n ℂ) : Module.End ℂ (Fock ((n × p) ⊕ (n × q))) :=
  secondQ (fromBlocks (blockDiagonal fun _ ↦ gᴴ) 0 0 (blockDiagonal fun _ ↦ gᵀ))

variable (p q) in
/-- The transformation with left and right exchanged. Source: arXiv:1607.08115, lines 339–343. -/
def exchanged (g : Matrix n n ℂ) : Module.End ℂ (Fock ((n × p) ⊕ (n × q))) :=
  secondQ (fromBlocks (blockDiagonal fun _ ↦ gᵀ) 0 0 (blockDiagonal fun _ ↦ gᴴ))

/-- **The exchanged transformation of `g` is the transformation of `ḡ`.** -/
theorem exchanged_eq (g : Matrix n n ℂ) : exchanged p q g = transform p q (g.map star) := by
  have h1 : (g.map star)ᴴ = gᵀ := by
    ext i j
    simp
  have h2 : (g.map star)ᵀ = gᴴ := rfl
  rw [exchanged, transform, h1, h2]

/-- **Statement 1 for a set of matrices closed under complex conjugation**: an operator is invariant
under all transformations if and only if it is invariant under all exchanged ones. Source:
arXiv:1607.08115, lines 350–361. -/
theorem commute_transform_iff_of_closed {S : Set (Matrix n n ℂ)}
    (hS : ∀ g ∈ S, g.map star ∈ S) (A : Module.End ℂ (Fock ((n × p) ⊕ (n × q)))) :
    (∀ g ∈ S, Commute (transform p q g) A) ↔ ∀ g ∈ S, Commute (exchanged p q g) A := by
  simp only [exchanged_eq]
  refine ⟨fun h g hg ↦ h _ (hS g hg), fun h g hg ↦ ?_⟩
  have := h _ (hS g hg)
  rwa [show (g.map star).map star = g by ext i j; simp] at this

/-- **Statement 1 for `SU(N)`**, for every operator. Source: arXiv:1607.08115, lines 350–361, for
`SU(2)`. -/
theorem commute_transform_iff (A : Module.End ℂ (Fock ((n × p) ⊕ (n × q)))) :
    (∀ g ∈ specialUnitaryGroup n ℂ, Commute (transform p q g) A) ↔
      ∀ g ∈ specialUnitaryGroup n ℂ, Commute (exchanged p q g) A := by
  refine commute_transform_iff_of_closed (S := specialUnitaryGroup n ℂ) (fun g hg ↦ ?_) A
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.mp hg
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · have h3 := congrArg transpose (mem_unitaryGroup_iff'.mp h1)
    have h4 : star (g.map star) = gᵀ := by
      ext i j
      simp [Matrix.star_apply]
    rw [transpose_mul, transpose_one, star_eq_conjTranspose, conjTranspose_transpose] at h3
    rw [h4]
    exact mul_eq_one_comm.mp h3
  · have h3 : (g.map star).det = star g.det :=
      ((starRingEnd ℂ).map_det g).symm
    rw [h3, h2, star_one]

/-- The one-particle operator `Σ_m v_m α†_m` on a leg that transforms by `α†_m ↦ α†_n D_{nm}(g⁻¹)`.
-/
private def create (v : Fin 2 → ℂ) : Module.End ℂ (Fock ((Fin 2 × Unit) ⊕ (Fin 2 × Unit))) :=
  ∑ m, v m • cdag (Sum.inl (m, ()))

private theorem transform_mul_create (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    transform Unit Unit g * create v = create (gᴴ *ᵥ v) * transform Unit Unit g := by
  simp only [create, transform, Finset.mul_sum, mul_smul_comm, secondQ_mul_cdag,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [blockDiagonal_apply, mulVec, dotProduct, Fin.sum_univ_two, add_mul, add_smul, smul_smul]
  module

private theorem c_create (v : Fin 2 → ℂ) :
    c (Sum.inl (0, ())) (create v 1) = v 0 • (1 : Fock ((Fin 2 × Unit) ⊕ (Fin 2 × Unit))) := by
  simp [create, c_cdag_apply]

/-- **A subgroup of `U(2)` for which the statement fails**, generated by the second Pauli matrix
`σ = (0, -i; i, 0)`: the operator `α†_1 + i α†_2` is invariant under the transformations and not
under the exchanged ones. -/
theorem exists_subgroup_commute_transform_not_exchanged :
    ∃ (H : Subgroup (unitaryGroup (Fin 2) ℂ))
      (A : Module.End ℂ (Fock ((Fin 2 × Unit) ⊕ (Fin 2 × Unit)))),
      (∀ g ∈ H, Commute (transform Unit Unit (g : Matrix (Fin 2) (Fin 2) ℂ)) A) ∧
        ¬ ∀ g ∈ H, Commute (exchanged Unit Unit (g : Matrix (Fin 2) (Fin 2) ℂ)) A := by
  have hσ : !![0, -Complex.I; Complex.I, 0] ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
      simp
  let σ : unitaryGroup (Fin 2) ℂ := ⟨_, hσ⟩
  have hσ2 : σ * σ = 1 := by
    apply Subtype.ext
    change !![0, -Complex.I; Complex.I, 0] * !![0, -Complex.I; Complex.I, 0] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let v : Fin 2 → ℂ := ![1, Complex.I]
  refine ⟨Subgroup.zpowers σ, create v, ?_, ?_⟩
  · intro g hg
    have hgv : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ v = v := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have h2 : σ ^ (2 : ℤ) = 1 := by rw [zpow_two, hσ2]
      rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
      · rw [_root_.zpow_mul, h2, _root_.one_zpow]
        simp
      · rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, one_mul, zpow_one]
        ext i
        fin_cases i <;> simp [σ, v, mulVec, dotProduct, Fin.sum_univ_two]
    have h := transform_mul_create (g : Matrix (Fin 2) (Fin 2) ℂ) v
    rwa [hgv] at h
  · intro h
    have h1 := h σ (Subgroup.mem_zpowers σ)
    rw [exchanged_eq] at h1
    have h2 := transform_mul_create ((σ : Matrix (Fin 2) (Fin 2) ℂ).map star) v
    have hv : ((σ : Matrix (Fin 2) (Fin 2) ℂ).map star)ᴴ *ᵥ v = -v := by
      ext i
      fin_cases i <;> simp [σ, v, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv, h1.eq] at h2
    have h3 := LinearMap.congr_fun h2 1
    simp only [transform, mul_apply_eq_comp, secondQ_apply_one] at h3
    have h4 := congrArg (c (Sum.inl (0, ()))) h3
    rw [c_create, c_create] at h4
    have h5 : (2 : ℂ) • (1 : Fock ((Fin 2 × Unit) ⊕ (Fin 2 × Unit))) = 0 := by
      simp only [v, Pi.neg_apply, Matrix.cons_val_zero] at h4
      rw [two_smul, ← one_smul ℂ (1 : Fock _)]
      nth_rewrite 1 [h4]
      rw [neg_smul, neg_add_cancel]
    exact (smul_ne_zero two_ne_zero one_ne_zero) h5

end LeftRightSinglets

end LGT

end
