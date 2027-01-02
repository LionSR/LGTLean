/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Generators
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The matrices on the staggered zero modes which commute with the kinetic term

The kinetic term of a one-component staggered fermion on a cubic lattice of even period in `d`
dimensions has `2ᵈ` zero modes, the functions of the parities `r ∈ (ℤ/2)ᵈ` of the coordinates. On
them it is given by the anticommuting matrices `velocity eᵢ`, and the lattice shifts by the
matrices `taste S`, `S ∈ (ℤ/2)ᵈ`, which commute with them
(`LGTLean/Examples/StaggeredOnsager/Taste.lean`).

`tasteAlgebra d` is the star algebra of the complex matrices on the `2ᵈ` zero modes which commute
with the kinetic term. It has dimension `2ᵈ`, with basis the shifts, and

* for `d = 2n` it is the algebra of matrices of size `2ⁿ` (`tasteAlgebra_even`);
* for `d = 2n + 1` it is the sum of two such algebras (`tasteAlgebra_odd`).

The isomorphism is determined by `d` anticommuting Hermitian involutions `eᵢ` in the target
algebra, and sends `taste S` to the ordered product `mon e S` of the `eᵢ` with `Sᵢ = 1`.

## Main definitions

* `LGT.StaggeredOnsager.tasteAlgebra`, `LGT.StaggeredOnsager.tasteHom`,
  `LGT.StaggeredOnsager.tasteEquiv`.

## Main results

* `LGT.StaggeredOnsager.tasteAlgebra_even`, `LGT.StaggeredOnsager.tasteAlgebra_odd`.
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

variable {d : ℕ}

/-- The matrices `velocity eᵢ` of the kinetic term are Hermitian. -/
lemma star_velocity_single (i : Fin d) :
    star (velocity ℂ (Pi.single i 1 : Parity d)) = velocity ℂ (Pi.single i 1) := by
  have h : twist (Pi.single i 1 : Parity d) (Pi.single i 1) = 0 :=
    sum_eq_zero fun j _ ↦ sum_eq_zero fun l _ ↦ by
      split_ifs with hjl
      · by_cases hj : j = i
        · subst hj; simp [hjl.ne']
        · simp [hj]
      · rfl
  have h' : (velocity ℂ (Pi.single i 1 : Parity d))ᴴ = (velocity ℂ (Pi.single i 1))ᵀ := by
    ext r q
    simp only [conjTranspose_apply, transpose_apply, velocity, of_apply, sgn]
    split_ifs <;> simp
  rw [star_eq_conjTranspose, h', transpose_velocity, h, sgn_zero, one_smul]

/-- The complex matrices on the zero modes which commute with the kinetic term. -/
def tasteAlgebra (d : ℕ) : StarSubalgebra ℂ (Matrix (Parity d) (Parity d) ℂ) where
  carrier := {M | ∀ i, Commute M (velocity ℂ (Pi.single i 1))}
  mul_mem' hX hY i := (hX i).mul_left (hY i)
  add_mem' hX hY i := (hX i).add_left (hY i)
  algebraMap_mem' c _ := Algebra.commutes c _
  star_mem' {M} hM i := by
    have h := (hM i).star_star
    rwa [star_velocity_single] at h

lemma mem_tasteAlgebra {M : Matrix (Parity d) (Parity d) ℂ} :
    M ∈ tasteAlgebra d ↔ ∀ i, Commute M (velocity ℂ (Pi.single i 1)) := Iff.rfl

lemma taste_mem (S : Parity d) : taste ℂ S ∈ tasteAlgebra d := fun _ ↦ taste_commute_velocity _ _

/-- An element of the algebra is determined by its row at the parity `0`, and every row occurs: its
entries are the coefficients of the shifts `taste S`. -/
def rowEquiv (d : ℕ) : tasteAlgebra d ≃ₗ[ℂ] (Parity d → ℂ) where
  toFun M := M.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ S, c S • taste ℂ S, sum_mem fun S _ ↦
    (tasteAlgebra d).toSubalgebra.smul_mem (taste_mem S) _⟩
  left_inv M := Subtype.ext (eq_sum_taste M.2).symm
  right_inv c := by ext q; simp [Matrix.sum_apply, taste]

/-- The algebra has the dimension `2ᵈ`. -/
lemma finrank_tasteAlgebra (d : ℕ) : Module.finrank ℂ (tasteAlgebra d) = 2 ^ d := by
  rw [(rowEquiv d).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [ZMod.card]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The adjoint of the shift `taste S` is `± taste S`. -/
lemma star_taste (S : Parity d) : star (taste ℂ S) = sgn ℂ (twist S S) • taste ℂ S := by
  rw [← transpose_taste, star_eq_conjTranspose]
  ext r q
  simp only [conjTranspose_apply, transpose_apply, taste, of_apply, sgn]
  split_ifs <;> simp

/-- Let `eᵢ` be `d` anticommuting Hermitian involutions in a star algebra `A`. The star homomorphism
from `tasteAlgebra d` to `A` which sends `taste S` to the ordered product of the `eᵢ` with `Sᵢ = 1`.
-/
noncomputable def tasteHom {e : Fin d → A} (h : IsClifford e) (hs : ∀ i, star (e i) = e i) :
    tasteAlgebra d →⋆ₐ[ℂ] A :=
  let Φ : Matrix (Parity d) (Parity d) ℂ →ₗ[ℂ] A :=
    { toFun M := ∑ S, M 0 S • mon e S
      map_add' M N := by simp [add_smul, sum_add_distrib]
      map_smul' c M := by simp [smul_sum, smul_smul] }
  have hΦ (M) : Φ M = ∑ S, M 0 S • mon e S := rfl
  have hT (S : Parity d) : Φ (taste ℂ S) = mon e S := by
    rw [hΦ, sum_eq_single S] <;> simp +contextual [taste]
  { toFun M := Φ M.1
    map_one' := by
      have := hT 0
      rwa [taste_zero, mon_zero] at this
    map_mul' M N := by
      change Φ (M.1 * N.1) = Φ M.1 * Φ N.1
      rw [eq_sum_taste M.2, eq_sum_taste N.2]
      simp only [sum_mul, mul_sum, map_sum, map_smul, smul_mul_assoc, mul_smul_comm, hT,
        taste_mul_taste, mon_mul_mon (𝕜 := ℂ) h]
    map_zero' := map_zero Φ
    map_add' _ _ := map_add Φ _ _
    commutes' c := by
      change Φ (algebraMap ℂ _ c) = _
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← taste_zero, hT, mon_zero,
        Algebra.algebraMap_eq_smul_one]
    map_star' M := by
      change Φ (star M.1) = star (Φ M.1)
      rw [eq_sum_taste M.2]
      simp only [star_sum, star_smul, map_sum, map_smul, hT, star_taste,
        star_mon (𝕜 := ℂ) h hs] }

lemma tasteHom_apply {e : Fin d → A} (h : IsClifford e) (hs : ∀ i, star (e i) = e i)
    (M : tasteAlgebra d) : tasteHom h hs M = ∑ S, M.1 0 S • mon e S := rfl

/-- Let `A` be a star algebra of dimension `2ᵈ` with `d` anticommuting Hermitian involutions `eᵢ`
and a trace `τ` with `τ 1 ≠ 0`. If `d` is even, or if `τ` vanishes on the product of all `eᵢ`, then
the homomorphism `tasteHom` is an isomorphism from `tasteAlgebra d` to `A`. -/
noncomputable def tasteEquiv [Module.Finite ℂ A] {e : Fin d → A} (h : IsClifford e)
    (hs : ∀ i, star (e i) = e i) (hd : Module.finrank ℂ A = 2 ^ d) (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h1 : τ 1 ≠ 0) (hodd : Even d ∨ τ (mon e 1) = 0) :
    tasteAlgebra d ≃⋆ₐ[ℂ] A :=
  have hinj : Function.Injective (tasteHom h hs) := by
    refine (injective_iff_map_eq_zero _).2 fun M hM ↦ (rowEquiv d).injective ?_
    rw [tasteHom_apply] at hM
    have hl := linearIndependent_mon h (IsUnit.mk0 _ two_ne_zero) τ hτ (IsUnit.mk0 _ h1) hodd
    rw [map_zero]
    exact funext (Fintype.linearIndependent_iff.1 hl _ hM)
  StarAlgEquiv.ofBijective (tasteHom h hs) ⟨hinj, by
    have : Module.Finite ℂ (tasteAlgebra d) := Module.Finite.equiv (rowEquiv d).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (tasteHom h hs).toAlgHom.toLinearMap) ((finrank_tasteAlgebra d).trans hd.symm)).1 hinj⟩

/-- **Even dimension.** The matrices commuting with the kinetic term in `d = 2n` space dimensions
form the algebra of matrices of size `2ⁿ`. -/
theorem tasteAlgebra_even (n : ℕ) :
    Nonempty (tasteAlgebra (2 * n) ≃⋆ₐ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  obtain ⟨e, he, hs⟩ := exists_generators n
  have he' : IsClifford fun i : Fin (2 * n) ↦ e i.castSucc :=
    ⟨fun _ ↦ he.mul_self _, fun _ _ hij ↦ he.anticomm _ _ fun h ↦ hij (Fin.castSucc_injective _ h)⟩
  refine ⟨tasteEquiv he' (fun _ ↦ hs _) ?_ (traceLinearMap _ ℂ ℂ) (trace_mul_comm · ·) ?_
    (Or.inl (even_two_mul n))⟩
  · rw [Module.finrank_matrix]; simp [← pow_add, two_mul]
  · simp

/-- **Odd dimension.** The matrices commuting with the kinetic term in `d = 2n + 1` space
dimensions form the sum of two algebras of matrices of size `2ⁿ`. -/
theorem tasteAlgebra_odd (n : ℕ) :
    Nonempty (tasteAlgebra (2 * n + 1) ≃⋆ₐ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  obtain ⟨e, he, hs⟩ := exists_generators n
  have he' : IsClifford fun i ↦ (e i, -e i) :=
    ⟨fun i ↦ by simp [he.mul_self], fun i j hij ↦ by simp [he.anticomm i j hij]⟩
  let τ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] ℂ :=
    (traceLinearMap _ ℂ ℂ).coprod (traceLinearMap _ ℂ ℂ)
  have hτ (x) : τ x = trace x.1 + trace x.2 := rfl
  refine ⟨tasteEquiv he' (fun i ↦ ?_) ?_ τ (fun a b ↦ ?_) ?_ (Or.inr ?_)⟩
  · simp [Prod.star_def, hs]
  · rw [Module.finrank_prod, Module.finrank_matrix]; simp; ring
  · simp only [hτ, Prod.fst_mul, Prod.snd_mul, trace_mul_comm a.1, trace_mul_comm a.2]
  · rw [hτ]; simp
  · have h1 := map_mon (RingHom.fst (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (fun i ↦ (e i, -e i)) 1
    have h2 := map_mon (RingHom.snd (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (fun i ↦ (e i, -e i)) 1
    have h3 : (∑ i : Fin (2 * n + 1), (1 : Parity (2 * n + 1)) i) = 1 := by
      simp [CharTwo.two_eq_zero]
    simp only [RingHom.coe_fst, RingHom.coe_snd] at h1 h2
    rw [hτ, h1, h2, mon_neg (𝕜 := ℂ), h3]
    simp

end LGT.StaggeredOnsager
