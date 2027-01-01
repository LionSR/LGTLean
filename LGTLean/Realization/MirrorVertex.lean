/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionGaussian.ParticleHole
import LGTLean.Realization.FermionMatter
import LGTLean.Realization.MirrorLink

/-!
# The mirror image of a vertex with fermions

In reflection positivity the reflection exchanges particles and holes. On the Fock space of a vertex
this is a unitary operator `Θ` (`LGT.FermionFock.mirrorVertex`), a product of Majorana operators,
with

`Θ ψ_a = ± ψ†_a Θ`, `Θ ψ†_a = ± ψ_a Θ`

with either sign. The matrices of `ψ_a` and `ψ†_a` in the occupation basis are real, so the
right-hand sides are the operators with the complex conjugate matrices, as for a link in
`LGTLean/Realization/MirrorLink.lean`.

**The gauge transformations.** For a unitary matrix `D` of **determinant one**
`Θ Λ(D) = Λ(D̄) Θ` (`LGT.FermionFock.mirrorVertex_mul_secondQ`), and `Λ(D̄)` has the complex
conjugate matrix of `Λ(D)` (`LGT.FermionFock.conjEnd_secondQ`). In general there is a factor
`det D̄`, since `Θ` maps the empty vertex to the full one. So the reflection preserves the Gauss law
of `SU(N)`, and that of `U(N)` only with a background charge.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-! ### Induction over the occupied modes -/

omit [Fintype n] in
/-- Two operators agree if they agree on the empty state and on `ψ†_a x` whenever on `x`. -/
theorem eq_of_cdag [Finite n] {M : Type*} [AddCommGroup M] {S : Type*} [Semiring S] [Module S M]
    {σ : ℂ →+* S} {A B : Fock n →ₛₗ[σ] M} (h1 : A 1 = B 1)
    (h : ∀ a x, A x = B x → A (cdag a x) = B (cdag a x)) : A = B := by
  have := Fintype.ofFinite n
  refine (basis n).ext fun s ↦ ?_
  induction s using Finset.induction_on with
  | empty => rwa [basis_empty]
  | insert a t ha ih =>
    have h2 : basis n (insert a t) = insertSign a t • cdag a (basis n t) := by
      rw [cdag_basis_of_notMem ha, smul_smul, insertSign_mul_self ha, one_smul]
    rw [h2, map_smulₛₗ, map_smulₛₗ, h a _ ih]

/-! ### Complex conjugation in the occupation basis -/

theorem conjVec_cdag (a : n) (x : Fock n) :
    conjVec (basis n) (cdag a x) = cdag a (conjVec (basis n) x) := by
  have h : (conjVec (basis n)).comp (cdag a) = (cdag a).comp (conjVec (basis n)) :=
    (basis n).ext fun s ↦ by
      simp only [LinearMap.comp_apply, conjVec_basis]
      by_cases ha : a ∈ s
      · rw [cdag_basis_of_mem ha, map_zero]
      · rw [cdag_basis_of_notMem ha, map_smulₛₗ, conjVec_basis]
        exact congrArg (· • _) (star_insertSign a s)
  exact LinearMap.congr_fun h x

theorem conjVec_c (a : n) (x : Fock n) :
    conjVec (basis n) (c a x) = c a (conjVec (basis n) x) := by
  have h : (conjVec (basis n)).comp (c a) = (c a).comp (conjVec (basis n)) :=
    (basis n).ext fun s ↦ by
      simp only [LinearMap.comp_apply, conjVec_basis]
      by_cases ha : a ∈ s
      · rw [c_basis_of_mem ha, map_smulₛₗ, conjVec_basis]
        exact congrArg (· • _) (star_insertSign a _)
      · rw [c_basis_of_notMem ha, map_zero]
  exact LinearMap.congr_fun h x

/-- The matrices of the creation operators are real. -/
theorem conjEnd_cdag (a : n) : conjEnd (basis n) (cdag a) = cdag a :=
  LinearMap.ext fun x ↦ by rw [conjEnd_apply, conjVec_cdag, conjVec_conjVec]

/-- The matrices of the annihilation operators are real. -/
theorem conjEnd_c (a : n) : conjEnd (basis n) (c a) = c a :=
  LinearMap.ext fun x ↦ by rw [conjEnd_apply, conjVec_c, conjVec_conjVec]

/-- **The matrix of `Λ(M̄)` is the complex conjugate of that of `Λ(M)`.** -/
theorem conjEnd_secondQ (M : Matrix n n ℂ) :
    conjEnd (basis n) (secondQ M) = secondQ (M.map star) := by
  have h : (conjVec (basis n)).comp (secondQ M) = (secondQ (M.map star)).comp (conjVec (basis n)) :=
    eq_of_cdag (by
      have h1 : conjVec (basis n) (1 : Fock n) = 1 := by rw [← basis_empty, conjVec_basis]
      simp only [LinearMap.comp_apply, secondQ_apply_one, h1]) fun a x hx ↦ by
      simp only [LinearMap.comp_apply] at hx ⊢
      rw [← mul_apply_eq_comp, secondQ_mul_cdag, mul_apply_eq_comp, conjVec_cdag,
        ← mul_apply_eq_comp (secondQ _), secondQ_mul_cdag, mul_apply_eq_comp, ← hx]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, conjVec_cdag]
      rfl
  refine LinearMap.ext fun x ↦ ?_
  have h1 := LinearMap.congr_fun h (conjVec (basis n) x)
  simp only [LinearMap.comp_apply, conjVec_conjVec] at h1
  exact h1

/-! ### The mirror image -/

variable (n) in
/-- **The mirror image of a vertex**: the exchange of particles and holes, with the sign `-` for
`σ = true` and `+` for `σ = false` in `Θ ψ_a = ± ψ†_a Θ`. -/
def mirrorVertex (σ : Bool) : Module.End ℂ (Fock n) :=
  particleHole ((Finset.univ : Finset n).sort (· ≤ ·)) *
    if (Even (Fintype.card n) ↔ σ = true) then 1 else parity

theorem mirrorVertex_mul_c (σ : Bool) (a : n) :
    mirrorVertex n σ * c a = (if σ then -cdag a else cdag a) * mirrorVertex n σ := by
  have h := particleHole_mul_c (Finset.sort_nodup (Finset.univ : Finset n) (· ≤ ·)) a
  rw [ite_eq_left (by simp), Finset.length_sort, Finset.card_univ] at h
  unfold mirrorVertex
  rcases Nat.even_or_odd (Fintype.card n) with hN | hN <;> cases σ
  · rw [hN.neg_one_pow, one_smul] at h
    simp only [hN, Bool.false_eq_true, iff_false, not_true, ite_false]
    rw [mul_assoc, parity_anticomm_c, mul_neg, ← mul_assoc, h, neg_mul, neg_mul, neg_neg, mul_assoc]
  · rw [hN.neg_one_pow, one_smul] at h
    simp only [hN, ite_true, mul_one]
    exact h
  · rw [hN.neg_one_pow] at h
    simp only [Nat.not_even_iff_odd.2 hN, Bool.false_eq_true, ite_true, mul_one, ite_false]
    rw [h]
    simp
  · rw [hN.neg_one_pow] at h
    simp only [Nat.not_even_iff_odd.2 hN, false_iff, not_true, ite_false, ite_true]
    rw [mul_assoc, parity_anticomm_c, mul_neg, ← mul_assoc, h]
    simp [mul_assoc]

theorem mirrorVertex_mul_cdag (σ : Bool) (a : n) :
    mirrorVertex n σ * cdag a = (if σ then -c a else c a) * mirrorVertex n σ := by
  have h := particleHole_mul_cdag (Finset.sort_nodup (Finset.univ : Finset n) (· ≤ ·)) a
  rw [ite_eq_left (by simp), Finset.length_sort, Finset.card_univ] at h
  unfold mirrorVertex
  rcases Nat.even_or_odd (Fintype.card n) with hN | hN <;> cases σ
  · rw [hN.neg_one_pow, one_smul] at h
    simp only [hN, Bool.false_eq_true, iff_false, not_true, ite_false]
    rw [mul_assoc, parity_anticomm_cdag, mul_neg, ← mul_assoc, h, neg_mul, neg_mul, neg_neg,
      mul_assoc]
  · rw [hN.neg_one_pow, one_smul] at h
    simp only [hN, ite_true, mul_one]
    exact h
  · rw [hN.neg_one_pow] at h
    simp only [Nat.not_even_iff_odd.2 hN, Bool.false_eq_true, ite_true, mul_one, ite_false]
    rw [h]
    simp
  · rw [hN.neg_one_pow] at h
    simp only [Nat.not_even_iff_odd.2 hN, false_iff, not_true, ite_false, ite_true]
    rw [mul_assoc, parity_anticomm_cdag, mul_neg, ← mul_assoc, h]
    simp [mul_assoc]

/-- A state that no mode can be added to is a multiple of the full state. -/
theorem exists_eq_smul_basis_univ {x : Fock n} (h : ∀ a, cdag a x = 0) :
    ∃ r : ℂ, x = r • basis n Finset.univ := by
  classical
  refine ⟨(basis n).repr x Finset.univ, (basis n).repr.injective (Finsupp.ext fun s ↦ ?_)⟩
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hs : Finset.univ = s
  · rw [ite_eq_left hs.symm, ← hs, smul_eq_mul, mul_one]
  · rw [ite_eq_right (Ne.symm hs), smul_zero]
    obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by
      by_contra h0
      push Not at h0
      exact hs (Finset.eq_univ_of_forall h0).symm
    -- the number operator of the mode `a` is the identity on `x`
    have h1 : number a x = x := by
      have h2 := LinearMap.congr_fun (c_cdag_self a) x
      rw [LinearMap.add_apply, mul_apply_eq_comp, h, map_zero, zero_add] at h2
      exact h2
    have h3 : ∀ y : Fock n, (basis n).repr (number a y) s = 0 := fun y ↦ by
      have h4 : (Finsupp.lapply s ∘ₗ (basis n).repr.toLinearMap) ∘ₗ number a = 0 :=
        (basis n).ext fun t ↦ by
          change (basis n).repr (number a (basis n t)) s = 0
          rw [number_basis]
          split_ifs with hat
          · rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
            rintro rfl
            exact ha hat
          · rw [map_zero]
            rfl
      exact LinearMap.congr_fun h4 y
    rw [← h1, h3]

/-- **The reflection preserves the gauge transformations of determinant one.** -/
theorem mirrorVertex_mul_secondQ (σ : Bool) {D : Matrix n n ℂ} (hD : D ∈ unitaryGroup n ℂ)
    (hdet : D.det = 1) :
    mirrorVertex n σ * secondQ D = secondQ (D.map star) * mirrorVertex n σ := by
  have hDt : Dᵀ * D.map star = 1 := by
    have h1 := congrArg transpose (mem_unitaryGroup_iff'.1 hD)
    rwa [transpose_mul, transpose_one] at h1
  refine eq_of_cdag ?_ fun a x hx ↦ ?_
  · -- the empty state goes to the full one
    obtain ⟨r, hr⟩ := exists_eq_smul_basis_univ (x := mirrorVertex n σ (1 : Fock n)) fun a ↦ by
      have h1 := LinearMap.congr_fun (mirrorVertex_mul_c σ a) (1 : Fock n)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, c_one, map_zero] at h1
      cases σ
      · exact h1.symm
      · simpa using h1.symm
    have h2 : (D.map star).det = 1 := by
      have h3 : D.map star = Dᴴᵀ := rfl
      rw [h3, det_transpose, det_conjTranspose, hdet, star_one]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, secondQ_apply_one, hr, map_smul, secondQ_basis_univ,
      h2, one_smul]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp] at hx ⊢
    have h1 : mirrorVertex n σ (secondQ D (cdag a x)) =
        ∑ b, D b a • (if σ then -c b else c b) (mirrorVertex n σ (secondQ D x)) := by
      rw [← mul_apply_eq_comp (secondQ D), secondQ_mul_cdag, mul_apply_eq_comp, LinearMap.sum_apply,
        map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, mirrorVertex_mul_cdag,
        mul_apply_eq_comp]
    have h2 : secondQ (D.map star) (mirrorVertex n σ (cdag a x)) =
        ∑ b, D b a • (if σ then -c b else c b) (secondQ (D.map star) (mirrorVertex n σ x)) := by
      have h3 := LinearMap.congr_fun (secondQ_mul_c hDt a) (mirrorVertex n σ x)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sum_apply] at h3
      rw [← mul_apply_eq_comp (mirrorVertex n σ), mirrorVertex_mul_cdag, mul_apply_eq_comp]
      cases σ
      · simp only [Bool.false_eq_true, ite_false]
        rw [h3]
        rfl
      · simp only [ite_true, LinearMap.neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib]
        rw [h3]
        rfl
    rw [h1, h2, hx]

/-- **The mirror image of a vertex is an isometry.** -/
theorem basisInner_mirrorVertex (σ : Bool) (x y : Fock n) :
    basisInner (basis n) (mirrorVertex n σ x) (mirrorVertex n σ y) = basisInner (basis n) x y := by
  rw [← fockInner_eq_basisInner]
  unfold mirrorVertex
  split_ifs
  · rw [mul_one, fockInner_particleHole]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, fockInner_particleHole, fockInner_parity_left,
      ← mul_apply_eq_comp, parity_mul_self, one_apply_eq_self]

end FermionFock

end LGT

end
