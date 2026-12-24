/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The Sylvester equation in a Banach algebra

Let `𝔸` be a complete normed algebra over `ℂ` and `a`, `b ∈ 𝔸` with disjoint spectra. For every
`Y` the equation `a X - X b = Y` has exactly one solution, and the solution is a bounded linear
function of `Y` (`exists_sylvester_inverse`). This is Rosenblum's theorem. There is no star, and the
norm of the solution is not bounded in terms of the distance of the spectra, which is impossible
for operators that are not normal.

The proof uses characters. The multiplications by `a` on the left and by `b` on the right commute;
they belong to a commutative closed subalgebra of the bounded operators on `𝔸` that contains the
inverse of each of its elements, namely their second commutant. A character that vanishes at
their difference takes the same value at both, which is a point of both spectra
(`exists_mem_spectrum_of_not_isUnit_sub`).

The file states no gauge theory and belongs in QICLean, or in Mathlib.

## Main results

* `exists_mem_spectrum_of_not_isUnit_sub` — for commuting `x`, `y` with `x - y` not invertible, the
  spectra of `x` and `y` have a common point.
* `exists_sylvester_inverse` — the bounded solution of the Sylvester equation.
-/

section Commuting

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- If `x` and `y` commute and `x - y` is not invertible, the spectra of `x` and `y` have a common
point. -/
theorem exists_mem_spectrum_of_not_isUnit_sub {x y : B} (h : Commute x y)
    (hu : ¬ IsUnit (x - y)) : ∃ z, z ∈ spectrum ℂ x ∧ z ∈ spectrum ℂ y := by
  -- the second commutant of `x` and `y`
  set C : Subalgebra ℂ B :=
    Subalgebra.centralizer ℂ (Subalgebra.centralizer ℂ {x, y} : Set B) with hC
  have hx1 : ({x, y} : Set B) ⊆ Subalgebra.centralizer ℂ ({x, y} : Set B) := by
    rintro u (rfl | rfl) v (rfl | rfl)
    exacts [rfl, h.symm.eq, h.eq, rfl]
  have hsub : ∀ u ∈ ({x, y} : Set B), u ∈ C := fun u hu v hv ↦ (hv u hu).symm
  have hcomm : ∀ u v : C, u * v = v * u := fun u v ↦ Subtype.ext <|
    (v.property u fun w hw ↦ (u.property w (hx1 hw)))
  have hclosed : IsClosed (C : Set B) := by
    simp only [hC, Subalgebra.coe_centralizer, Set.centralizer, Set.ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hinv : ∀ u : C, IsUnit (u : B) → IsUnit u := by
    rintro ⟨u, hu⟩ ⟨w, rfl⟩
    have hw : (↑w⁻¹ : B) ∈ C := fun v hv ↦ (Commute.units_inv_right (hu v hv)).eq
    exact ⟨⟨⟨w, hu⟩, ⟨_, hw⟩, Subtype.ext w.mul_inv, Subtype.ext w.inv_mul⟩, rfl⟩
  let _ : NormedCommRing C := { (inferInstance : NormedRing C) with mul_comm := hcomm }
  let _ : CompleteSpace C := hclosed.completeSpace_coe
  set x' : C := ⟨x, hsub x (.inl rfl)⟩
  set y' : C := ⟨y, hsub y (.inr rfl)⟩
  have hu' : ¬ IsUnit (x' - y') := fun h1 ↦ hu (h1.map C.val)
  obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hu'
  have hf' : f x' = f y' := by rwa [map_sub, sub_eq_zero] at hf
  have hmem : ∀ u : C, f u ∈ spectrum ℂ (u : B) := fun u ↦ by
    have h1 := AlgHom.apply_mem_spectrum f u
    rw [spectrum.mem_iff] at h1 ⊢
    exact fun h2 ↦ h1 (hinv _ h2)
  exact ⟨f x', hmem x', hf' ▸ hmem y'⟩

end Commuting

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- **Rosenblum's theorem**: if the spectra of `a` and `b` are disjoint, there is a bounded `T` with
`a T(Y) - T(Y) b = Y` and `T(a X - X b) = X`. -/
theorem exists_sylvester_inverse {a b : 𝔸} (h : Disjoint (spectrum ℂ a) (spectrum ℂ b)) :
    ∃ T : 𝔸 →L[ℂ] 𝔸, (∀ Y, a * T Y - T Y * b = Y) ∧ ∀ X, T (a * X - X * b) = X := by
  set l : 𝔸 →L[ℂ] 𝔸 := ContinuousLinearMap.mul ℂ 𝔸 a with hl
  set r : 𝔸 →L[ℂ] 𝔸 := (ContinuousLinearMap.mul ℂ 𝔸).flip b with hr
  have hlr : Commute l r := ContinuousLinearMap.ext fun X ↦ (mul_assoc a X b).symm
  have hu : IsUnit (l - r) := by
    by_contra hu
    obtain ⟨z, h1, h2⟩ := exists_mem_spectrum_of_not_isUnit_sub hlr hu
    refine Set.disjoint_left.mp h (?_ : z ∈ _) ?_
    · rw [spectrum.mem_iff] at h1 ⊢
      rintro ⟨w, hw⟩
      have hw' : ∀ X : 𝔸, z • X - a * X = w * X := fun X ↦ by
        rw [hw, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      refine h1 ⟨⟨algebraMap ℂ _ z - l, ContinuousLinearMap.mul ℂ 𝔸 ↑w⁻¹, ?_, ?_⟩, rfl⟩
      · refine ContinuousLinearMap.ext fun X ↦ ?_
        exact (hw' _).trans (w.mul_inv_cancel_left X)
      · refine ContinuousLinearMap.ext fun X ↦ ?_
        exact (congrArg ((↑w⁻¹ : 𝔸) * ·) (hw' X)).trans (w.inv_mul_cancel_left X)
    · rw [spectrum.mem_iff] at h2 ⊢
      rintro ⟨w, hw⟩
      have hw' : ∀ X : 𝔸, z • X - X * b = X * w := fun X ↦ by
        rw [hw, mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      refine h2 ⟨⟨algebraMap ℂ _ z - r, (ContinuousLinearMap.mul ℂ 𝔸).flip ↑w⁻¹, ?_, ?_⟩, rfl⟩
      · refine ContinuousLinearMap.ext fun X ↦ ?_
        exact (hw' _).trans (w.inv_mul_cancel_right X)
      · refine ContinuousLinearMap.ext fun X ↦ ?_
        exact (congrArg (· * (↑w⁻¹ : 𝔸)) (hw' X)).trans (w.mul_inv_cancel_right X)
  obtain ⟨w, hw⟩ := hu
  refine ⟨↑w⁻¹, fun Y ↦ ?_, fun X ↦ ?_⟩
  · have h1 := congrArg (· Y) w.mul_inv
    rw [hw] at h1
    exact h1
  · have h1 := congrArg (· X) w.inv_mul
    rw [hw] at h1
    exact h1
