/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EigenvalueMatching

/-!
# Matching the eigenvalues of a matrix with those of a Hermitian matrix

Let `M` and `S` be complex matrices of the same size, with `S` Hermitian, and let `R` be a relation
on `ℝ`. `SpectralMatching M S R` says that for every enumeration `e` of the eigenvalues of `S` with
multiplicity there is an enumeration `E` of the roots of the characteristic polynomial of `M` with
`R (E i) (e i)` for all `i`. Only the characteristic polynomial of `M` enters. If it is that of a
Hermitian matrix `A`, a comparison of the ordered eigenvalues of `A` and `S` gives a matching; for
`R x y = (|x - y| ≤ δ)` a bound `|I| ε ≤ δ` with `‖(A - S) i j‖ ≤ ε` suffices.

## Main definitions

* `LGT.SpectralMatching`, and `LGT.MatchesSpectrum M S δ` for the relation `|x - y| ≤ δ`.

## Main results

* `LGT.SpectralMatching.of_eigenvalues`: a matching from the ordered eigenvalues.
* `LGT.SpectralMatching.label`: enumerations by another finite index type.
* `LGT.MatchesSpectrum.of_close`: a matching from a bound of the entries.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

variable {I : Type*} [Fintype I] [DecidableEq I] {M A S : Matrix I I ℂ} {δ ε : ℝ}

/-- The matrix `S` is Hermitian, and for every enumeration `e` of its eigenvalues with multiplicity
the characteristic polynomial of `M` has an enumeration `E` of its roots, all real, with
`R (E i) (e i)` for every `i`. -/
structure SpectralMatching (M S : Matrix I I ℂ) (R : ℝ → ℝ → Prop) : Prop where
  /-- The comparison matrix is Hermitian. -/
  hermitian : S.IsHermitian
  /-- Every enumeration of the eigenvalues of `S` is matched by one of the roots of `M`. -/
  match_roots : ∀ {e : I → ℝ}, S.charpoly = ∏ i, (X - C (e i : ℂ)) →
    ∃ E : I → ℝ, M.charpoly = ∏ i, (X - C (E i : ℂ)) ∧ ∀ i, R (E i) (e i)

/-- If the characteristic polynomial of `M` is `∏_j (X - e j)`, the spectrum of `M` is the set of
the numbers `e j`. -/
theorem mem_spectrum_of_product_iff {J : Type*} [Fintype J] {e : J → ℝ}
    (h : M.charpoly = ∏ j, (X - C (e j : ℂ))) {z : ℂ} :
    z ∈ spectrum ℂ M ↔ ∃ i, z = (e i : ℂ) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, h, Polynomial.IsRoot, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero]

namespace SpectralMatching

variable {R : ℝ → ℝ → Prop}

/-- If `M` has the characteristic polynomial of the Hermitian matrix `A`, and the ordered
eigenvalues of `A` and `S` satisfy the relation `R` index by index, then the eigenvalues of `M`
match those of `S`. -/
theorem of_eigenvalues (hM : A.charpoly = M.charpoly) (hA : A.IsHermitian) (hS : S.IsHermitian)
    (h : ∀ i, R (hA.eigenvalues i) (hS.eigenvalues i)) : SpectralMatching M S R := by
  refine ⟨hS, fun {e} he ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues hS he
  refine ⟨fun i ↦ hA.eigenvalues (σ i), ?_, fun i ↦ by rw [← hσ i]; exact h _⟩
  rw [← hM, hA.charpoly_eq, ← Equiv.prod_comp σ]
  rfl

theorem mono {R' : ℝ → ℝ → Prop} (h : SpectralMatching M S R)
    (f : ∀ x y, R x y → R' x y) : SpectralMatching M S R' := by
  refine ⟨h.hermitian, fun {e} he ↦ ?_⟩
  obtain ⟨E, hE, hδ⟩ := h.match_roots he
  exact ⟨E, hE, fun i ↦ f _ _ (hδ i)⟩

/-- A matching also holds for enumerations of the eigenvalues of `S` by any finite type `J`. -/
theorem label (h : SpectralMatching M S R) {J : Type*} [Fintype J] {e : J → ℝ}
    (he : S.charpoly = ∏ j, (X - C (e j : ℂ))) :
    ∃ E : J → ℝ, M.charpoly = ∏ j, (X - C (E j : ℂ)) ∧ ∀ j, R (E j) (e j) := by
  classical
  have hcard : Fintype.card I = Fintype.card J := by
    simpa using congrArg Polynomial.natDegree (h.hermitian.charpoly_eq.symm.trans he)
  let f := Fintype.equivOfCardEq hcard
  obtain ⟨E, hE, hδ⟩ := h.match_roots (e := fun i ↦ e (f i))
    (he.trans (Equiv.prod_comp f (fun j ↦ X - C (e j : ℂ))).symm)
  refine ⟨fun j ↦ E (f.symm j), hE.trans (Equiv.prod_comp f.symm _).symm, fun j ↦ ?_⟩
  simpa using hδ (f.symm j)

/-- Every eigenvalue `z` of `S` has a partner: a real eigenvalue `E` of `M` with `R E z`. -/
theorem exact_near (h : SpectralMatching M S R) {z : ℂ} (hz : z ∈ spectrum ℂ S) :
    ∃ E : ℝ, (E : ℂ) ∈ spectrum ℂ M ∧ R E z.re := by
  obtain ⟨E, hE, hδ⟩ := h.match_roots h.hermitian.charpoly_eq
  obtain ⟨i, rfl⟩ := (mem_spectrum_of_product_iff h.hermitian.charpoly_eq).1 hz
  exact ⟨_, (mem_spectrum_of_product_iff hE).2 ⟨i, rfl⟩, hδ i⟩

/-- Every eigenvalue `z` of `M` has a partner: an eigenvalue `e` of `S` with `R z e`. -/
theorem model_near (h : SpectralMatching M S R) {z : ℂ} (hz : z ∈ spectrum ℂ M) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrum ℂ S ∧ R z.re e := by
  obtain ⟨E, hE, hδ⟩ := h.match_roots h.hermitian.charpoly_eq
  obtain ⟨i, rfl⟩ := (mem_spectrum_of_product_iff hE).1 hz
  exact ⟨_, (mem_spectrum_of_product_iff h.hermitian.charpoly_eq).2 ⟨i, rfl⟩, hδ i⟩

end SpectralMatching

/-- The eigenvalues of `M` and `S` can be enumerated, with multiplicity, such that they differ by at
most `δ`. -/
abbrev MatchesSpectrum (M S : Matrix I I ℂ) (δ : ℝ) :=
  SpectralMatching M S fun x y ↦ |x - y| ≤ δ

namespace MatchesSpectrum

/-- If `M` has the characteristic polynomial of a Hermitian matrix `A` with `‖(A - S) i j‖ ≤ ε` for
all entries, then the eigenvalues of `M` match those of `S` up to `δ ≥ |I| ε`. -/
theorem of_close (hM : A.charpoly = M.charpoly) (hA : A.IsHermitian) (hS : S.IsHermitian)
    (hε : 0 ≤ ε) (h : ∀ i j, ‖(A - S) i j‖ ≤ ε) (hd : Fintype.card I * ε ≤ δ) :
    MatchesSpectrum M S δ := by
  refine ⟨hS, fun {e} he ↦ ?_⟩
  obtain ⟨-, E, -, hE, hEA⟩ := exists_eigenbasis_near hA hS he (η := Fintype.card I * ε)
    (norm_toLp_mulVec_le (by positivity)
      (fun i ↦ (Finset.sum_le_sum fun j _ ↦ h i j).trans_eq (by simp))
      (fun j ↦ (Finset.sum_le_sum fun i _ ↦ h i j).trans_eq (by simp)))
  exact ⟨E, hM.symm.trans hEA, fun i ↦ (hE i).trans hd⟩

end MatchesSpectrum

end LGT

end
