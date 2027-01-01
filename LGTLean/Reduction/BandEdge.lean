/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.RelativeMatching
import LGTLean.Net.GramTrial

/-!
# Isolation of a band edge by a single linear observable

A form bound on the kernel of one functional keeps all but one
eigenvalue above a threshold. Relative spectral comparison transports
this isolation with algebraic multiplicity, without a continuous
choice of eigenvectors. This principle belongs in QICLean.
-/

open Matrix Submodule ManyBody Polynomial Finset

noncomputable section

namespace LGT

open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I] {S M : Matrix I I ℂ}
  {m r δ η b x : ℝ}

private theorem finrank_tail_le_one (hS : S.IsHermitian)
    (h : ∀ v : I → ℂ, ∑ i, v i = 0 → b * normSqSum v ≤ formRe S v)
    (i : Fin (Fintype.card I)) (hi : hS.eigenvalues₀ i < b) :
    Fintype.card I - i.val ≤ 1 := by
  let T := S.toEuclideanLin
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hS
  let W := span ℂ (hT.eigenvectorBasis finrank_euclideanSpace '' Set.Ici i)
  let f : W →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ∑ j, (x.val j)
      map_add' := fun x y ↦ by simp [sum_add_distrib]
      map_smul' := fun a x ↦ by simp [mul_sum] }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra hx'
    have hpos : 0 < ‖x.val‖ ^ 2 := by
      have : x.val ≠ 0 := fun h0 ↦ hx' (Subtype.ext h0)
      positivity
    have h1 := Feshbach.re_inner_apply_le_of_mem_span_Ici hT finrank_euclideanSpace i x.property
    have h2 : b * ‖x.val‖ ^ 2 ≤ RCLike.re ⟪x.val, T x.val⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        dotProduct_comm _ (star x.val.ofLp)]
      exact h x.val.ofLp hx
    exact (not_lt_of_ge (le_of_mul_le_mul_right (h2.trans h1) hpos)) hi
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_self] at h1
  exact (Feshbach.finrank_span_eigenvectorBasis_Ici hT finrank_euclideanSpace i).symm.le.trans h1

/-- Two eigenvalues below the mean-zero bound have the same index. -/
theorem eigenvalue_unique_below (hS : S.IsHermitian)
    (h : ∀ v : I → ℂ, ∑ i, v i = 0 → b * normSqSum v ≤ formRe S v)
    {i j : I} (hi : hS.eigenvalues i < b) (hj : hS.eigenvalues j < b) : i = j := by
  let σ := (Fintype.equivOfCardEq (α := Fin (Fintype.card I)) (β := I) (Fintype.card_fin _)).symm
  have hi' := finrank_tail_le_one hS h (σ i) hi
  have hj' := finrank_tail_le_one hS h (σ j) hj
  exact σ.injective (Fin.ext (by omega))

/-- An algebraically simple eigenvalue, with an explicit lower edge
for all the other spectral values. -/
structure IsSimpleBottom (M : Matrix I I ℂ) (x b : ℝ) : Prop where
  mem : (x : ℂ) ∈ spectrum ℂ M
  lt : x < b
  simple : M.charpoly.rootMultiplicity (x : ℂ) = 1
  gap : ∀ z ∈ spectrum ℂ M, z = x ∨ b ≤ z.re

theorem IsSimpleBottom.of_label {E : I → ℝ}
    (hE : M.charpoly = ∏ i, (X - C (E i : ℂ)))
    (h : ∀ i j, E i < b → E j < b → i = j)
    (hx : (x : ℂ) ∈ spectrum ℂ M) (hl : x < b) : IsSimpleBottom M x b := by
  obtain ⟨i, hi⟩ := (mem_spectrum_of_product_iff hE).mp hx
  have hi' := Complex.ofReal_injective hi
  refine ⟨hx, hl, ?_, fun z hz ↦ ?_⟩
  · let p := ∏ j ∈ univ.erase i, (X - C (E j : ℂ))
    have hp : ¬p.IsRoot (x : ℂ) := by
      simp only [p, Polynomial.IsRoot, eval_prod, prod_eq_zero_iff, mem_erase, mem_univ, and_true,
        eval_sub, eval_X, eval_C, sub_eq_zero]
      rintro ⟨j, hj, hxj⟩
      exact hj (h j i ((Complex.ofReal_injective hxj) ▸ hl) (hi' ▸ hl))
    have hc : M.charpoly = (X - C (E i : ℂ)) * p :=
      hE.trans (mul_prod_erase _ _ (mem_univ i)).symm
    have hne : (X - C (E i : ℂ)) * p ≠ 0 := hc ▸ M.charpoly_monic.ne_zero
    rw [hc, rootMultiplicity_mul hne, rootMultiplicity_eq_zero hp, hi, rootMultiplicity_X_sub_C,
      ite_eq_left rfl, Nat.add_zero]
  · obtain ⟨j, rfl⟩ := (mem_spectrum_of_product_iff hE).mp hz
    rcases le_or_gt b (E j) with hj | hj
    · exact .inr hj
    rw [h j i hj (hi' ▸ hl)]
    exact .inl hi.symm

/-- Match both absolute energies and their displacements from rest. -/
abbrev MatchesRelative (M S : Matrix I I ℂ) (m r δ η : ℝ) :=
  SpectralMatching M S (fun x y ↦ |x - y| ≤ δ ∧ |(x - m) - (y - r)| ≤ η * (y - r))

namespace MatchesRelative

theorem at_reference (h : MatchesRelative M S m r δ η) (hr : (r : ℂ) ∈ spectrum ℂ S) :
    (m : ℂ) ∈ spectrum ℂ M ∧ |m - r| ≤ δ := by
  obtain ⟨e, he, he', hrel⟩ := h.exact_near hr
  simp only [Complex.ofReal_re, sub_self, sub_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hrel
  subst e
  exact ⟨he, he'⟩

theorem lower (h : MatchesRelative M S m r δ η) (hη : η ≤ 1)
    (hS : ∀ z ∈ spectrum ℂ S, b ≤ z.re - r) {z : ℂ} (hz : z ∈ spectrum ℂ M) :
    (1 - η) * b ≤ z.re - m := by
  obtain ⟨y, hy, -, hrel⟩ := h.model_near hz
  have h1 := mul_le_mul_of_nonneg_left (hS _ hy) (sub_nonneg.mpr hη)
  rw [Complex.ofReal_re] at h1
  linarith [(abs_le.mp hrel).1]

theorem upper (h : MatchesRelative M S m r δ η) (hη : 0 ≤ η)
    (hS : ∃ y : ℝ, (y : ℂ) ∈ spectrum ℂ S ∧ y - r ≤ b) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrum ℂ M ∧ e - m ≤ (1 + η) * b := by
  obtain ⟨y, hy, hy'⟩ := hS
  obtain ⟨e, he, -, hrel⟩ := h.exact_near hy
  rw [Complex.ofReal_re] at hrel
  exact ⟨e, he, by linarith [(abs_le.mp hrel).2, mul_le_mul_of_nonneg_left hy' hη]⟩

/-- **A single low level with multiplicity one**, whenever a low trial
state exists below the transported codimension-one bound. -/
theorem simple (h : MatchesRelative M S m r δ η) (hη : η ≤ 1)
    (hS : ∀ v : I → ℂ, ∑ i, v i = 0 → (r + b) * normSqSum v ≤ formRe S v)
    (hx : (x : ℂ) ∈ spectrum ℂ M) (hl : x < m + (1 - η) * b) :
    IsSimpleBottom M x (m + (1 - η) * b) := by
  obtain ⟨E, hE, he⟩ := h.match_roots h.hermitian.charpoly_eq
  have hf (i) (hi : E i < m + (1 - η) * b) : h.hermitian.eigenvalues i < r + b := by
    by_contra! hi'
    have h1 := mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hη)
    have h2 : |E i - m - (h.hermitian.eigenvalues i - r)| ≤
        η * (h.hermitian.eigenvalues i - r) := (he i).2
    linarith [(abs_le.mp h2).1]
  exact IsSimpleBottom.of_label hE (fun i j hi hj ↦
    eigenvalue_unique_below h.hermitian hS (hf i hi) (hf j hj)) hx hl

end MatchesRelative

end LGT

end
