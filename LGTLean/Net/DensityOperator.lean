/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IrreducibleSubspaces
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# The density operator of a square-summable family of vectors

Let `ψ_y`, `y ∈ Y`, be vectors of a complex Hilbert space `𝓗` with `∑_y ‖ψ_y‖² < ∞`, for example the
slices `ψ_y(x) = Ω(x, y)` of a vector `Ω` of `ℓ²(X × Y)`. The density operator is
`ρ = ∑_y |ψ_y⟩⟨ψ_y|` (`LGT.densityOperator`). The sum converges in the norm, so `ρ` is compact.

* **The spectral theorem with a symmetry.** Let `𝒢` be a set of operators that contains the adjoints
  of its elements, and let `R` be a compact positive operator that commutes with `𝒢`. The orthogonal
  complement of the kernel of `R` is the closed orthogonal sum of irreducible invariant subspaces
  `W_i` of finite dimension, and `R` is a number `r_i > 0` on `W_i`
  (`LGT.exists_irreducible_spectral`).
* **The Schmidt decomposition exists.** If `u_i` is an orthonormal family of eigenvectors of `ρ`
  with the eigenvalues `p_i > 0`, and `ρ` vanishes on the vectors orthogonal to all of them, then
  `ψ_y = ∑_i √p_i v_i(y) u_i` with an orthonormal family `v_i` of `ℓ²(Y)`, and
  `∑_i p_i = ∑_y ‖ψ_y‖²` (`LGT.IsEigenfamily`). Such a family always exists
  (`LGT.exists_isEigenfamily`), and it can be adapted to a symmetry
  (`LGT.exists_isEigenfamily_irreducible`).

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace ComplexConjugate lp

noncomputable section

namespace LGT

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-! ### The spectral theorem with a symmetry -/

section Spectral

variable [CompleteSpace 𝓗] {𝒢 : Set (𝓗 →L[ℂ] 𝓗)}

/-- **The spectral theorem for a compact positive operator with a symmetry.** The eigenspaces are
split into irreducible invariant subspaces of the symmetry. -/
theorem exists_irreducible_spectral (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {R : 𝓗 →L[ℂ] 𝓗}
    (hc : IsCompactOperator R) (hR : R.IsPositive) (hcomm : ∀ g ∈ 𝒢, Commute g R) :
    ∃ (ι : Type) (W : ι → Submodule ℂ 𝓗) (r : ι → ℝ), (∀ i, 0 < r i) ∧
      (∀ i, FiniteDimensional ℂ (W i)) ∧ (∀ i, IsIrreducibleSubspace 𝒢 (W i)) ∧
      (∀ i j, i ≠ j → W i ⟂ W j) ∧ (∀ i, ∀ x ∈ W i, R x = (r i : ℂ) • x) ∧
      ∀ x, (∀ i, x ∈ (W i)ᗮ) → R x = 0 := by
  have hs : (R : 𝓗 →ₗ[ℂ] 𝓗).IsSymmetric := hR.isSymmetric
  let V (r : {r : ℝ // 0 < r}) : Submodule ℂ 𝓗 :=
    Module.End.eigenspace (R : 𝓗 →ₗ[ℂ] 𝓗) ((r : ℝ) : ℂ)
  have hVmem : ∀ r x, x ∈ V r ↔ R x = ((r : ℝ) : ℂ) • x := fun r x ↦ Module.End.mem_eigenspace_iff
  have hVfin : ∀ r, FiniteDimensional ℂ (V r) := fun r ↦
    R.finite_dimensional_eigenspace hc _ (Complex.ofReal_ne_zero.2 r.property.ne')
  have hVinv : ∀ r, IsInvariantSubspace 𝒢 (V r) := fun r g hg x hx ↦ by
    rw [hVmem] at hx ⊢
    have h1 : R (g x) = g (R x) := (congrArg (· x) (hcomm g hg).eq).symm
    rw [h1, hx, map_smul]
  choose n W hW hort hsup using fun r ↦ exists_irreducible_decomposition h𝒢 (V r) (hVinv r)
  have hle : ∀ r i, W r i ≤ V r := fun r i ↦ (le_iSup (W r) i).trans (hsup r).le
  have hVort : ∀ r r', r ≠ r' → V r ⟂ V r' := fun r r' h ↦
    hs.orthogonalFamily_eigenspaces.isOrtho fun h' ↦ h (Subtype.ext (Complex.ofReal_injective h'))
  refine ⟨Σ r, Fin (n r), fun i ↦ W i.1 i.2, fun i ↦ i.1, fun i ↦ i.1.property,
    fun i ↦ Submodule.finiteDimensional_of_le (hle _ _), fun i ↦ hW _ _, ?_,
    fun i x hx ↦ (hVmem _ _).1 (hle _ _ hx), fun x hx ↦ ?_⟩
  · rintro ⟨r, i⟩ ⟨r', j⟩ hij
    by_cases h : r = r'
    · subst h
      exact hort r i j fun h ↦ hij (by rw [h])
    · exact (hVort r r' h).mono (hle _ _) (hle _ _)
  · -- `R x` is orthogonal to every eigenspace
    have hxV : ∀ r, x ∈ (V r)ᗮ := fun r ↦ by
      rw [← hsup r, ← Submodule.iInf_orthogonal]
      exact (Submodule.mem_iInf _).2 fun i ↦ hx ⟨r, i⟩
    have h1 : R x ∈ (⨆ μ, Module.End.eigenspace (R : 𝓗 →ₗ[ℂ] 𝓗) μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      refine (Submodule.mem_iInf _).2 fun μ ↦ (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
      have hw' : R w = μ • w := Module.End.mem_eigenspace_iff.1 hw
      have h2 : ⟪w, R x⟫_ℂ = ⟪R w, x⟫_ℂ := (hs w x).symm
      rw [h2, hw', inner_smul_left]
      by_cases hw0 : w = 0
      · simp [hw0]
      have hμ := Module.End.hasEigenvalue_of_hasEigenvector ⟨hw, hw0⟩
      have hre : ((μ.re : ℝ) : ℂ) = μ :=
        Complex.conj_eq_iff_re.1 (hs.conj_eigenvalue_eq_self hμ)
      have hnn : 0 ≤ μ.re := by
        have h3 := hR.re_inner_nonneg_right w
        rw [hw', inner_smul_right, inner_self_eq_norm_sq_to_K, ← hre] at h3
        have h4 : (0 : ℝ) ≤ μ.re * ‖w‖ ^ 2 := by
          have h5 : ((μ.re : ℝ) : ℂ) * ((‖w‖ : ℝ) : ℂ) ^ 2 = ((μ.re * ‖w‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; rfl
          have h6 := congrArg Complex.re h5
          rw [Complex.ofReal_re] at h6
          exact h3.trans_eq h6
        exact nonneg_of_mul_nonneg_left h4 (by positivity)
      rcases hnn.eq_or_lt with h0 | h0
      · rw [← hre, ← h0]; simp
      · rw [(Submodule.mem_orthogonal _ _).1 (hxV ⟨μ.re, h0⟩) w ((hVmem _ _).2 (by
          rw [hw', hre])), mul_zero]
    rw [R.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at h1
    exact (Submodule.mem_bot ℂ).1 h1

end Spectral

/-! ### The density operator -/

section Density

variable {Y : Type*} {ψ : Y → 𝓗}

/-- **The density operator** `∑_y |ψ_y⟩⟨ψ_y|` of a family of vectors. -/
def densityOperator (ψ : Y → 𝓗) : 𝓗 →L[ℂ] 𝓗 := ∑' y, InnerProductSpace.rankOne ℂ (ψ y) (ψ y)

variable [CompleteSpace 𝓗]

theorem hasSum_densityOperator (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) :
    HasSum (fun y ↦ InnerProductSpace.rankOne ℂ (ψ y) (ψ y)) (densityOperator ψ) := by
  refine (Summable.of_norm ?_).hasSum
  simpa [sq] using hψ

theorem hasSum_densityOperator_inner (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (x x' : 𝓗) :
    HasSum (fun y ↦ ⟪x, ψ y⟫_ℂ * ⟪ψ y, x'⟫_ℂ) ⟪x, densityOperator ψ x'⟫_ℂ := by
  have h1 := ((hasSum_densityOperator hψ).mapL (ContinuousLinearMap.apply ℂ 𝓗 x')).mapL
    (innerSL ℂ x)
  refine h1.congr_fun fun y ↦ ?_
  simp [mul_comm]

/-- The expectation value of the density operator. -/
theorem hasSum_sq_norm_inner (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (x : 𝓗) :
    HasSum (fun y ↦ ‖⟪x, ψ y⟫_ℂ‖ ^ 2) (⟪x, densityOperator ψ x⟫_ℂ).re := by
  refine (Complex.hasSum_re (hasSum_densityOperator_inner hψ x x)).congr_fun fun y ↦ ?_
  rw [← inner_conj_symm (ψ y) x, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem isPositive_densityOperator (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) :
    (densityOperator ψ).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 := hasSum_densityOperator_inner hψ x y
    have h2 := (hasSum_densityOperator_inner hψ y x).map (starRingEnd ℂ) Complex.continuous_conj
    change ⟪densityOperator ψ x, y⟫_ℂ = ⟪x, densityOperator ψ y⟫_ℂ
    rw [← inner_conj_symm]
    refine h2.unique (h1.congr_fun fun z ↦ ?_)
    simp [mul_comm]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    exact (hasSum_sq_norm_inner hψ x).nonneg fun _ ↦ sq_nonneg _

theorem isCompactOperator_densityOperator (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) :
    IsCompactOperator (densityOperator ψ) := by
  have hcl : IsClosed {A : 𝓗 →L[ℂ] 𝓗 | IsCompactOperator A} := isClosed_setOfPred_isCompactOperator
  refine hcl.mem_of_tendsto (hasSum_densityOperator hψ) (Filter.Eventually.of_forall fun s ↦ ?_)
  refine Finset.sum_induction _ (fun B : 𝓗 →L[ℂ] 𝓗 ↦ IsCompactOperator B)
    (fun _ _ h h' ↦ h.add h') isCompactOperator_zero fun y _ ↦ ?_
  exact (isCompactOperator_id.comp_clm (innerSL ℂ (ψ y))).clm_comp
    ((1 : ℂ →L[ℂ] ℂ).smulRight (ψ y))

/-- A vector on which the density operator vanishes is orthogonal to the vectors of the family. -/
theorem inner_eq_zero_of_densityOperator (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) {x : 𝓗}
    (hx : densityOperator ψ x = 0) (y : Y) : ⟪x, ψ y⟫_ℂ = 0 := by
  have h1 := hasSum_sq_norm_inner hψ x
  rw [hx, inner_zero_right, Complex.zero_re] at h1
  have h2 := (hasSum_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).1 h1
  simpa using congrFun h2 y

/-! ### The Schmidt decomposition -/

/-- **A family of eigenvectors of the density operator** that determines it: orthonormal, with
eigenvalues `p_i > 0`, and the density operator vanishes on the orthogonal complement. -/
structure IsEigenfamily {ι : Type*} (ψ : Y → 𝓗) (u : ι → 𝓗) (p : ι → ℝ) : Prop where
  /-- The family is orthonormal. -/
  orthonormal : Orthonormal ℂ u
  /-- The eigenvalues are positive. -/
  pos : ∀ i, 0 < p i
  /-- The vectors are eigenvectors. -/
  apply_eq : ∀ i, densityOperator ψ (u i) = (p i : ℂ) • u i
  /-- The operator vanishes on the orthogonal complement. -/
  apply_eq_zero : ∀ x, (∀ i, ⟪u i, x⟫_ℂ = 0) → densityOperator ψ x = 0

namespace IsEigenfamily

variable {ι : Type*} {u : ι → 𝓗} {p : ι → ℝ}

/-- The projection of a vector to the closed span of the eigenvectors, as a sum. -/
theorem exists_hasSum_smul (h : IsEigenfamily ψ u p) (x : 𝓗) :
    ∃ r, HasSum (fun i ↦ ⟪u i, x⟫_ℂ • u i) r ∧ ∀ i, ⟪u i, x - r⟫_ℂ = 0 := by
  classical
  have h1 : Summable fun i ↦ ⟪u i, x⟫_ℂ • u i := by
    have h2 := (h.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable
      fun i ↦ ⟪u i, x⟫_ℂ).2 (by simpa using h.orthonormal.inner_products_summable (x := x))
    simpa using h2
  obtain ⟨r, hr⟩ := h1
  refine ⟨r, hr, fun i ↦ ?_⟩
  have h4 := hr.mapL (innerSL ℂ (u i))
  have h5 : HasSum (fun j ↦ innerSL ℂ (u i) (⟪u j, x⟫_ℂ • u j)) ⟪u i, x⟫_ℂ := by
    refine (hasSum_ite_eq i ⟪u i, x⟫_ℂ).congr_fun fun j ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 h.orthonormal i j]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [inner_sub_right, sub_eq_zero]
  exact h5.unique h4

/-- The expansion of the vectors in the eigenvectors. -/
theorem hasSum_smul (h : IsEigenfamily ψ u p) (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (y : Y) :
    HasSum (fun i ↦ ⟪u i, ψ y⟫_ℂ • u i) (ψ y) := by
  obtain ⟨r, hr, h3⟩ := h.exists_hasSum_smul (ψ y)
  have h6 : ⟪ψ y - r, ψ y⟫_ℂ = 0 :=
    inner_eq_zero_of_densityOperator hψ (h.apply_eq_zero _ h3) y
  have h7 : ⟪ψ y - r, r⟫_ℂ = 0 := by
    refine (hr.mapL (innerSL ℂ (ψ y - r))).unique (hasSum_zero.congr_fun fun i ↦ ?_)
    rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm (ψ y - r) (u i),
      h3, map_zero, mul_zero]
  have h8 : ψ y - r = 0 :=
    inner_self_eq_zero (𝕜 := ℂ) |>.1 (by rw [inner_sub_right, h6, h7, sub_zero])
  exact (sub_eq_zero.1 h8).symm ▸ hr

theorem hasSum_sq (h : IsEigenfamily ψ u p) (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (i : ι) :
    HasSum (fun y ↦ ‖⟪u i, ψ y⟫_ℂ‖ ^ 2) (p i) := by
  have h1 := hasSum_sq_norm_inner hψ (u i)
  rw [h.apply_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, h.orthonormal.1] at h1
  simpa using h1

/-- **The eigenvalues sum to the trace.** -/
theorem hasSum_eigenvalues (h : IsEigenfamily ψ u p) {t : ℝ}
    (hψ : HasSum (fun y ↦ ‖ψ y‖ ^ 2) t) : HasSum p t := by
  have h1 : ∀ y, HasSum (fun i ↦ ‖⟪u i, ψ y⟫_ℂ‖ ^ 2) (‖ψ y‖ ^ 2) := fun y ↦ by
    have h2 := Complex.hasSum_re ((h.hasSum_smul hψ.summable y).mapL (innerSL ℂ (ψ y)))
    have h3 : (innerSL ℂ (ψ y) (ψ y)).re = ‖ψ y‖ ^ 2 := by
      rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h3] at h2
    refine h2.congr_fun fun i ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm (ψ y), Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have h4 : Summable fun q : Y × ι ↦ ‖⟪u q.2, ψ q.1⟫_ℂ‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).2 ⟨fun y ↦ (h1 y).summable,
      hψ.summable.congr fun y ↦ (h1 y).tsum_eq.symm⟩
  have h5 := h4.hasSum
  have h6 := h5.prod_fiberwise h1
  rw [← hψ.unique h6] at h5
  exact ((Equiv.prodComm ι Y).hasSum_iff.2 h5).prod_fiberwise fun i ↦ h.hasSum_sq hψ.summable i

/-- The partner vectors of the Schmidt decomposition, `v_i(y) = ⟨u_i, ψ_y⟩ / √p_i`. -/
def partner (h : IsEigenfamily ψ u p) (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (i : ι) : ℓ²(Y, ℂ) :=
  ((√(p i) : ℝ) : ℂ)⁻¹ • ⟨fun y ↦ ⟪u i, ψ y⟫_ℂ, memℓp_gen (by
    simpa using (h.hasSum_sq hψ i).summable)⟩

theorem partner_apply (h : IsEigenfamily ψ u p) (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (i : ι) (y : Y) :
    h.partner hψ i y = ((√(p i) : ℝ) : ℂ)⁻¹ * ⟪u i, ψ y⟫_ℂ := rfl

theorem sqrt_mul_partner_apply (h : IsEigenfamily ψ u p) (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (i : ι)
    (y : Y) : ((√(p i) : ℝ) : ℂ) * h.partner hψ i y = ⟪u i, ψ y⟫_ℂ := by
  rw [partner_apply, mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (h.pos i)).ne'

/-- **The partner vectors are orthonormal.** -/
theorem orthonormal_partner (h : IsEigenfamily ψ u p) (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) :
    Orthonormal ℂ (h.partner hψ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have h0 : ∀ k, ((√(p k) : ℝ) : ℂ) ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (h.pos k)).ne'
  have h1 := (hasSum_densityOperator_inner hψ (u j) (u i)).mul_left
    (((√(p i) : ℝ) : ℂ)⁻¹ * ((√(p j) : ℝ) : ℂ)⁻¹)
  rw [h.apply_eq, inner_smul_right, orthonormal_iff_ite.1 h.orthonormal j i] at h1
  have h2 := lp.hasSum_inner (𝕜 := ℂ) (h.partner hψ i) (h.partner hψ j)
  refine (h2.congr_fun fun y ↦ ?_).unique (h1.congr_fun fun y ↦ rfl) |>.trans ?_
  · rw [partner_apply, partner_apply, RCLike.inner_apply, map_mul, inner_conj_symm, map_inv₀,
      Complex.conj_ofReal]
    ring
  · by_cases hij : i = j
    · subst hij
      have h3 : ((p i : ℝ) : ℂ) = ((√(p i) : ℝ) : ℂ) * ((√(p i) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.pos i).le]
      have := h0 i
      simp only [ite_true, mul_one]
      rw [h3]
      field_simp
    · simp [hij, Ne.symm hij]

end IsEigenfamily

/-- **The Schmidt decomposition with a symmetry.** Let the density operator commute with the set `𝒢`
of operators, which contains the adjoints of its elements. There are pairwise orthogonal irreducible
invariant subspaces `W_i` of finite dimension and numbers `r_i > 0` such that orthonormal bases of
the `W_i` together are a family of eigenvectors with the eigenvalues `r_i`. The projection onto
`W_i` has the weight `r_i dim W_i`. -/
theorem exists_isEigenfamily_irreducible {𝒢 : Set (𝓗 →L[ℂ] 𝓗)} (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢)
    (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (hρ : ∀ g ∈ 𝒢, Commute g (densityOperator ψ)) :
    ∃ (ι : Type) (W : ι → Submodule ℂ 𝓗) (r : ι → ℝ) (_ : ∀ i, FiniteDimensional ℂ (W i)),
      (∀ i, 0 < r i) ∧ (∀ i, IsIrreducibleSubspace 𝒢 (W i)) ∧ (∀ i j, i ≠ j → W i ⟂ W j) ∧
      IsEigenfamily ψ (fun q : Σ i, Fin (Module.finrank ℂ (W i)) ↦
        (stdOrthonormalBasis ℂ (W q.1) q.2 : 𝓗)) (fun q ↦ r q.1) ∧
      ∀ i, HasSum (fun y ↦ ‖(W i).starProjection (ψ y)‖ ^ 2) (Module.finrank ℂ (W i) * r i) := by
  classical
  obtain ⟨ι, W, r, hr, hfin, hW, hort, hev, hker⟩ := exists_irreducible_spectral h𝒢
    (isCompactOperator_densityOperator hψ) (isPositive_densityOperator hψ) hρ
  let b (i : ι) := stdOrthonormalBasis ℂ (W i)
  have hu : IsEigenfamily ψ (fun q : Σ i, Fin (Module.finrank ℂ (W i)) ↦ (b q.1 q.2 : 𝓗))
      fun q ↦ r q.1 := by
    refine ⟨?_, fun q ↦ hr q.1, fun q ↦ hev _ _ (b q.1 q.2).property, fun x hx ↦
      hker x fun i ↦ (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_⟩
    · exact (OrthogonalFamily.of_pairwise fun i j h ↦ hort i j h).orthonormal_sigma_orthonormal
        fun i ↦ (b i).orthonormal
    · have h1 := congrArg Subtype.val ((b i).sum_repr ⟨w, hw⟩)
      rw [← show _ = w from h1, Submodule.coe_sum, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Submodule.coe_smul, inner_smul_left, hx ⟨i, j⟩, mul_zero]
  refine ⟨ι, W, r, hfin, hr, hW, hort, hu, fun i ↦ ?_⟩
  have h3 : HasSum (fun y ↦ ∑ j, ‖⟪(b i j : 𝓗), ψ y⟫_ℂ‖ ^ 2)
      (∑ _j : Fin (Module.finrank ℂ (W i)), r i) :=
    hasSum_sum fun j _ ↦ hu.hasSum_sq hψ ⟨i, j⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  refine h3.congr_fun fun y ↦ ?_
  have h2 := (b i).sum_sq_norm_inner_right ((W i).orthogonalProjectionOnto (ψ y))
  rw [Submodule.starProjection_apply, Submodule.norm_coe, ← h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- **The density operator of every square-summable family has a family of eigenvectors that
determines it.** -/
theorem exists_isEigenfamily (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) :
    ∃ (ι : Type) (u : ι → 𝓗) (p : ι → ℝ), IsEigenfamily ψ u p := by
  obtain ⟨ι, W, r, _, -, -, -, h, -⟩ := exists_isEigenfamily_irreducible (𝒢 := ∅)
    (fun _ h ↦ h.elim) hψ fun _ h ↦ h.elim
  exact ⟨_, _, _, h⟩

end Density

end LGT

end
