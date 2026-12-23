/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroupFourierNorm
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Matrix.MonomialMatrix

/-!
# Functions on a product of copies of a finite group, sorted by the energy at every site

Let `T ψ(x) = Σ_h c(h) ψ(h⁻¹ x)` be an operator on the functions on a finite group `G`, with a class
function `c`, `c(h⁻¹) = c(h)*` and `Σ_h c(h) = 0`, that is at least `γ > 0` on the functions of mean
zero (`ManyBody.IsGappedKernel`). This is an arbitrary Hermitian operator that commutes with the
left and the right translations, vanishes on the constants and is positive on the other irreducible
representations. Its spectral projections `P_l` commute with all translations
(`ManyBody.IsGappedKernel.exists_siteResolution`).

On the functions on `G^E`, for a finite set `E` of sites, the products `P_J = ⊗_e P_{J(e)}` split
every function into components, `F = Σ_J F_J`. The Fourier algebra norm is additive over the
components. The sum of the norms of the components with `J(a) ≠ 0` measures the dependence of `F` on
the group element at the site `a` (`ManyBody.SiteResolution.siteNorm`); it vanishes exactly when `F`
does not depend on it and obeys a Leibniz inequality.

The file mentions no gauge theory and belongs in QICLean; it is stated here while its interface is
unsettled, and moves there together with `LGTLean/Reduction/ProductGroundGap.lean`.

## Main definitions

* `ManyBody.IsGappedKernel` — the hypotheses on `c`.
* `ManyBody.SiteResolution` — a resolution of the identity into spectral projections of `T`.
* `ManyBody.siteHop` — the operator `T` at one site of `G^E`.
* `ManyBody.SiteResolution.comp` — the component `F_J`.
* `ManyBody.SiteResolution.siteNorm` — the norm of the part of `F` that depends on one site.

## Main results

* `ManyBody.IsGappedKernel.exists_siteResolution` — existence of the resolution.
* `ManyBody.SiteResolution.fourierNorm_eq_sum_comp` — additivity of the norm.
* `ManyBody.SiteResolution.siteHop_comp` — `T` at the site `e` acts on `F_J` by the energy of
  `J(e)`.
* `ManyBody.SiteResolution.siteNorm_mul_le` — the Leibniz inequality.
-/

open Finset Matrix

noncomputable section

namespace ManyBody

variable {G : Type*} [Group G] [Fintype G]

/-- **A bi-invariant Hermitian operator on the functions on a finite group with a gap `γ` above the
constants**, given by its kernel: `T ψ(x) = Σ_h c(h) ψ(h⁻¹ x)` with a class function `c`,
`c(h⁻¹) = c(h)*` and `Σ_h c(h) = 0`, and `⟨ψ, T ψ⟩ ≥ γ ‖ψ‖²` for `ψ` of mean zero. -/
structure IsGappedKernel (c : G → ℂ) (γ : ℝ) : Prop where
  pos : 0 < γ
  conj : ∀ g k, c (k * g * k⁻¹) = c g
  inv : ∀ g, c g⁻¹ = star (c g)
  sum_eq_zero : ∑ g, c g = 0
  gap : ∀ ψ : G → ℂ, ∑ x, ψ x = 0 →
    γ * ∑ x, ‖ψ x‖ ^ 2 ≤ (∑ x, star (ψ x) * ∑ h, c h * ψ (h⁻¹ * x)).re

/-- The matrix `c(x y⁻¹)` of the operator `T ψ(x) = Σ_h c(h) ψ(h⁻¹ x)`. -/
def convolutionMatrix (c : G → ℂ) : Matrix G G ℂ :=
  .of fun x y ↦ c (x * y⁻¹)

theorem convolutionMatrix_mulVec (c ψ : G → ℂ) (x : G) :
    (convolutionMatrix c *ᵥ ψ) x = ∑ h, c h * ψ (h⁻¹ * x) := by
  let e : G ≃ G :=
    { toFun := fun h ↦ h⁻¹ * x
      invFun := fun y ↦ x * y⁻¹
      left_inv := fun w ↦ by group
      right_inv := fun w ↦ by group }
  rw [mulVec, dotProduct, ← Equiv.sum_comp e]
  refine sum_congr rfl fun h _ ↦ ?_
  simp [convolutionMatrix, e]

/-- **A resolution of the identity on the functions on `G`** into orthogonal projections that
commute with the left and the right translations and diagonalize the operator `T` of the kernel
`c`, with energy `0` exactly on the constants and at least `γ` elsewhere. -/
structure SiteResolution (L : Type*) [Fintype L] [DecidableEq G] (c : G → ℂ) (γ : ℝ) where
  /-- The projections. -/
  proj : L → Matrix G G ℂ
  /-- The energies. -/
  energy : L → ℝ
  /-- The label of the constants. -/
  zero : L
  isHermitian : ∀ l, (proj l).IsHermitian
  mul_self : ∀ l, proj l * proj l = proj l
  mul_eq_zero : ∀ l l', l ≠ l' → proj l * proj l' = 0
  sum_proj : ∑ l, proj l = 1
  left_inv : ∀ l x y a, proj l (a * x) (a * y) = proj l x y
  right_inv : ∀ l x y b, proj l (x * b) (y * b) = proj l x y
  proj_zero : ∀ x y, proj zero x y = (Fintype.card G : ℂ)⁻¹
  energy_zero : energy zero = 0
  le_energy : ∀ l, l ≠ zero → γ ≤ energy l
  conv_mul : ∀ l, convolutionMatrix c * proj l = (energy l : ℂ) • proj l

section Existence

variable [DecidableEq G] {c : G → ℂ} {γ : ℝ}

/-- **The spectral projections of a gapped bi-invariant operator.** -/
theorem IsGappedKernel.exists_siteResolution (hc : IsGappedKernel c γ) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L), Nonempty (SiteResolution L c γ) := by
  classical
  set A := convolutionMatrix c with hA'
  have hA : A.IsHermitian := by
    ext x y
    rw [conjTranspose_apply, hA', convolutionMatrix, of_apply, of_apply, ← hc.inv,
      _root_.mul_inv_rev, inv_inv]
  have hfin : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  have := hfin.fintype
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f ↦ hfin.continuousOn f
  let ind : ℝ → ℝ → ℝ := fun l t ↦ if t = l then 1 else 0
  let P : spectrum ℝ A → Matrix G G ℂ := fun l ↦ cfc (ind l) A
  have hPm : ∀ l l' : spectrum ℝ A, P l * P l' = if l = l' then P l else 0 := fun l l' ↦ by
    simp only [P]
    rw [← cfc_mul (ind l) (ind l') A (hcont _) (hcont _)]
    split_ifs with h
    · subst h
      congr 1
      funext t
      simp [ind]
    · rw [← cfc_zero (R := ℝ) A]
      congr 1
      funext t
      have h' : (l : ℝ) ≠ l' := fun h1 ↦ h (Subtype.ext h1)
      by_cases h1 : t = l <;> simp [ind, h1, h']
  have hPh : ∀ l, (P l).IsHermitian := fun l ↦ cfc_predicate (ind l) A
  have hPs : ∑ l, P l = 1 := by
    simp only [P]
    rw [← cfc_sum (fun l : spectrum ℝ A ↦ ind l) A univ fun _ _ ↦ hcont _, ← cfc_one ℝ A]
    refine cfc_congr fun t ht ↦ ?_
    simp only [Finset.sum_apply, ind, Pi.one_apply]
    rw [sum_eq_single ⟨t, ht⟩ (fun l _ hl ↦ ite_eq_right fun h ↦ hl (Subtype.ext h.symm))
      fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
  have hAP : ∀ l, A * P l = ((l : ℝ) : ℂ) • P l := fun l ↦ by
    simp only [P]
    have h1 : A * cfc (ind l) A = cfc (fun t ↦ t * ind l t) A := by
      rw [cfc_mul (fun t ↦ t) (ind l) A (hcont _) (hcont _), cfc_id' ℝ A]
    rw [h1, show (fun t ↦ t * ind l t) = fun t ↦ (l : ℝ) * ind l t by
      funext t; by_cases h : t = l <;> simp [ind, h], cfc_const_mul _ _ _ (hcont _)]
    ext x y
    simp
  have hinv : ∀ (τ : Equiv.Perm G), (∀ x y, A (τ x) (τ y) = A x y) → ∀ l x y,
      P l (τ x) (τ y) = P l x y := fun τ hτ l x y ↦ by
    have h1 : Commute (P l) (τ.permMatrix ℂ) :=
      (commute_permMatrix_of_entry_invariant A τ hτ).cfc_real _
    have h2 := congrFun (congrFun h1.eq x) (τ y)
    rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at h2
    simpa using h2.symm
  -- constants
  have hsumA : ∀ y, ∑ x, A x y = 0 := fun y ↦ by
    rw [← hc.sum_eq_zero, ← Equiv.sum_comp (Equiv.mulRight y⁻¹) c]
    rfl
  let Q : Matrix G G ℂ := .of fun _ _ ↦ (Fintype.card G : ℂ)⁻¹
  have hQh : Q.IsHermitian := by ext x y; simp [Q]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQA : Q * A = 0 := by
    ext x y
    simp only [Q, Matrix.mul_apply, of_apply, ← mul_sum, hsumA, mul_zero, Matrix.zero_apply]
  have hAQ : A * Q = 0 := by
    have h1 := congrArg conjTranspose hQA
    rwa [conjTranspose_mul, hA.eq, hQh.eq, conjTranspose_zero] at h1
  -- vectors orthogonal to the constants
  have hgap : ∀ (ψ : G → ℂ) (l : ℝ), ∑ x, ψ x = 0 → ψ ≠ 0 → A *ᵥ ψ = (l : ℂ) • ψ → γ ≤ l := by
    intro ψ l hψ hψ0 hl
    have h1 := hc.gap ψ hψ
    simp_rw [← convolutionMatrix_mulVec, ← hA', hl, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ x, star (ψ x) * ((l : ℂ) * ψ x) = ((l * ∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.conj_mul' (ψ x), Complex.star_def]
      ring
    rw [h2, Complex.ofReal_re] at h1
    refine le_of_mul_le_mul_right h1 ?_
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hψ0
    exact sum_pos' (fun _ _ ↦ by positivity) ⟨x, mem_univ x, by
      have := norm_pos_iff.mpr hx; positivity⟩
  have h0mem : (0 : ℝ) ∈ spectrum ℝ A := by
    rw [spectrum.zero_mem_iff]
    intro hu
    have h1 : Q = 0 := by
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at hAQ
      exact (Units.mul_right_eq_zero u).mp hAQ
    have h2 := congrFun (congrFun h1 1) 1
    simp [Q] at h2
  have hsumzero : ∀ (ψ : G → ℂ) (l : ℝ), l ≠ 0 → A *ᵥ ψ = (l : ℂ) • ψ → ∑ x, ψ x = 0 := by
    intro ψ l hl h
    have h1 : ∑ x, (A *ᵥ ψ) x = 0 := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      simp_rw [← sum_mul, hsumA, zero_mul, sum_const_zero]
    simp only [h, Pi.smul_apply, smul_eq_mul, ← mul_sum] at h1
    exact (_root_.mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hl)
  let o : spectrum ℝ A := ⟨0, h0mem⟩
  have hPo : P o = Q := by
    have h1 : Q * P o = P o := by
      ext x y
      let ψ : G → ℂ := fun x ↦ P o x y - (Q * P o) x y
      have hψs : ∑ x, ψ x = 0 := by
        simp only [ψ, sum_sub_distrib, Q, Matrix.mul_apply, of_apply, ← mul_sum, sum_const,
          card_univ, nsmul_eq_mul]
        rw [inv_mul_cancel_left₀ hcard, sub_self]
      have hψA : A *ᵥ ψ = ((0 : ℝ) : ℂ) • ψ := by
        have h2 : A * (P o - Q * P o) = 0 := by
          rw [mul_sub, hAP, ← mul_assoc, hAQ, zero_mul, sub_zero]
          simp [o]
        funext z
        have h3 := congrFun (congrFun h2 z) y
        simpa [Matrix.mul_apply, mulVec, dotProduct, ψ] using h3
      by_contra hne
      exact absurd (hgap ψ 0 hψs (fun h ↦ hne (sub_eq_zero.mp (congrFun h x)).symm) hψA)
        (not_le.mpr hc.pos)
    have h2 : ∀ l, l ≠ o → P l * Q = 0 := fun l hl ↦ by
      have h3 : P l * A = ((l : ℝ) : ℂ) • P l := by
        have h4 := congrArg conjTranspose (hAP l)
        rw [conjTranspose_mul, hA.eq, (hPh l).eq, conjTranspose_smul, (hPh l).eq] at h4
        simpa using h4
      have h5 : ((l : ℝ) : ℂ) • (P l * Q) = 0 := by
        rw [← smul_mul_assoc, ← h3, mul_assoc, hAQ, mul_zero]
      refine (smul_eq_zero.mp h5).resolve_left ?_
      exact_mod_cast fun h ↦ hl (Subtype.ext h)
    have h3 : P o * Q = Q := by
      have h4 : (∑ l, P l) * Q = P o * Q := by
        rw [sum_mul, sum_eq_single o (fun l _ hl ↦ h2 l hl) fun h ↦ (h (mem_univ _)).elim]
      rw [← h4, hPs, one_mul]
    have h4 := congrArg conjTranspose h3
    rw [conjTranspose_mul, hQh.eq, (hPh o).eq, h1] at h4
    exact h4
  refine ⟨spectrum ℝ A, inferInstance, Classical.decEq _, ⟨{
    proj := P
    energy := fun l ↦ l
    zero := o
    isHermitian := hPh
    mul_self := fun l ↦ by rw [hPm, ite_eq_left rfl]
    mul_eq_zero := fun l l' h ↦ by rw [hPm, ite_eq_right h]
    sum_proj := hPs
    left_inv := fun l x y a ↦ hinv (Equiv.mulLeft a) (fun x y ↦ by
      simp only [hA', convolutionMatrix, of_apply, Equiv.coe_mulLeft]
      rw [← hc.conj (x * y⁻¹) a]
      congr 1
      group) l x y
    right_inv := fun l x y b ↦ hinv (Equiv.mulRight b) (fun x y ↦ by
      simp only [hA', convolutionMatrix, of_apply, Equiv.coe_mulRight]
      congr 1
      group) l x y
    proj_zero := fun x y ↦ by rw [hPo]; rfl
    energy_zero := rfl
    le_energy := fun l hl ↦ ?_
    conv_mul := hAP }⟩⟩
  have hl0 : (l : ℝ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
  obtain ⟨i, hi⟩ : (l : ℝ) ∈ Set.range hA.eigenvalues := by
    rw [← hA.spectrum_real_eq_range_eigenvalues]; exact l.property
  have h1 := hA.mulVec_eigenvectorBasis i
  rw [hi] at h1
  have h2 : A *ᵥ ⇑(hA.eigenvectorBasis i) = ((l : ℝ) : ℂ) • ⇑(hA.eigenvectorBasis i) := by
    rw [h1]
    funext x
    simp
  refine hgap _ l (hsumzero _ l hl0 h2) (fun h ↦ ?_) h2
  have h3 := (hA.eigenvectorBasis.orthonormal.ne_zero i)
  exact h3 (by ext x; exact congrFun h x)

end Existence

/-! ### Functions on a product of copies of the group -/

section Product

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- The operator `F ↦ Σ_h c(h) F(h_e⁻¹ x)` on the functions on `G^E`, with `h_e` the configuration
that is `h` at the site `e` and `1` elsewhere. -/
def siteHop (c : G → ℂ) (e : E) (F : (E → G) → ℂ) (x : E → G) : ℂ :=
  ∑ h, c h * F (Pi.mulSingle e h⁻¹ * x)

namespace SiteResolution

variable {L : Type*} [Fintype L] [DecidableEq G] {c : G → ℂ} {γ : ℝ}
  (R : SiteResolution L c γ)

/-- The product `P_J = ⊗_e P_{J(e)}` of the projections at the sites. -/
def prodProj (J : E → L) : Matrix (E → G) (E → G) ℂ :=
  piKronecker fun e ↦ R.proj (J e)

/-- **The component `F_J = P_J F`** of a function on `G^E`. -/
def comp (J : E → L) : ((E → G) → ℂ) →ₗ[ℂ] ((E → G) → ℂ) :=
  (R.prodProj J).mulVecLin

theorem comp_apply (J : E → L) (F : (E → G) → ℂ) (x : E → G) :
    R.comp J F x = ∑ y, (∏ e, R.proj (J e) (x e) (y e)) * F y :=
  rfl

theorem prodProj_mul_self (J : E → L) : R.prodProj J * R.prodProj J = R.prodProj J := by
  rw [prodProj, piKronecker_mul]
  simp only [R.mul_self]

theorem prodProj_mul_of_ne {J J' : E → L} (h : J ≠ J') : R.prodProj J * R.prodProj J' = 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp h
  rw [prodProj, prodProj, piKronecker_mul]
  ext x y
  rw [piKronecker_apply]
  exact prod_eq_zero (mem_univ e) (by rw [R.mul_eq_zero _ _ he]; rfl)

theorem sum_prodProj : ∑ J : E → L, R.prodProj J = 1 := by
  ext x y
  simp only [Matrix.sum_apply, prodProj, piKronecker_apply]
  rw [← Fintype.prod_sum fun e l ↦ R.proj l (x e) (y e)]
  have h : ∀ e, ∑ l, R.proj l (x e) (y e) = if x e = y e then 1 else 0 := fun e ↦ by
    rw [← Matrix.sum_apply, R.sum_proj, Matrix.one_apply]
  simp_rw [h]
  rw [Matrix.one_apply]
  split_ifs with hxy
  · simp [hxy]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hxy
    exact prod_eq_zero (mem_univ e) (ite_eq_right he)

omit [DecidableEq E] in
theorem isHermitian_prodProj (J : E → L) : (R.prodProj J).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, prodProj, piKronecker_apply, star_prod]
  exact prod_congr rfl fun e _ ↦ (R.isHermitian (J e)).apply _ _

omit [DecidableEq E] in
theorem prodProj_mul_left (J : E → L) (x y a : E → G) :
    R.prodProj J (a * x) (a * y) = R.prodProj J x y := by
  simp only [prodProj, piKronecker_apply, Pi.mul_apply, R.left_inv]

omit [DecidableEq E] in
theorem prodProj_mul_right (J : E → L) (x y b : E → G) :
    R.prodProj J (x * b) (y * b) = R.prodProj J x y := by
  simp only [prodProj, piKronecker_apply, Pi.mul_apply, R.right_inv]

theorem comp_comp_self (J : E → L) (F : (E → G) → ℂ) : R.comp J (R.comp J F) = R.comp J F := by
  simp only [comp, mulVecLin_apply, mulVec_mulVec, prodProj_mul_self]

theorem comp_comp_of_ne {J J' : E → L} (h : J ≠ J') (F : (E → G) → ℂ) :
    R.comp J (R.comp J' F) = 0 := by
  simp only [comp, mulVecLin_apply, mulVec_mulVec, R.prodProj_mul_of_ne h, zero_mulVec]

/-- A function is the sum of its components. -/
theorem sum_comp (F : (E → G) → ℂ) : ∑ J : E → L, R.comp J F = F := by
  simp only [comp, mulVecLin_apply]
  rw [← sum_mulVec, sum_prodProj, one_mulVec]

/-- **The Fourier algebra norm is additive over the components.** -/
theorem fourierNorm_eq_sum_comp (F : (E → G) → ℂ) :
    fourierNorm F = ∑ J : E → L, fourierNorm (R.comp J F) :=
  fourierNorm_eq_sum R.isHermitian_prodProj R.prodProj_mul_self R.sum_prodProj
    R.prodProj_mul_left R.prodProj_mul_right F

/-- The components commute with left translations. -/
theorem comp_mul_left (J : E → L) (F : (E → G) → ℂ) (a : E → G) :
    R.comp J (fun x ↦ F (a * x)) = fun x ↦ R.comp J F (a * x) := by
  funext x
  change ∑ y, R.prodProj J x y * F (a * y) = ∑ y, R.prodProj J (a * x) y * F y
  rw [← Equiv.sum_comp (Equiv.mulLeft a) fun y ↦ R.prodProj J (a * x) y * F y]
  simp only [Equiv.coe_mulLeft, prodProj_mul_left]

/-- The components commute with right translations. -/
theorem comp_mul_right (J : E → L) (F : (E → G) → ℂ) (b : E → G) :
    R.comp J (fun x ↦ F (x * b)) = fun x ↦ R.comp J F (x * b) := by
  funext x
  change ∑ y, R.prodProj J x y * F (y * b) = ∑ y, R.prodProj J (x * b) y * F y
  rw [← Equiv.sum_comp (Equiv.mulRight b) fun y ↦ R.prodProj J (x * b) y * F y]
  simp only [Equiv.coe_mulRight, prodProj_mul_right]

theorem comp_siteHop (J : E → L) (e : E) (F : (E → G) → ℂ) :
    R.comp J (siteHop c e F) = siteHop c e (R.comp J F) := by
  have h : siteHop c e F = ∑ h, c h • fun x ↦ F (Pi.mulSingle e h⁻¹ * x) := by
    funext x
    simp [siteHop]
  rw [h, map_sum]
  simp_rw [map_smul, comp_mul_left]
  funext x
  simp [siteHop]

/-- **The operator at the site `e` acts on the component `F_J` by the energy of `J(e)`.** -/
theorem siteHop_comp (J : E → L) (e : E) (F : (E → G) → ℂ) :
    siteHop c e (R.comp J F) = (R.energy (J e) : ℂ) • R.comp J F := by
  funext x
  rw [siteHop, Pi.smul_apply, smul_eq_mul, comp_apply, mul_sum]
  simp_rw [comp_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have h1 : ∀ h : G, ∏ e', R.proj (J e') (((Pi.mulSingle e h⁻¹ : E → G) * x) e') (y e') =
      R.proj (J e) (h⁻¹ * x e) (y e) * ∏ e' ∈ univ.erase e, R.proj (J e') (x e') (y e') :=
    fun h ↦ by
      rw [← mul_prod_erase univ _ (mem_univ e)]
      congr 1
      · simp
      · refine prod_congr rfl fun e' he' ↦ ?_
        simp [Pi.mulSingle_eq_of_ne (ne_of_mem_erase he')]
  have h2 : ∑ h, c h * R.proj (J e) (h⁻¹ * x e) (y e) =
      R.energy (J e) * R.proj (J e) (x e) (y e) := by
    rw [← convolutionMatrix_mulVec c fun z ↦ R.proj (J e) z (y e)]
    exact congrFun (congrFun (R.conv_mul (J e)) (x e)) (y e)
  simp_rw [h1]
  rw [← mul_prod_erase univ (fun e' ↦ R.proj (J e') (x e') (y e')) (mem_univ e)]
  calc _ = (∑ h, c h * R.proj (J e) (h⁻¹ * x e) (y e)) *
        ((∏ e' ∈ univ.erase e, R.proj (J e') (x e') (y e')) * F y) := by
        rw [sum_mul]
        exact sum_congr rfl fun h _ ↦ by ring
    _ = _ := by rw [h2]; ring

/-- A component depends only on the sites `e` with `J(e)` different from the label of the
constants. -/
theorem comp_congr {J : E → L} {F : (E → G) → ℂ} {x x' : E → G}
    (h : ∀ e, J e ≠ R.zero → x e = x' e) : R.comp J F x = R.comp J F x' := by
  rw [comp_apply, comp_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases he : J e = R.zero
  · rw [he, R.proj_zero, R.proj_zero]
  · rw [h e he]

/-- A component with `J(e)` the label of the constants does not depend on the site `e`. -/
theorem comp_mulSingle_mul {J : E → L} {e : E} (hJ : J e = R.zero) (F : (E → G) → ℂ) (h : G)
    (x : E → G) : R.comp J F (Pi.mulSingle e h * x) = R.comp J F x :=
  R.comp_congr fun e' he' ↦ by
    have he : e' ≠ e := fun h ↦ he' (h ▸ hJ)
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne he, one_mul]

/-- A function that does not depend on the site `e` has no component with `J(e)` different from
the label of the constants. -/
theorem comp_eq_zero (hγ : 0 < γ) (hc : ∑ h, c h = 0) {F : (E → G) → ℂ} {e : E}
    (hF : ∀ h x, F (Pi.mulSingle e h * x) = F x) {J : E → L} (hJ : J e ≠ R.zero) :
    R.comp J F = 0 := by
  have h1 : siteHop c e F = 0 := by
    funext x
    simp only [siteHop, hF, ← sum_mul, hc, zero_mul, Pi.zero_apply]
  have h2 := R.comp_siteHop J e F
  rw [h1, map_zero, siteHop_comp] at h2
  refine (smul_eq_zero.mp h2.symm).resolve_left ?_
  exact_mod_cast (hγ.trans_le (R.le_energy _ hJ)).ne'

/-- A function whose components vanish, except for the one of the constants, is constant. -/
theorem eq_of_comp_eq_zero {F : (E → G) → ℂ}
    (hF : ∀ J : E → L, J ≠ (fun _ ↦ R.zero) → R.comp J F = 0) (x : E → G) : F x = F 1 := by
  have h1 : R.comp (fun _ ↦ R.zero) F = F := by
    conv_rhs => rw [← R.sum_comp F]
    exact (sum_eq_single _ (fun J _ hJ ↦ hF J hJ) fun h ↦ (h (mem_univ _)).elim).symm
  rw [← h1, comp_apply, comp_apply]
  simp only [R.proj_zero]

/-! ### The dependence on one site -/

variable [DecidableEq L]

/-- **The norm of the dependence of `F` on the site `a`**: the sum of the norms of the components
`F_J` with `J(a)` different from the label of the constants. -/
def siteNorm (a : E) (F : (E → G) → ℂ) : ℝ :=
  ∑ J : E → L with J a ≠ R.zero, fourierNorm (R.comp J F)

theorem siteNorm_nonneg (a : E) (F : (E → G) → ℂ) : 0 ≤ R.siteNorm a F :=
  sum_nonneg fun _ _ ↦ fourierNorm_nonneg _

theorem siteNorm_le_fourierNorm (a : E) (F : (E → G) → ℂ) : R.siteNorm a F ≤ fourierNorm F := by
  rw [R.fourierNorm_eq_sum_comp F]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ fourierNorm_nonneg _

theorem siteNorm_smul (a : E) (z : ℂ) (F : (E → G) → ℂ) :
    R.siteNorm a (z • F) = ‖z‖ * R.siteNorm a F := by
  simp only [siteNorm, map_smul, fourierNorm_smul, mul_sum]

theorem siteNorm_sum_le {ι : Type*} (a : E) (s : Finset ι) (F : ι → (E → G) → ℂ) :
    R.siteNorm a (∑ i ∈ s, F i) ≤ ∑ i ∈ s, R.siteNorm a (F i) := by
  simp only [siteNorm, map_sum]
  rw [sum_comm]
  exact sum_le_sum fun J _ ↦ fourierNorm_sum_le _ _

theorem siteNorm_add_le (a : E) (F F' : (E → G) → ℂ) :
    R.siteNorm a (F + F') ≤ R.siteNorm a F + R.siteNorm a F' := by
  simp only [siteNorm, map_add, ← sum_add_distrib]
  exact sum_le_sum fun J _ ↦ fourierNorm_add_le _ _

theorem siteNorm_eq_zero (hγ : 0 < γ) (hc : ∑ h, c h = 0) {F : (E → G) → ℂ} {a : E}
    (hF : ∀ h x, F (Pi.mulSingle a h * x) = F x) : R.siteNorm a F = 0 :=
  sum_eq_zero fun J hJ ↦ by
    rw [R.comp_eq_zero hγ hc hF (mem_filter.mp hJ).2, fourierNorm_zero]

omit [DecidableEq L] in
theorem continuous_fourierNorm_comp (J : E → L) :
    Continuous fun F : (E → G) → ℂ ↦ fourierNorm (R.comp J F) :=
  continuous_fourierNorm.comp (LinearMap.continuous_of_finiteDimensional _)

theorem continuous_siteNorm (a : E) : Continuous (R.siteNorm a) :=
  continuous_finsetSum _ fun J _ ↦ R.continuous_fourierNorm_comp J

/-- The part of a function that depends on the site `a`. -/
def sitePart (a : E) (F : (E → G) → ℂ) : (E → G) → ℂ :=
  ∑ J : E → L with J a ≠ R.zero, R.comp J F

theorem fourierNorm_sitePart_le (a : E) (F : (E → G) → ℂ) :
    fourierNorm (R.sitePart a F) ≤ R.siteNorm a F :=
  fourierNorm_sum_le _ _

theorem sub_sitePart_mulSingle_mul (a : E) (F : (E → G) → ℂ) (h : G) (x : E → G) :
    (F - R.sitePart a F) (Pi.mulSingle a h * x) = (F - R.sitePart a F) x := by
  have h1 : F - R.sitePart a F = ∑ J : E → L with ¬ J a ≠ R.zero, R.comp J F := by
    rw [sub_eq_iff_eq_add', sitePart, sum_filter_add_sum_filter_not, R.sum_comp]
  rw [h1, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun J hJ ↦ R.comp_mulSingle_mul (not_not.mp (mem_filter.mp hJ).2) F h x

theorem fourierNorm_sub_sitePart_le (a : E) (F : (E → G) → ℂ) :
    fourierNorm (F - R.sitePart a F) ≤ fourierNorm F := by
  have h1 : F - R.sitePart a F = ∑ J : E → L with ¬ J a ≠ R.zero, R.comp J F := by
    rw [sub_eq_iff_eq_add', sitePart, sum_filter_add_sum_filter_not, R.sum_comp]
  rw [h1, R.fourierNorm_eq_sum_comp F]
  exact (fourierNorm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ fourierNorm_nonneg _)

/-- **The Leibniz inequality** for the dependence on one site. -/
theorem siteNorm_mul_le (hγ : 0 < γ) (hc : ∑ h, c h = 0) (a : E) (F F' : (E → G) → ℂ) :
    R.siteNorm a (F * F') ≤
      R.siteNorm a F * fourierNorm F' + fourierNorm F * R.siteNorm a F' := by
  set F₁ := R.sitePart a F
  set F₁' := R.sitePart a F'
  have h1 : F * F' = (F - F₁) * (F' - F₁') + (F₁ * F' + (F - F₁) * F₁') := by ring
  have h2 : R.siteNorm a ((F - F₁) * (F' - F₁')) = 0 :=
    R.siteNorm_eq_zero hγ hc fun h x ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, R.sub_sitePart_mulSingle_mul, R.sub_sitePart_mulSingle_mul]
  calc R.siteNorm a (F * F') ≤ fourierNorm (F₁ * F' + (F - F₁) * F₁') := by
        rw [h1]
        refine (R.siteNorm_add_le a _ _).trans ?_
        rw [h2, zero_add]
        exact R.siteNorm_le_fourierNorm a _
    _ ≤ _ := by
        refine (fourierNorm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (fourierNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (R.fourierNorm_sitePart_le a F) (fourierNorm_nonneg _))
        · exact (fourierNorm_mul_le _ _).trans (mul_le_mul (R.fourierNorm_sub_sitePart_le a F)
            (R.fourierNorm_sitePart_le a F') (fourierNorm_nonneg _) (fourierNorm_nonneg _))

end SiteResolution

end Product

end ManyBody

end
