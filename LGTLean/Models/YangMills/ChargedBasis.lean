/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhaseLinks
import LGTLean.Realization.UnitaryGap
import LGTLean.Realization.WeightGap

/-!
# A link basis of definite abelian flux

For a compact group of matrices that contains the phases `e^{i θ} 1`, with a gap of the electric
energy of a link, there is an orthonormal basis of eigenfunctions of `E²` of definite abelian flux
(`LGT.YangMills.exists_isLinkBasis_charged`), and in particular for `U(N)`
(`LGT.YangMills.exists_isLinkBasis_charged_unitary`).

*Proof.* Every representative function is a finite sum of functions of integer flux. Take an
eigenbasis of `A = Q + φ(E²)` with an injective function `φ` with values in `(0, 1/2]`. The
components of an eigenvector of `A` of the eigenvalue `α` with the flux `m` have
`φ(E²) = α - m ∈ (0, 1/2]`, so only one `m` occurs, and `E²` has one value.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- **The functions of abelian flux `m`** on a link. -/
def fluxSpace (Q : lieAlgebra D) (z : ℝ → G) (m : ℤ) : Submodule ℂ (Space D) where
  carrier := {f | leftGen D Q f = (m : ℂ) • f ∧
    ∀ θ : ℝ, leftHom D (z θ) f = Complex.exp ((θ * m : ℝ) * Complex.I) • f}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
    ⟨by rw [map_add, h1, h3, smul_add], fun θ ↦ by rw [map_add, h2, h4, smul_add]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun θ ↦ by rw [map_zero, smul_zero]⟩
  smul_mem' := fun r f ⟨h1, h2⟩ ↦
    ⟨by rw [map_smul, h1, smul_comm], fun θ ↦ by rw [map_smul, h2, smul_comm]⟩

variable {Q : lieAlgebra D} {z : ℝ → G}

theorem mul_mem_fluxSpace {m m' : ℤ} {f f' : Space D} (hf : f ∈ fluxSpace Q z m)
    (hf' : f' ∈ fluxSpace Q z m') : f * f' ∈ fluxSpace Q z (m + m') := by
  refine ⟨?_, fun θ ↦ ?_⟩
  · rw [leftGen_mul, hf.1, hf'.1]
    push_cast
    rw [mul_smul_comm, mul_smul_comm, mul_comm f' f, ← add_smul, add_comm]
  · have h1 : leftHom D (z θ) (f * f') = leftHom D (z θ) f * leftHom D (z θ) f' :=
      RepFunctions.ext fun u ↦ rfl
    rw [h1, hf.2, hf'.2, smul_mul_smul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

variable (hQ : Q.val = 1) (hz : ∀ θ, D (z θ) = Complex.exp ((θ : ℂ) * Complex.I) • 1)
  (hinj : Function.Injective D)

include hQ hz hinj in
/-- **Every representative function is a sum of functions of integer flux.** -/
theorem iSup_fluxSpace : ⨆ m, fluxSpace Q z m = ⊤ := by
  have h1 : ∀ θ, (z θ)⁻¹ = z (-θ) := fun θ ↦ inv_eq_of_mul_eq_one_right (hinj (by
    rw [map_mul, hz, hz, map_one, Matrix.smul_mul, one_mul, smul_smul, ← Complex.exp_add]
    push_cast
    rw [neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]))
  refine eq_top_iff.2 fun f h0 ↦ ?_
  clear h0
  induction f using RepFunctions.induction with
  | coeff i j =>
    refine Submodule.mem_iSup_of_mem (-1) ⟨?_, fun θ ↦ ?_⟩
    · rw [leftGen_apply, (isLeftGen_leftDer Q).coeff, hQ]
      simp [Matrix.one_apply]
    · rw [leftHom_apply, leftTranslate_coeff, h1, hz]
      simp [Matrix.one_apply, Matrix.smul_apply]
  | coeffInv i j =>
    refine Submodule.mem_iSup_of_mem 1 ⟨?_, fun θ ↦ ?_⟩
    · rw [leftGen_apply, (isLeftGen_leftDer Q).coeffInv, hQ]
      simp [Matrix.one_apply]
    · rw [leftHom_apply, leftTranslate_coeffInv, hz]
      simp [Matrix.one_apply, Matrix.smul_apply]
  | algebraMap r =>
    refine Submodule.mem_iSup_of_mem 0 ⟨?_, fun θ ↦ ?_⟩
    · rw [leftGen_algebraMap, Int.cast_zero, zero_smul]
    · have h2 : leftHom D (z θ) (algebraMap ℂ (Space D) r) = algebraMap ℂ (Space D) r :=
        RepFunctions.ext fun u ↦ rfl
      rw [h2]
      simp
  | add f f' hf hf' => exact Submodule.add_mem _ hf hf'
  | mul f f' hf hf' =>
    refine Submodule.iSup_induction _ (motive := fun f ↦ f * f' ∈ ⨆ m, fluxSpace Q z m) hf
      (fun m f hf ↦ ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
      fun f g hf hg ↦ by rw [add_mul]; exact Submodule.add_mem _ hf hg
    refine Submodule.iSup_induction _ (motive := fun f' ↦ f * f' ∈ ⨆ m, fluxSpace Q z m) hf'
      (fun m' f' hf' ↦ Submodule.mem_iSup_of_mem _ (mul_mem_fluxSpace hf hf'))
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      fun f g hf hg ↦ by rw [mul_add]; exact Submodule.add_mem _ hf hg

/-- The components of a function with different fluxes are independent. -/
theorem eq_zero_of_sum_fluxSpace {g : ℤ →₀ Space D} (hg : ∀ m, g m ∈ fluxSpace Q z m)
    (h : g.sum (fun _ f ↦ f) = 0) (m : ℤ) : g m = 0 := by
  by_contra hm
  have h1 := Module.End.eigenvectors_linearIndependent' (leftGen D Q)
    (fun i : g.support ↦ ((i.val : ℤ) : ℂ))
    (fun i j hij ↦ Subtype.ext (Int.cast_injective (α := ℂ) hij)) (fun i ↦ g i.val)
    fun i ↦ ⟨Module.End.mem_eigenspace_iff.2 (hg _).1, Finsupp.mem_support_iff.1 i.property⟩
  have h2 := Fintype.linearIndependent_iff.1 h1 (fun _ ↦ 1) (by
    simp only [one_smul]
    rw [Finset.sum_coe_sort g.support fun i ↦ g i]
    exact h) ⟨m, Finsupp.mem_support_iff.2 hm⟩
  exact one_ne_zero h2

/-! ### The basis -/

/-- An injective function with values in `(0, 1/2]`. -/
theorem half_inv_mem {t : ℝ} (ht : 0 ≤ t) : 0 < (2 + t)⁻¹ ∧ (2 + t)⁻¹ ≤ 1 / 2 :=
  ⟨by positivity, by rw [one_div]; exact inv_anti₀ two_pos (by linarith)⟩

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

include hQ hz hinj in
/-- **A link basis of definite abelian flux.** For a compact group of matrices that contains the
phases `e^{i θ} 1`, with a gap `c` of the electric energy of a link, there is an orthonormal basis
  of
eigenfunctions of `E²` that is charged. -/
theorem exists_isLinkBasis_charged (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (q : κ → ℝ),
      IsLinkBasis μ hD hU T b ev o c ∧ IsChargedBasis b Q z q := by
  classical
  obtain ⟨κ₁, b₁, ev₁, o₁, hb₁⟩ := exists_isLinkBasis μ hD hU hT hc
  have hev₁ : ∀ k, 0 ≤ ev₁ k := fun k ↦ by
    by_cases hk : k = o₁
    · rw [hk, hb₁.ev_vacuum]
    · exact hc.pos.le.trans (hb₁.le_ev k hk)
  set Φ := diagonalEnd b₁ fun k ↦ (((2 + ev₁ k)⁻¹ : ℝ) : ℂ) with hΦ
  have hQh : Q.val.IsHermitian := by rw [hQ]; exact isHermitian_one
  -- the flux commutes with the electric energy
  have hcomm : ∀ (X : lieAlgebra D) (f : Space D),
      leftGen D X (leftGen D Q f) = leftGen D Q (leftGen D X f) := fun X f ↦ by
    have h1 : ⁅X, Q⁆ = 0 := Subtype.ext (by
      change X.val * Q.val - Q.val * X.val = 0
      rw [hQ, mul_one, one_mul, sub_self])
    have h2 := leftGen_lie X Q
    rw [h1] at h2
    have h3 := LinearMap.congr_fun h2 f
    have h4 : leftGen D (0 : lieAlgebra D) = 0 := by rw [← leftGenₗ_apply, map_zero]
    rw [h4] at h3
    simp only [LinearMap.zero_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h3
    exact sub_eq_zero.1 h3
  have hCQ : Commute (casimir T) (leftGen D Q) := LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, casimir_apply, casimir_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hcomm, hcomm]
  -- functions of the electric energy preserve what commutes with it
  have hΦcomm : ∀ {A : Module.End ℂ (Space D)}, Commute (casimir T) A → ∀ f, Φ (A f) = A (Φ f) :=
    fun {A} hA f ↦ by
      refine LinearMap.congr_fun (f := Φ ∘ₗ A) (g := A ∘ₗ Φ) (b₁.ext fun k ↦ ?_) f
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ, diagonalEnd_basis, map_smul]
      refine b₁.repr.injective (Finsupp.ext fun l ↦ ?_)
      rw [repr_diagonalEnd, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hl : b₁.repr (A (b₁ k)) l = 0
      · rw [hl, mul_zero, mul_zero]
      · rw [ev_eq_of_commute hb₁.casimir_eq hA hl]
  -- the operator
  set A := leftGen D Q + Φ with hAdef
  have hΦs : ∀ f f', haarInner μ hD hU (Φ f) f' = haarInner μ hD hU f (Φ f') := fun f f' ↦ by
    rw [hb₁.haarInner_eq, hb₁.haarInner_eq]
    exact basisInner_diagonalEnd _ f f'
  have hAs : ∀ f f', haarInner μ hD hU (A f) f' = haarInner μ hD hU f (A f') := fun f f' ↦ by
    rw [hAdef, LinearMap.add_apply, LinearMap.add_apply, haarInner_add_left, haarInner_add_right,
      haarInner_leftGen μ hD hU hQh, hΦs]
  obtain ⟨κ, b, α, hb, hα⟩ := exists_haar_eigenbasis_of_symmetric μ hD hU hAs fun f ↦ by
    -- the functions of bounded electric energy
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k ∈ (b₁.repr f).support, ev₁ k ≤ R := by
      obtain ⟨R, hR⟩ := ((b₁.repr f).support.image ev₁).bddAbove
      exact ⟨R, fun k hk ↦ hR (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))⟩
    set W := Submodule.span ℂ (b₁ '' {k | ev₁ k ≤ R}) with hW
    have hWmem : ∀ f, f ∈ W ↔ ∀ k, b₁.repr f k ≠ 0 → ev₁ k ≤ R := fun f ↦ by
      rw [hW, Module.Basis.mem_span_image]
      exact ⟨fun h k hk ↦ h (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hk)),
        fun h k hk ↦ h k (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hk))⟩
    refine ⟨W, FiniteDimensional.span_of_finite ℂ ((hb₁.finite R).image _),
      (hWmem f).2 fun k hk ↦ hR k (Finsupp.mem_support_iff.2 hk), fun g hg ↦ ?_⟩
    rw [hAdef, LinearMap.add_apply]
    refine W.add_mem ?_ ((hWmem _).2 fun k hk ↦ ?_)
    · refine Submodule.span_induction (p := fun g _ ↦ leftGen D Q g ∈ W) ?_
        (by rw [map_zero]; exact W.zero_mem)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
        (fun r x _ hx ↦ by rw [map_smul]; exact W.smul_mem r hx) hg
      rintro _ ⟨k, hk, rfl⟩
      exact (hWmem _).2 fun l hl ↦ (ev_eq_of_commute hb₁.casimir_eq hCQ hl).trans_le hk
    · rw [hΦ, repr_diagonalEnd] at hk
      exact (hWmem g).1 hg k (right_ne_zero_of_mul hk)
  -- the eigenvectors have one flux and one electric energy
  have key : ∀ k, ∃ (m : ℤ) (t : ℝ), b k ∈ fluxSpace Q z m ∧
      casimir T (b k) = (t : ℂ) • b k := fun k ↦ by
    have h1 : b k ∈ ⨆ m, fluxSpace Q z m := by
      rw [iSup_fluxSpace hQ hz hinj]
      exact Submodule.mem_top
    obtain ⟨g, hg, hgs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
    have hΦg : ∀ m, Φ (g m) ∈ fluxSpace Q z m := fun m ↦
      ⟨by rw [← hΦcomm hCQ, (hg m).1, map_smul], fun θ ↦ by
        rw [← hΦcomm (commute_casimir_leftHom hT _), (hg m).2, map_smul]⟩
    -- the components are eigenvectors
    have h2 : ∀ m, Φ (g m) = ((α k - m : ℝ) : ℂ) • g m := fun m ↦ by
      set g' : ℤ →₀ Space D := g.mapRange (fun f ↦ A f - (α k : ℂ) • f) (by simp) with hg'
      have h3 : ∀ m, g' m = Φ (g m) - ((α k - m : ℝ) : ℂ) • g m := fun m ↦ by
        rw [hg', Finsupp.mapRange_apply, hAdef, LinearMap.add_apply, (hg m).1]
        push_cast
        module
      have h4 := eq_zero_of_sum_fluxSpace (Q := Q) (z := z) (g := g') (fun m ↦ by
        rw [h3]
        exact Submodule.sub_mem _ (hΦg m) (Submodule.smul_mem _ _ (hg m))) (by
        rw [hg', Finsupp.sum_mapRange_index (fun _ ↦ rfl), Finsupp.sum_sub]
        have h5 : g.sum (fun _ f ↦ A f) = A (b k) := by rw [← hgs, map_finsuppSum]
        have h6 : g.sum (fun _ f ↦ (α k : ℂ) • f) = (α k : ℂ) • b k := by
          rw [← hgs, Finsupp.smul_sum]
        rw [h5, h6, hα, sub_self]) m
      rw [h3] at h4
      exact sub_eq_zero.1 h4
    have h3 : ∀ m k₁, b₁.repr (g m) k₁ ≠ 0 → (2 + ev₁ k₁)⁻¹ = α k - m := fun m k₁ hk₁ ↦ by
      have h4 := congrArg (fun f ↦ b₁.repr f k₁) (h2 m)
      beta_reduce at h4
      rw [hΦ, repr_diagonalEnd, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
      exact_mod_cast mul_right_cancel₀ hk₁ h4
    have hex : ∀ m, g m ≠ 0 → ∃ k₁, b₁.repr (g m) k₁ ≠ 0 := fun m hm ↦ by
      by_contra! h4
      exact hm (b₁.repr.injective (Finsupp.ext fun k₁ ↦ by
        rw [h4, LinearEquiv.map_zero, Finsupp.zero_apply]))
    -- one flux
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, g m₀ ≠ 0 := by
      by_contra! h4
      refine b.ne_zero k ?_
      rw [← hgs, Finsupp.sum]
      exact Finset.sum_eq_zero fun m _ ↦ h4 m
    obtain ⟨k₀, hk₀⟩ := hex m₀ hm₀
    have huniq : ∀ m, m ≠ m₀ → g m = 0 := fun m hm ↦ by
      by_contra h4
      obtain ⟨k₁, hk₁⟩ := hex m h4
      obtain ⟨h5, h6⟩ := half_inv_mem (hev₁ k₁)
      obtain ⟨h7, h8⟩ := half_inv_mem (hev₁ k₀)
      rw [h3 m k₁ hk₁] at h5 h6
      rw [h3 m₀ k₀ hk₀] at h7 h8
      have h9 : (m : ℝ) - m₀ < 1 := by linarith
      have h10 : (m₀ : ℝ) - m < 1 := by linarith
      have h11 : m - m₀ < 1 := by exact_mod_cast h9
      have h12 : m₀ - m < 1 := by exact_mod_cast h10
      exact hm (by omega)
    have hgk : g m₀ = b k := by
      rw [← hgs, Finsupp.sum, Finset.sum_eq_single m₀ (fun m _ hm ↦ huniq m hm)
        fun h4 ↦ Finsupp.notMem_support_iff.1 h4]
    refine ⟨m₀, ev₁ k₀, hgk ▸ hg m₀, b₁.repr.injective (Finsupp.ext fun k₁ ↦ ?_)⟩
    have h4 : casimir T = diagonalEnd b₁ fun k ↦ (ev₁ k : ℂ) := b₁.ext fun k ↦ by
      rw [hb₁.casimir_eq, diagonalEnd_basis]
    rw [h4, repr_diagonalEnd, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← hgk]
    by_cases hk₁ : b₁.repr (g m₀) k₁ = 0
    · rw [hk₁, mul_zero, mul_zero]
    · have h5 := (h3 m₀ k₁ hk₁).trans (h3 m₀ k₀ hk₀).symm
      have h6 : ev₁ k₁ = ev₁ k₀ := by linarith [inv_injective h5]
      rw [h6]
  choose m ev hm hev using key
  -- the constant function
  have hev0 : ∀ k, ev k = 0 → ∃ r, b k = algebraMap ℂ (Space D) r := fun k h0 ↦
    (hc.le_of_apply_eq _ _ (hev k)).resolve_right fun h2 ↦ by
      rw [h0] at h2
      exact h2.not_gt hc.pos
  obtain ⟨o, ho⟩ : ∃ o, ev o = 0 := by
    obtain ⟨o, ho⟩ : ∃ o, b.repr (1 : Space D) o ≠ 0 := by
      by_contra! h4
      have h5 : (1 : Space D) = 0 :=
        b.repr.injective (Finsupp.ext fun k₁ ↦ by
        rw [h4, LinearEquiv.map_zero, Finsupp.zero_apply])
      have h6 := congrArg (fun f : Space D ↦ f.val 1) h5
      exact one_ne_zero h6
    have h4 : casimir T = diagonalEnd b fun k ↦ (ev k : ℂ) := b.ext fun k ↦ by
      rw [hev, diagonalEnd_basis]
    have h5 : casimir T (1 : Space D) = 0 := by
      have h6 := casimir_algebraMap (D := D) T (1 : ℂ)
      rwa [map_one] at h6
    have h6 := congrArg (fun f ↦ b.repr f o) h5
    beta_reduce at h6
    rw [h4, repr_diagonalEnd, LinearEquiv.map_zero, Finsupp.zero_apply] at h6
    exact ⟨o, by exact_mod_cast (mul_eq_zero.1 h6).resolve_right ho⟩
  obtain ⟨r₀, hr₀⟩ := hev0 o ho
  refine ⟨κ, b, ev, o, fun k ↦ m k, ⟨hb, hev, ⟨r₀, hr₀⟩, ho, fun k hk ↦ ?_,
    finite_setOf_casimir_le hD hU hT hev⟩, ⟨hQ, hz, fun k ↦ ?_, fun θ k ↦ (hm k).2 θ⟩⟩
  · refine (hc.le_of_apply_eq _ _ (hev k)).resolve_left ?_
    rintro ⟨r, hr⟩
    have hr₀0 : r₀ ≠ 0 := fun h ↦ b.ne_zero o (by rw [hr₀, h, map_zero])
    have h1 : b k = (r / r₀) • b o := by
      rw [hr, hr₀, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
        div_mul_cancel₀ _ hr₀0]
    have h2 := congrArg (fun f ↦ b.repr f k) h1
    beta_reduce at h2
    rw [LinearEquiv.map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_of_ne hk, smul_zero] at h2
    exact one_ne_zero h2
  · rw [(hm k).1]
    push_cast
    rfl

/-! ### The unitary group -/

/-- The phases as elements of the unitary group. -/
def unitaryPhase (n : Type*) [Fintype n] [DecidableEq n] (θ : ℝ) : unitaryGroup n ℂ :=
  ⟨Complex.exp ((θ : ℂ) * Complex.I) • 1, by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    simp⟩

/-- **A charged link basis for `U(N)`**, `N ≥ 1`, with the gap `N/2`. -/
theorem exists_isLinkBasis_charged_unitary [Nonempty n] [MeasurableSpace (unitaryGroup n ℂ)]
    [BorelSpace (unitaryGroup n ℂ)] (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T) :
    ∃ (Q : lieAlgebra (unitaryHom n)) (κ : Type) (b : Module.Basis κ ℂ (Space (unitaryHom n)))
      (ev : κ → ℝ) (o : κ) (q : κ → ℝ),
      IsLinkBasis μ continuous_unitaryHom unitaryHom_mem_unitaryGroup T b ev o
        ((Fintype.card n : ℝ) / 2) ∧ IsChargedBasis b Q (unitaryPhase n) q := by
  exact ⟨⟨1, mem_lieAlgebra_unitary 1⟩, exists_isLinkBasis_charged rfl (fun θ ↦ rfl)
    Subtype.val_injective μ
    continuous_unitaryHom unitaryHom_mem_unitaryGroup hT (hasLinkGap_unitary hT)⟩

end YangMills

end LGT
