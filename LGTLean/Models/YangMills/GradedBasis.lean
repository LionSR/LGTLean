/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.DynamicalMatter
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Net.Leakage.ExponentialWeight
import LGTLean.Realization.HeatKernel
import LGTLean.Realization.WeightGap

/-!
# Eigenfunctions of the electric energy with a second quantum number

Let `Q` be a symmetric operator on the states of a link that commutes with the electric energy `E²`,
and let every state be a sum of eigenvectors of `Q` with integer eigenvalues. Then there is an
orthonormal basis of common eigenfunctions of `E²` and `Q`
(`LGT.YangMills.exists_isLinkBasis_graded`).

*Proof.* Take an eigenbasis of `A = Q + φ(E²)` with an injective function `φ` with values in
`(0, 1/2]`. The components of an eigenvector of `A` of the eigenvalue `α` in the eigenspace `Q = m`
have `φ(E²) = α - m ∈ (0, 1/2]`, so only one `m` occurs, and `E²` has one value.

**The centre.** Let `z` be a central element of the group that is represented by a number `ζ`,
`|ζ| = 1`, `D(z) = ζ 1`. Then there is an orthonormal basis of eigenfunctions of `E²` on which `z`
acts by powers of `ζ` (`LGT.YangMills.exists_isLinkBasis_central`). For `SU(N)` and `ζ = e^{2πi/N}`
the exponent is the `N`-ality of the flux of the link.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-! ### Sums of eigenvectors -/

/-- If every vector is a sum of vectors of spaces `F j` on which `Q` acts by different numbers
`c j`, the eigenvectors of `Q` for `c j` are the vectors of `F j`. -/
theorem mem_of_apply_eq_smul {M J : Type*} [AddCommGroup M] [Module ℂ M] {F : J → Submodule ℂ M}
    {Q : Module.End ℂ M} {c : J → ℂ} (hc : Function.Injective c)
    (hF : ∀ j, ∀ f ∈ F j, Q f = c j • f)
    (hsup : ⨆ j, F j = ⊤) {j : J} {f : M} (hf : Q f = c j • f) : f ∈ F j := by
  classical
  obtain ⟨g, hg, hgs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (hsup ▸ Submodule.mem_top : f ∈ ⨆ j, F j)
  have h1 : f - g j ∈ Module.End.eigenspace Q (c j) := by
    rw [Module.End.mem_eigenspace_iff, map_sub, hf, hF j _ (hg j), smul_sub]
  have h2 : f - g j ∈ ⨆ μ, ⨆ _ : μ ≠ c j, Module.End.eigenspace Q μ := by
    have h3 : f - g j = ∑ i ∈ g.support.erase j, g i := by
      rw [← hgs, Finsupp.sum]
      by_cases hj : j ∈ g.support
      · rw [← Finset.add_sum_erase _ _ hj, add_sub_cancel_left]
      · rw [Finsupp.notMem_support_iff.1 hj, sub_zero, Finset.erase_eq_of_notMem hj]
    rw [h3]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    exact Submodule.mem_iSup_of_mem (c i) (Submodule.mem_iSup_of_mem
      (fun h4 ↦ (Finset.mem_erase.1 hi).1 (hc h4))
      (Module.End.mem_eigenspace_iff.2 (hF i _ (hg i))))
  have h4 := (Submodule.disjoint_def.1 ((Module.End.eigenspaces_iSupIndep Q) (c j))) _ h1 h2
  rw [sub_eq_zero.1 h4]
  exact hg j

/-- The components of a vector in different eigenspaces are independent. -/
theorem eq_zero_of_sum_eigenspace {M : Type*} [AddCommGroup M] [Module ℂ M] {Q : Module.End ℂ M}
    {g : ℤ →₀ M} (hg : ∀ m, g m ∈ Module.End.eigenspace Q ((m : ℤ) : ℂ))
    (h : g.sum (fun _ f ↦ f) = 0) (m : ℤ) : g m = 0 := by
  by_contra hm
  have h1 := Module.End.eigenvectors_linearIndependent' Q
    (fun i : g.support ↦ ((i.val : ℤ) : ℂ))
    (fun i j hij ↦ Subtype.ext (Int.cast_injective (α := ℂ) hij)) (fun i ↦ g i.val)
    fun i ↦ ⟨hg _, Finsupp.mem_support_iff.1 i.property⟩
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

/-- **A link basis with a second quantum number**: see the module docstring. -/
theorem exists_isLinkBasis_graded (μ : Measure G) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) {Q : Module.End ℂ (Space D)}
    (hQs : ∀ f f', haarInner μ hD hU (Q f) f' = haarInner μ hD hU f (Q f'))
    (hCQ : Commute (casimir T) Q) (hsup : ⨆ m : ℤ, Module.End.eigenspace Q (m : ℂ) = ⊤) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (q : κ → ℤ),
      IsLinkBasis μ hD hU T b ev o c ∧ ∀ k, Q (b k) = (q k : ℂ) • b k := by
  classical
  obtain ⟨κ₁, b₁, ev₁, o₁, hb₁⟩ : ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ)
      (o : κ), IsLinkBasis μ hD hU T b ev o c := by
    obtain ⟨κ, b, ev, o, h1, h2, h3, h4, h5⟩ := exists_vacuum_eigenbasis.{0} μ hD hU hc hT
    exact ⟨κ, b, ev, o, h1, h2, h4, h3, h5, finite_setOf_casimir_le hD hU hT h2⟩
  have hev₁ : ∀ k, 0 ≤ ev₁ k := fun k ↦ by
    by_cases hk : k = o₁
    · rw [hk, hb₁.ev_vacuum]
    · exact hc.pos.le.trans (hb₁.le_ev k hk)
  set Φ := diagonalEnd b₁ fun k ↦ (((2 + ev₁ k)⁻¹ : ℝ) : ℂ) with hΦ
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
  set A := Q + Φ with hAdef
  have hΦs : ∀ f f', haarInner μ hD hU (Φ f) f' = haarInner μ hD hU f (Φ f') := fun f f' ↦ by
    rw [hb₁.haarInner_eq, hb₁.haarInner_eq]
    exact basisInner_diagonalEnd _ f f'
  have hAs : ∀ f f', haarInner μ hD hU (A f) f' = haarInner μ hD hU f (A f') := fun f f' ↦ by
    rw [hAdef, LinearMap.add_apply, LinearMap.add_apply, haarInner_add_left, haarInner_add_right,
      hQs, hΦs]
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
    · refine Submodule.span_induction (p := fun g _ ↦ Q g ∈ W) ?_
        (by rw [map_zero]; exact W.zero_mem)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
        (fun r x _ hx ↦ by rw [map_smul]; exact W.smul_mem r hx) hg
      rintro _ ⟨k, hk, rfl⟩
      exact (hWmem _).2 fun l hl ↦ (ev_eq_of_commute hb₁.casimir_eq hCQ hl).trans_le hk
    · rw [hΦ, repr_diagonalEnd] at hk
      exact (hWmem g).1 hg k (right_ne_zero_of_mul hk)
  -- the eigenvectors have one flux and one electric energy
  have key : ∀ k, ∃ (m : ℤ) (t : ℝ), b k ∈ Module.End.eigenspace Q (m : ℂ) ∧
      casimir T (b k) = (t : ℂ) • b k := fun k ↦ by
    have h1 : b k ∈ ⨆ m : ℤ, Module.End.eigenspace Q (m : ℂ) := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨g, hg, hgs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
    have hgQ : ∀ m : ℤ, Q (g m) = (m : ℂ) • g m := fun m ↦ Module.End.mem_eigenspace_iff.1 (hg m)
    have hΦg : ∀ m : ℤ, Φ (g m) ∈ Module.End.eigenspace Q (m : ℂ) := fun m ↦
      Module.End.mem_eigenspace_iff.2 (by rw [← hΦcomm hCQ, hgQ m, map_smul])
    -- the components are eigenvectors
    have h2 : ∀ m : ℤ, Φ (g m) = ((α k - m : ℝ) : ℂ) • g m := fun m ↦ by
      set g' : ℤ →₀ Space D := g.mapRange (fun f ↦ A f - (α k : ℂ) • f) (by simp) with hg'
      have h3 : ∀ m : ℤ, g' m = Φ (g m) - ((α k - m : ℝ) : ℂ) • g m := fun m ↦ by
        rw [hg', Finsupp.mapRange_apply, hAdef, LinearMap.add_apply, hgQ m]
        push_cast
        module
      have h4 := eq_zero_of_sum_eigenspace (Q := Q) (g := g') (fun m ↦ by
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
  refine ⟨κ, b, ev, o, m, ⟨hb, hev, ⟨r₀, hr₀⟩, ho, fun k hk ↦ ?_,
    finite_setOf_casimir_le hD hU hT hev⟩,
    fun k ↦ Module.End.mem_eigenspace_iff.1 (hm k)⟩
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

/-! ### The centre -/

omit [CompactSpace G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- Every representative function is a sum of functions on which an element `z` with `D(z) = ζ 1`
acts by powers of `ζ`. -/
theorem iSup_eigenspace_leftHom {z : G} {ζ : ℂ} (hζ : ζ ≠ 0) (hz : D z = ζ • 1) :
    ⨆ u : Set.range fun m : ℤ ↦ ζ ^ m, Module.End.eigenspace (leftHom D z) (u : ℂ) = ⊤ := by
  have hz' : D z⁻¹ = ζ⁻¹ • 1 := by
    have h1 : D z⁻¹ * D z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hz, Matrix.mul_smul, mul_one] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hζ, one_smul]
  have hmem : ∀ (m : ℤ) (f : Space D), leftHom D z f = ζ ^ m • f →
      f ∈ ⨆ u : Set.range fun m : ℤ ↦ ζ ^ m, Module.End.eigenspace (leftHom D z) (u : ℂ) :=
    fun m f hf ↦ Submodule.mem_iSup_of_mem ⟨_, m, rfl⟩ (Module.End.mem_eigenspace_iff.2 hf)
  refine eq_top_iff.2 fun f h0 ↦ ?_
  clear h0
  induction f using RepFunctions.induction with
  | coeff i j =>
    refine hmem (-1) _ ?_
    rw [leftHom_apply, leftTranslate_coeff, hz']
    simp [Matrix.one_apply, Matrix.smul_apply]
  | coeffInv i j =>
    refine hmem 1 _ ?_
    rw [leftHom_apply, leftTranslate_coeffInv, hz]
    simp [Matrix.one_apply, Matrix.smul_apply]
  | algebraMap r =>
    refine hmem 0 _ ?_
    rw [zpow_zero, one_smul]
    exact RepFunctions.ext fun u ↦ rfl
  | add f f' hf hf' => exact Submodule.add_mem _ hf hf'
  | mul f f' hf hf' =>
    refine Submodule.iSup_induction _ (motive := fun f ↦ f * f' ∈ _) hf
      (fun u f hf ↦ ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
      fun f g hf hg ↦ by rw [add_mul]; exact Submodule.add_mem _ hf hg
    refine Submodule.iSup_induction _ (motive := fun f' ↦ f * f' ∈ _) hf'
      (fun u' f' hf' ↦ ?_) (by rw [mul_zero]; exact Submodule.zero_mem _)
      fun f g hf hg ↦ by rw [mul_add]; exact Submodule.add_mem _ hf hg
    obtain ⟨_, m, rfl⟩ := u
    obtain ⟨_, m', rfl⟩ := u'
    refine hmem (m + m') _ ?_
    have h1 : leftHom D z (f * f') = leftHom D z f * leftHom D z f' := RepFunctions.ext fun u ↦ rfl
    rw [h1, Module.End.mem_eigenspace_iff.1 hf, Module.End.mem_eigenspace_iff.1 hf',
      smul_mul_smul_comm, zpow_add₀ hζ]

/-- **A link basis on which the centre acts by numbers**: for an element `z` of the group with
`D(z) = ζ 1`, `|ζ| = 1`, there is an orthonormal basis of eigenfunctions of `E²` that the
translation by `z` multiplies by powers of `ζ`. -/
theorem exists_isLinkBasis_central (μ : Measure G) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) {z : G} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hz : D z = ζ • 1) :
    ∃ (κ : Type u) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (q : κ → ℤ),
      IsLinkBasis μ hD hU T b ev o c ∧ ∀ k, leftHom D z (b k) = ζ ^ q k • b k := by
  classical
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  set F : (Set.range fun m : ℤ ↦ ζ ^ m) → Submodule ℂ (Space D) := fun u ↦
    Module.End.eigenspace (leftHom D z) (u : ℂ) with hF
  have hsup : ⨆ u, F u = ⊤ := iSup_eigenspace_leftHom hζ0 hz
  have hFmem : ∀ {u f}, f ∈ F u ↔ leftHom D z f = (u : ℂ) • f := Module.End.mem_eigenspace_iff
  have hind : ∀ {p : Space D → Prop}, (∀ u, ∀ f ∈ F u, p f) → p 0 →
      (∀ f g, p f → p g → p (f + g)) → ∀ f, p f := fun h1 h2 h3 f ↦
    Submodule.iSup_induction F (motive := _) (hsup ▸ Submodule.mem_top : f ∈ ⨆ u, F u) h1 h2 h3
  -- an operator with a different integer on every space
  have : Countable (Set.range fun m : ℤ ↦ ζ ^ m) := (Set.countable_range _).to_subtype
  obtain ⟨I, hI⟩ := exists_injective_nat (Set.range fun m : ℤ ↦ ζ ^ m)
  have hint : DirectSum.IsInternal F :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top F).2
      ⟨(Module.End.eigenspaces_iSupIndep (leftHom D z)).comp Subtype.val_injective, hsup⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Module.End ℂ (Space D), ∀ u, ∀ f ∈ F u, Q f = ((I u : ℤ) : ℂ) • f := by
    refine ⟨DirectSum.toModule ℂ _ _ (fun u ↦ ((I u : ℤ) : ℂ) • (F u).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap F) hint).symm.toLinearMap, fun u f hf ↦ ?_⟩
    have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap F) hint).symm f =
        DirectSum.lof ℂ _ (fun u ↦ F u) u ⟨f, hf⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_lof F u ⟨f, hf⟩).symm
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, DirectSum.toModule_lof]
    rfl
  have hcI : Function.Injective fun u ↦ ((I u : ℤ) : ℂ) := fun u u' h ↦
    hI (by
      have h' : ((I u : ℤ) : ℂ) = ((I u' : ℤ) : ℂ) := h
      exact_mod_cast h')
  have hsupQ : ⨆ m : ℤ, Module.End.eigenspace Q (m : ℂ) = ⊤ :=
    eq_top_iff.2 (hsup ▸ iSup_le fun u f hf ↦ Submodule.mem_iSup_of_mem (I u : ℤ)
      (Module.End.mem_eigenspace_iff.2 (hQ u f hf)))
  -- it commutes with the electric energy
  have hCQ : Commute (casimir T) Q := LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine hind (p := fun f ↦ casimir T (Q f) = Q (casimir T f)) (fun u f hf ↦ ?_)
      (by simp only [map_zero]) (fun f g h1 h2 ↦ by simp only [map_add, h1, h2]) f
    have h1 : casimir T f ∈ F u := hFmem.2 (by
      have h2 := LinearMap.congr_fun (commute_casimir_leftHom hT z).eq f
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hFmem.1 hf, map_smul] at h2
      exact h2.symm)
    rw [hQ u f hf, hQ u _ h1, map_smul]
  -- it is symmetric
  have zero_haar_left : ∀ f, haarInner μ hD hU 0 f = 0 := fun f ↦ by
    simpa using haarInner_smul_left μ hD hU 0 0 f
  have zero_haar_right : ∀ f, haarInner μ hD hU f 0 = 0 := fun f ↦ by
    simpa using haarInner_smul_right μ hD hU 0 f 0
  have hnorm : ∀ u : Set.range fun m : ℤ ↦ ζ ^ m, ‖(u : ℂ)‖ = 1 := by
    rintro ⟨_, m, rfl⟩
    simp [norm_zpow, hζ]
  have hQs : ∀ f f', haarInner μ hD hU (Q f) f' = haarInner μ hD hU f (Q f') := fun f f' ↦ by
    refine hind (p := fun f ↦ haarInner μ hD hU (Q f) f' = haarInner μ hD hU f (Q f'))
      (fun u f hf ↦ ?_) (by simp only [map_zero, zero_haar_left])
      (fun f g h1 h2 ↦ by simp only [map_add, haarInner_add_left, h1, h2]) f
    refine hind (p := fun f' ↦ haarInner μ hD hU (Q f) f' = haarInner μ hD hU f (Q f'))
      (fun u' f' hf' ↦ ?_) (by simp only [map_zero, zero_haar_right])
      (fun f g h1 h2 ↦ by simp only [map_add, haarInner_add_right, h1, h2]) f'
    rw [hQ u f hf, hQ u' f' hf', haarInner_smul_left, haarInner_smul_right]
    by_cases hu : u = u'
    · subst hu
      simp
    · have h1 := haarInner_leftHom μ hD hU z f f'
      rw [hFmem.1 hf, hFmem.1 hf', haarInner_smul_left, haarInner_smul_right, ← mul_assoc] at h1
      have h2 : haarInner μ hD hU f f' = 0 := by
        by_contra h3
        have h4 := mul_right_cancel₀ h3 (h1.trans (one_mul _).symm)
        have h5 : (u : ℂ) * star (u : ℂ) = 1 := by
          rw [Complex.star_def, Complex.mul_conj', hnorm]
          simp
        refine hu (Subtype.ext ?_)
        calc (u : ℂ) = u * (star (u : ℂ) * u') := by rw [h4, mul_one]
          _ = u' := by rw [← mul_assoc, h5, one_mul]
      rw [h2, mul_zero, mul_zero]
  obtain ⟨κ, b, ev, o, m, hb, hm⟩ := exists_isLinkBasis_graded μ hD hU hT hc hQs hCQ hsupQ
  have key : ∀ k, ∃ q : ℤ, leftHom D z (b k) = ζ ^ q • b k := fun k ↦ by
    obtain ⟨u, hu⟩ : ∃ u, (I u : ℤ) = m k := by
      by_contra! hne
      refine b.ne_zero k (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep Q (m k)) _
        (Module.End.mem_eigenspace_iff.2 (hm k)) ?_)
      refine (?_ : (⊤ : Submodule ℂ (Space D)) ≤ _) Submodule.mem_top
      rw [← hsup]
      exact iSup_le fun u f hf ↦ Submodule.mem_iSup_of_mem ((I u : ℤ) : ℂ)
        (Submodule.mem_iSup_of_mem (fun h ↦ hne u (by exact_mod_cast h))
          (Module.End.mem_eigenspace_iff.2 (hQ u f hf)))
    have h1 := hFmem.1 (mem_of_apply_eq_smul hcI hQ hsup (j := u) (f := b k) (by
      rw [hm, ← hu]))
    obtain ⟨_, q, rfl⟩ := u
    exact ⟨q, h1⟩
  choose q hq using key
  refine ⟨ULift.{u} κ, b.reindex Equiv.ulift.symm, fun k ↦ ev k.down, ⟨o⟩, fun k ↦ q k.down,
    ⟨fun f f' ↦ by rw [hb.haarInner_eq, basisInner_reindex], fun k ↦ by simpa using hb.casimir_eq _,
      by simpa using hb.vacuum, hb.ev_vacuum,
      fun k hk ↦ hb.le_ev _ fun h ↦ hk (congrArg ULift.up h),
      fun r ↦ (hb.finite r).preimage Equiv.ulift.injective.injOn⟩, fun k ↦ by simpa using hq k.down⟩

end YangMills

end LGT

end
