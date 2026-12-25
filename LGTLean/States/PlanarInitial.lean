/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.ShiftTerms
import LGTLean.Net.ProductTerms.SiteEntropy
import LGTLean.Net.ProductTerms.SubvolumeLaw
import LGTLean.States.PlanarAmplification

/-!
# A sub-volume law for planar Hamiltonians whose terms are sums of few products

Let `Ω` be a normalized ground state, with a gap `Δ` on all states, of a planar Hamiltonian
(`LGT.LocalCutoff.IsPlanarHamiltonian`) with links in a finite region `Λ`. **Let every term be a sum
of at most `N` products of contractions of the links, with coefficients of at most `J`**
(`ManyBody.HasSiteProducts`). Then the entropy of `Ω` on the links with positions in a rectangle of
side `r` is at most `C r^(1 + e₀)` with `e₀ < 1`, and `C`, `e₀` depend on the bounds of the
Hamiltonian, on `J`, `N` and `Δ` only (`LGT.LocalCutoff.exists_configEntropy_le_rpow`). There is no
cutoff in the statement.

This is the initial bound of the area law. The number of products of a term is used here and nowhere
else in the proof of the area law.

*Proof.* With the heights cut off at `⌈log (n + d(e, c))⌉` the sub-volume law
`LGT.SubvolumeLaw.regionEntropy_le_constant_mul_rpow` applies. Its constants depend on the entropy
of a site, which is bounded by the partition function of its links
(`LGT.SiteEntropy.regionEntropy_singleton_le`), and neither on the number of states of a site nor on
the on-site energies. The entropy with the cutoff tends to that of `Ω` as `n` grows.

**Scope restriction (sub-volume law):** this is not an area law, since `1 + e₀ > 1`. The gap,
uniform in the size of the region, is a hypothesis. See `docs/paper-gaps/area_law_subvolume.tex`.
The statements mention no gauge theory.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.ProductTerms LGT.AreaLawInterface
open scoped lp InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### Sums of decompositions into products -/

/-- A sum of operators with few products across a cut. -/
theorem hasProductDecomposition_sum {V ι : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {B : Finset V} (t : Finset ι)
    {A : ι → Matrix (Config X) (Config X) ℂ} {J : ℝ} {N : ℕ}
    (h : ∀ i ∈ t, Matrix.HasProductDecomposition (cutOperator B (A i)) J N) :
    Matrix.HasProductDecomposition (cutOperator B (∑ i ∈ t, A i)) J (t.card * N) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, by
      rw [Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]; rfl, fun a ↦ a.elim0⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := h i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [show cutOperator B (A i + ∑ j ∈ t, A j) =
      cutOperator B (A i) + cutOperator B (∑ j ∈ t, A j) from rfl]
    exact h1.add h2 le_rfl le_rfl (by rw [add_mul, one_mul, add_comm])

section Sites

variable {𝔼 κ : Type*} {P : Type} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
  {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

/-- The energy of a site as a function of its state. -/
def siteEnergy (pos : 𝔼 → ↥Λ) (s : 𝔼 → Finset κ) (u : 𝔼 → κ → ℝ) (v : ↥Λ)
    (a : Fin (groupDim (fun e ↦ s e) pos v)) : ℝ :=
  ∑ e : {e // pos e = v}, u e ((groupState (fun e ↦ s e) pos v).symm a e)

omit [Fintype P] in
theorem siteTerm_eq (s : 𝔼 → Finset κ) (v : ↥Λ) :
    siteTerm pos s u v = diagonal fun σ ↦ (siteEnergy pos s u v (σ v) : ℂ) := by
  have h (σ : SiteConfig pos s) : ∑ e with pos e = v,
      u e ((groupEquiv (fun e ↦ s e) pos).symm σ e) = siteEnergy pos s u v (σ v) := by
    rw [siteEnergy, Finset.sum_subtype (p := fun e ↦ pos e = v) _ (by simp)]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    subst he
    rfl
  ext σ τ
  rw [siteTerm, reindex_apply, submatrix_apply, diagonal_apply, diagonal_apply]
  simp only [(groupEquiv (fun e ↦ s e) pos).symm.injective.eq_iff]
  split_ifs
  · exact congrArg _ (h σ)
  · rfl

namespace IsPlanarHamiltonian

variable (h : IsPlanarHamiltonian D pos T S f u o)
include h

omit [DecidableEq κ] in
/-- The partition function of a site is at most `Z^b`. -/
theorem sum_exp_siteEnergy_le [Nonempty 𝔼] (s : 𝔼 → Finset κ) (v : ↥Λ) :
    ∑ a, Real.exp (-(D.β * siteEnergy pos s u v a)) ≤ D.Z ^ D.b := by
  have h1 : ∀ a, Real.exp (-(D.β * siteEnergy pos s u v a)) = ∏ e : {e // pos e = v},
      Real.exp (-(D.β * u e ((groupState (fun e ↦ s e) pos v).symm a e))) := fun a ↦ by
    rw [siteEnergy, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp only [h1]
  rw [(groupState (fun e ↦ s e) pos v).symm.sum_comp
    (fun x ↦ ∏ e : {e // pos e = v}, Real.exp (-(D.β * u e (x e)))),
    ← Fintype.prod_sum fun (e : {e // pos e = v}) (l : s e) ↦ Real.exp (-(D.β * u e l))]
  have hZ := h.one_le_Z
  refine (Finset.prod_le_prod₀ (g := fun _ ↦ D.Z)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun e _ ↦ ?_).trans ?_
  · rw [Finset.sum_coe_sort (s e.val) fun l ↦ Real.exp (-(D.β * u e l))]
    exact h.sum_exp_le e _
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
    exact pow_le_pow_right₀ hZ (h.card_pos_le v)

/-- A bound of the entropy of a site. -/
theorem regionEntropy_site_le [Nonempty 𝔼] {s : 𝔼 → Finset κ} (ho : ∀ e, o ∈ s e) {δ E : ℝ}
    (hδ : 0 ≤ δ) {Φ : EuclideanSpace ℂ (Config fun e ↦ s e)} (hΦ : ‖Φ‖ = 1)
    (hgap : IsGapped (boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E δ)
    (hspan : groundSpace (boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E =
      Submodule.span ℂ {Φ}) (v : ↥Λ) :
    regionEntropy (groupVector pos Φ) {v} ≤
      2 * D.β * (D.degree * D.strength) + D.b * Real.log D.Z := by
  classical
  obtain ⟨hΨ, heig, hpsd⟩ := gap_terms_of_isGapped (pos := pos) h.mem h.isSelfAdjoint s hΦ hgap
    hspan (Ψ := groupVector pos Φ) rfl
  let t : ↥Λ ⊕ P → Matrix (SiteConfig pos s) (SiteConfig pos s) ℂ :=
    Sum.elim (siteTerm pos s u) (siteInteraction h.mem pos s).term
  have hsum : ∑ i, t i = ∑ v, siteTerm pos s u v + ∑ p, (siteInteraction h.mem pos s).term p :=
    Fintype.sum_sum_type _
  have hP : (1 - vecMulVec (WithLp.ofLp (groupVector pos Φ))
      (star (WithLp.ofLp (groupVector pos Φ)))).PosSemidef := by
    have hP : IsStarProjection (vecMulVec (WithLp.ofLp (groupVector pos Φ))
        (star (WithLp.ofLp (groupVector pos Φ)))) :=
      Entropy.blankOuterProduct_isStarProjection _ (by simpa using hΨ)
    exact Matrix.nonneg_iff_posSemidef.1 hP.one_sub.nonneg
  have hpos : ((∑ i, t i) - (E : ℂ) • 1).PosSemidef := by
    rw [hsum]
    have h1 := hpsd.add (hP.smul (show (0 : ℂ) ≤ (δ : ℂ) by exact_mod_cast hδ))
    rwa [sub_add_cancel] at h1
  have h1 := SiteEntropy.regionEntropy_singleton_le (h := t)
    (S := Sum.elim (fun v ↦ {v}) (termPositions pos S)) (x := v) (E₀ := E) (i₀ := Sum.inl v)
    (o := groupState (fun e ↦ s e) pos v fun e ↦ ⟨o, ho e⟩) (f := siteEnergy pos s u v)
    (k := D.degree * D.strength) (by
      rintro (w | p)
      · exact siteTerm_mem s u w
      · exact (siteInteraction h.mem pos s).mem p) hΨ
    (by
      apply WithLp.ofLp_injective 2
      rw [hsum]
      exact heig) hpos
    (by simp only [siteEnergy, Equiv.symm_apply_apply, h.energy_vacuum, Finset.sum_const_zero])
    (siteTerm_eq s v) (by
      refine le_trans (le_of_eq ?_) (h.sum_norm_siteInteraction_le s v)
      rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
      rw [Finset.sum_eq_zero fun w _ ↦ ?_, zero_add]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Sum.elim_inr, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
        rfl
      · refine ite_eq_right ?_
        rintro ⟨h2, h3⟩
        exact h3 (congrArg Sum.inl (Finset.mem_singleton.1 h2).symm)) D.β_nonneg
  refine h1.trans (add_le_add le_rfl ?_)
  rw [← Real.log_pow]
  have : Nonempty (Fin (groupDim (fun e ↦ s e) pos v)) :=
    ⟨groupState (fun e ↦ s e) pos v fun e ↦ ⟨o, ho e⟩⟩
  exact Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    (h.sum_exp_siteEnergy_le s v)

/-! ### The terms by their supports -/

omit [DecidableEq κ] in
theorem isAdmissibleSupport_termPositions {p : P} (hS : (S p).Nonempty) :
    IsAdmissibleSupport Λ D.R (termPositions pos S p) := by
  refine ⟨hS.image pos, fun y hy z hz ↦ ?_⟩
  have h1 := h.edist_termPositions_le p y hy z hz
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top D.R) h1)
  exact ⟨w, by rw [← hw] at h1; exact_mod_cast h1⟩

open Classical in
/-- **The truncated Hamiltonian as an interaction of finite range**, with one term for every
admissible set of sites. -/
def rangeInteraction (s : 𝔼 → Finset κ) :
    Interaction (fun v ↦ Fin (groupDim (fun e ↦ s e) pos v))
      fun X : AdmissibleSupport Λ D.R ↦ X.val where
  term X := ∑ v with {v} = X.val, siteTerm pos s u v +
    ∑ p with termPositions pos S p = X.val, (siteInteraction h.mem pos s).term p
  mem X := by
    refine add_mem (sum_mem fun v hv ↦ ?_) (sum_mem fun p hp ↦ ?_)
    · rw [← (Finset.mem_filter.1 hv).2]
      exact siteTerm_mem s u v
    · rw [← (Finset.mem_filter.1 hp).2]
      exact (siteInteraction h.mem pos s).mem p

theorem hamiltonian_rangeInteraction (hS : ∀ p, (S p).Nonempty) (s : 𝔼 → Finset κ) :
    (h.rangeInteraction s).hamiltonian =
      ∑ v, siteTerm pos s u v + ∑ p, (siteInteraction h.mem pos s).term p := by
  classical
  have h1 {ι : Type} [Fintype ι] (g : ι → AdmissibleSupport Λ D.R)
      (A : ι → Matrix (SiteConfig pos s) (SiteConfig pos s) ℂ) :
      ∑ X : AdmissibleSupport Λ D.R, ∑ i with (g i).val = X.val, A i = ∑ i, A i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
  change ∑ X, (h.rangeInteraction s).term X = _
  simp only [rangeInteraction]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ _ ?_ ?_
  · refine Eq.trans ?_ (h1 (fun v ↦ ⟨{v}, isAdmissibleSupport_singleton _ _ _⟩) _)
    exact Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  · refine Eq.trans ?_ (h1 (fun p ↦ ⟨_, h.isAdmissibleSupport_termPositions (hS p)⟩) _)
    exact Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **The terms across a cut are sums of few products**, with numbers that do not depend on the
cutoff. -/
theorem hasProductTerms_rangeInteraction {J : ℝ} {N : ℕ}
    (hprod : ∀ p, HasSiteProducts (S p) (T p) J N) (s : 𝔼 → Finset κ) :
    HasProductTerms (n := groupDim (fun e ↦ s e) pos) (h.rangeInteraction s).term
      (fun X ↦ X.val) (max J (D.degree * D.strength) + 1) (D.degree * N + 1) := by
  classical
  have hJ0 : 0 ≤ D.degree * D.strength := mul_nonneg (Nat.cast_nonneg _) D.strength_pos.le
  -- a term that crosses a cut
  have hcross : ∀ B, ∀ X ∈ crossingTerms (fun X : AdmissibleSupport Λ D.R ↦ X.val) B,
      (h.rangeInteraction s).term X = ∑ p with termPositions pos S p = X.val,
        (siteInteraction h.mem pos s).term p ∧
      (Finset.univ.filter fun p ↦ termPositions pos S p = X.val).card ≤ D.degree := by
    intro B X hX
    obtain ⟨⟨y, hy, hyB⟩, ⟨z, hz, hzB⟩⟩ := mem_crossingTerms.1 hX
    have hyz : y ≠ z := fun h ↦ hzB (h ▸ hyB)
    have h1 : (Finset.univ.filter fun v : ↥Λ ↦ {v} = X.val) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun v _ h ↦ by
        rw [← h, Finset.mem_singleton] at hy hz
        exact hyz (hy.trans hz.symm)
    refine ⟨?_, le_trans (Finset.card_le_card fun p hp ↦ ?_)
      (h.card_filter_mem_termPositions_le y)⟩
    · simp only [rangeInteraction]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun v : ↥Λ ↦ {v} = X.val), zero_add]
      intro v hv
      rw [h1] at hv
      simp at hv
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(Finset.mem_filter.1 hp).2]
      exact hy
  refine ⟨(h.rangeInteraction s).mem, fun X ↦ ?_, by positivity, by omega, fun B X hX ↦ ?_,
    fun B X hX ↦ ?_⟩
  · simp only [rangeInteraction]
    exact (isHermitian_sum _ fun v _ ↦ isHermitian_siteTerm s u v).add
      (isHermitian_sum _ fun p _ ↦ isHermitian_siteInteraction h.mem h.isSelfAdjoint s p)
  · obtain ⟨h1, h2⟩ := hcross B X hX
    rw [h1]
    refine (norm_sum_le_of_le _ fun p _ ↦ h.norm_term_le_strength s p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h2) D.strength_pos.le).trans ?_
    linarith [le_max_right J (D.degree * D.strength)]
  · obtain ⟨h1, h2⟩ := hcross B X hX
    rw [h1]
    have h6 (p : P) : Matrix.HasProductDecomposition
        (cutOperator B ((siteInteraction h.mem pos s).term p)) J N := by
      have h7 := (hprod p).hasProductDecomposition s (sitesOver pos B)
      exact hasProductDecomposition_reindex_groupEquiv (X := fun e ↦ ↥(s e)) h7
    have h8 := hasProductDecomposition_sum (B := B)
      (Finset.univ.filter fun p ↦ termPositions pos S p = X.val)
      (A := fun p ↦ (siteInteraction h.mem pos s).term p) (J := J) (N := N) fun p _ ↦ h6 p
    obtain ⟨M, c, d, h3, h4, h5⟩ := h8
    refine ⟨M, c, d, h3.trans ?_, h4, fun i ↦ (h5 i).trans ?_⟩
    · have := Nat.mul_le_mul_right N h2
      nlinarith
    · linarith [le_max_left J (D.degree * D.strength)]

end IsPlanarHamiltonian

end Sites

/-! ### Terms that act on no link -/

/-- A multiple of the identity in the bounded operator is a shift of the energy. -/
theorem _root_.LGT.FluxTail.IsGappedGroundState.sub_smul_one {X : Type*} {d : X → ℝ}
    {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ r : ℝ}
    (hT : T = T' + (r : ℂ) • 1) (h : FluxTail.IsGappedGroundState d T Ω E₀ Δ) :
    FluxTail.IsGappedGroundState d T' Ω (E₀ - r) Δ where
  norm_eq_one := h.norm_eq_one
  eigen x := by
    have h1 := h.eigen x
    rw [hT] at h1
    change (d x : ℂ) * Ω x + (T' Ω x + (r : ℂ) * Ω x) = _ at h1
    push_cast
    linear_combination h1
  gap y hy hy0 := by
    have h1 := h.gap y hy hy0
    have h2 : (⟪y, T y⟫_ℂ).re = (⟪y, T' y⟫_ℂ).re + r * ‖y‖ ^ 2 := by
      rw [hT]
      change (⟪y, T' y + (r : ℂ) • y⟫_ℂ).re = _
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re]
      congr 1
      norm_cast
      rw [Complex.re_ofReal_mul]
      norm_cast
    rw [h2] at h1
    linarith

/-- An operator that acts on no site is a multiple of the identity. -/
theorem exists_eq_smul_one_of_mem_region_empty {𝔼 κ : Type*} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region ∅) (hsa : IsSelfAdjoint O) : ∃ r : ℝ, O = (r : ℂ) • 1 := by
  rw [mem_configNet_region_iff] at hO
  rcases isEmpty_or_nonempty (𝔼 → κ) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, ext_ketL2 fun a ↦ hX.elim a⟩
  have h1 : O = (O (ketL2 x₀) x₀) • 1 := ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ by
    change O (ketL2 y) x = O (ketL2 x₀) x₀ * ketL2 y x
    classical
    rw [ketL2_apply]
    split_ifs with hxy
    · subst hxy
      rw [mul_one]
      exact hO.2 _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    · rw [mul_zero]
      obtain ⟨e, he⟩ := Function.ne_iff.1 hxy
      exact hO.1 _ _ ⟨e, by simp, he⟩)
  refine ⟨(O (ketL2 x₀) x₀).re, ?_⟩
  have h2 : ((O (ketL2 x₀) x₀).re : ℂ) = O (ketL2 x₀) x₀ := by
    rw [← Complex.conj_eq_iff_re, ← inner_ketL2, inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa) _ _
  rw [h2]
  exact h1

/-- **Terms that act on no link may be left out**, and the others may be numbered. -/
theorem exists_nonempty_terms {D : PlanarBounds} {Δ : ℝ} {𝔼 κ P : Type*} [Fintype 𝔼]
    [DecidableEq 𝔼] [Fintype P] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
    {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
    {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} (h : IsPlanarHamiltonian D pos T S f u o)
    (hΩ : FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ) :
    ∃ (m : ℕ) (g : Fin m → P) (E₁ : ℝ), (∀ i, (S (g i)).Nonempty) ∧
      IsPlanarHamiltonian D pos (T ∘ g) (S ∘ g) f u o ∧
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ i, (T ∘ g) i) Ω E₁ Δ := by
  classical
  let e := (Fintype.equivFin {p // (S p).Nonempty}).symm
  let g : Fin (Fintype.card {p // (S p).Nonempty}) → P := fun i ↦ (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hr : ∀ p, ∃ r : ℝ, ¬(S p).Nonempty → T p = (r : ℂ) • 1 := fun p ↦ by
    by_cases hp : (S p).Nonempty
    · exact ⟨0, fun h ↦ (h hp).elim⟩
    · have h1 := h.mem p
      rw [Finset.not_nonempty_iff_eq_empty.1 hp] at h1
      obtain ⟨r, hr⟩ := exists_eq_smul_one_of_mem_region_empty h1 (h.isSelfAdjoint p)
      exact ⟨r, fun _ ↦ hr⟩
  choose r hr using hr
  have hsum : ∑ p, T p = ∑ i, (T ∘ g) i + ((∑ p with ¬(S p).Nonempty, r p : ℝ) : ℂ) • 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun p ↦ (S p).Nonempty]
    refine congrArg₂ _ ?_ ?_
    · refine Eq.trans ?_ (e.sum_comp fun p : {p // (S p).Nonempty} ↦ T p).symm
      exact Finset.sum_subtype _ (by simp) T
    · rw [Finset.sum_congr rfl fun p hp ↦ hr p (Finset.mem_filter.1 hp).2, ← Finset.sum_smul,
        Complex.ofReal_sum]
  refine ⟨_, g, E₀ - ∑ p with ¬(S p).Nonempty, r p, fun i ↦ (e i).property, ?_,
    hΩ.sub_smul_one hsum⟩
  exact
    { mem := fun i ↦ h.mem _
      isSelfAdjoint := fun i ↦ h.isSelfAdjoint _
      norm_le := fun i ↦ h.norm_le _
      card_le := fun e ↦ (Finset.card_le_card_of_injOn g (fun i hi ↦ by
        simpa using hi) hg.injOn).trans (h.card_le e)
      raises := fun i ↦ h.raises _
      card_pos_le := h.card_pos_le
      edist_le := fun i ↦ h.edist_le _
      energy_nonneg := h.energy_nonneg
      energy_vacuum := h.energy_vacuum
      growth_le := h.growth_le
      energy_le := h.energy_le
      sum_exp_le := h.sum_exp_le }

/-! ### The sub-volume law -/

/-- **A sub-volume law for planar Hamiltonians without a cutoff.** For all bounds `D`, every `J`,
`N` and every gap `Δ > 0` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let `Ω`
be a normalized ground state with a gap `Δ` on all states of a planar Hamiltonian with the bounds
`D`, on links in any finite region `Λ`, whose terms are sums of at most
`N` products of contractions of the links with coefficients of at most `J`. For every set `A` of
sites and every rectangle `Q` of side `r` far from the boundary of `A`, the entropy of `Ω` on the
links with positions in `A ∩ Q` is at most `C r^(1 + e₀)`.

**The gap `Δ` is a hypothesis.** -/
theorem exists_configEntropy_le_rpow (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
        {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
        {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
        IsPlanarHamiltonian D pos T S f u o →
        FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
        (∀ p, HasSiteProducts (S p) (T p) J N) →
        ∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A (2 * D.R + 11) Q →
          configEntropy Ω (sitesOver pos (rectRegion A Q)) ≤
            ENNReal.ofReal (C * (Q.size : ℝ) ^ (1 + e₀)) := by
  classical
  have hΔ2 := half_pos hΔ
  set J' := max J (D.degree * D.strength) + 1
  set N' := D.degree * N + 1
  have hJ' : 0 < J' := by
    have : 0 ≤ D.degree * D.strength := mul_nonneg (Nat.cast_nonneg _) D.strength_pos.le
    positivity
  set s₀ : ℝ := max 0 (2 * D.β * (D.degree * D.strength) + D.b * Real.log D.Z)
  have hs₀ : 0 ≤ s₀ := le_max_left _ _
  obtain ⟨he0, he1⟩ := SubvolumeLaw.exponent_pos_and_lt_one D.R N' J' (Δ / 2)
  obtain ⟨hc0, hc1⟩ := SubvolumeLaw.constant_le D.R N' hJ'.le hΔ2 hs₀ le_rfl
  rw [add_zero] at hc1
  set C := SubvolumeLaw.constant D.R N' J' (Δ / 2) 1 0 * (1 + s₀)
  have hC : 0 ≤ C := by positivity
  obtain ⟨n₀, H⟩ := exists_abs_regionEntropy_posHeight_sub_le D hΔ 1
  refine ⟨C + 1, SubvolumeLaw.exponent D.R N' J' (Δ / 2), by positivity, he0, he1,
    fun {𝔼 κ P₀} _ _ _ {Λ pos T₀ S₀ f u o Ω E₀} h₀ hΩ₀ hprod₀ A Q hQ ↦ ?_⟩
  rcases isEmpty_or_nonempty 𝔼 with hE | hne
  · rw [Finset.eq_empty_of_isEmpty (sitesOver pos _), configEntropy_empty hΩ₀.norm_eq_one]
    exact zero_le
  obtain ⟨m, g, E₁, hS, h, hΩ⟩ := exists_nonempty_terms h₀ hΩ₀
  set T := T₀ ∘ g
  set S := S₀ ∘ g
  have hprod : ∀ p, HasSiteProducts (S p) (T p) J N := fun p ↦ hprod₀ (g p)
  -- a scale at which the cutoff contains the state `o` and the region is small
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (Real.exp (f o))
  set n := max (max n₀ n₁) (max (extent Λ) 1)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨e₁⟩ := id hne
  set c := (pos e₁).val
  obtain ⟨E, Φ, hΦ, hgap, hspan, -, Htr⟩ := H n ((le_max_left _ _).trans (le_max_left _ _)) hne h
    hΩ c
  set s : 𝔼 → Finset κ := fun e ↦ states f (posHeight pos n c e) with hs
  have ho : ∀ e, o ∈ s e := fun e ↦ h.mem_states.2 (le_posHeight (hn₁.trans (by
    exact_mod_cast (le_max_right n₀ n₁).trans (le_max_left _ _))) c e)
  obtain ⟨hΨ, -, -⟩ := gap_terms_of_isGapped (pos := pos) h.mem h.isSelfAdjoint s hΦ hgap
    hspan (Ψ := groupVector pos Φ) rfl
  have hham : (h.rangeInteraction s).hamiltonian =
      reindex (groupEquiv (fun e ↦ s e) pos) (groupEquiv (fun e ↦ s e) pos)
        (boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) := by
    rw [h.hamiltonian_rangeInteraction hS, sum_terms_eq_boxMatrix]
  have h1 := SubvolumeLaw.regionEntropy_le_constant_mul_rpow hΔ2 (by omega)
    (h.rangeInteraction s) (h.hasProductTerms_rangeInteraction hprod s) hΨ (E₀ := E)
    (by rw [hham]; exact (isGapped_reindex_iff _).2 hgap)
    (by rw [hham]; exact groundSpace_reindex_eq_span _ hspan) hs₀
    (fun x ↦ (h.regionEntropy_site_le ho hΔ2.le hΦ hgap hspan x).trans (le_max_right _ _)) hQ
  have hr : (1 : ℝ) ≤ (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) :=
    Real.one_le_rpow (by exact_mod_cast Q.one_le_size) (by linarith)
  refine configEntropy_le_of_eventually hΩ.norm_eq_one ?_
  filter_upwards [eventually_ge_atTop s] with s' hs'
  have h2 := (abs_le.1 (Htr (sitesOver pos (rectRegion A Q)) (fun e _ ↦
    (supDist_le_extent (pos e) (pos e₁)).trans ((le_max_left _ _).trans (le_max_right _ _)))
      s' hs').1).2
  rw [← regionEntropy_groupVector Φ] at h2
  have h3 : ((n : ℝ) ^ 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn1))
  have h4 := mul_le_mul_of_nonneg_right hc1 (zero_le_one.trans hr)
  have h5 : (C + 1) * (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) =
      C * (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) +
        (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) := by ring
  rw [h5]
  linarith

end LocalCutoff

end LGT

end
