/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.ShiftTerms
import LGTLean.Net.ProductTerms.SiteEntropy
import LGTLean.Net.ProductTerms.SubvolumeLaw
import LGTLean.States.PlanarAmplification
import LGTLean.States.PlanarSymmetryCost

/-!
# A sub-volume law for planar Hamiltonians whose terms are sums of few products

Let `Ω` be a ground state of a planar Hamiltonian (`LGT.LocalCutoff.IsPlanarHamiltonian`) with links
in a finite region `Λ`, invariant under a local symmetry, with a gap `Δ` **on the invariant
functions** and with exponential tails of the heights (`LGT.LocalCutoff.IsPlanarGroundState`). **Let
every term be a sum of at most `N` products of contractions of the links, with coefficients of at
most `J`** (`ManyBody.HasSiteProducts`). Then the entropy of `Ω` on the links with positions in a
rectangle of side `r` is at most `C r^(1 + e₀)` with `e₀ < 1`, and `C`, `e₀` depend on the bounds of
the Hamiltonian and of the tails, on `J`, `N` and `Δ` only
(`LGT.LocalCutoff.exists_configEntropy_le_rpow_of_groundState`). There is no cutoff in the
statement. For a gap on all functions the tails are a theorem
(`LGT.LocalCutoff.exists_configEntropy_le_rpow`).

This is the initial bound of the area law. The number of products of a term is used here and nowhere
else in the proof of the area law.

*Proof.* With the heights cut off at `⌈log (n + d(e, c))⌉` the sub-volume law
`LGT.SubvolumeLaw.regionEntropy_le_constant_mul_rpow_of_invariantGap` applies. Its constants depend
on the entropy of a site and on the cost of the symmetry on a rectangle. Both are bounded by the
mean of a power of the heights (`LGTLean/States/PlanarSymmetryCost.lean`), the first with the
partition function of the links of the site, and neither depends on the number of states of a site
or on the on-site energies. The entropy with the cutoff tends to that of `Ω` as `n` grows.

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
omit [DecidableEq κ] in
/-- The energy of the links at a site. -/
theorem sum_energy_eq_siteEnergy (s : 𝔼 → Finset κ) (v : ↥Λ) (σ : SiteConfig pos s) :
    ∑ e with pos e = v, u e ((groupEquiv (fun e ↦ s e) pos).symm σ e) =
      siteEnergy pos s u v (σ v) := by
  rw [siteEnergy, Finset.sum_subtype (p := fun e ↦ pos e = v) _ (by simp)]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  subst he
  rfl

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

omit [DecidableEq κ] in
/-- **The entropy of a site** is bounded by the mean of `(1 + f(k_e))^a` for the links there and by
the partition function of these links. -/
theorem regionEntropy_site_le [Nonempty 𝔼] {s : 𝔼 → Finset κ}
    {Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(s e))} (hΦ : ‖Φ‖ = 1) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ e, ∑ x, ‖Φ x‖ ^ 2 * (1 + (f (x e) : ℝ)) ^ D.a ≤ μ) (v : ↥Λ) :
    regionEntropy (groupVector pos Φ) {v} ≤ D.β * (D.b * (D.c * μ)) + D.b * Real.log D.Z := by
  classical
  have hΨ : ‖groupVector pos Φ‖ = 1 := (norm_groupVector Φ).trans hΦ
  refine (SiteEntropy.regionEntropy_singleton_le_mean hΨ (siteEnergy pos s u v) D.β).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ D.β_nonneg) ?_)
  · calc ∑ σ, ‖groupVector pos Φ σ‖ ^ 2 * siteEnergy pos s u v (σ v)
        = ∑ σ, ‖groupVector pos Φ σ‖ ^ 2 *
            ∑ e with pos e = v, u e ((groupEquiv (fun e ↦ s e) pos).symm σ e) :=
          Finset.sum_congr rfl fun σ _ ↦ by rw [sum_energy_eq_siteEnergy]
      _ = ∑ x, ‖Φ x‖ ^ 2 * ∑ e with pos e = v, u e (x e) :=
          (groupEquiv (fun e ↦ ↥(s e)) pos).symm.sum_comp fun x ↦
            ‖Φ x‖ ^ 2 * ∑ e with pos e = v, u e (x e)
      _ = ∑ e with pos e = v, ∑ x, ‖Φ x‖ ^ 2 * u e (x e) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ e with pos e = v, D.c * μ := Finset.sum_le_sum fun e _ ↦ by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (hμ e) D.c_nonneg)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          calc _ ≤ ‖Φ x‖ ^ 2 * (D.c * (1 + (f (x e) : ℝ)) ^ D.a) :=
                mul_le_mul_of_nonneg_left (h.energy_le e _) (sq_nonneg _)
            _ = _ := by ring
      _ ≤ D.b * (D.c * μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_pos_le v)
            (mul_nonneg D.c_nonneg hμ0)
  · obtain ⟨σ⟩ : Nonempty (SiteConfig pos s) := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have : groupVector pos Φ = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hΨ
      exact zero_ne_one hΨ
    have : Nonempty (Fin (groupDim (fun e ↦ s e) pos v)) := ⟨σ v⟩
    rw [← Real.log_pow]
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
theorem _root_.LGT.FluxTail.IsGappedGroundStateOn.sub_smul_one {X : Type*}
    {K : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ} {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)}
    {E₀ Δ r : ℝ} (hT : T = T' + (r : ℂ) • 1) (h : IsGappedGroundStateOn K d T Ω E₀ Δ) :
    IsGappedGroundStateOn K d T' Ω (E₀ - r) Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    have h1 := h.eigen x
    rw [hT] at h1
    change (d x : ℂ) * Ω x + (T' Ω x + (r : ℂ) * Ω x) = _ at h1
    push_cast
    linear_combination h1
  gap y hyK hy hy0 := by
    have h1 := h.gap y hyK hy hy0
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

/-- **Terms that act on no link may be left out**, and the others may be numbered: their sum differs
by a multiple of the identity. -/
theorem exists_nonempty_terms_sum {D : PlanarBounds} {𝔼 κ P : Type*} [Fintype 𝔼]
    [DecidableEq 𝔼] [Fintype P] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
    {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
    {o : κ} (h : IsPlanarHamiltonian D pos T S f u o) :
    ∃ (k : ℕ) (g : Fin k → P) (r : ℝ), (∀ i, (S (g i)).Nonempty) ∧
      IsPlanarHamiltonian D pos (T ∘ g) (S ∘ g) f u o ∧
      ∑ p, T p = ∑ i, (T ∘ g) i + (r : ℂ) • 1 := by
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
  refine ⟨_, g, ∑ p with ¬(S p).Nonempty, r p, fun i ↦ (e i).property, ?_, hsum⟩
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

/-- The terms that act on no link may be left out, for a ground state with a gap on all
functions. -/
theorem exists_nonempty_terms {D : PlanarBounds} {Δ : ℝ} {𝔼 κ P : Type*} [Fintype 𝔼]
    [DecidableEq 𝔼] [Fintype P] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
    {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
    {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} (h : IsPlanarHamiltonian D pos T S f u o)
    (hΩ : FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ) :
    ∃ (k : ℕ) (g : Fin k → P) (E₁ : ℝ), (∀ i, (S (g i)).Nonempty) ∧
      IsPlanarHamiltonian D pos (T ∘ g) (S ∘ g) f u o ∧
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ i, (T ∘ g) i) Ω E₁ Δ := by
  obtain ⟨k, g, r, hS, h', hsum⟩ := exists_nonempty_terms_sum h
  exact ⟨k, g, E₀ - r, hS, h',
    isGappedGroundStateOn_top.1 ((isGappedGroundStateOn_top.2 hΩ).sub_smul_one hsum)⟩

/-- The terms that act on no link may be left out, for an invariant ground state. -/
theorem IsPlanarGroundState.exists_nonempty_terms {D : PlanarBounds} {Δ : ℝ} {𝔼 κ P W : Type*}
    [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P] [Fintype W] {Λ : Finset (ℤ × ℤ)}
    {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
    {u : 𝔼 → κ → ℝ} {o : κ} {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {p m : ℕ}
    {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} (hΩ : IsPlanarGroundState D pos T f u 𝒰 Sg p m Ω E₀ Δ)
    (h : IsPlanarHamiltonian D pos T S f u o) :
    ∃ (k : ℕ) (g : Fin k → P) (E₁ : ℝ), (∀ i, (S (g i)).Nonempty) ∧
      IsPlanarHamiltonian D pos (T ∘ g) (S ∘ g) f u o ∧
      IsPlanarGroundState D pos (T ∘ g) f u 𝒰 Sg p m Ω E₁ Δ := by
  obtain ⟨k, g, r, hS, h', hsum⟩ := exists_nonempty_terms_sum h
  have hU := hΩ.symmetry
  exact ⟨k, g, E₀ - r, hS, h',
    { symmetry :=
        { eq_of_ne_zero := hU.eq_of_ne_zero
          unitary := hU.unitary
          star_mem := hU.star_mem
          eq_one := hU.eq_one
          commute := hU.commute
          commute_term := fun w m hm i M ↦ hU.commute_term w m hm (g i) M
          nonempty := hU.nonempty
          edist_le := hU.edist_le
          card_le := hU.card_le }
      ground := hΩ.ground.sub_smul_one hsum
      norm_cut_le := hΩ.norm_cut_le }⟩

/-! ### The sub-volume law -/

/-- **A sub-volume law for planar Hamiltonians without a cutoff, from a gap on the invariant
functions.** For all bounds `D`, every `J`, `N`, every gap `Δ > 0` and every threshold `m` of the
tails there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let `Ω` be a ground state of
a planar Hamiltonian with the bounds `D`, on links in any finite region `Λ`, that is invariant under
a local symmetry, with the gap `Δ` on the invariant functions and with exponential tails of the
heights (`LGT.LocalCutoff.IsPlanarGroundState`). Let the terms be sums of at most `N` products of
contractions of the links with coefficients of at most `J`. For every set `A` of sites and every
rectangle `Q` of side `r` far from the boundary of `A`, the entropy of `Ω` on the links with
positions in `A ∩ Q` is at most `C r^(1 + e₀)`.

**The gap `Δ` and the tails are hypotheses.** -/
theorem exists_configEntropy_le_rpow_of_groundState (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (m : ℕ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
        {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
        {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
        {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
        IsPlanarHamiltonian D pos T S f u o →
        IsPlanarGroundState D pos T f u 𝒰 Sg D.tailPower m Ω E₀ Δ →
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
  -- the moment of the heights, the entropy of a site and the cost of the symmetry
  set μ := D.moment m
  have hμ0 : 0 ≤ μ := D.moment_nonneg m
  set s₀ : ℝ := max 0 (D.β * (D.b * (D.c * μ)) + D.b * Real.log D.Z)
  have hs₀ : 0 ≤ s₀ := le_max_left _ _
  set L : ℝ := D.b * (2 * D.supportCard * 48) * (D.logStates * μ) with hLdef
  have hL : 0 ≤ L := by have := D.logStates_nonneg; positivity
  obtain ⟨he0, he1⟩ := SubvolumeLaw.exponent_pos_and_lt_one D.R N' J' (Δ / 2)
  obtain ⟨hc0, hc1⟩ := SubvolumeLaw.constant_le D.R N' hJ'.le hΔ2 hs₀ hL
  set C := SubvolumeLaw.constant D.R N' J' (Δ / 2) 1 0 * (1 + s₀ + L)
  have hC : 0 ≤ C := by positivity
  obtain ⟨n₀, H⟩ := exists_isInvariantGroundState_entropy D hΔ (s := D.a + 1) (p := D.tailPower)
    (by unfold PlanarBounds.tailPower; omega) m
  refine ⟨C + 1, SubvolumeLaw.exponent D.R N' J' (Δ / 2), by positivity, he0, he1,
    fun {𝔼 κ P₀} _ _ _ _ {Λ pos T₀ S₀ f u o W} _ {𝒰 Sg Ω E₀} h₀ hΩ₀ hprod₀ A Q hQ ↦ ?_⟩
  have hΩ1 := hΩ₀.ground.norm_eq_one
  rcases isEmpty_or_nonempty 𝔼 with hE | hne
  · rw [Finset.eq_empty_of_isEmpty (sitesOver pos _), configEntropy_empty hΩ1]
    exact zero_le
  obtain ⟨k, g, E₁, hS, h, hΩ⟩ := hΩ₀.exists_nonempty_terms h₀
  set T := T₀ ∘ g
  set S := S₀ ∘ g
  have hprod : ∀ p, HasSiteProducts (S p) (T p) J N := fun p ↦ hprod₀ (g p)
  -- a scale at which the region is small
  set n := max (max n₀ m) (max (extent Λ) 1)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨e₁⟩ := id hne
  set c := (pos e₁).val
  have hdist (e : 𝔼) : supDist (pos e).val c ≤ n :=
    (supDist_le_extent (pos e) (pos e₁)).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨E, Φ, hΦ, hd, Htr⟩ := H n ((le_max_left _ _).trans (le_max_left _ _)) hne h hΩ c
  set s : 𝔼 → Finset κ := fun e ↦ states f (posHeight pos n c e) with hs
  have hμ (e : 𝔼) : ∑ x, ‖Φ x‖ ^ 2 * (1 + (f (x e) : ℝ)) ^ D.a ≤ μ := by
    refine sum_mul_one_add_height_pow_le D hn1 ((le_max_right _ _).trans (le_max_left _ _))
      (fun M hM ↦ (hΩ.norm_cut_le e M hM).trans ?_) (fun l hl ↦ ?_) hΦ.norm_eq_one hd
    · rw [Real.exp_le_exp]
      have h1 : (1 : ℝ) ≤ D.tailPower := by
        exact_mod_cast (by unfold PlanarBounds.tailPower; omega : 1 ≤ D.tailPower)
      nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    · have h1 := posHeight_le_two_mul hn1 (hdist e)
      exact (h.mem_states.1 hl).trans (by exact_mod_cast h1)
  have hG := h.gap_terms hΩ.symmetry hΦ
  have hham := h.hamiltonian_rangeInteraction hS s
  have hpin (Q' : IntRect) (hQ' : IsSafe Λ A (2 * D.R + 11) Q') : Entropy.HasInvariantPins
      ((hΩ.symmetry.boxSymmetry (posHeight pos n c)).group pos).toOnsite (groupVector pos Φ)
        (rectRegion A Q') (L * Q'.size) := by
    refine (h.hasInvariantPins hΩ.symmetry hΦ.isInvariantVector hμ0 hμ _).mono ?_
    have h1 : ((edgeBoundary (planeDomainGraph Λ) (rectRegion A Q')).card : ℝ) ≤
        48 * Q'.size := by
      exact_mod_cast TNLean.PEPS.AreaLaw.card_edgeBoundary_rectRegion_le_of_disjoint Λ A Q'
        (Finset.disjoint_left.2 fun x hx hx' ↦ by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx'
          obtain ⟨e, he, hz⟩ := Finset.mem_biUnion.1 hz
          have h2 := hQ' e he z (Sym2.mem_toFinset.1 hz) _ hx
          simp [supDist] at h2)
    have h2 : 0 ≤ D.logStates * μ := mul_nonneg D.logStates_nonneg hμ0
    calc _ ≤ D.b * (2 * D.supportCard * (48 * (Q'.size : ℝ))) * (D.logStates * μ) := by gcongr
      _ = _ := by rw [hLdef]; ring
  have h1 := SubvolumeLaw.regionEntropy_le_constant_mul_rpow_of_invariantGap hΔ2 (by omega)
    (h.rangeInteraction s) (h.hasProductTerms_rangeInteraction hprod s) hG.norm_eq_one
    hG.isInvariantVector (E₀ := E) (by rw [hham]; exact hG.eigen) (by rw [hham]; exact hG.gap) hL
    hpin hs₀ (fun x ↦ (h.regionEntropy_site_le hΦ.norm_eq_one hμ0 hμ x).trans (le_max_right _ _)) hQ
  have hr : (1 : ℝ) ≤ (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) :=
    Real.one_le_rpow (by exact_mod_cast Q.one_le_size) (by linarith)
  refine configEntropy_le_of_eventually hΩ1 ?_
  filter_upwards [eventually_ge_atTop s] with s' hs'
  have h2 := (abs_le.1 (Htr (sitesOver pos (rectRegion A Q)) (fun e _ ↦ hdist e) s' hs').1).2
  rw [← regionEntropy_groupVector Φ] at h2
  have h3 : ((n : ℝ) ^ (D.a + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn1))
  have h4 := mul_le_mul_of_nonneg_right hc1 (zero_le_one.trans hr)
  have h5 : (C + 1) * (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) =
      C * (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) +
        (Q.size : ℝ) ^ (1 + SubvolumeLaw.exponent D.R N' J' (Δ / 2)) := by ring
  rw [h5]
  linarith

/-- **A sub-volume law for planar Hamiltonians without a cutoff, from a gap on all functions.** For
all bounds `D`, every `J`, `N` and every gap `Δ > 0` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the
following property. Let `Ω` be a normalized ground state with a gap `Δ` on all states of a planar
Hamiltonian with the bounds `D`, on links in any finite region `Λ`, whose terms are sums of at most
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
  obtain ⟨m, Hm⟩ := exists_isPlanarGroundState D D.tailPower
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_configEntropy_le_rpow_of_groundState D J N hΔ m
  exact ⟨C, e₀, hC, h0, h1, fun h hΩ hprod A Q hQ ↦ H h (Hm h hΔ.le hΩ) hprod A Q hQ⟩

end LocalCutoff

end LGT

end
