/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CutExcitationNorm
import LGTLean.Reduction.ProductVacuum.EntropyBound
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# An area law for terms that are bounded in the trace norm across a cut

`LGTLean/Reduction/ProductVacuum/EntropyBound.lean` bounds the entropy of the ground vector of a
weakly perturbed product vacuum if the column sums of the terms are bounded. The multiplication by
a matrix element of a nonabelian gauge field has no bound of the column sums that is uniform in the
number of states of a link. Here the terms are bounded in two norms instead:

* in a block norm `Σ_I ‖P_I f‖_p`, for example for `p = 2`, which gives the ground vector and the
  gap;
* for the given set `A` of sites, in the norm `Σ_I ‖P_I f‖_1` with the trace norm across the cut
  along `A` (`LGT.ProductVacuum.excNorm_cut_mulVec_le` gives such bounds).

The dressing `T` is the limit of the iterates of the cluster equation, so it does not depend on the
norm, and the second bound estimates the same `T` once more. The conclusions are the same: the part
of `T` that is excited at a site and at a distance of `n` terms decays as `ρ^n`, and

`S(A) ≤ S_{1/2}(A) ≤ 2 ρ |∂A| / (k (1 - ρ D))`, `Σ_i s_i ≤ exp(ρ |∂A| / (k (1 - ρ D)))`

for the Schmidt coefficients `s_i` of the normalized ground vector. The constants depend neither on
`A` nor on the number of sites nor on the number of states of a site.

**Fermions.** The terms may be local for an exchange factor `σ` in place of being supported on their
sites, if `σ` factorizes along the cut on the central configurations
(`LGT.ProductVacuum.ExchangeFactor.FactorsAlong`). For fermions this holds in an order in which the
sites of `A` come first.

This file mentions no gauge theory; it belongs in QICLean.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.excSiteNorm_dressing_le` — the dressing is small in every
  norm of the blocks in which the terms are.
* `LGT.ProductVacuum.IsWeakPerturbationIn.excNorm_dressingWith_far_le` — the decay of the dressing.
* `LGT.ProductVacuum.cutNorm_dressed_le_excNorm` — the trace norm of a dressed
  vacuum across the cut.
* `LGT.ProductVacuum.IsWeakPerturbationIn.cutNorm_le_boundary_of_factorsAlong` — the area law, for
  an exchange factor that factorizes along the cut;
  `LGT.ProductVacuum.IsWeakPerturbationIn.cutNorm_le_boundary` — the case of terms supported on
  their sites.
-/

open ManyBody Metric
open scoped ENNReal Matrix

noncomputable section

/-- **A linear functional that attains a seminorm at a vector** and is bounded by it. -/
theorem Seminorm.exists_dual_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Seminorm ℂ V)
    (x : V) : ∃ φ : V →ₗ[ℂ] ℂ, (∀ y, ‖φ y‖ ≤ N y) ∧ φ x = N x := by
  by_cases hx : N x = 0
  · exact ⟨0, fun y ↦ by simp, by simp [hx]⟩
  have hx0 : x ≠ 0 := fun h ↦ hx (by rw [h, map_zero])
  let f : Module.Dual ℂ (Submodule.span ℂ {x}) :=
    (N x : ℂ) • (LinearEquiv.toSpanNonzeroSingleton ℂ V x hx0).symm.toLinearMap
  have hf : ∀ c : ℂ, f (LinearEquiv.toSpanNonzeroSingleton ℂ V x hx0 c) = N x * c := fun c ↦ by
    simp [f]
  obtain ⟨g, hg, hl⟩ := Module.Dual.exists_extension_of_le_seminorm (Submodule.span ℂ {x}) f
    (p := N) fun y ↦ by
      obtain ⟨c, rfl⟩ := (LinearEquiv.toSpanNonzeroSingleton ℂ V x hx0).surjective y
      rw [hf, LinearEquiv.toSpanNonzeroSingleton_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (apply_nonneg N x), map_smul_eq_mul, mul_comm]
  refine ⟨g, hl, ?_⟩
  have h1 := hg (LinearEquiv.toSpanNonzeroSingleton ℂ V x hx0 1)
  rw [hf, mul_one] at h1
  simpa using h1

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {lev : E → ℕ} {n : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Seminorm ℂ (L1 (Config X))}

/-! ### The dressing in another norm -/

section Exchange

variable {σ : ExchangeFactor o} {V : ι → Matrix (Config X) (Config X) ℂ} {Q : Type*}
  [AddCommGroup Q] {q : Config X → Q}

/-- **The dressing is small in every norm of the blocks in which the terms are small**, for any
exchange factor. -/
theorem IsWeakPerturbationIn.excSiteNorm_dressingWith_le
    (h : IsWeakPerturbationIn σ p ε S V Δ v k d) (hq : IsCentralCharge σ V q)
    (hν : IsExcitationNorm σ ν)
    (hV : ∀ i f, excNorm ν o (V i *ᵥ f) ≤ v * excNorm ν o f) {c : ι → ℂ} (hc : ‖c‖ < 1)
    (e : E) : excSiteNorm o ν (dressingWith σ ε V c) e ≤ 1 / (2 * k) := by
  have h1 : ∀ i (f : L1 (Config X)), excSeminorm ν o (ofMatrix (c i • V i) f) ≤
      v * excSeminorm ν o f := fun i f ↦ by
    have h2 : WithLp.ofLp (ofMatrix (c i • V i) f) =
        c i • (V i *ᵥ WithLp.ofLp f) := by
      rw [← Matrix.smul_mulVec]
      exact funext fun x ↦ ofMatrix_apply _ f x
    rw [excSeminorm_apply, excSeminorm_apply, h2, excNorm_smul]
    exact (mul_le_of_le_one_left (excNorm_nonneg ν o _)
      ((norm_le_pi_norm c i).trans hc.le)).trans (hV i _)
  have h2 : ∀ m e, excSiteNorm o ν (clusterIterateWith σ ε V m c) e ≤ 1 / (2 * k) := by
    intro m
    induction m with
    | zero =>
      intro e
      have h3 : weigh o (fun I ↦ if e ∈ I then (I.card : ℝ) else 0) (0 : Config X → ℂ) = 0 :=
        funext fun x ↦ mul_zero _
      rw [clusterIterateWith_zero, excSiteNorm, h3, excNorm_zero]
      positivity
    | succ m ih =>
      rw [clusterIterateWith_succ]
      exact h.excSiteNorm_clusterStep_le hν (fun i ↦ (h.isLocal i).smul (c i)) h1
        (hq.isCentralFun (hq.clusterIterateWith_eq_zero c m)) ih
  have hcont : Continuous fun T ↦ excSiteNorm o ν T e :=
    (continuous_excNorm ν o).comp
      (continuous_pi fun x ↦ continuous_const.mul (continuous_apply x))
  exact le_of_tendsto ((hcont.tendsto _).comp (h.tendsto_clusterIterateWith hq hc))
    (Filter.Eventually.of_forall fun m ↦ h2 m e)

end Exchange

/-- **The dressing is small in every norm of the blocks in which the terms are small.** -/
theorem IsWeakPerturbationIn.excSiteNorm_dressing_le
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hν : IsExcitationNorm (.trivial o) ν)
    (hΦ : ∀ i f, excNorm ν o (Φ.term i *ᵥ f) ≤ v * excNorm ν o f) {c : ι → ℂ} (hc : ‖c‖ < 1)
    (e : E) : excSiteNorm o ν (dressing o ε Φ c) e ≤ 1 / (2 * k) :=
  h.excSiteNorm_dressingWith_le (isCentralCharge_trivial _) hν hΦ hc e

/-- The part of a function that is excited at `e` is bounded by the weight at `e`. -/
theorem excNorm_weigh_le_excSiteNorm (T : Config X → ℂ) {e : E} {w : Finset E → ℝ}
    (hw : ∀ I, 0 ≤ w I) (hw' : ∀ I, w I ≤ if e ∈ I then 1 else 0) :
    excNorm ν o (weigh o w T) ≤ excSiteNorm o ν T e :=
  excNorm_weigh_mono ν o hw (fun I ↦ (hw' I).trans (by
    split_ifs with h
    · exact_mod_cast Finset.card_pos.2 ⟨e, h⟩
    · exact le_rfl)) T

open Classical in
/-- The sets of sites that contain `e` and a site of level at least `n`. -/
def farWeight (lev : E → ℕ) (e : E) (n : ℕ) (I : Finset E) : ℝ :=
  if e ∈ I ∧ ∃ e' ∈ I, n ≤ lev e' then 1 else 0

/-- **The decay of the dressing in another norm.** Let `lev` be a function of the sites that varies
by at most one on the support of every term and vanishes at `e`. The part of the dressing that is
excited at `e` and at a site of level at least `n` has norm at most `(1/(2k)) ρ^n`. -/
theorem IsWeakPerturbationIn.excNorm_dressingWith_far_le {σ : ExchangeFactor o}
    {V : ι → Matrix (Config X) (Config X) ℂ} {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (h : IsWeakPerturbationIn σ p ε S V Δ v k d) (hq : IsCentralCharge σ V q)
    (hν : IsExcitationNorm σ ν)
    (hV : ∀ i f, excNorm ν o (V i *ᵥ f) ≤ v * excNorm ν o f)
    (hlev : IsLevel S lev) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ) {e : E}
    (he : lev e = 0) :
    excNorm ν o (weigh o (farWeight lev e n) (dressingWith σ ε V c)) ≤ 1 / (2 * k) * ρ ^ n := by
  classical
  have hr : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ
  set w : Finset E → ℝ := farWeight lev e n with hw
  have hw0 : ∀ I, 0 ≤ w I := fun I ↦ by simp only [hw, farWeight]; split_ifs <;> norm_num
  have hw1 : ∀ I, w I ≤ if e ∈ I then 1 else 0 := fun I ↦ by
    simp only [hw, farWeight]
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd h1.1 h2, zero_le_one, le_rfl]
  -- a functional that attains the norm
  obtain ⟨φ, hφ, hφ1⟩ := (excSeminorm ν o).exists_dual_eq
    (WithLp.toLp 1 (weigh o w (dressingWith σ ε V c)))
  let ψ : (Config X → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun T := φ (WithLp.toLp 1 (weigh o w T))
      map_add' T T' := by rw [weigh_add, WithLp.toLp_add, map_add]
      map_smul' z T := by rw [weigh_smul, WithLp.toLp_smul, map_smul]; rfl }
  have hψ : ∀ T, ψ T = φ (WithLp.toLp 1 (weigh o w T)) := fun _ ↦ rfl
  have key := norm_le_mul_prod_of_shells (κ := Fin n) (r := ρ⁻¹) (M := 1 / (2 * k))
    (G := fun z ↦ ψ (dressingWith σ ε V (shellCouplings S lev c z))) (inv_pos.2 hρ0)
    (fun z hz ↦ ?_) (fun z j hz ↦ ?_) (fun z j hz hj ↦ ?_) (z := fun _ ↦ 1)
    (fun j ↦ by simpa using hr)
  · have h1 : ∏ _j : Fin n, (‖(1 : ℂ)‖ / ρ⁻¹) = ρ ^ n := by simp
    simp only [shellCouplings_one, h1] at key
    rwa [hψ, hφ1, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg _ _)] at key
  · have hc1 := norm_shellCouplings_lt hlev hρ0 hρ hc hz
    exact (hφ _).trans ((excNorm_weigh_le_excSiteNorm _ hw0 hw1).trans
      (h.excSiteNorm_dressingWith_le hq hν hV hc1 e))
  · refine ψ.differentiable.comp_differentiableOn (h.differentiableOn_dressingWith hq isOpen_ball
      (differentiable_shellCouplings_update c z j).differentiableOn fun w hw ↦ ?_)
    refine norm_shellCouplings_lt hlev hρ0 hρ hc fun j' ↦ ?_
    rcases eq_or_ne j' j with rfl | hj
    · simpa using hw
    · simpa [hj] using hz j'
  · have hs := h.dressingWith_split hq (norm_shellCouplings_lt hlev hρ0 hρ hc hz)
      (splitsAt_shellCouplings c hj)
    have h1 : weigh o w (dressingWith σ ε V (shellCouplings S lev c z)) = 0 := by
      funext x
      rw [weigh, Pi.zero_apply]
      by_contra h0
      have h2 : w (excited o x) ≠ 0 := fun h2 ↦ h0 (by rw [h2]; simp)
      obtain ⟨h3, e', h4, h5⟩ : e ∈ excited o x ∧ ∃ e' ∈ excited o x, n ≤ lev e' := by
        by_contra h6
        exact h2 (by simp only [hw, farWeight, ite_eq_right h6])
      rcases hs x (right_ne_zero_of_mul h0) with h6 | h6
      · have h7 := (Finset.mem_filter.1 (h6 h4)).2
        have := j.isLt
        omega
      · refine Finset.mem_compl.1 (h6 h3) ?_
        simp [he]
    rw [hψ, h1, WithLp.toLp_zero, map_zero]

/-! ### The entropy of a dressed vacuum -/

variable {A : Finset E}

/-- The trace norm across a cut is at least the Euclidean norm. -/
theorem norm_toLp_two_le_cutNorm (f : L1 (Config X)) :
    ‖WithLp.toLp 2 (WithLp.ofLp f)‖ ≤ cutNorm A f := by
  have h := seminorm_map_le_mul_cutNorm (A := A) (C := 1) (lpSeminorm 2)
    (LinearMap.id : L1 (Config X) →ₗ[ℂ] L1 (Config X)) (fun g h ↦ ?_) f
  · rwa [one_mul] at h
  · rw [one_mul]
    change ‖WithLp.toLp 2 (cutProduct g h)‖ ≤ _
    refine norm_toLp_le_mul (cutEquiv X A) (cutEquiv X A).injective.injOn fun x ↦ ?_
    rw [cutProduct, norm_mul]
    rfl

section Product

variable {σ : ExchangeFactor o} {σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e}
  {σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e}

omit [∀ e, Fintype (X e)] [DecidableEq E] [Fintype E] in
/-- The vacuum on the left has the factor one. -/
theorem _root_.LGT.ProductVacuum.ExchangeFactor.factor_vacuum_left (σ : ExchangeFactor o)
    (y : Config X) : σ.factor o y = 1 := by
  classical
  have hl : ∀ z, Apart o o z := fun z e ↦ Or.inl rfl
  have h1 := σ.cocycle o o y (hl o) (hl y) (hl y)
  have h2 : join o o y = y := by rw [join_comm o (hl y), join_vacuum]
  rw [h2, join_vacuum, σ.factor_vacuum, one_mul] at h1
  have h3 : σ.factor o y ≠ 0 := norm_ne_zero_iff.1 (by rw [σ.norm_factor]; exact one_ne_zero)
  exact (mul_eq_right₀ h3).1 h1

/-- Creation by the vacuum is the identity. -/
theorem creation_ket_vacuum (σ : ExchangeFactor o) : creation σ (WithLp.ofLp (ket o)) = 1 := by
  refine ext_ket fun y ↦ ?_
  have h1 : ∀ x, x ≠ o → (ket o : L1 (Config X)) x = 0 := fun x hx ↦ by
    rw [ket_apply, ite_eq_right hx]
  rw [creation_ket, Finset.sum_eq_single o (fun x _ hx ↦ by rw [h1 x hx, zero_smul]) (by simp),
    ket_apply, ite_eq_left rfl, one_smul, create_ket, ite_eq_left fun _ ↦ Or.inl rfl,
    σ.factor_vacuum_left, one_smul, join_comm o fun _ ↦ Or.inl rfl, join_vacuum]
  rfl

/-- **Without excitations across the cut the dressed vacuum is a product**, and the sum of its
Schmidt coefficients is its norm, for every exchange factor that factorizes along the cut. -/
theorem cutNorm_dressed_le_of_factorsAlong (hσ : σ.FactorsAlong A σA σB) {T : Config X → ℂ}
    (hTc : σ.IsCentralFun T) (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ) :
    cutNorm A (NormedSpace.exp (creation σ T) (ket o)) ≤
      ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o)))‖ := by
  set a : Config X → ℂ := fun x ↦ if excited o x ⊆ A then T x else 0 with ha
  set b : Config X → ℂ := fun x ↦ if excited o x ⊆ A then 0 else T x with hb
  have hab : T = a + b := by
    funext x
    simp only [ha, hb, Pi.add_apply]
    split_ifs <;> simp
  have hac : σ.IsCentralFun a := hTc.mono fun x hx ↦ (ite_ne_right_iff.1 hx).2
  have hbc : σ.IsCentralFun b := hTc.mono fun x hx ↦ (ite_ne_left_iff.1 hx).2.symm
  let glA : RegionConfig X A → Config X := fun y ↦ (cutEquiv X A).symm (y, fun e ↦ o e)
  let glB : ComplConfig X A → Config X := fun y ↦ (cutEquiv X A).symm (fun e ↦ o e, y)
  have hgl : ∀ (u : RegionConfig X A) (w : ComplConfig X A) (e : E),
      (cutEquiv X A).symm (u, w) e = if h : e ∈ A then u ⟨e, h⟩ else w ⟨e, h⟩ := fun _ _ _ ↦ rfl
  have ha1 : a = cutProduct (fun y ↦ a (glA y)) (WithLp.ofLp (ket fun e : {e // e ∉ A} ↦ o e)) := by
    funext x
    rw [cutProduct]
    change a x = a _ * ket _ _
    rw [ket_apply]
    split_ifs with h
    · have h1 : glA (fun e ↦ x e) = x := funext fun e ↦ by
        by_cases he : e ∈ A
        · simp [glA, hgl, he]
        · simpa [glA, hgl, he] using (congrFun h ⟨e, he⟩).symm
      rw [h1, mul_one]
    · rw [mul_zero]
      refine ite_eq_right fun hx ↦ h (funext fun e ↦ ?_)
      by_contra he
      exact e.property (hx ((mem_excited o).2 he))
  have hb1 : b = cutProduct (WithLp.ofLp (ket fun e : {e // e ∈ A} ↦ o e)) fun y ↦ b (glB y) := by
    funext x
    rw [cutProduct]
    change b x = ket _ _ * b _
    rw [ket_apply]
    split_ifs with h
    · have h1 : glB (fun e ↦ x e) = x := funext fun e ↦ by
        by_cases he : e ∈ A
        · simpa [glB, hgl, he] using (congrFun h ⟨e, he⟩).symm
        · simp [glB, hgl, he]
      rw [h1, one_mul]
    · rw [zero_mul]
      by_contra hx
      obtain ⟨h1, h2⟩ := ite_ne_left_iff.1 hx
      have h3 := (hT x h2.symm).resolve_left h1
      refine h (funext fun e ↦ ?_)
      by_contra he
      exact Finset.mem_compl.1 (h3 ((mem_excited o).2 he)) e.property
  let LB : L1 (ComplConfig X A) →L[ℂ] L1 (Config X) := LinearMap.toContinuousLinearMap
    { toFun h := WithLp.toLp 1 (cutProduct (WithLp.ofLp (ket fun e : {e // e ∈ A} ↦ o e))
        (WithLp.ofLp h))
      map_add' h h' := by ext x; simp [cutProduct, mul_add]
      map_smul' c h := by ext x; simp [cutProduct, mul_left_comm] }
  let LA (h : ComplConfig X A → ℂ) : L1 (RegionConfig X A) →L[ℂ] L1 (Config X) :=
    LinearMap.toContinuousLinearMap
      { toFun g := WithLp.toLp 1 (cutProduct (WithLp.ofLp g) h)
        map_add' g g' := by ext x; simp [cutProduct, add_mul]
        map_smul' c g := by ext x; simp [cutProduct, mul_assoc] }
  have h1 : NormedSpace.exp (creation σ b) (ket o) =
      LB (NormedSpace.exp (creation σB fun y ↦ b (glB y)) (ket fun e : {e // e ∉ A} ↦ o e)) := by
    have h2 : ket o = LB (ket fun e : {e // e ∉ A} ↦ o e) := ket_eq_cutProduct o A
    rw [h2]
    refine (exp_intertwine (J := LB) (fun f ↦ ?_) _).symm
    rw [hσ.creation_eq hbc]
    conv_rhs => rw [hb1]
    refine ((creation_cutProduct (σA := σA) (σB := σB) _ _ _ (WithLp.ofLp f)).trans ?_).symm
    change WithLp.toLp 1 (cutProduct (WithLp.ofLp (creation σA _ (ket _))) _) = _
    rw [creation_ket_vacuum]
    rfl
  set h := WithLp.ofLp
    (NormedSpace.exp (creation σB fun y ↦ b (glB y)) (ket fun e : {e // e ∉ A} ↦ o e)) with hh
  have h2 : NormedSpace.exp (creation σ T) (ket o) =
      LA h (NormedSpace.exp (creation σA fun y ↦ a (glA y)) (ket fun e : {e // e ∈ A} ↦ o e)) := by
    rw [hab, creation_add, exp_add_of_commute (commute_creation hac b), mul_apply_eq_comp, h1]
    change NormedSpace.exp (creation σ a) (LA h (ket fun e : {e // e ∈ A} ↦ o e)) = _
    refine (exp_intertwine (J := LA h) (fun f ↦ ?_) _).symm
    rw [hσ.creation_eq hac]
    conv_rhs => rw [ha1]
    refine ((creation_cutProduct (σA := σA) (σB := σB) _ (WithLp.ofLp f) _ h).trans ?_).symm
    rw [creation_ket_vacuum]
    rfl
  rw [h2]
  exact cutNorm_le_of_product fun x ↦ rfl

end Product

/-- **The sum of the Schmidt coefficients of a dressed vacuum** is at most its norm times
`e^{2τ}`, with `τ` the norm `Σ_I ‖P_I T‖_1` of the part of `T` across the cut. -/
theorem cutNorm_dressed_le_excNorm {σ : ExchangeFactor o}
    {σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e}
    {σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e}
    (hσ : σ.FactorsAlong A σA σB) {T : Config X → ℂ} (hTc : σ.IsCentralFun T) :
    cutNorm A (NormedSpace.exp (creation σ T) (ket o)) ≤
      Real.exp (2 * excNorm (cutSeminorm X A) o (crossing o A T)) *
        ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o)))‖ := by
  set c := crossing o A T with hc
  set r : Config X → ℂ := T - c with hr
  set τ := excNorm (cutSeminorm X A) o c with hτ
  have hτ0 : 0 ≤ τ := excNorm_nonneg _ _ _
  have hT : T = c + r := by rw [hr]; abel
  have hsplit : ∀ x, r x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ := fun x hx ↦ by
    by_contra h
    exact hx (by rw [hr, Pi.sub_apply, hc, crossing, ite_eq_right h, sub_self])
  have hcc : σ.IsCentralFun c := hTc.mono fun x hx ↦ (ite_ne_left_iff.1 hx).2.symm
  have hcn : σ.IsCentralFun (-c) := hcc.mono fun x hx ↦ neg_ne_zero.1 hx
  have hrc : σ.IsCentralFun r := hTc.mono fun x hx h0 ↦ hx (by
    rw [hr, Pi.sub_apply, hc, crossing, h0, ite_self, sub_zero])
  set ψ := NormedSpace.exp (creation σ T) (ket o) with hψ
  set φ := NormedSpace.exp (creation σ r) (ket o) with hφ
  have h1 : ψ = NormedSpace.exp (creation σ c) φ := by
    rw [hψ, hφ, ← mul_apply_eq_comp,
      ← exp_add_of_commute (commute_creation hcc r),
      ← creation_add, ← hT]
  have h2 : φ = NormedSpace.exp (creation σ (-c)) ψ := by
    have h3 : r = -c + T := by rw [hr]; abel
    rw [hψ, hφ, ← mul_apply_eq_comp,
      ← exp_add_of_commute (commute_creation hcn T),
      ← creation_add, ← h3]
  have h3 : ∀ f, cutSeminorm X A (creation σ c f) ≤ τ * cutSeminorm X A f :=
    (isExcitationNorm_cutSeminorm_of_factorsAlong hσ).seminorm_creation_le hcc
  have h3' : ∀ f, lpSeminorm 2 (creation σ (-c) f) ≤ τ * lpSeminorm 2 f := fun f ↦ by
    refine ((isExcitationNorm_lpSeminorm 2 σ).seminorm_creation_le hcn f).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ f)
    have h4 : -c = (-1 : ℂ) • c := by rw [neg_smul, one_smul]
    rw [h4, excNorm_smul, norm_neg, norm_one, one_mul]
    exact Finset.sum_le_sum fun I _ ↦ norm_toLp_two_le_cutNorm _
  have h4 : ‖WithLp.toLp 2 (WithLp.ofLp φ)‖ ≤ Real.exp τ * ‖WithLp.toLp 2 (WithLp.ofLp ψ)‖ := by
    have h5 := seminorm_exp_le (continuous_seminorm (lpSeminorm (X := X) 2)) hτ0 h3' ψ
    rwa [← h2] at h5
  calc cutNorm A ψ ≤ Real.exp τ * cutNorm A φ := by
        rw [h1]
        exact seminorm_exp_le (continuous_seminorm (cutSeminorm X A)) hτ0 h3 φ
    _ ≤ Real.exp τ * (Real.exp τ * ‖WithLp.toLp 2 (WithLp.ofLp ψ)‖) := by
        gcongr
        exact (cutNorm_dressed_le_of_factorsAlong hσ hrc hsplit).trans h4
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-- The entropy of a unit vector is at most twice the logarithm of a bound of the sum of its Schmidt
coefficients. The same holds for the Rényi entropy of order `1/2`. -/
theorem regionEntropy_le_of_cutNorm_le {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (h : cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) ≤ Real.exp t) :
    regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
      renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤ 2 * t := by
  set f : L1 (Config X) := WithLp.toLp 1 (WithLp.ofLp χ) with hf
  have hren := renyiEntropy_half_eq (cutMatrix A f) (regionState_isHermitian A χ)
    (regionState_eq_cutMatrix χ)
  refine ⟨(vonNeumannEntropy_le_two_mul_log_traceNorm (cutMatrix A f)
    (regionState_isHermitian A χ) (regionState_eq_cutMatrix χ)
    (trace_regionState_eq_one hχ)).trans hren.ge, ?_⟩
  rw [hren]
  rcases (show 0 ≤ cutNorm A f from apply_nonneg (cutSeminorm X A) f).eq_or_lt with h0 | h0
  · rw [show Matrix.traceNorm (cutMatrix A f) = 0 from h0.symm, Real.log_zero]
    linarith
  · have h5 := Real.log_le_log h0 h
    rw [Real.log_exp] at h5
    change 2 * Real.log (cutNorm A f) ≤ _
    linarith

/-- The sum of the Schmidt coefficients of a unit vector proportional to `e^{a†(T)} |o⟩`. -/
theorem cutNorm_normalized_le {σ : ExchangeFactor o}
    {σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e}
    {σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e}
    (hσ : σ.FactorsAlong A σA σB) {T : Config X → ℂ} (hTc : σ.IsCentralFun T)
    {χ : EuclideanSpace ℂ (Config X)}
    (hχ : ‖χ‖ = 1) {r : ℂ}
    (h : ∀ x, χ x = r * NormedSpace.exp (creation σ T) (ket o) x) :
    cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) ≤
      Real.exp (2 * excNorm (cutSeminorm X A) o (crossing o A T)) := by
  have h1 : (WithLp.toLp 1 (WithLp.ofLp χ) : L1 (Config X)) =
      r • NormedSpace.exp (creation σ T) (ket o) := by
    ext x
    rw [PiLp.smul_apply, smul_eq_mul, ← h x]
  have h3 := mul_le_mul_of_nonneg_left (cutNorm_dressed_le_excNorm hσ hTc)
    (norm_nonneg r)
  have h4 : ‖r‖ *
      ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o)))‖ = 1 := by
    rw [← norm_smul, ← hχ]
    congr 1
    ext x
    exact (h x).symm
  rw [h1, cutNorm_smul]
  refine h3.trans (le_of_eq ?_)
  rw [mul_left_comm, h4, mul_one]

/-! ### The area law -/

/-- The part of the dressing across the cut. -/
theorem IsWeakPerturbationIn.excNorm_crossing_dressingWith_le {σ : ExchangeFactor o}
    {σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e}
    {σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e}
    (hσ : σ.FactorsAlong A σA σB) {V : ι → Matrix (Config X) (Config X) ℂ} {Q : Type*}
    [AddCommGroup Q] {q : Config X → Q} (h : IsWeakPerturbationIn σ p ε S V Δ v k d)
    (hq : IsCentralCharge σ V q)
    (hV : ∀ i f, excNorm (cutSeminorm X A) o (V i *ᵥ f) ≤
      v * excNorm (cutSeminorm X A) o f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ) {m : E → ℕ}
    (hm : ∀ e ∈ A, ∃ lev : E → ℕ, IsLevel S lev ∧ lev e = 0 ∧ ∀ e' ∉ A, m e ≤ lev e') :
    excNorm (cutSeminorm X A) o (crossing o A (dressingWith σ ε V c)) ≤
      1 / (2 * k) * ∑ e ∈ A, ρ ^ m e := by
  classical
  choose! lev hlev h0 hout using hm
  have h1 : crossing o A (dressingWith σ ε V c) =
      weigh o (fun I ↦ if I ⊆ A ∨ I ⊆ Aᶜ then 0 else 1) (dressingWith σ ε V c) := by
    funext x
    rw [crossing, weigh]
    split_ifs <;> simp
  have hnn : ∀ (e : E) (I : Finset E), 0 ≤ farWeight (lev e) e (m e) I := fun e I ↦ by
    rw [farWeight]
    split_ifs <;> norm_num
  have h2 : excNorm (cutSeminorm X A) o (crossing o A (dressingWith σ ε V c)) ≤
      ∑ e ∈ A, excNorm (cutSeminorm X A) o
        (weigh o (farWeight (lev e) e (m e)) (dressingWith σ ε V c)) := by
    rw [h1, sum_excNorm_weigh _ o A fun e I ↦ hnn e I]
    refine excNorm_weigh_mono _ o (fun I ↦ by split_ifs <;> norm_num) (fun I ↦ ?_) _
    split_ifs with hI
    · exact Finset.sum_nonneg fun e _ ↦ hnn e I
    · push Not at hI
      obtain ⟨e', he', he'A⟩ := Finset.not_subset.1 hI.1
      obtain ⟨e, he, heA⟩ := Finset.not_subset.1 hI.2
      have heA' : e ∈ A := by simpa using heA
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun e ↦ farWeight (lev e) e (m e) I) (fun e _ ↦ hnn e I) heA')
      simp only [farWeight]
      rw [ite_eq_left ⟨he, e', he', hout e heA' e' he'A⟩]
  refine h2.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ h.excNorm_dressingWith_far_le hq
    (isExcitationNorm_cutSeminorm_of_factorsAlong hσ) hV
    (hlev e he) hρ0 hρ hc (h0 e he)

open Classical in
/-- **The area law for terms that are bounded in the trace norm across the cut.** Let the terms be a
weak perturbation of a product vacuum in a block norm, local for an exchange factor that factorizes
along the cut, such as the one of fermions in an order in which `A` comes first, and let them have
the same bound `v` in the norm `Σ_I ‖P_I f‖_1` for the cut along `A`. Let every site be in a common
term with at most `D` sites, itself included, and let the couplings be at most `ρ` with `ρ D < 1`.
Then the sum of the Schmidt coefficients of the normalized ground vector for the cut is at most
`exp(ρ |∂A| / (k (1 - ρ D)))`, with `∂A` the sites of `A` in a common term with a site outside. -/
theorem IsWeakPerturbationIn.cutNorm_le_boundary_of_factorsAlong {σ : ExchangeFactor o}
    {σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e}
    {σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e}
    (hσ : σ.FactorsAlong A σA σB) {V : ι → Matrix (Config X) (Config X) ℂ} {Q : Type*}
    [AddCommGroup Q] {q : Config X → Q} (h : IsWeakPerturbationIn σ p ε S V Δ v k d)
    (hq : IsCentralCharge σ V q)
    (hV : ∀ i f, excNorm (cutSeminorm X A) o (V i *ᵥ f) ≤
      v * excNorm (cutSeminorm X A) o f)
    {D : ℕ} (hD : ∀ e, (Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ D)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hρD : ρ * D < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ)
    {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1) {r : ℂ}
    (hr : ∀ x, χ x = r * NormedSpace.exp (creation σ (dressingWith σ ε V c)) (ket o) x) :
    cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) ≤
      Real.exp (ρ / (k * (1 - ρ * D)) * (termBoundary S A).card) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  refine (cutNorm_normalized_le hσ
    (h.isCentralFun_dressingWith hq (hc.trans_lt hρ)) hχ hr).trans (Real.exp_le_exp.2 ?_)
  have h1 : Filter.Tendsto (fun M : ℕ ↦ 1 / (2 * k : ℝ) *
      (ρ / (1 - ρ * D) * (termBoundary S A).card + A.card * ρ ^ M)) Filter.atTop
      (nhds (1 / (2 * k : ℝ) * (ρ / (1 - ρ * D) * (termBoundary S A).card + A.card * 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ).const_mul _ |>.const_add _).const_mul _
  have h2 : excNorm (cutSeminorm X A) o (crossing o A (dressingWith σ ε V c)) ≤ _ :=
    ge_of_tendsto' h1 fun M ↦ (h.excNorm_crossing_dressingWith_le hσ hq hV
      (m := termLevel S Aᶜ M) hρ0 hρ hc
      fun e _ ↦ ⟨termLevel S {e} M, isLevel_termLevel,
        termLevel_eq_zero (Finset.mem_singleton_self e), fun e' he' ↦
          termLevel_le (Finset.mem_compl.2 he')⟩).trans
      (mul_le_mul_of_nonneg_left (sum_pow_termLevel_le hD hρ0.le hρD M) (by positivity))
  refine (mul_le_mul_of_nonneg_left h2 zero_le_two).trans (le_of_eq ?_)
  have h3 : 1 - ρ * D ≠ 0 := by linarith
  field_simp
  ring

open Classical in
/-- **The area law for terms that are bounded in the trace norm across the cut**, for terms that are
supported on their sites: the case of the trivial exchange factor. -/
theorem IsWeakPerturbationIn.cutNorm_le_boundary
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hΦ : ∀ i f, excNorm (cutSeminorm X A) o (Φ.term i *ᵥ f) ≤
      v * excNorm (cutSeminorm X A) o f)
    {D : ℕ} (hD : ∀ e, (Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ D)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hρD : ρ * D < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ)
    {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1) {r : ℂ}
    (hr : ∀ x, χ x = r * NormedSpace.exp (creation (.trivial o) (dressing o ε Φ c)) (ket o) x) :
    cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) ≤
      Real.exp (ρ / (k * (1 - ρ * D)) * (termBoundary S A).card) :=
  h.cutNorm_le_boundary_of_factorsAlong (factorsAlong_trivial o A) (isCentralCharge_trivial _) hΦ hD
    hρ0 hρ hρD hc hχ hr

end ProductVacuum

end LGT

end
