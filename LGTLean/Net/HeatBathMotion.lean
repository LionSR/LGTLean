/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathBarrier

/-!
# Local heat-bath estimates from small symmetry transformations

Suppose every group element has an `n`-th root whose action, applied to any
subset of the support, changes the weight by at most a factor `L`. Move one
site at a time, and then repeat the root `n` times. Since each *completed*
action preserves the law, the weight ratio is paid only once.

For a local symmetry this controls the orthogonal complement of the invariant
functions. For a symmetry with large support it can be applied to a projection
onto an exterior algebra, where only one site moves.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath.Weight.Symmetry

variable {E G H : Type*} [TopologicalSpace G] [MeasurableSpace G] [DecidableEq E]
  [Group H] [TopologicalSpace H] {μ : E → Measure G} {W : Weight E G}
  {M S A B : Finset E} (σ : Symmetry μ W H M) {n : ℕ} {L K : ℝ}

/-- Apply an action on a subset of the coordinates. -/
def move (B : Finset E) (h : H) : C(E → G, E → G) :=
  ⟨fun x ↦ B.piecewise (σ.shift h x) x, by
    refine continuous_pi fun e ↦ ?_
    by_cases he : e ∈ B
    · simp only [piecewise_eq_of_mem _ _ _ he, shift]
      exact (σ.continuous e).comp (continuous_const.prodMk (continuous_apply e))
    · simp only [piecewise_eq_of_notMem _ _ _ he]
      exact continuous_apply e⟩

/-- Uniform control of the cost of a *partial* rotation in a small step. -/
def SmallSteps (S : Finset E) (n : ℕ) (L : ℝ) : Prop :=
  ∀ g : H, ∃ h : H, h ^ n = g ∧ ∀ B ⊆ S, ∀ x, W.val x ≤ L * W.val (σ.move B h x)

/-- For Boltzmann weights, right translations in a common neighbourhood of the
identity suffice. A root is needed only for the moving coordinates. -/
theorem smallSteps_of_action [Group G] {D : (E → G) → ℝ} {V : Set G} {β c δ ε : ℝ}
    (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (he : #S * δ ≤ ε)
    (hr : ∀ g : H, ∃ h : H, h ^ n = g ∧
      ∀ e ∈ S, ∀ x, x⁻¹ * σ.act e h x ∈ V) :
    σ.SmallSteps S n (Real.exp (β * ε)) := by
  intro g
  obtain ⟨h, hpow, hh⟩ := hr g
  refine ⟨h, hpow, fun B hB x ↦ ?_⟩
  have ha : AgreeOff B x (σ.move B h x) :=
    fun i hi ↦ (piecewise_eq_of_notMem _ _ _ hi).symm
  have hv (i : E) (hi : i ∈ B) : (x i)⁻¹ * σ.move B h x i ∈ V := by
    simp only [move, ContinuousMap.coe_mk, piecewise_eq_of_mem _ _ _ hi]
    exact hh i (hB hi) (x i)
  have ht := (le_abs_self _).trans ((hD.block ha hv).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hB)) hδ).trans he))
  rw [hW, hW, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht]) hβ

theorem move_support (h : H) (x : E → G) : σ.move M h x = σ.shift h x := by
  funext e
  by_cases he : e ∈ M
  · exact piecewise_eq_of_mem _ _ _ he
  · exact (piecewise_eq_of_notMem _ _ _ he).trans (σ.fixed e he h (x e)).symm

theorem move_empty (h : H) (x : E → G) : σ.move ∅ h x = x := by
  simp [move]

theorem move_fixed {f : C(E → G, ℝ)} (hf : Off (M \ S) f) (h : H) :
    f.comp (σ.move S h) = f.comp (σ.move M h) := by
  ext x
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, move_support]
  apply hf
  intro e he
  by_cases h' : e ∈ S
  · exact piecewise_eq_of_mem _ _ _ h'
  have hm : e ∉ M := fun h ↦ he (mem_sdiff.mpr ⟨h, h'⟩)
  exact (piecewise_eq_of_notMem _ _ _ h').trans (σ.fixed e hm h (x e)).symm

variable [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)]

omit [T2Space G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
private theorem move_preserving (h : H) (B : Finset E) :
    MeasurePreserving (σ.move B h) (Measure.pi μ) (Measure.pi μ) := by
  let T (e : E) (x : G) := if e ∈ B then σ.act e h x else x
  have ht (e : E) : MeasurePreserving (T e) (μ e) (μ e) := by
    by_cases he : e ∈ B
    · simpa [T, he] using σ.preserving e h
    · rw [show T e = id by funext x; simp [T, he]]
      exact MeasurePreserving.id (μ e)
  exact measurePreserving_pi μ μ ht

omit [T2Space G] in
private theorem sq_move_le (h : H) (hb : ∀ x, W.val x ≤ L * W.val (σ.move B h x))
    (f : C(E → G, ℝ)) : W.sq μ (f.comp (σ.move B h)) ≤ L * W.sq μ f := by
  have hp := σ.move_preserving h B
  have he : mean μ ((W.val * f ^ 2).comp (σ.move B h)) = W.sq μ f := by
    let g := W.val * f ^ 2
    exact (integral_map hp.measurable.aemeasurable
      g.continuous.aestronglyMeasurable).symm.trans
        (congrArg (fun ν ↦ ∫ x, g x ∂ν) hp.map_eq)
  rw [← he, sq, ← smul_eq_mul L, ← map_smul]
  refine mean_mono μ (ContinuousMap.le_def.mpr fun x ↦ ?_)
  simp only [mul_apply, pow_apply, ContinuousMap.comp_apply, smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (_root_.sq_nonneg _)

omit [T2Space G] in
private theorem sq_move_support_le (h : H) (f : C(E → G, ℝ)) :
    W.sq μ (f.comp (σ.move M h)) ≤ W.sq μ f := by
  have he (x) : W.val x ≤ 1 * W.val (σ.move M h x) := by
    rw [one_mul, move_support]
    exact (σ.invariant h x).ge
  simpa using σ.sq_move_le h he f

private theorem move_differences (f : C(E → G, ℝ)) (h : H)
    (hb : ∀ B ⊆ S, ∀ x, W.val x ≤ L * W.val (σ.move B h x)) :
    ∃ u : E → C(E → G, ℝ), f - f.comp (σ.move S h) = ∑ i ∈ S, u i ∧
      ∀ i ∈ S, W.sq μ (u i) ≤ 4 * L * W.energy μ {i} f := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, ?_, by simp⟩
    ext x
    simp [move_empty]
  | @insert e B he ih =>
    obtain ⟨u, hu, hu'⟩ := ih fun s hs ↦ hb s (hs.trans (subset_insert _ _))
    let a := σ.move B h
    let b := σ.move (insert e B) h
    let v := f.comp a - f.comp b
    refine ⟨Function.update u e v, ?_, ?_⟩
    · rw [sum_insert he, Function.update_self, sum_congr (s₁ := B) (g := u) rfl
        (fun i hi ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _), ← hu]
      unfold v a b
      abel
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [Function.update_self]
      let g := W.proj μ {i} f
      have hg : g.comp a = g.comp b := by
        ext x
        simp only [ContinuousMap.comp_apply]
        exact W.proj_off μ {i} f (x := a x) (y := b x) (by
          intro j hj
          have hne : j ≠ i := by simpa using hj
          simp [a, b, move, hne])
      have heq : v = (f - g).comp a - (f - g).comp b := by
        ext x
        have h' : g (a x) = g (b x) := DFunLike.congr_fun hg x
        simp [v, h']
      rw [heq]
      refine (W.sq_sub_le μ _ _).trans ?_
      have h₁ := σ.sq_move_le h (hb B (subset_insert _ _)) (f - g)
      have h₂ := σ.sq_move_le h (hb _ subset_rfl) (f - g)
      refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      change 2 * (L * W.energy μ {i} f + L * W.energy μ {i} f) ≤ _
      exact le_of_eq (by ring)
    · rw [Function.update_of_ne (by rintro rfl; contradiction)]
      exact hu' _ hi

omit [T2Space G] in
private theorem sq_pow_le (hn : 0 < n) (h : H) (f : C(E → G, ℝ)) :
    W.sq μ (f - f.comp (σ.move M (h ^ n))) ≤
      (n : ℝ) ^ 2 * W.sq μ (f - f.comp (σ.move M h)) := by
  let T (i : ℕ) := if i = 0 then f else f.comp (σ.move M (h ^ i))
  have hstep (i : ℕ) (_ : i ∈ range n) :
      W.sq μ (T i - T (i + 1)) ≤ W.sq μ (f - f.comp (σ.move M h)) := by
    by_cases hi : i = 0
    · simp [hi, T]
    have he : T i - T (i + 1) = (f - f.comp (σ.move M h)).comp (σ.move M (h ^ i)) := by
      ext x
      simp only [T, hi, Nat.succ_ne_zero, ↓reduceIte, sub_apply,
        ContinuousMap.comp_apply, move_support]
      rw [pow_succ']
      congr 1
      exact congrArg f (funext fun e ↦ σ.mul e h (h ^ i) _)
    rw [he]
    exact σ.sq_move_support_le _ _
  have hsum := W.sq_sum_le μ (range n) fun i ↦ T i - T (i + 1)
  rw [sum_range_sub' T, card_range, show T 0 = f by simp [T],
    show T n = f.comp (σ.move M (h ^ n)) by simp [T, hn.ne']] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_left (sum_le_sum hstep) (Nat.cast_nonneg _)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, pow_two, mul_assoc]

/-- A root with small cost controls the full move. Sites ignored by the test
function need not be included in the estimate. -/
theorem sq_sub_move_le (hn : 0 < n) (hs : σ.SmallSteps S n L)
    {f : C(E → G, ℝ)} (hf : Off (M \ S) f) (g : H) :
    W.sq μ (f - f.comp (σ.move M g)) ≤
      4 * n ^ 2 * (#S : ℝ) * L * ∑ e ∈ S, W.energy μ {e} f := by
  obtain ⟨h, rfl, hb⟩ := hs g
  obtain ⟨u, hu, hv⟩ := σ.move_differences f h hb
  rw [σ.move_fixed hf] at hu
  refine (σ.sq_pow_le hn h f).trans ?_
  rw [hu]
  have h' := (W.sq_sum_le μ S u).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum hv) (Nat.cast_nonneg _))
  rw [← mul_sum] at h'
  exact (mul_le_mul_of_nonneg_left h' (_root_.sq_nonneg _)).trans_eq (by ring)

variable [CompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (ν : Measure H) [IsProbabilityMeasure ν]

omit [Group H] [SecondCountableTopology H] in
private theorem sq_integral_le {f : H → ℝ} (hf : Continuous f) :
    (∫ h, f h ∂ν) ^ 2 ≤ ∫ h, f h ^ 2 ∂ν := by
  let m := ∫ h, f h ∂ν
  have hi : Integrable (fun h ↦ 2 * m * f h) ν :=
    (continuous_const.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun h ↦ f h ^ 2) ν :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hi.sub (integrable_const (m ^ 2))) hj (by
    intro h
    change 2 * m * f h - m ^ 2 ≤ f h ^ 2
    nlinarith [_root_.sq_nonneg (m - f h)])
  change (∫ h, 2 * m * f h - m ^ 2 ∂ν) ≤ ∫ h, f h ^ 2 ∂ν at h
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h
  exact (show m ^ 2 = 2 * m * m - m ^ 2 by ring).le.trans h

/-- The mean-square distance from the invariant part is controlled by the
single-site forms of the observable on the moving coordinates. -/
theorem sq_sub_average_le (hn : 0 < n) (hs : σ.SmallSteps S n L)
    {f : C(E → G, ℝ)} (hf : Off (M \ S) f) :
    W.sq μ (f - σ.average ν f) ≤
      4 * n ^ 2 * (#S : ℝ) * L * ∑ e ∈ S, W.energy μ {e} f := by
  let R := 4 * n ^ 2 * (#S : ℝ) * L * ∑ e ∈ S, W.energy μ {e} f
  let F (x : E → G) (h : H) := W.val x * (f x - f (σ.shift h x)) ^ 2
  have hc : Continuous (Function.uncurry F) :=
    (W.val.continuous.comp continuous_fst).mul (((f.continuous.comp continuous_fst).sub
      (f.continuous.comp (σ.continuous_shift.comp continuous_swap))).pow 2)
  have hi := hc.integrable_of_hasCompactSupport (μ := (Measure.pi μ).prod ν)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, ∫ h, F x h ∂ν ∂Measure.pi μ := by
      refine integral_mono
        ((W.val * (f - σ.average ν f) ^ 2).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hi.integral_prod_left ?_
      intro x
      have hx : Continuous fun h ↦ f (σ.shift h x) :=
        f.continuous.comp (σ.continuous_shift.comp (continuous_id.prodMk continuous_const))
      have h := sq_integral_le ν (f := fun h ↦ f x - f (σ.shift h x)) (continuous_const.sub hx)
      rw [integral_sub (integrable_const _) (hx.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, one_smul] at h
      change W.val x * (f x - σ.average ν f x) ^ 2 ≤
        ∫ h, W.val x * (f x - f (σ.shift h x)) ^ 2 ∂ν
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h (W.pos _).le
    _ = ∫ h, ∫ x, F x h ∂Measure.pi μ ∂ν := integral_integral_swap hi
    _ ≤ ∫ _ : H, R ∂ν := by
      refine integral_mono hi.integral_prod_right (integrable_const _) fun h ↦ ?_
      have he : σ.move M h = ⟨σ.shift h,
          σ.continuous_shift.comp (continuous_const.prodMk continuous_id)⟩ :=
        ContinuousMap.ext (σ.move_support h)
      have h' := σ.sq_sub_move_le hn hs hf h
      rw [he] at h'
      exact h'
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

variable [IsTopologicalGroup H] [ν.IsMulRightInvariant]

omit [DecidableEq E] [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)]
  [SecondCountableTopology H] in
private theorem average_sub_average (f : C(E → G, ℝ)) :
    σ.average ν (f - σ.average ν f) = 0 := by
  ext x
  have hc : Continuous fun h ↦ f (σ.shift h x) :=
    f.continuous.comp (σ.continuous_shift.comp (continuous_id.prodMk continuous_const))
  change (∫ h, f (σ.shift h x) - σ.average ν f (σ.shift h x) ∂ν) = 0
  simp_rw [σ.average_fixed ν f _ x]
  rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_self _

include ν in
/-- Apply a bounded number of small steps on the entire symmetry support.
There is no multiplicative loss when this insertion is repeated. -/
theorem poincare_insert_of_smallSteps {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) (hK : 0 ≤ K) (ha : W.Poincare μ A K)
    (hn : 0 < n) (hs : σ.SmallSteps M n L) (hb : 4 * n ^ 2 * (#M : ℝ) * L ≤ K) :
    W.Poincare μ (insert e A) K := by
  refine σ.poincare_insert_of_orbit ν ht hm hK ha ?_
  intro f
  have ho : Off (M \ M) (f - σ.average ν f) := by
    rw [sdiff_self]
    exact fun _ _ h ↦ congrArg _ (funext fun i ↦ h i (by simp))
  have h := σ.sq_sub_average_le ν hn hs ho
  rw [average_sub_average, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb
    (sum_nonneg fun _ _ ↦ W.energy_nonneg μ _ _))

include ν in
/-- Insert a site using a symmetry of arbitrarily large support. After projecting
out the old region, the action only has to be performed on one coordinate. This
costs a factor independent of the size of the symmetry support. -/
theorem poincare_insert_of_one_move {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) (hK : 1 ≤ K) (ha : W.Poincare μ A K)
    (hn : 0 < n) (hs : σ.SmallSteps {e} n L) (hL : 0 ≤ L) :
    W.Poincare μ (insert e A) ((1 + 16 * n ^ 2 * L) * K) := by
  intro f
  let g := W.proj μ A f
  let R := ∑ i ∈ insert e A, W.energy μ {i} f
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ W.energy_nonneg μ _ _
  have hA : W.energy μ A f ≤ K * R := (ha f).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ ↦ W.energy_nonneg μ _ _))
    (zero_le_one.trans hK))
  have he : W.energy μ {e} f ≤ K * R := by
    refine le_trans ?_ (le_mul_of_one_le_left hR hK)
    exact single_le_sum (f := fun i ↦ W.energy μ {i} f) (fun _ _ ↦ W.energy_nonneg μ _ _)
      (mem_insert_self _ _)
  have hg : Off A g := W.proj_off μ _ _
  have hg' : Off (insert e A) (σ.average ν g) := by
    apply σ.off_insert ht hm (σ.average_fixed ν g)
    intro x y h
    refine integral_congr_ae (.of_forall fun t ↦ hg fun i hi ↦ ?_)
    exact congrArg (σ.act i t) (h i hi)
  have hs' := σ.sq_sub_average_le ν hn hs (f := g) (hg.subset (by
    intro i hi
    exact (mem_insert.mp (hm (mem_sdiff.mp hi).1)).resolve_left
      (fun h ↦ (mem_sdiff.mp hi).2 (mem_singleton.mpr h))))
  rw [card_singleton, Nat.cast_one, mul_one, sum_singleton] at hs'
  have h₁ : W.energy μ {e} g ≤ 2 * (W.energy μ {e} f + W.energy μ A f) := by
    refine (W.energy_le μ g (W.proj_off μ {e} f)).trans ?_
    have h := W.sq_sub_le μ (f - W.proj μ {e} f) (f - g)
    rw [sub_sub_sub_cancel_left] at h
    exact h
  rw [← W.energy_add_energy_proj μ (subset_insert e A)]
  refine (add_le_add hA ((W.energy_le μ g hg').trans (hs'.trans
    (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add he hA) (by norm_num))) (by positivity))))).trans_eq ?_
  change _ = (1 + 16 * n ^ 2 * L) * K * R
  ring

end LGT.HeatBath.Weight.Symmetry
