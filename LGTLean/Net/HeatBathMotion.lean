/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainEntropy
import LGTLean.Net.HeatBathBarrier

/-!
# Local heat-bath estimates from small symmetry transformations

Suppose every group element is a product of `n` small steps. The action of
one step on any subset of the support changes the weight by at most a factor
`L`. Move one site at a time. Since each *completed*
action preserves the law, the weight ratio is paid only once.

For a local symmetry this controls the orthogonal complement of the invariant
functions. For a symmetry with large support it can be applied to a projection
onto an exterior algebra, where only one site moves.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [PreconnectedSpace G]

private theorem exists_pow_cover {U : Set G} (ho : IsOpen U) (hu : 1 ∈ U) :
    ∃ n : ℕ, 0 < n ∧ (Set.univ : Set G) ⊆ U ^ n := by
  let V (n : ℕ) := U ^ (n + 1)
  have hv (n) : IsOpen (V n) := by
    unfold V
    rw [pow_succ]
    exact ho.mul_left
  have hm : Monotone V := monotone_nat_of_le_succ fun n x hx ↦ by
    change x ∈ U ^ (n + 1 + 1)
    rw [pow_succ]
    exact Set.mem_mul.mpr ⟨x, hx, 1, hu, mul_one _⟩
  have hc : IsClosed (⋃ n, V n) := by
    refine ⟨isOpen_iff_forall_mem_open.mpr fun x hx ↦
      ⟨{x} * U⁻¹, ?_, ho.inv.mul_left, Set.mem_mul.mpr
        ⟨x, rfl, 1, Set.mem_inv.mpr (by simpa), mul_one _⟩⟩⟩
    intro y hy hy'
    obtain ⟨_, rfl : _ = x, z, hz, rfl⟩ := Set.mem_mul.mp hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy'
    apply hx
    apply Set.mem_iUnion.mpr
    refine ⟨n + 1, ?_⟩
    unfold V
    rw [pow_succ]
    exact Set.mem_mul.mpr ⟨_, hn, z⁻¹, Set.mem_inv.mp hz, mul_inv_cancel_right _ _⟩
  have h₁ : (⋃ n, V n).Nonempty := ⟨1, Set.mem_iUnion.mpr ⟨0, by simpa [V]⟩⟩
  have hall := IsClopen.eq_univ ⟨hc, isOpen_iUnion hv⟩ h₁
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover V hv hall.ge hm.directed_le
  exact ⟨n + 1, Nat.succ_pos _, hn⟩

/-- Every rotation is a product of uniformly many steps. The steps can be required
to be small even after conjugation or inversion, as needed for a vertex action. -/
theorem exists_small_product {V : Set G} (ho : IsOpen V) (h₁ : 1 ∈ V) :
    ∃ n : ℕ, 0 < n ∧ ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, (∀ x : G, x⁻¹ * h * x ∈ V) ∧ h⁻¹ ∈ V := by
  let F (p : G × G) := p.2⁻¹ * p.1 * p.2
  have hf : Continuous F := (continuous_snd.inv.mul continuous_fst).mul continuous_snd
  have hu : ({1} : Set G) ×ˢ Set.univ ⊆ F ⁻¹' V := by
    rintro ⟨x, y⟩ ⟨rfl : x = 1, _⟩
    simpa [F]
  obtain ⟨u, v, ho', -, h₀, hv, hu'⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (ho.preimage hf) hu
  let U := u ∩ V⁻¹
  have hone : 1 ∈ U := ⟨h₀ rfl, Set.mem_inv.mpr (by simpa)⟩
  obtain ⟨n, hn, hall⟩ := exists_pow_cover (ho'.inter ho.inv) hone
  refine ⟨n, hn, fun g ↦ ?_⟩
  have h := hall (Set.mem_univ g)
  clear hall hn
  induction n generalizing g with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    exact ⟨[], rfl, h.symm, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
    obtain ⟨l, hl, hp, hm⟩ := ih y hy
    refine ⟨x :: l, by simp [hl], by simp [hp], fun t ht ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨fun z ↦ hu' (show (t, z) ∈ u ×ˢ v from ⟨hx.1, hv (Set.mem_univ _)⟩),
        Set.mem_inv.mp hx.2⟩
    · exact hm _ ht

end LGT.HeatBath

namespace LGT.HeatBath.Weight.Symmetry

variable {E G H : Type*} [TopologicalSpace G] [MeasurableSpace G] [DecidableEq E]
  [Group H] [TopologicalSpace H] {μ : E → Measure G} {W : Weight E G}
  {M S A B : Finset E} {U : Weight E G} (σ : Symmetry μ W H M) {n : ℕ} {L K : ℝ}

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
def SmallSteps (U : Weight E G) (S : Finset E) (n : ℕ) (L : ℝ) : Prop :=
  ∀ g : H, ∃ l : List H, l.length = n ∧ l.prod = g ∧
    ∀ h ∈ l, ∀ B ⊆ S, ∀ x, U.val x ≤ L * U.val (σ.move B h x)

/-- For Boltzmann weights, right translations in a common neighbourhood of the
identity suffice. Factorizations are needed only for the moving coordinates. -/
theorem smallSteps_of_action [Group G] {D : (E → G) → ℝ} {V : Set G} {β c δ ε : ℝ}
    (hβ : 0 ≤ β) (hW : ∀ x, U.val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (he : #S * δ ≤ ε)
    (hr : ∀ g : H, ∃ l : List H, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, ∀ e ∈ S, ∀ x, x⁻¹ * σ.act e h x ∈ V) :
    σ.SmallSteps U S n (Real.exp (β * ε)) := by
  intro g
  obtain ⟨l, hl, hp, hh⟩ := hr g
  refine ⟨l, hl, hp, fun h h₀ B hB x ↦ ?_⟩
  have ha : AgreeOff B x (σ.move B h x) :=
    fun i hi ↦ (piecewise_eq_of_notMem _ _ _ hi).symm
  have hv (i : E) (hi : i ∈ B) : (x i)⁻¹ * σ.move B h x i ∈ V := by
    simp only [move, ContinuousMap.coe_mk, piecewise_eq_of_mem _ _ _ hi]
    exact hh h h₀ i (hB hi) (x i)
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
private theorem sq_move_le (h : H) (hb : ∀ x, U.val x ≤ L * U.val (σ.move B h x))
    (f : C(E → G, ℝ)) : U.sq μ (f.comp (σ.move B h)) ≤ L * U.sq μ f := by
  have hp := σ.move_preserving h B
  have he : mean μ ((U.val * f ^ 2).comp (σ.move B h)) = U.sq μ f := by
    let g := U.val * f ^ 2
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
    (hb : ∀ B ⊆ S, ∀ x, U.val x ≤ L * U.val (σ.move B h x)) :
    ∃ u : E → C(E → G, ℝ), f - f.comp (σ.move S h) = ∑ i ∈ S, u i ∧
      ∀ i ∈ S, U.sq μ (u i) ≤ 4 * L * U.energy μ {i} f := by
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
      let g := U.proj μ {i} f
      have hg : g.comp a = g.comp b := by
        ext x
        simp only [ContinuousMap.comp_apply]
        exact U.proj_off μ {i} f (x := a x) (y := b x) (by
          intro j hj
          have hne : j ≠ i := by simpa using hj
          simp [a, b, move, hne])
      have heq : v = (f - g).comp a - (f - g).comp b := by
        ext x
        have h' : g (a x) = g (b x) := DFunLike.congr_fun hg x
        simp [v, h']
      rw [heq]
      refine (U.sq_sub_le μ _ _).trans ?_
      have h₁ := σ.sq_move_le h (hb B (subset_insert _ _)) (f - g)
      have h₂ := σ.sq_move_le h (hb _ subset_rfl) (f - g)
      refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      change 2 * (L * U.energy μ {i} f + L * U.energy μ {i} f) ≤ _
      exact le_of_eq (by ring)
    · rw [Function.update_of_ne (by rintro rfl; contradiction)]
      exact hu' _ hi

omit [T2Space G] [DecidableEq E] in
private theorem sq_add_scaled (W : Weight E G) (μ : E → Measure G)
    [∀ e, IsProbabilityMeasure (μ e)] (f g : C(E → G, ℝ)) (r : ℝ) :
    r * W.sq μ (f + g) ≤ (r + 1) * (W.sq μ f + r * W.sq μ g) := by
  unfold sq
  change r • mean μ _ ≤ (r + 1) • (mean μ _ + r • mean μ _)
  rw [← map_smul, ← map_smul, ← map_add, ← map_smul]
  refine mean_mono μ (ContinuousMap.le_def.mpr fun x ↦ ?_)
  simp only [mul_apply, pow_apply, add_apply, smul_apply, smul_eq_mul]
  nlinarith only [mul_nonneg (W.pos x).le (_root_.sq_nonneg (f x - r * g x))]

omit [T2Space G] in
private theorem sq_prod_le {l : List H} (hn : 0 < l.length) (f : C(E → G, ℝ))
    {R : ℝ} (hb : ∀ h ∈ l, W.sq μ (f - f.comp (σ.move M h)) ≤ R) :
    W.sq μ (f - f.comp (σ.move M l.prod)) ≤ (l.length : ℝ) ^ 2 * R := by
  induction l with
  | nil => simp at hn
  | cons h l ih =>
    have h₁ := hb h List.mem_cons_self
    rcases Nat.eq_zero_or_pos l.length with h₀ | h₀
    · obtain rfl := List.length_eq_zero_iff.mp h₀
      simpa using h₁
    let v := f - f.comp (σ.move M l.prod)
    let u := (f - f.comp (σ.move M h)).comp (σ.move M l.prod)
    have hv : W.sq μ v ≤ (l.length : ℝ) ^ 2 * R :=
      ih h₀ fun t ht ↦ hb _ (List.mem_cons_of_mem _ ht)
    have hu : W.sq μ u ≤ R := (σ.sq_move_support_le _ _).trans h₁
    have he : f - f.comp (σ.move M (h :: l).prod) = v + u := by
      have hh (x) : σ.shift (h * l.prod) x = σ.shift h (σ.shift l.prod x) :=
        funext fun e ↦ σ.mul e _ _ _
      ext x
      simp only [List.prod_cons, v, u, sub_apply, add_apply, ContinuousMap.comp_apply,
        move_support, hh]
      abel
    have hp : 0 < (l.length : ℝ) := Nat.cast_pos.mpr h₀
    rw [he, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hp
    refine (sq_add_scaled W μ v u l.length).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (add_le_add hv (mul_le_mul_of_nonneg_left hu hp.le)) (by positivity)).trans_eq (by ring)

/-- Small steps control the full move. Sites ignored by the test
function need not be included in the estimate. The comparison of weights is
required only on functions ignoring the coordinates in `A`. -/
theorem sq_sub_move_le (hn : 0 < n) (hs : σ.SmallSteps U S n L)
    (hcomp : ∀ f, Off A f → W.sq μ f ≤ U.sq μ f)
    {f : C(E → G, ℝ)} (hA : Off A f) (hf : Off (M \ S) f) (g : H) :
    W.sq μ (f - f.comp (σ.move M g)) ≤
      4 * n ^ 2 * (#S : ℝ) * L * ∑ e ∈ S, U.energy μ {e} f := by
  obtain ⟨l, hl, rfl, hb⟩ := hs g
  subst n
  rw [show 4 * (l.length : ℝ) ^ 2 * #S * L * (∑ e ∈ S, U.energy μ {e} f) =
    (l.length : ℝ) ^ 2 * (4 * #S * L * ∑ e ∈ S, U.energy μ {e} f) by ring]
  apply σ.sq_prod_le hn f
  · intro h hh
    refine (hcomp _ (hA.sub ?_)).trans ?_
    · intro x y hxy
      simp only [ContinuousMap.comp_apply, move_support]
      exact hA fun e he ↦ congrArg (σ.act e h) (hxy e he)
    obtain ⟨u, hu, hv⟩ := σ.move_differences f h (hb h hh)
    rw [σ.move_fixed hf] at hu
    rw [hu]
    have h' := (U.sq_sum_le μ S u).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum hv) (Nat.cast_nonneg _))
    rw [← mul_sum] at h'
    exact h'.trans_eq (by ring)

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
theorem sq_sub_average_le (hn : 0 < n) (hs : σ.SmallSteps U S n L)
    (hcomp : ∀ f, Off A f → W.sq μ f ≤ U.sq μ f)
    {f : C(E → G, ℝ)} (hA : Off A f) (hf : Off (M \ S) f) :
    W.sq μ (f - σ.average ν f) ≤
      4 * n ^ 2 * (#S : ℝ) * L * ∑ e ∈ S, U.energy μ {e} f := by
  let R := 4 * n ^ 2 * (#S : ℝ) * L * ∑ e ∈ S, U.energy μ {e} f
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
      have h' := σ.sq_sub_move_le hn hs hcomp hA hf h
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
    (hn : 0 < n) (hs : σ.SmallSteps W M n L) (hb : 4 * n ^ 2 * (#M : ℝ) * L ≤ K) :
    W.Poincare μ (insert e A) K := by
  refine σ.poincare_insert_of_orbit ν ht hm hK ha ?_
  intro f
  have ho : Off (M \ M) (f - σ.average ν f) := by
    rw [sdiff_self]
    exact fun _ _ h ↦ congrArg _ (funext fun i ↦ h i (by simp))
  have h := σ.sq_sub_average_le ν hn hs (fun _ _ ↦ le_rfl) ho ho
  rw [average_sub_average, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb
    (sum_nonneg fun _ _ ↦ W.energy_nonneg μ _ _))


omit [DecidableEq E] [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)]
  [SecondCountableTopology H] in
private theorem average_root (F : Weight E G) :
    ∃ D : Weight E G, σ.Fixed D.val ∧ D.root = σ.average ν F.root := by
  let u := σ.average ν F.root
  have hu (x : E → G) : 0 < u x := by
    let g (h : H) := F.root (σ.shift h x)
    have hc : Continuous g :=
      F.root.continuous.comp (σ.continuous_shift.comp (continuous_id.prodMk continuous_const))
    have hp (h : H) : 0 < g h := Real.sqrt_pos.mpr (F.pos _)
    apply (integral_pos_iff_support_of_nonneg (fun h ↦ (hp h).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun h ↦ (hp h).ne',
      measure_univ]
    exact one_pos
  refine ⟨⟨u ^ 2, fun x ↦ pow_pos (hu x) _⟩, ?_, ?_⟩
  · intro h x
    exact congrArg (fun s : ℝ ↦ s ^ 2) (σ.average_fixed ν F.root h x)
  · ext x
    exact Real.sqrt_sq (hu x).le

omit [SecondCountableTopology H] in
/-- For the conditional square root, the cost of inserting a site can be
bounded by the distance from the invariant part of the original square root. -/
theorem root_insert_le {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) (F : Weight E G) :
    W.sq μ ((W.cond μ A F).root - (W.cond μ (insert e A) F).root) ≤
      2 * W.sq μ (F.root - σ.average ν F.root) := by
  obtain ⟨D, hd, hD⟩ := σ.average_root ν F
  let X := W.cond μ A F
  have hx := W.cond_off μ A F
  have hy : Off (insert e A) (W.cond μ A D).val :=
    σ.off_insert ht hm (σ.proj_fixed hd A) (W.cond_off μ A D)
  have h := W.sq_root_cond_le μ X (subset_insert e A)
  rw [W.cond_fixed μ hx, show W.cond μ (insert e A) X = W.cond μ (insert e A) F from
    W.cond_cond μ (subset_insert e A) F] at h
  rw [← hD]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((W.energy_le μ _ (off_root hy)).trans (W.root_distance_cond_le μ F D A)) (by norm_num))

include ν in
/-- **Small symmetry steps for entropy.** It suffices to move along the orbit.
A one-site ratio is only charged logarithmically. -/
theorem entropy_insert_of_smallSteps {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (he : e ∈ M) (hm : M ⊆ insert e A) {r : ℝ} (hr : 1 ≤ r)
    (hc : W.Cut {e} {e} r) (hn : 0 < n) (hL : 0 ≤ L) (hs : σ.SmallSteps W M n L)
    (F : Weight E G) :
    W.entropy μ (insert e A) F ≤ W.entropy μ A F +
      (2 + 64 * (1 + 2 * Real.log r) * n ^ 2 * (#M : ℝ) * L) *
        ∑ i ∈ M, W.entropy μ {i} F := by
  have hl := Real.log_nonneg hr
  have hu : W.Cut A {e} r := by
    obtain ⟨P, Q, hp, hq, hw⟩ := hc
    refine ⟨⟨P.val * Q.val, fun x ↦ mul_pos (P.pos x) (Q.pos x)⟩,
      ⟨1, fun _ ↦ one_pos⟩, hp.mul hq, Off.one _, fun x ↦ ?_⟩
    simpa only [mul_apply, one_apply, mul_one] using hw x
  have hi := hu.entropy_split_of_hellinger μ hr F
  rw [union_singleton] at hi
  have h₀ : Off (M \ M) F.root := by
    rw [sdiff_self]
    exact fun _ _ h ↦ congrArg _ (funext fun i ↦ h i (by simp))
  have h₁ := σ.sq_sub_average_le ν hn hs (fun _ _ ↦ le_rfl) h₀ h₀
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := M) (fun _ _ ↦ W.energy_root_le_entropy μ F _)) (by positivity))
  have h₃ := (σ.root_insert_le ν ht hm F).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have h₄ := single_le_sum (s := M) (f := fun i ↦ W.entropy μ {i} F)
    (fun _ _ ↦ W.entropy_nonneg μ F _) he
  apply hi.trans
  linarith only [h₄, mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 8 * (1 + 2 * Real.log r))]

include ν in
/-- Insert a site using a symmetry of arbitrarily large support. After projecting
out the old region, the action only has to be performed on one coordinate. This
costs a factor independent of the size of the symmetry support. The symmetry
may belong to another law, provided the marginals off `A` are comparable. -/
theorem poincare_insert_of_one_move {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    {q : ℝ} (hq : 0 ≤ q) (hcomp : ∀ f, Off A f →
      W.sq μ f ≤ U.sq μ f ∧ U.sq μ f ≤ q * W.sq μ f)
    (hm : M ⊆ insert e A) (hK : 1 ≤ K) (ha : U.Poincare μ A K)
    (hn : 0 < n) (hs : σ.SmallSteps U {e} n L) (hL : 0 ≤ L) :
    U.Poincare μ (insert e A) ((1 + 16 * n ^ 2 * q * L) * K) := by
  intro f
  let g := U.proj μ A f
  let R := ∑ i ∈ insert e A, U.energy μ {i} f
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ U.energy_nonneg μ _ _
  have hA : U.energy μ A f ≤ K * R := (ha f).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ ↦ U.energy_nonneg μ _ _))
    (zero_le_one.trans hK))
  have he : U.energy μ {e} f ≤ K * R := by
    refine le_trans ?_ (le_mul_of_one_le_left hR hK)
    exact single_le_sum (f := fun i ↦ U.energy μ {i} f) (fun _ _ ↦ U.energy_nonneg μ _ _)
      (mem_insert_self _ _)
  have hg : Off A g := U.proj_off μ _ _
  have hg' : Off (insert e A) (σ.average ν g) := by
    apply σ.off_insert ht hm (σ.average_fixed ν g)
    intro x y h
    refine integral_congr_ae (.of_forall fun t ↦ hg fun i hi ↦ ?_)
    exact congrArg (σ.act i t) (h i hi)
  have hs' := σ.sq_sub_average_le ν hn hs (fun u hu ↦ (hcomp u hu).1) hg (hg.subset (by
    intro i hi
    exact (mem_insert.mp (hm (mem_sdiff.mp hi).1)).resolve_left
      (fun h ↦ (mem_sdiff.mp hi).2 (mem_singleton.mpr h))))
  rw [card_singleton, Nat.cast_one, mul_one, sum_singleton] at hs'
  have hb := (hcomp _ (hg.sub (hg'.subset (subset_insert _ _)))).2.trans
    (mul_le_mul_of_nonneg_left hs' hq)
  rw [← mul_assoc] at hb
  have h₁ : U.energy μ {e} g ≤ 2 * (U.energy μ {e} f + U.energy μ A f) := by
    refine (U.energy_le μ g (U.proj_off μ {e} f)).trans ?_
    have h := U.sq_sub_le μ (f - U.proj μ {e} f) (f - g)
    rw [sub_sub_sub_cancel_left] at h
    exact h
  rw [← U.energy_add_energy_proj μ (subset_insert e A)]
  refine (add_le_add hA ((U.energy_le μ g hg').trans (hb.trans
    (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add he hA) (by norm_num))) (by positivity))))).trans_eq ?_
  change _ = (1 + 16 * n ^ 2 * q * L) * K * R
  ring

end LGT.HeatBath.Weight.Symmetry

namespace LGT.HeatBath.Weight

variable {E G : Type*} [TopologicalSpace G] [MeasurableSpace G] [DecidableEq E]
  [Group G] [IsTopologicalGroup G] [BorelSpace G]
  {W : Weight E G} {e : E} (ν : Measure G) [ν.IsMulRightInvariant]

/-- A weight independent of a coordinate has a right action there. -/
private def rightAt (h : Off {e} W.val) : Symmetry (fun _ ↦ ν) W G {e} where
  act i g x := if i = e then x * g⁻¹ else x
  continuous i := by
    by_cases hi : i = e
    · simp only [hi, ↓reduceIte]
      exact continuous_snd.mul continuous_fst.inv
    · simp only [hi, ↓reduceIte]
      exact continuous_snd
  mul i g k x := by by_cases hi : i = e <;> simp [hi, mul_assoc]
  fixed i hi g x := ite_eq_right (by simpa using hi)
  preserving i g := by
    by_cases hi : i = e
    · simpa [hi] using measurePreserving_mul_right ν g⁻¹
    · simp only [hi, ↓reduceIte]
      exact MeasurePreserving.id ν
  invariant g x := h fun i hi ↦ ite_eq_right (by simpa using hi)

variable [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsProbabilityMeasure ν] {A J : Finset E} {n : ℕ} {K q β c δ : ℝ}

/-- Insert a coordinate whose marginal, after integrating out part of `A`, is
within a factor `q` of Haar. Only the cost of an individual small step is
estimated in the original weight. In particular the ratio of the largest to
smallest *conditional* one-site densities need not be small. -/
theorem Poincare.insert_of_marginal {D : (E → G) → ℝ} {V : Set G}
    (ha : W.Poincare (fun _ ↦ ν) A K) (hK : 1 ≤ K)
    (hJ : J ⊆ A) (hc : (W.marginal (fun _ ↦ ν) J).Cut {e} {e} q) (hq : 0 ≤ q)
    (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, h⁻¹ ∈ V) :
    W.Poincare (fun _ ↦ ν) (insert e A) ((1 + 16 * n ^ 2 * q * Real.exp (β * δ)) * K) := by
  let μ : E → Measure G := fun _ ↦ ν
  obtain ⟨F, B, hf, hb, hv⟩ := hc
  let Z : Weight E G := ⟨F.val * B.val, fun x ↦ mul_pos (F.pos x) (B.pos x)⟩
  let σ := rightAt (W := Z) ν (hf.mul hb)
  have ht (a b : G) : ∃ h, σ.act e h a = b :=
    ⟨b⁻¹ * a, by simp [σ, rightAt]⟩
  have hcomp (f : C(E → G, ℝ)) (ho : Off A f) :
      Z.sq μ f ≤ W.sq μ f ∧ W.sq μ f ≤ q * Z.sq μ f := by
    rw [← W.sq_marginal μ (ho.subset hJ)]
    refine ⟨?_, (W.marginal μ J).sq_le_mul μ (U := Z) (fun x ↦ (hv x).2) f⟩
    have h (x) : Z.val x ≤ 1 * (W.marginal μ J).val x := by
      rw [one_mul]
      exact (hv x).1
    simpa using Z.sq_le_mul μ h f
  refine σ.poincare_insert_of_one_move ν ht hq hcomp (singleton_subset_iff.mpr
    (mem_insert_self _ _)) hK ha hn ?_ (Real.exp_pos _).le
  refine σ.smallSteps_of_action hβ hW hD hδ (by simp) fun g ↦ ?_
  obtain ⟨l, hl, hp, hh⟩ := hr g
  refine ⟨l, hl, hp, fun t ht' i hi x ↦ ?_⟩
  obtain rfl := mem_singleton.mp hi
  simpa [σ, rightAt] using hh t ht'

end LGT.HeatBath.Weight
