/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathComparison

/-!
# Upper bounds on heat-bath gaps from a local action barrier

For an additive test function, a change in one update may require one endpoint to
have an expensive defect. If the defect can be removed locally, the resulting upper
bound on the single-site form uses only the volume of a neighbourhood in a fixed
number of coordinates. In the other direction, two local fillings of comparable
action with separated test values give a lower bound on the variance in that block.
Orthogonal residuals allow these lower bounds to add over a family of blocks.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath

variable {E G : Type*} {A B : Finset E}

/-- Agreement outside `A`, including coordinates that are not in any active region. -/
def AgreeOff (A : Finset E) (x y : E → G) : Prop := ∀ e ∉ A, x e = y e

theorem AgreeOff.symm {x y : E → G} (h : AgreeOff A x y) : AgreeOff A y x :=
  fun e he ↦ (h e he).symm

theorem AgreeOff.mono {x y : E → G} (h : AgreeOff A x y) (hs : A ⊆ B) : AgreeOff B x y :=
  fun e he ↦ h e (fun he' ↦ he (hs he'))

theorem AgreeOff.trans {x y z : E → G} (h : AgreeOff A x y) (h' : AgreeOff A y z) :
    AgreeOff A x z := fun e he ↦ (h e he).trans (h' e he)

variable [DecidableEq E]

section Product

variable [TopologicalSpace G] [MeasurableSpace G] [Fintype E] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [BorelSpace G] (μ : E → Measure G)
  [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G) {f g : C(E → G, ℝ)}

omit [T2Space G] in
private theorem integrable_fill (A : Finset E) (x : E → G) (f : C(E → G, ℝ)) :
    Integrable (fun y ↦ f (A.piecewise y x)) (Measure.pi μ) := by
  have hc : Continuous fun y : E → G ↦ A.piecewise y x := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : e ∈ A
    · simp only [piecewise_eq_of_mem _ _ _ he]
      exact continuous_apply e
    · simp only [piecewise_eq_of_notMem _ _ _ he]
      exact continuous_const
  exact (f.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace Weight

theorem proj_mono_at (x : E → G) (h : ∀ y, AgreeOff A x y → f y ≤ g y) :
    W.proj μ A f x ≤ W.proj μ A g x := by
  rw [proj_apply, proj_apply]
  refine div_le_div_of_nonneg_right ?_ ((W.marginal μ A).pos x).le
  exact integral_mono (integrable_fill μ A x _) (integrable_fill μ A x _) fun y ↦
    mul_le_mul_of_nonneg_left (h _ (fun i hi ↦ by simp [hi])) (W.pos _).le

/-- If the squared change across any update is charged to a function at its two
endpoints, then the integral of that function bounds the Dirichlet form. -/
theorem energy_le_of_endpoints
    (h : ∀ x y, AgreeOff A x y → (f x - f y) ^ 2 ≤ g x + g y) :
    W.energy μ A f ≤ W.mass μ g := by
  have hp : f ^ 2 - 2 * (f * W.proj μ A f) + W.proj μ A (f ^ 2) ≤ g + W.proj μ A g := by
    intro x
    let a : C(E → G, ℝ) := f x • 1
    let b : C(E → G, ℝ) := g x • 1
    have ha : Off A a := fun _ _ _ ↦ rfl
    have hb : Off A b := fun _ _ _ ↦ rfl
    have hu : W.proj μ A ((a - f) ^ 2) x ≤ W.proj μ A (b + g) x := by
      apply W.proj_mono_at μ
      exact fun y hy ↦ by simpa [a, b] using h _ _ hy
    have ha2 : Off A (a ^ 2) := by rw [pow_two]; exact ha.mul ha
    rw [sub_sq, mul_assoc, two_mul, map_add, map_sub, map_add, map_add, W.proj_fixed μ hb,
      W.proj_fixed μ ha2, mul_comm a, W.proj_mul μ _ ha] at hu
    change (f ^ 2 - 2 * (f * W.proj μ A f) + W.proj μ A (f ^ 2) : C(E → G, ℝ)) x ≤
      (g + W.proj μ A g) x
    simpa [a, b, two_mul, mul_comm] using hu
  have hm := W.mass_mono μ hp
  have hq : W.mass μ (W.proj μ A f ^ 2) = W.mass μ (f * W.proj μ A f) := by
    rw [pow_two, W.mass_proj_mul μ f (W.proj_off μ _ _)]
  rw [map_add, map_sub, two_mul, map_add, map_add, mass_proj, mass_proj] at hm
  change W.mass μ ((f - W.proj μ A f) ^ 2) ≤ _
  rw [sub_sq, mul_assoc, two_mul, map_add, map_sub, map_add, hq]
  linarith only [hm]

/-- Add conditional variances when the centered residual for each block is
independent of the other blocks as a function of their spins. -/
theorem sum_energy_le {ι : Type*} (I : Finset ι) (S : ι → Finset E) (f : C(E → G, ℝ))
    (hs : ∀ i ∈ I, S i ⊆ A)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Off (S j) (f - W.proj μ (S i) f)) :
    ∑ i ∈ I, W.energy μ (S i) f ≤ W.energy μ A f := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty => simpa using W.energy_nonneg μ A f
  | @insert i I hi ih =>
    let u := W.proj μ (S i) f
    have he (j : ι) (hj : j ∈ I) :
        u - W.proj μ (S j) u = f - W.proj μ (S j) f := by
      have h := ho i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
      have hp : W.proj μ (S j) (f - u) = f - u := W.proj_fixed μ h
      rw [map_sub] at hp
      have hu : W.proj μ (S j) u = W.proj μ (S j) f - (f - u) := by rw [← hp]; abel
      rw [hu]
      abel
    have hu := ih u (fun j hj ↦ hs j (mem_insert_of_mem hj)) (by
      intro j hj k hk hne
      rw [he j hj]
      exact ho _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk) hne)
    have hh : ∑ j ∈ I, W.energy μ (S j) u = ∑ j ∈ I, W.energy μ (S j) f :=
      sum_congr rfl fun j hj ↦ by rw [energy, energy, he j hj]
    rw [hh] at hu
    rw [sum_insert hi, ← W.energy_add_energy_proj μ (hs i (mem_insert_self _ _))]
    exact add_le_add le_rfl hu

/-- Test any Poincaré bound against a family of local fluctuations and an update
estimate. Only the ratio of the numbers of links and blocks is needed. -/
theorem Poincare.ge_of_blocks {μ : E → Measure G} [∀ e, IsProbabilityMeasure (μ e)]
    {W : Weight E G} {K s t R : ℝ} (h : W.Poincare μ A K)
    {ι : Type*} (I : Finset ι) (S : ι → Finset E) (f : C(E → G, ℝ))
    (hI : I.Nonempty) (hR : 0 < R) (hcard : (#A : ℝ) ≤ R * #I)
    (hs : 0 < s) (ht : 0 < t)
    (hsub : ∀ i ∈ I, S i ⊆ A)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Off (S j) (f - W.proj μ (S i) f))
    (hl : ∀ i ∈ I, s * W.mass μ 1 ≤ W.energy μ (S i) f)
    (hu : ∀ e ∈ A, W.energy μ {e} f ≤ t * W.mass μ 1) :
    s / (R * t) ≤ K := by
  have hi : 0 < (#I : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hm := W.mass_one_pos μ
  have hdraw := (sum_le_sum hl).trans ((W.sum_energy_le μ I S f hsub ho).trans (h f))
  rw [sum_const, nsmul_eq_mul] at hdraw
  have hK := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hi (mul_pos hs hm)) hdraw)
    (sum_nonneg fun _ _ ↦ W.energy_nonneg μ _ _)
  have hb := sum_le_sum hu
  rw [sum_const, nsmul_eq_mul] at hb
  rw [div_le_iff₀ (mul_pos hR ht)]
  apply le_of_mul_le_mul_left _ (mul_pos hi hm)
  calc
    _ = (#I : ℝ) * (s * W.mass μ 1) := by ring
    _ ≤ _ := hdraw
    _ ≤ K * (R * #I * (t * W.mass μ 1)) := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_right hcard (mul_pos ht hm).le)) hK.le
    _ = _ := by ring

end Weight
end Product

section Variation

variable [Group G] {V : Set G} {δ : ℝ}

/-- Small right translations of any one coordinate change the observable by at most
`δ`. The neighbourhood can be independent of the size of the product. -/
def SmallChanges (F : (E → G) → ℝ) (V : Set G) (δ : ℝ) : Prop :=
  ∀ x e t, t ∈ V → |F (Function.update x e (x e * t)) - F x| ≤ δ

/-- A product neighbourhood around any filling has uniformly bounded oscillation. -/
theorem SmallChanges.block {F : (E → G) → ℝ} (h : SmallChanges F V δ) {x y : E → G}
    (he : AgreeOff A x y) (hv : ∀ e ∈ A, (x e)⁻¹ * y e ∈ V) :
    |F y - F x| ≤ #A * δ := by
  induction A using Finset.induction_on generalizing y with
  | empty =>
    have hxy : x = y := funext fun e ↦ he e (by simp)
    simp [hxy]
  | @insert e T heT ih =>
    let z := Function.update y e (x e)
    have hze : z e = x e := Function.update_self _ _ _
    have hzy (i) (hi : i ≠ e) : z i = y i := Function.update_of_ne hi _ _
    have h₁ : AgreeOff T x z := by
      intro i hi
      by_cases hi' : i = e
      · subst i
        exact hze.symm
      rw [hzy i hi']
      exact he _ (by simp [hi, hi'])
    have h₂ : ∀ i ∈ T, (x i)⁻¹ * z i ∈ V := by
      intro i hi
      rw [hzy i (by rintro rfl; contradiction)]
      exact hv _ (mem_insert_of_mem hi)
    have h₃ := h z e _ (hv e (mem_insert_self _ _))
    rw [hze, mul_inv_cancel_left] at h₃
    have heu : Function.update z e (y e) = y := by simp [z]
    rw [heu] at h₃
    rw [card_insert_of_notMem heT, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (abs_sub_le _ (F z) _).trans (add_le_add h₃ (ih h₁ h₂))

end Variation

section Haar

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G]
  (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {V : Set G} {m : ℕ}

/-- A one-sided oscillation estimate on a product of translates of `V` gives a
lower bound on the block integral. No Haar volume from the exterior is lost. -/
theorem resample_ge_of_near (hV : IsOpen V) (hm : #A ≤ m) {f : C(E → G, ℝ)} (hf : 0 ≤ f)
    {x y : E → G} (ha : AgreeOff A x y) {a : ℝ} (ha₀ : 0 ≤ a)
    (h : ∀ z, AgreeOff A y z → (∀ e ∈ A, (y e)⁻¹ * z e ∈ V) → a ≤ f z) :
    ν.real V ^ m * a ≤ resample (fun _ ↦ ν) A f x := by
  let μ : E → Measure G := fun _ ↦ ν
  let T (e : E) := (fun t ↦ (y e)⁻¹ * t) ⁻¹' V
  let R := (A : Set E).pi T
  have hR : MeasurableSet R :=
    MeasurableSet.pi A.countable_toSet fun _ _ ↦ hV.measurableSet.preimage (by fun_prop)
  have hmR : (Measure.pi μ).real R = ν.real V ^ #A := by
    have ht : ∀ e ∈ A, μ e (T e) = ν V := fun e _ ↦
      (measurePreserving_mul_left ν (y e)⁻¹).measure_preimage hV.measurableSet.nullMeasurableSet
    rw [measureReal_def, Measure.pi_pi_finset μ T A, prod_congr rfl ht, prod_const,
      ENNReal.toReal_pow, measureReal_def]
  have hi := integrable_fill μ A x f
  calc
    _ ≤ ν.real V ^ #A * a := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) measureReal_le_one hm) ha₀
    _ = ∫ _ in R, a ∂Measure.pi μ := by rw [setIntegral_const, hmR, smul_eq_mul]
    _ ≤ ∫ z in R, f (A.piecewise z x) ∂Measure.pi μ := by
      refine setIntegral_mono_on (integrable_const a).integrableOn hi.integrableOn hR ?_
      intro z hz
      refine h _ (fun e he ↦ (ha e he).symm.trans (piecewise_eq_of_notMem _ _ _ he).symm) ?_
      intro e he
      rw [piecewise_eq_of_mem _ _ _ he]
      exact hz e he
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun _ ↦ hf _)

/-- A uniform estimate of a block partition function. The exterior contribution
`H` is unchanged by the update. The action `d` inside the block is nonnegative
and can be reduced to `s` with the boundary fixed. A global modulus for changes
of `D` suffices if all changes in this block are changes of `d`. -/
theorem resample_of_fillings {D d : (E → G) → ℝ} {f H : C(E → G, ℝ)}
    {β δ s ε : ℝ} (hβ : 0 ≤ β) (hf : ∀ x, f x = Real.exp (β * (H x - d x)))
    (hH : Off A H) (hd : ∀ x, 0 ≤ d x)
    (hdiff : ∀ x y, AgreeOff A x y → D x - D y = d x - d y)
    (hfill : ∀ x, ∃ y, AgreeOff A x y ∧ d y ≤ s)
    (hV : IsOpen V) (h1 : (1 : G) ∈ V) (hm : #A ≤ m)
    (hδ : 0 ≤ δ) (he : m * δ ≤ ε) (hvar : SmallChanges D V δ) (x : E → G) :
    let l := ν.real V ^ m * Real.exp (β * (H x - (s + ε)))
    l ≤ resample (fun _ ↦ ν) A f x ∧
      resample (fun _ ↦ ν) A f x ≤ ((ν.real V ^ m)⁻¹ * Real.exp (β * (s + ε))) * l := by
  have hp : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  constructor
  · obtain ⟨y, hy, hcost⟩ := hfill x
    have hf₀ : 0 ≤ f := fun x ↦ show 0 ≤ f x by rw [hf]; positivity
    refine resample_ge_of_near ν hV hm hf₀ hy (Real.exp_pos _).le ?_
    intro z hz hv
    have hb := (le_abs_self _).trans ((hvar.block hz hv).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ).trans he))
    rw [hdiff z y hz.symm] at hb
    have hh : H z = H x := hH (hy.trans hz).symm
    rw [hf, hh, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb, hcost]) hβ
  · let g : C(E → G, ℝ) := ⟨fun x ↦ Real.exp (β * H x),
      (continuous_const.mul H.continuous).rexp⟩
    have hg : Off A g := fun _ _ h ↦ congrArg (fun t ↦ Real.exp (β * t)) (hH h)
    have hc : f ≤ g := fun y ↦ show f y ≤ Real.exp (β * H y) by
      rw [hf, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hd y)) hβ
    have hr := resample_mono (fun _ ↦ ν) A hc x
    rw [resample_fixed _ hg] at hr
    refine hr.trans_eq ?_
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul, ← Real.exp_add]
    change Real.exp (β * H x) = _
    congr 1
    ring

namespace Weight

/-- An integrated density is approximately constant on the extra coordinates
`B` when a bounded-cost filling is possible in `A` for every boundary value
and the exterior action ignores both regions. -/
theorem marginal_cut_of_fillings {W : Weight E G} {D d : (E → G) → ℝ}
    {β c δ s ε : ℝ} (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hD : Continuous D) (hd : Continuous d) (hd₀ : ∀ x, 0 ≤ d x)
    (hoff : ∀ x y, AgreeOff (B ∪ A) x y → D x - d x = D y - d y)
    (hfill : ∀ x, ∃ y, AgreeOff A x y ∧ d y ≤ s)
    (hV : IsOpen V) (h1 : (1 : G) ∈ V) (hm : #A ≤ m)
    (hδ : 0 ≤ δ) (he : m * δ ≤ ε) (hvar : SmallChanges D V δ) :
    (W.marginal (fun _ ↦ ν) A).Cut B B ((ν.real V ^ m)⁻¹ * Real.exp (β * (s + ε))) := by
  let H : C(E → G, ℝ) := ⟨fun x ↦ c - (D x - d x), continuous_const.sub (hD.sub hd)⟩
  have hH : Off (B ∪ A) H := fun x y h ↦ congrArg (c - ·) (hoff x y h)
  have hf (x) : W.val x = Real.exp (β * (H x - d x)) := by
    rw [hW, show H x - d x = c - D x by change c - (D x - d x) - d x = _; ring]
  have hdiff (x y) (h : AgreeOff A x y) : D x - D y = d x - d y := by
    linarith only [hoff x y (h.mono subset_union_right)]
  have hp : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  let F : Weight E G :=
    ⟨⟨fun x ↦ ν.real V ^ m * Real.exp (β * (H x - (s + ε))),
      continuous_const.mul (continuous_const.mul (H.continuous.sub continuous_const)).rexp⟩,
      fun _ ↦ mul_pos (pow_pos hp _) (Real.exp_pos _)⟩
  have hF : Off B F.val := fun _ _ h ↦ congrArg
    (fun t ↦ ν.real V ^ m * Real.exp (β * (t - (s + ε)))) (hH.subset subset_union_left h)
  let I : Weight E G := ⟨1, fun _ ↦ one_pos⟩
  refine ⟨F, I, hF, Off.one _, fun x ↦ ?_⟩
  rw [show I.val x = 1 from rfl, mul_one]
  exact resample_of_fillings ν hβ hf (hH.subset subset_union_right) hd₀ hdiff
    hfill hV h1 hm hδ he hvar x

variable (W : Weight E G) {D : (E → G) → ℝ} {F : C(E → G, ℝ)}
  {β c b ε δ L d : ℝ}

omit [Group G] [IsTopologicalGroup G] in
private theorem ratio_mass (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)]
    (S : Finset E) :
    ∃ g : C(E → G, ℝ), (∀ x, g x = resample μ S W.val x / W.val x) ∧
      (∀ x, 0 ≤ g x) ∧ W.mass μ g = W.mass μ 1 := by
  let g : C(E → G, ℝ) := ⟨fun x ↦ resample μ S W.val x / W.val x,
    (resample μ S W.val).continuous.div₀ W.val.continuous fun x ↦ (W.pos x).ne'⟩
  refine ⟨g, fun _ ↦ rfl, fun x ↦ (div_pos ((W.marginal μ S).pos x) (W.pos x)).le, ?_⟩
  have he : W.val * g = resample μ S W.val := by
    ext x
    exact mul_div_cancel₀ _ (W.pos x).ne'
  change mean μ (W.val * g) = mean μ (W.val * 1)
  rw [he, mean_resample, mul_one]

/-- An update of size at most `L` which requires a locally removable defect at
one of its endpoints has exponentially small average squared displacement. -/
theorem energy_le_of_barrier {S : Finset E} {Bad : (E → G) → Prop}
    (hV : IsOpen V) (h1 : (1 : G) ∈ V) (hm : #S ≤ m)
    (hδ : 0 ≤ δ) (he : m * δ ≤ ε) (hD : SmallChanges D V δ)
    (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hbad : ∀ x, Bad x → ∃ y, AgreeOff S x y ∧ D y ≤ D x - b)
    (hF : ∀ x y, AgreeOff A x y →
      |F x - F y| ≤ L ∧ (F x ≠ F y → Bad x ∨ Bad y)) :
    W.energy (fun _ ↦ ν) A F ≤
      L ^ 2 / (ν.real V ^ m * Real.exp (β * (b - ε))) * W.mass (fun _ ↦ ν) 1 := by
  let μ : E → Measure G := fun _ ↦ ν
  let q := ν.real V ^ m * Real.exp (β * (b - ε))
  have hv : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨g, hg, hg₀, hgm⟩ := W.ratio_mass μ S
  have hb (x) (hx : Bad x) : q ≤ g x := by
    obtain ⟨y, hy, hDy⟩ := hbad _ hx
    rw [hg, le_div_iff₀ (W.pos x), hW]
    unfold q
    rw [mul_assoc, ← Real.exp_add]
    refine resample_ge_of_near ν hV hm (fun z ↦ (W.pos z).le) hy
      (Real.exp_pos _).le ?_
    intro z hz ht
    have hd := (le_abs_self _).trans ((hD.block hz ht).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ).trans he))
    rw [hW, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ
  have hq₀ := div_nonneg (_root_.sq_nonneg L) hq.le
  have h : W.mass μ ((L ^ 2 / q) • g) = L ^ 2 / q * W.mass μ 1 := by
    rw [map_smul, hgm, smul_eq_mul]
  rw [← h]
  apply W.energy_le_of_endpoints μ
  intro x y hxy
  simp only [smul_apply, smul_eq_mul]
  rw [← mul_add]
  by_cases hf : F x = F y
  · rw [hf, sub_self, zero_pow (by decide)]
    exact mul_nonneg hq₀ (add_nonneg (hg₀ x) (hg₀ y))
  obtain ⟨hl, hb'⟩ := hF x y hxy
  have hxy' : q ≤ g x + g y := (hb' hf).elim
    (fun hx ↦ (hb x hx).trans (le_add_of_nonneg_right (hg₀ _)))
    (fun hy ↦ (hb y hy).trans (le_add_of_nonneg_left (hg₀ _)))
  calc
    _ ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl _
    _ = L ^ 2 / q * q := (div_mul_cancel₀ _ hq.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy' hq₀

/-- If the observable can be moved a fixed distance from any prescribed value
at bounded local cost, its block variance has a matching exponential lower bound. -/
theorem energy_ge_of_fillings {a : ℝ} (hV : IsOpen V) (hm : #A ≤ m)
    (hδ : 0 ≤ δ) (he : m * δ ≤ ε) (hd : ε ≤ d)
    (hD : SmallChanges D V δ) (hF : SmallChanges F V δ)
    (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hfill : ∀ x t, ∃ y, AgreeOff A x y ∧ D y ≤ D x + a ∧ d ≤ |F y - t|) :
    ν.real V ^ m * Real.exp (-(β * (a + ε))) * (d - ε) ^ 2 * W.mass (fun _ ↦ ν) 1 ≤
      W.energy (fun _ ↦ ν) A F := by
  let μ : E → Measure G := fun _ ↦ ν
  let u := F - W.proj μ A F
  let q := ν.real V ^ m * Real.exp (-(β * (a + ε))) * (d - ε) ^ 2
  have hmass : W.mass μ 1 = mean μ W.val := by
    change mean μ (W.val * 1) = _
    rw [mul_one]
  have hu : 0 ≤ W.val * u ^ 2 := fun x ↦ mul_nonneg (W.pos x).le (_root_.sq_nonneg (u x))
  change q * W.mass μ 1 ≤ mean μ (W.val * u ^ 2)
  rw [hmass, ← smul_eq_mul, ← map_smul, ← mean_resample μ A (W.val * u ^ 2)]
  apply mean_mono μ
  intro x
  obtain ⟨y, hy, hDy, hFy⟩ := hfill x (W.proj μ A F x)
  change q * W.val x ≤ _
  unfold q
  rw [show ∀ v w t : ℝ, ν.real V ^ m * v * w * t = ν.real V ^ m * ((v * t) * w) from
    fun v w t ↦ by ring]
  refine resample_ge_of_near ν hV hm hu hy
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (W.pos _).le) (_root_.sq_nonneg _)) ?_
  intro z hz ht
  have hδε := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ).trans he
  have hdz := (le_abs_self _).trans ((hD.block hz ht).trans hδε)
  have hFz : d - ε ≤ |u z| := by
    change d - ε ≤ |F z - W.proj μ A F z|
    have hp : W.proj μ A F x = W.proj μ A F z := W.proj_off μ _ _ (hy.trans hz)
    rw [← hp]
    have h' := (hF.block hz ht).trans hδε
    rw [abs_sub_comm] at h'
    linarith only [h', hFy, abs_sub_le (F y) (F z) (W.proj μ A F x)]
  have hwz : Real.exp (-(β * (a + ε))) * W.val x ≤ W.val z := by
    rw [hW, hW, ← Real.exp_add, Real.exp_le_exp, ← mul_neg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ
  refine mul_le_mul hwz ?_ (_root_.sq_nonneg _) (W.pos z).le
  simpa only [sq_abs, pow_apply] using pow_le_pow_left₀ (sub_nonneg.mpr hd) hFz 2

end Weight
end Haar

section Translation

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G]
  (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- A fixed translation of the full configuration space. -/
def translate (r : E → G) : C(E → G, E → G) :=
  ⟨fun x ↦ x * r, continuous_id.mul continuous_const⟩

omit [DecidableEq E] [T2Space G] in
theorem mean_translate (r : E → G) (f : C(E → G, ℝ)) :
    mean (fun _ ↦ ν) (f.comp (translate r)) = mean (fun _ ↦ ν) f := by
  change (∫ x, f (x * r) ∂Measure.pi (fun _ ↦ ν)) = ∫ x, f x ∂Measure.pi (fun _ ↦ ν)
  simp_rw [mul_comm _ r]
  exact integral_mul_left_eq_self _ _

theorem resample_translate (r : E → G) (A : Finset E) (f : C(E → G, ℝ)) (x : E → G) :
    resample (fun _ ↦ ν) A (f.comp (translate r)) x = resample (fun _ ↦ ν) A f (x * r) := by
  have he (y : E → G) : A.piecewise y x * r = A.piecewise (r * y) (x * r) := by
    funext i
    by_cases hi : i ∈ A <;> simp [hi, mul_comm]
  rw [resample_apply, resample_apply]
  simp only [ContinuousMap.comp_apply, translate, ContinuousMap.coe_mk, he]
  exact integral_mul_left_eq_self (fun y ↦ f (A.piecewise y (x * r))) r

omit [CommGroup G] [IsTopologicalGroup G] in
theorem resample_sq_le_mul (μ : E → Measure G) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Finset E) {f g h : C(E → G, ℝ)} (hg : ∀ x, 0 < g x)
    (hs : ∀ x, f x ^ 2 ≤ g x * h x) (x : E → G) :
    resample μ A f x ^ 2 ≤ resample μ A g x * resample μ A h x := by
  let a := resample μ A f x
  let b := resample μ A g x
  have hb : 0 < b := ((Weight.mk g hg).marginal μ A).pos x
  have hp : (2 * a * b) • f ≤ (a ^ 2) • g + (b ^ 2) • h := by
    intro y
    change 2 * a * b * f y ≤ a ^ 2 * g y + b ^ 2 * h y
    apply le_of_mul_le_mul_left _ (hg y)
    have h₁ := mul_le_mul_of_nonneg_left (hs y) (sq_nonneg b)
    nlinarith only [h₁, sq_nonneg (a * g y - b * f y)]
  have hq := resample_mono μ A hp x
  rw [map_smul, map_add, map_smul, map_smul] at hq
  change 2 * a * b * a ≤ a ^ 2 * b + b ^ 2 * resample μ A h x at hq
  change a ^ 2 ≤ b * resample μ A h x
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [hq]

/-- A comparison of opposite translations bounds the full range of a
conditional partition function. Taking the initial point at the maximum
lets one discard the partition function in the other direction. -/
theorem resample_ratio_of_shifts {f : C(E → G, ℝ)} (hf : ∀ x, 0 < f x)
    {q : ℝ} (hq : 0 < q)
    (h : ∀ x y, ∃ r : E → G, AgreeOff A y (x * r) ∧
      ∀ z, f z ^ 2 ≤ q * f (z * r) * f (z * r⁻¹)) :
    ∃ l : ℝ, 0 < l ∧ ∀ x, l ≤ resample (fun _ ↦ ν) A f x ∧
      resample (fun _ ↦ ν) A f x ≤ q * l := by
  let μ : E → Measure G := fun _ ↦ ν
  let F := resample μ A f
  have hp (x) : 0 < F x := ((Weight.mk f hf).marginal μ A).pos x
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.continuousOn
  refine ⟨F x / q, div_pos (hp x) hq, fun y ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, hs⟩ := h x y
    have h₁ := resample_sq_le_mul μ A (f := f) (g := q • f.comp (translate r))
      (h := f.comp (translate r⁻¹)) (fun _ ↦ mul_pos hq (hf _)) hs x
    rw [map_smul, smul_apply, smul_eq_mul, resample_translate, resample_translate,
      ← resample_off μ A f hr] at h₁
    change F x ^ 2 ≤ q * F y * F (x * r⁻¹) at h₁
    rw [div_le_iff₀ hq, mul_comm]
    apply le_of_mul_le_mul_right _ (hp x)
    rw [← pow_two]
    exact h₁.trans (mul_le_mul_of_nonneg_left (hx (Set.mem_univ _)) (mul_pos hq (hp y)).le)
  · rw [mul_div_cancel₀ _ hq.ne']
    exact hx (Set.mem_univ _)

/-- A shift and its inverse separate a test observable outside an exceptional
set. The function `g` majorizes the indicator of this set. Unlike a comparison
using a full block neighbourhood, no volume factor is lost in the translation. -/
theorem Weight.energy_ge_of_translation {W : Weight E G} {f g : C(E → G, ℝ)}
    {r : E → G} (hr : AgreeOff A 1 r) {d L : ℝ} (hd : 0 < d) (hL : 1 ≤ L)
    (hg : 0 ≤ g) (hm : W.mass (fun _ ↦ ν) g ≤ W.mass (fun _ ↦ ν) 1 / 2)
    (h : ∀ x, g x < 1 → ∃ y, (y = x * r ∨ y = x * r⁻¹) ∧
      W.val x ≤ L * W.val y ∧ 2 * d ≤ |f x - f y|) :
    d ^ 2 / (6 * L) * W.mass (fun _ ↦ ν) 1 ≤ W.energy (fun _ ↦ ν) A f := by
  let μ : E → Measure G := fun _ ↦ ν
  let P := W.proj μ A f
  let Z := W.val * (f - P) ^ 2
  let S := Z + Z.comp (translate r) + Z.comp (translate r⁻¹)
  have hl := zero_lt_one.trans_le hL
  have hz (x) : 0 ≤ Z x := mul_nonneg (W.pos x).le (_root_.sq_nonneg _)
  have hs (x) : Z x ≤ S x := le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (hz _)) (hz _)
  have hd' (x) (hx : d ≤ |f x - P x|) : W.val x * d ^ 2 ≤ Z x :=
    mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs, pow_apply, sub_apply] using pow_le_pow_left₀ hd.le hx 2)
      (W.pos x).le
  have he : d ^ 2 • W.val ≤ d ^ 2 • (W.val * g) + L • S := by
    intro x
    change d ^ 2 * W.val x ≤ d ^ 2 * (W.val x * g x) + L * S x
    by_cases hb : 1 ≤ g x
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (W.pos _).le hb) (_root_.sq_nonneg _))
        (mul_nonneg hl.le ((hz _).trans (hs _)))
    refine le_add_of_nonneg_of_le (mul_nonneg (_root_.sq_nonneg _)
      (mul_nonneg (W.pos _).le (hg _))) ?_
    obtain ⟨y, hy, hw, hf⟩ := h x (not_le.mp hb)
    have hxy : AgreeOff A x y := by
      intro i hi
      have hi' : r i = 1 := (hr i hi).symm
      rcases hy with rfl | rfl <;> simp [hi']
    have hp : P x = P y := W.proj_off μ _ _ hxy
    rw [mul_comm]
    rcases le_total d |f x - P x| with hx | hx
    · exact (hd' x hx).trans ((hs x).trans (le_mul_of_one_le_left ((hz _).trans (hs _)) hL))
    have hy' : d ≤ |f y - P y| := by
      have ht := abs_sub_le (f x) (P x) (f y)
      rw [← hp, abs_sub_comm (f y)]
      linarith only [hf, ht, hx]
    have hsy : Z y ≤ S x := by
      rcases hy with rfl | rfl
      · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (hz _)) (hz _)
      · exact le_add_of_nonneg_left (add_nonneg (hz _) (hz _))
    refine (mul_le_mul_of_nonneg_right hw (_root_.sq_nonneg d)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hd' _ hy').trans hsy) hl.le
  have hi := mean_mono μ he
  unfold S at hi
  rw [map_smul, map_add, map_smul, map_smul, map_add, map_add,
    mean_translate, mean_translate] at hi
  have hone : W.mass μ 1 = mean μ W.val := by
    change mean μ (W.val * 1) = _
    rw [mul_one]
  change d ^ 2 * mean μ W.val ≤ d ^ 2 * W.mass μ g +
    L * (W.energy μ A f + W.energy μ A f + W.energy μ A f) at hi
  rw [← hone] at hi
  change d ^ 2 / (6 * L) * W.mass μ 1 ≤ W.energy μ A f
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hi, mul_le_mul_of_nonneg_left hm (_root_.sq_nonneg d)]

end Translation

end LGT.HeatBath
