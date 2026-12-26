/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.CenterElements
import LGTLean.Net.KernelTorusOrder

/-!
# Order of the Polyakov loops at small `s = a/T`

Let `p` be a heat family on `SU(N)` (`LGT.TransferMatrix.IsHeatFamily`) and `K_s` its loop kernel.
In the classical spin model on the torus `(ℤ/L)^D`, `D ≥ 2`, with the weight `Π K_s(g_x, g_y)` over
the links, the spins are near a central element, and near the same one at all vertices, with a
probability close to one for small `s`, uniformly in `L`
(`LGT.TransferMatrix.IsHeatFamily.exists_loop_order`).

*Why.* `K_s(x, x) ≤ p_s(1) ν{u : ‖x u x⁻¹ u⁻¹ - 1‖ ≤ r} + sup_{‖u - 1‖ > r} p_s`, and few elements
commute nearly with a noncentral `x`. So `K_s` is small compared with `p_s(1)` if `x` is not near
  the
centre, and also if `x` and `y` are near different central elements
(`LGT.TransferMatrix.IsHeatFamily.exists_bad_le`). The order follows from
`LGT.IsLinkKernel.kernel_order`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The elements near the central element `z`. -/
def nearCenter (δ : ℝ) (z : specialUnitaryGroup n ℂ) : Set (specialUnitaryGroup n ℂ) :=
  {g | dist1 (g * z⁻¹) < δ}

/-- The elements near a central element other than `z`. -/
def nearOther (δ : ℝ) (z : specialUnitaryGroup n ℂ) : Set (specialUnitaryGroup n ℂ) :=
  {g | ∃ w ∈ Subgroup.center (specialUnitaryGroup n ℂ), w ≠ z ∧ dist1 (g * w⁻¹) < δ}

open scoped Classical in
/-- **The symbol of a Polyakov loop** for the central element `z`: `0` near `z`, `2` near another
central element, and `1` otherwise. -/
def centerSymbol (δ : ℝ) (z g : specialUnitaryGroup n ℂ) : Fin 3 :=
  if g ∈ nearCenter δ z then 0 else if g ∈ nearOther δ z then 2 else 1

theorem isOpen_nearCenter (δ : ℝ) (z : specialUnitaryGroup n ℂ) : IsOpen (nearCenter δ z) :=
  isOpen_lt (continuous_dist1.comp (continuous_id.mul continuous_const)) continuous_const

theorem isOpen_nearOther (δ : ℝ) (z : specialUnitaryGroup n ℂ) : IsOpen (nearOther δ z) := by
  have h1 : nearOther δ z = ⋃ w ∈ {w | w ∈ Subgroup.center (specialUnitaryGroup n ℂ) ∧ w ≠ z},
      nearCenter δ w := by
    ext g
    simp only [nearOther, nearCenter, mem_setOf_eq, mem_iUnion, exists_prop, and_assoc]
  rw [h1]
  exact isOpen_biUnion fun w _ ↦ isOpen_nearCenter δ w

theorem centerSymbol_eq_one_iff {δ : ℝ} {z g : specialUnitaryGroup n ℂ} :
    centerSymbol δ z g = 1 ↔ g ∉ nearCenter δ z ∧ g ∉ nearOther δ z := by
  rw [centerSymbol]
  split_ifs <;> simp_all

theorem centerSymbol_eq_zero_iff {δ : ℝ} {z g : specialUnitaryGroup n ℂ} :
    centerSymbol δ z g = 0 ↔ g ∈ nearCenter δ z := by
  rw [centerSymbol]
  split_ifs <;> simp_all

theorem mem_of_centerSymbol_eq_two {δ : ℝ} {z g : specialUnitaryGroup n ℂ}
    (h : centerSymbol δ z g = 2) : g ∈ nearOther δ z := by
  rw [centerSymbol] at h
  split_ifs at h with h1 h2
  · simp at h
  · exact h2
  · simp at h

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]

theorem measurable_centerSymbol (δ : ℝ) (z : specialUnitaryGroup n ℂ) :
    Measurable (centerSymbol δ z) :=
  Measurable.ite (isOpen_nearCenter δ z).measurableSet measurable_const
    (Measurable.ite (isOpen_nearOther δ z).measurableSet measurable_const measurable_const)

variable {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {p : ℝ → specialUnitaryGroup n ℂ → ℝ} (hp : IsHeatFamily ν p) {s : ℝ}

omit hp in
/-- The Cauchy–Schwarz inequality for continuous functions on the group. -/
theorem sq_integral_mul_le {f h : specialUnitaryGroup n ℂ → ℝ} (hf : Continuous f)
    (hh : Continuous h) :
    (∫ u, f u * h u ∂ν) ^ 2 ≤ (∫ u, f u * f u ∂ν) * ∫ u, h u * h u ∂ν := by
  have i1 : Integrable (fun u ↦ f u * f u) ν := integrable_of_continuous_group ν (hf.mul hf)
  have i2 : Integrable (fun u ↦ f u * h u) ν := integrable_of_continuous_group ν (hf.mul hh)
  have i3 : Integrable (fun u ↦ h u * h u) ν := integrable_of_continuous_group ν (hh.mul hh)
  have hpos : ∀ t : ℝ, 0 ≤ (∫ u, h u * h u ∂ν) * (t * t) + 2 * (∫ u, f u * h u ∂ν) * t +
      ∫ u, f u * f u ∂ν := fun t ↦ by
    have h1 : 0 ≤ ∫ u, (f u + t * h u) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : ∀ u, (f u + t * h u) ^ 2 =
        t * t * (h u * h u) + (2 * t * (f u * h u) + f u * f u) := fun u ↦ by ring
    simp only [h2] at h1
    have i4 : Integrable (fun u ↦ 2 * t * (f u * h u) + f u * f u) ν := (i2.const_mul _).add i1
    rw [integral_add (i3.const_mul _) i4, integral_add (i2.const_mul _) i1,
      integral_const_mul, integral_const_mul] at h1
    linarith
  have h := discrim_le_zero hpos
  rw [discrim] at h
  nlinarith

include hp

/-- The Cauchy–Schwarz inequality for the loop kernel. -/
theorem IsHeatFamily.loopKernel_sq_le (hs : 0 < s) (x y : specialUnitaryGroup n ℂ) :
    loopKernel ν p s x y ^ 2 ≤ loopKernel ν p s x x * loopKernel ν p s y y := by
  have hK := hp.isLinkKernel hs
  have hc : ∀ x, Continuous (loopKernel ν p (s / 2) x) := fun x ↦
    (hp.continuous_loopKernel (half_pos hs)).uncurry_left x
  rw [hK.factor x y, hK.factor x x, hK.factor y y]
  exact sq_integral_mul_le (hc x) (hc y)

/-- **The kernel is small on bad links.** -/
theorem IsHeatFamily.exists_bad_le {δ₁ : ℝ}
    (hδ₁ : ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ),
      ∀ w ∈ Subgroup.center (specialUnitaryGroup n ℂ), z ≠ w → δ₁ ≤ dist1 (z * w⁻¹))
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : 4 * δ ≤ δ₁) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ s, 0 < s → s ≤ s₀ →
      ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ), ∀ x y,
        IsBadPair (N := 2) (centerSymbol δ z x) (Fin.rev (centerSymbol δ z y)) →
          loopKernel ν p s x y ≤ η * p s 1 := by
  obtain ⟨e, c₁, C, he, hc₁, hC, hest⟩ := hp.exists_estimates
  -- the elements that are not near the centre
  set B : Set (specialUnitaryGroup n ℂ) :=
    (⋃ w ∈ (Subgroup.center (specialUnitaryGroup n ℂ) : Set _), nearCenter δ w)ᶜ with hB
  have hBc : IsCompact B :=
    (isOpen_biUnion fun w _ ↦ isOpen_nearCenter δ w).isClosed_compl.isCompact
  have hBz : ∀ x ∈ B, x ∉ Subgroup.center (specialUnitaryGroup n ℂ) := fun x hx h ↦ by
    refine hx (mem_iUnion₂.2 ⟨x, h, ?_⟩)
    change dist1 (x * x⁻¹) < δ
    rw [mul_inv_cancel, dist1]
    have h3 : ((1 : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 = 0 := sub_self _
    rwa [h3, norm_zero]
  have hη2 : 0 < η ^ 2 / 2 := by positivity
  obtain ⟨r, hr0, hr⟩ := exists_nearly_commuting_le ν hBc hBz hη2
  refine ⟨min 1 (min (η ^ 2 / 2 * r ^ 2 / C) (η * δ ^ 2 / C)), by positivity, min_le_left _ _,
    fun s hs hs0 z hz x y hxy ↦ ?_⟩
  have hs1 : s ≤ 1 := hs0.trans (min_le_left _ _)
  have hs2 : C * s ≤ η ^ 2 / 2 * r ^ 2 := by
    have := (hs0.trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  have hs3 : C * s ≤ η * δ ^ 2 := by
    have := (hs0.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  obtain ⟨-, -, htail⟩ := hest s hs hs1
  have hM0 : 0 ≤ p s 1 := hp.nonneg s hs 1
  -- the tail of the density
  have htail' : ∀ {ρ e : ℝ}, 0 < ρ → C * s ≤ e * ρ ^ 2 → ∀ u, ρ ≤ dist1 u → p s u ≤ e * p s 1 :=
    fun {ρ e} hρ he u hu ↦ by
      have h1 : p s u * ρ ^ 2 ≤ p s u * dist1 u ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hu 2) (hp.nonneg s hs u)
      have h2 : p s u * ρ ^ 2 ≤ e * p s 1 * ρ ^ 2 := by
        calc _ ≤ C * s * p s 1 := h1.trans (htail u)
          _ ≤ e * ρ ^ 2 * p s 1 := mul_le_mul_of_nonneg_right he hM0
          _ = _ := by ring
      exact le_of_mul_le_mul_right h2 (by positivity)
  -- elements that are not near the centre
  have hbad : ∀ x, x ∈ B → ∀ y, loopKernel ν p s x y ≤ η * p s 1 := fun x hx y ↦ by
    set A : Set (specialUnitaryGroup n ℂ) := {u | dist1 (x * u * x⁻¹ * u⁻¹) ≤ r} with hA
    have hcont : Continuous fun u : specialUnitaryGroup n ℂ ↦ dist1 (x * u * x⁻¹ * u⁻¹) :=
      continuous_dist1.comp
        (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv)
    have hAm : MeasurableSet A := (isClosed_le hcont continuous_const).measurableSet
    have h1 : loopKernel ν p s x x ≤ η ^ 2 * p s 1 := by
      have hpt : ∀ u, p s (x * u * x⁻¹ * u⁻¹) ≤
          A.indicator (fun _ ↦ p s 1) u + η ^ 2 / 2 * p s 1 := fun u ↦ by
        by_cases hu : u ∈ A
        · rw [indicator_of_mem hu]
          have : 0 ≤ η ^ 2 / 2 * p s 1 := by positivity
          linarith [hp.le_one s hs (x * u * x⁻¹ * u⁻¹)]
        · rw [indicator_of_notMem hu, zero_add]
          exact htail' hr0 hs2 _ (not_le.1 hu).le
      have hi : Integrable (A.indicator fun _ ↦ p s 1) ν := (integrable_const _).indicator hAm
      have h2 := integral_mono (integrable_of_continuous_group ν (hp.continuous_integrand hs x x))
        (hi.add (integrable_const (η ^ 2 / 2 * p s 1))) hpt
      simp only [Pi.add_apply] at h2
      rw [integral_add hi (integrable_const _), integral_indicator_const _ hAm, integral_const,
        probReal_univ, one_smul, smul_eq_mul] at h2
      refine h2.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (hr x hx) hM0]
    have h3 := hp.loopKernel_sq_le hs x y
    have h4 : loopKernel ν p s x y ^ 2 ≤ (η * p s 1) ^ 2 := by
      calc _ ≤ η ^ 2 * p s 1 * p s 1 := h3.trans
            (mul_le_mul h1 (hp.loopKernel_le hs y y) (hp.loopKernel_nonneg hs y y) (by positivity))
        _ = _ := by ring
    exact le_of_sq_le_sq h4 (by positivity)
  have hnear : ∀ {x}, centerSymbol δ z x = 1 → x ∈ B := fun {x} hx h ↦ by
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 h
    obtain ⟨h1, h2⟩ := centerSymbol_eq_one_iff.1 hx
    by_cases hwz : w = z
    · exact h1 (hwz ▸ hxw)
    · exact h2 ⟨w, hw, hwz, hxw⟩
  -- near different central elements
  have hdiff : ∀ x y, x ∈ nearCenter δ z → y ∈ nearOther δ z →
      loopKernel ν p s x y ≤ η * p s 1 := fun x y hx hy ↦ by
    obtain ⟨w, hw, hwz, hyw⟩ := hy
    have hx : dist1 (x * z⁻¹) < δ := hx
    have hpt : ∀ u, p s (x * u * y⁻¹ * u⁻¹) ≤ η * p s 1 := fun u ↦ by
      refine htail' hδ hs3 _ ?_
      have h1 := hδ₁ z hz w hw (Ne.symm hwz)
      have hwi := (Subgroup.center (specialUnitaryGroup n ℂ)).inv_mem hw
      have hzi := (Subgroup.center (specialUnitaryGroup n ℂ)).inv_mem hz
      have cz : ∀ g, g * z = z * g := fun g ↦ Subgroup.mem_center_iff.1 hz g
      have cw : ∀ g, g * w = w * g := fun g ↦ Subgroup.mem_center_iff.1 hw g
      have e : z * w⁻¹ = (x * z⁻¹)⁻¹ * (x * u * y⁻¹ * u⁻¹) * (u * (y * w⁻¹) * u⁻¹) := by
        have cwi : ∀ g, g * w⁻¹ = w⁻¹ * g := fun g ↦ Subgroup.mem_center_iff.1 hwi g
        calc z * w⁻¹ = z * (u * (w⁻¹ * u⁻¹)) := by rw [← cwi u⁻¹]; group
          _ = _ := by group
      have h2 := dist1_mul_le ((x * z⁻¹)⁻¹ * (x * u * y⁻¹ * u⁻¹)) (u * (y * w⁻¹) * u⁻¹)
      have h3 := dist1_mul_le (x * z⁻¹)⁻¹ (x * u * y⁻¹ * u⁻¹)
      rw [← e, dist1_conj] at h2
      rw [dist1_inv] at h3
      linarith
    calc loopKernel ν p s x y ≤ ∫ _ : specialUnitaryGroup n ℂ, η * p s 1 ∂ν :=
          integral_mono (integrable_of_continuous_group ν (hp.continuous_integrand hs x y))
            (integrable_const _) hpt
      _ = _ := by simp
  have hsymm : ∀ x y, loopKernel ν p s x y = loopKernel ν p s y x := (hp.isLinkKernel hs).symm
  -- the cases
  have hx3 : ∀ x, centerSymbol δ z x = 0 ∨ centerSymbol δ z x = 1 ∨ centerSymbol δ z x = 2 :=
    fun x ↦ by
      rcases centerSymbol δ z x with ⟨k, hk⟩
      interval_cases k <;> simp
  rcases hx3 x with hx | hx | hx
  · rcases hx3 y with hy | hy | hy
    · exact absurd hxy (by rw [hx, hy]; exact fun h ↦ h (Or.inl ⟨rfl, rfl⟩))
    · rw [hsymm]
      exact hbad y (hnear hy) x
    · exact hdiff x y (centerSymbol_eq_zero_iff.1 hx) (mem_of_centerSymbol_eq_two hy)
  · exact hbad x (hnear hx) y
  · rcases hx3 y with hy | hy | hy
    · rw [hsymm]
      exact hdiff y x (centerSymbol_eq_zero_iff.1 hy) (mem_of_centerSymbol_eq_two hx)
    · rw [hsymm]
      exact hbad y (hnear hy) x
    · exact absurd hxy (by rw [hx, hy]; exact fun h ↦ h (Or.inr ⟨rfl, rfl⟩))

/-- **Order for a law comparable with the loop kernel at small `s`.** The statement of
`LGT.TransferMatrix.IsHeatFamily.exists_loop_order` for every reflection positive law `W` with
`C₁^{L^D} Π K_s ≤ W ≤ C₂^{L^D} Π K_s`, `C₂ ≤ B C₁`. The number `s₀` depends on `B`, but
not on `W`. -/
theorem IsHeatFamily.exists_loop_order_law {D : ℕ} (hD : 2 ≤ D) {δ₁ : ℝ}
    (hδ₁ : ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ),
      ∀ w ∈ Subgroup.center (specialUnitaryGroup n ℂ), z ≠ w → δ₁ ≤ dist1 (z * w⁻¹))
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : 4 * δ ≤ δ₁) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 < B) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ W : ((Fin D → ZMod L) → specialUnitaryGroup n ℂ) → ℝ, IsReflectedLaw ν W →
      ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 ≤ C₂ → C₂ ≤ B * C₁ →
      (∀ g, C₁ ^ L ^ D * kernelWeight (loopKernel ν p s) torusSrc torusDst g ≤ W g) →
      (∀ g, W g ≤ C₂ ^ L ^ D * kernelWeight (loopKernel ν p s) torusSrc torusDst g) →
      ∀ c : (Fin D → ZMod L) → Bool, (∀ x i, c (x + Pi.single i 1) = !c x) →
        ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ), ∀ x y : Fin D → ZMod L,
          0 < ∫ g, W g ∂Measure.pi (fun _ : Fin D → ZMod L ↦ ν) ∧
          1 - ε ≤ (∫ g, W g ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν)⁻¹ *
            ∫ g, W g *
              ((1 - ((centerSymbol δ z (g x) : ℕ) : ℝ)) * (1 - ((centerSymbol δ z (g y) : ℕ) : ℝ)))
                ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν := by
  obtain ⟨e, c₁, C, he, hc₁, hC, hest⟩ := hp.exists_estimates
  set r : ℝ := min (1 / (16 * Real.exp 1)) (ε / (256 * Real.exp 1 * D + 4)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 16 * Real.exp 1 * r ≤ 1 := by
    have h1 : r ≤ 1 / (16 * Real.exp 1) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hr2 : (256 * Real.exp 1 * D + 4) * r ≤ ε := by
    have h1 : r ≤ ε / (256 * Real.exp 1 * D + 4) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  set θ : ℝ := min 1 (r ^ 2 * c₁ / (B * 2 ^ (2 * D + 1))) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨s₀, hs₀, hs₀1, hbad⟩ := hp.exists_bad_le hδ₁ hδ hδ4 (pow_pos hθ0 (2 ^ (D + 1)))
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨hlow, hvol, -⟩ := hest s hs (hss.trans hs₀1)
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (p s 1) one_lt_two
  have hM1 := hp.one_le hs
  have hM0 : 0 < p s 1 := one_pos.trans_le hM1
  refine ⟨L₀, fun L _ hL hL4 W hWr C₁ C₂ hC₁ hC₂ hCB hW₁ hW₂ c hc z hz x y ↦ ?_⟩
  have hv0 : 0 < ν.real (groupBall (n := n) (e * √s)) :=
    groupBall_pos ν (mul_pos he (Real.sqrt_pos.2 hs))
  have key := hWr.law_order (hp.isLinkKernel hs) (σ := centerSymbol δ z)
    (measurable_centerSymbol δ z) c hC₁ hC₂ hW₁ hW₂ hL4 hD hc hM1 (hp.loopKernel_le hs) hθ0.le
    (min_le_left _ _)
    (fun x y h ↦ hbad s hs hss z hz x y h) (isClosed_groupBall _).measurableSet hv0 le_rfl
    (half_pos hM0) hlow (hL₀.le.trans (pow_le_pow_right₀ one_le_two hL)) hr0.le hr1 ?_ x y
  · exact ⟨key.1, le_trans (by linarith) key.2⟩
  · have h1 : θ * (B * 2 ^ (2 * D + 1)) ≤ r ^ 2 * c₁ := by
      have : θ ≤ r ^ 2 * c₁ / (B * 2 ^ (2 * D + 1)) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    have h2 : 2 ^ (2 * (d + 1) + 1) = (2 : ℝ) ^ (d + 1 + 1) * 2 ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      ring
    rw [Nat.add_sub_cancel, div_pow]
    have h3 : B * (2 ^ (d + 1 + 1) * θ * p s 1 ^ d) * 2 ^ (d + 1) ≤
        r ^ 2 * (ν.real (groupBall (n := n) (e * √s)) * p s 1 ^ (d + 1)) := by
      calc _ = θ * (B * 2 ^ (2 * (d + 1) + 1)) * p s 1 ^ d := by rw [h2]; ring
        _ ≤ r ^ 2 * c₁ * p s 1 ^ d := by gcongr
        _ ≤ r ^ 2 * (ν.real (groupBall (n := n) (e * √s)) * p s 1) * p s 1 ^ d := by gcongr
        _ = _ := by ring
    have h4 : B * (2 ^ (d + 1 + 1) * θ * p s 1 ^ d) ≤
        r ^ 2 * (ν.real (groupBall (n := n) (e * √s)) * (p s 1 ^ (d + 1) / 2 ^ (d + 1))) := by
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact h3
    calc _ ≤ B * C₁ * (2 ^ (d + 1 + 1) * θ * p s 1 ^ d) :=
          mul_le_mul_of_nonneg_right hCB (by positivity)
      _ = C₁ * (B * (2 ^ (d + 1 + 1) * θ * p s 1 ^ d)) := by ring
      _ ≤ C₁ * (r ^ 2 * (ν.real (groupBall (n := n) (e * √s)) *
            (p s 1 ^ (d + 1) / 2 ^ (d + 1)))) := mul_le_mul_of_nonneg_left h4 hC₁.le
      _ = _ := by ring

/-- **Order of the Polyakov loops at small `s`.** Let `D ≥ 2` and let `p` be a heat family on
`SU(N)` with the loop kernel `K_s`. For every `ε > 0` and every small `δ > 0` there is `s₀` such
that for `0 < s ≤ s₀`, all large `L` with `4 ∣ L`, every central element `z` and ALL vertices `x`,
`y` of the torus `(ℤ/L)^D` the mean of `σ(g_x) σ(g_y)` with the weight `Π K_s(g_x, g_y)` over the
links is at least `1 - ε`, where `σ = 1` within `δ` of `z`, `σ = -1` within `δ` of another central
element, and `σ = 0` otherwise. -/
theorem IsHeatFamily.exists_loop_order {D : ℕ} (hD : 2 ≤ D) {δ₁ : ℝ}
    (hδ₁ : ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ),
      ∀ w ∈ Subgroup.center (specialUnitaryGroup n ℂ), z ≠ w → δ₁ ≤ dist1 (z * w⁻¹))
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : 4 * δ ≤ δ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ c : (Fin D → ZMod L) → Bool, (∀ x i, c (x + Pi.single i 1) = !c x) →
        ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ), ∀ x y : Fin D → ZMod L,
          0 < ∫ g, kernelWeight (loopKernel ν p s) torusSrc torusDst g
              ∂Measure.pi (fun _ : Fin D → ZMod L ↦ ν) ∧
          1 - ε ≤ (∫ g, kernelWeight (loopKernel ν p s) torusSrc torusDst g
              ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν)⁻¹ *
            ∫ g, kernelWeight (loopKernel ν p s) torusSrc torusDst g *
              ((1 - ((centerSymbol δ z (g x) : ℕ) : ℝ)) * (1 - ((centerSymbol δ z (g y) : ℕ) : ℝ)))
                ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν := by
  obtain ⟨s₀, hs₀, h⟩ := hp.exists_loop_order_law hD hδ₁ hδ hδ4 hε one_pos
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL hL4 ↦ hL₀ L hL hL4 _ ((hp.isLinkKernel hs).isReflectedLaw
    ((even_iff_two_dvd).2 ((by norm_num : 2 ∣ 4).trans hL4))) 1 1 one_pos zero_le_one (by norm_num)
    (fun g ↦ by rw [one_pow, one_mul]) fun g ↦ by rw [one_pow, one_mul]⟩

end LGT.TransferMatrix
