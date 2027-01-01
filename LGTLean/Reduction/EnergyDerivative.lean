/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Expectation values from the energy density

Let `H(g) = g² D - Q/g²` be a family of Hamiltonians, as the Kogut–Susskind Hamiltonian of a gauge
theory with the electric term `D` and the magnetic term `Q`, and let `e_i(g)` be the ground state
energy densities of a sequence of systems, with volumes that grow, discretizations that are
refined or both. If `e_i → e` for every `g > 0` and `e` is differentiable at `g`, the densities of
`D` and `Q` in the ground states at `g`, and in all states whose energy density exceeds that of the
ground state by `δ_i → 0`, converge, and their limits are given by `e(g)` and `e'(g)`:

`D_i → (2 e + g e')/(4 g²)`, `Q_i → g² (g e' - 2 e)/4`

(`LGT.tendsto_of_energyDensity`). This is Griffiths' argument for the magnetization: a state gives,
as a trial state for the other couplings, a line above the concave function
`s ↦ inf (s D - Q)`, `s = g⁴`, that touches it at `s`, and such lines converge to the tangent of the
limit. No gap and no uniqueness of the ground state is used.

`e` is differentiable at all `g > 0` but countably many
(`LGT.countable_not_differentiableAt_energyDensity`), as `s ↦ √s e(s^{1/4})` is concave; a concave
function on an interval is differentiable outside a countable set
(`LGT.countable_not_differentiableAt_of_concaveOn`).

For a Hamiltonian that is a linear function of several couplings, the limits of the energy densities
of the terms are the partial derivatives of `e`, where they exist
(`LGT.tendsto_of_energyDensity_line`), and on every line of couplings all but countably many points
are such (`LGT.concaveOn_energyDensity`, `LGT.countable_not_differentiableAt_line`).

The statements mention no gauge theory; the file moves to QICLean.

## Main results

* `LGT.countable_not_differentiableAt_of_convexOn`,
  `LGT.countable_not_differentiableAt_of_concaveOn` — the points where a convex function is not
  differentiable.
* `LGT.tendsto_of_supergradient` — the convergence of the slopes.
* `LGT.tendsto_of_energyDensity_line`, `LGT.concaveOn_energyDensity`,
  `LGT.countable_not_differentiableAt_line` — several couplings.
* `LGT.tendsto_of_energyDensity` — **the convergence of the electric and the magnetic energy**.
* `LGT.countable_not_differentiableAt_energyDensity` — the exceptional couplings are countable.
-/

noncomputable section

namespace LGT

open Filter Set Topology

/-- **A convex function is differentiable outside a countable set.** -/
theorem countable_not_differentiableAt_of_convexOn {f : ℝ → ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f) :
    {x | x ∈ interior S ∧ ¬DifferentiableAt ℝ f x}.Countable := by
  have h1 : ∀ x : {x | x ∈ interior S ∧ ¬DifferentiableAt ℝ f x},
      ∃ q : ℚ, derivWithin f (Iio x.val) x.val < q ∧ (q : ℝ) < derivWithin f (Ioi x.val) x.val := by
    rintro ⟨x, hx, hd⟩
    refine exists_rat_btwn (lt_of_le_of_ne (hf.leftDeriv_le_rightDeriv_of_mem_interior hx)
      fun h ↦ hd ?_)
    have h2 := (hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx).Iic_of_Iio
    have h3 := (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx).Ici_of_Ioi
    rw [h] at h2
    have h4 := h2.union h3
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h4
    exact h4.differentiableAt
  choose q hq using h1
  have hinj : Function.Injective q := by
    have h2 : ∀ x y, x.val < y.val → q x < q y := fun x y hxy ↦ by
      have h3 := hf.rightDeriv_le_slope_of_mem_interior x.property.1
        (interior_subset y.property.1) hxy
      have h4 := hf.slope_le_leftDeriv_of_mem_interior (interior_subset x.property.1)
        y.property.1 hxy
      exact_mod_cast (hq x).2.trans_le ((h3.trans h4).trans (hq y).1.le)
    intro x y h
    rcases lt_trichotomy x.val y.val with h3 | h3 | h3
    · exact absurd h (h2 x y h3).ne
    · exact Subtype.ext h3
    · exact absurd h (h2 y x h3).ne'
  exact Set.countable_coe_iff.1 hinj.countable

/-- **A concave function is differentiable outside a countable set.** -/
theorem countable_not_differentiableAt_of_concaveOn {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ConcaveOn ℝ S f) : {x | x ∈ interior S ∧ ¬DifferentiableAt ℝ f x}.Countable := by
  have h1 : {x | x ∈ interior S ∧ ¬DifferentiableAt ℝ f x} ⊆
      {x | x ∈ interior S ∧ ¬DifferentiableAt ℝ (-f) x} := fun x hx ↦
    ⟨hx.1, fun h ↦ hx.2 (by simpa using h.neg)⟩
  exact (countable_not_differentiableAt_of_convexOn hf.neg).mono h1

variable {I : Type*} {l : Filter I}

/-- **The convergence of slopes.** Let `G_i(t) → G(t)` for all `t` near `g`, and let
`G_i(t) ≤ σ(t) D_i - Q_i` for these `t`, with equality up to `δ_i → 0` at `t = g`. If `G` and `σ`
are differentiable at `g` and `σ'(g) > 0`, then `D_i → G'(g)/σ'(g)` and
`Q_i → σ(g) G'(g)/σ'(g) - G(g)`. -/
theorem tendsto_of_supergradient {G : I → ℝ → ℝ} {G₀ σ : ℝ → ℝ} {g m σ' : ℝ} {D Q δ : I → ℝ}
    {T : Set ℝ} (hT : T ∈ 𝓝 g) (hlim : ∀ t ∈ T, Tendsto (fun i ↦ G i t) l (𝓝 (G₀ t)))
    (hG₀ : HasDerivAt G₀ m g) (hσ : HasDerivAt σ σ' g) (hσ' : 0 < σ')
    (hle : ∀ᶠ i in l, ∀ t ∈ T, G i t ≤ σ t * D i - Q i)
    (hge : ∀ᶠ i in l, σ g * D i - Q i ≤ G i g + δ i) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto D l (𝓝 (m / σ')) ∧ Tendsto Q l (𝓝 (σ g * (m / σ') - G₀ g)) := by
  have hg : g ∈ T := mem_of_mem_nhds hT
  have hq : Tendsto (fun t ↦ (G₀ t - G₀ g) / (σ t - σ g)) (𝓝[≠] g) (𝓝 (m / σ')) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hG₀).div (hasDerivAt_iff_tendsto_slope.1 hσ)
      hσ'.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Pi.div_apply, slope_def_field, slope_def_field, div_div_div_cancel_right₀
      (sub_ne_zero.2 ht)]
  have hs : ∀ᶠ t in 𝓝[≠] g, 0 < slope σ g t :=
    (tendsto_order.1 (hasDerivAt_iff_tendsto_slope.1 hσ)).1 0 hσ'
  have hne : ∀ᶠ t in 𝓝[≠] g, t ∈ T := nhdsWithin_le_nhds hT
  have hq' : ∀ t ∈ T, Tendsto (fun i ↦ (G i t - G i g - δ i) / (σ t - σ g)) l
      (𝓝 ((G₀ t - G₀ g) / (σ t - σ g))) := fun t ht ↦ by
    have := (((hlim t ht).sub (hlim g hg)).sub hδ).div_const (σ t - σ g)
    rwa [sub_zero] at this
  have key : ∀ᶠ i in l, ∀ t ∈ T, G i t - G i g - δ i ≤ (σ t - σ g) * D i := by
    filter_upwards [hle, hge] with i h1 h2 t ht
    linarith [h1 t ht]
  have hD : Tendsto D l (𝓝 (m / σ')) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have h1 := ((tendsto_order.1 hq).1 a ha).and (hs.and hne)
      obtain ⟨t, ⟨h2, h3, h4⟩, ht⟩ := ((h1.filter_mono
        (nhdsWithin_mono g (s := Ioi g) fun t ht ↦ ne_of_gt ht)).and self_mem_nhdsWithin).exists
      have ht' : g < t := ht
      have h5 : 0 < σ t - σ g := by
        rw [slope_def_field] at h3
        exact (div_pos_iff_of_pos_right (sub_pos.2 ht')).1 h3
      filter_upwards [key, (tendsto_order.1 (hq' t h4)).1 a h2] with i h6 h7
      refine h7.trans_le ?_
      rw [div_le_iff₀' h5]
      exact h6 t h4
    · have h1 := ((tendsto_order.1 hq).2 a ha).and (hs.and hne)
      obtain ⟨t, ⟨h2, h3, h4⟩, ht⟩ := ((h1.filter_mono
        (nhdsWithin_mono g (s := Iio g) fun t ht ↦ ne_of_lt ht)).and self_mem_nhdsWithin).exists
      have ht' : t < g := ht
      have h5 : σ t - σ g < 0 := by
        rw [slope_def_field] at h3
        by_contra h
        exact absurd h3 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 h) (sub_neg.2 ht').le))
      filter_upwards [key, (tendsto_order.1 (hq' t h4)).2 a h2] with i h6 h7
      refine lt_of_le_of_lt ?_ h7
      rw [le_div_iff_of_neg' h5]
      exact h6 t h4
  refine ⟨hD, ?_⟩
  have h1 : Tendsto (fun i ↦ σ g * D i - G i g) l (𝓝 (σ g * (m / σ') - G₀ g)) :=
    (hD.const_mul _).sub (hlim g hg)
  have h2 : Tendsto (fun i ↦ σ g * D i - G i g - δ i) l (𝓝 (σ g * (m / σ') - G₀ g)) := by
    simpa using h1.sub hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hge] with i h
    linarith
  · filter_upwards [hle] with i h
    linarith [h g hg]

/-! ### Several couplings -/

section Couplings

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ℰ : I → W → ℝ} {e : W → ℝ}

/-- **Expectation values from the energy density, with several couplings.** Let `ℰ_i(p) → e(p)` for
the couplings on a line through `p` near `p`, and let `F_i(p)` be the energy density of a state as a
linear function of the couplings: `ℰ_i ≤ F_i` near `p` on the line, with equality up to `δ_i → 0` at
`p`. If `e` has the derivative `e'` at `p` in the direction `q`, then `F_i(q) → e'`. -/
theorem tendsto_of_energyDensity_line {F : I → W →ₗ[ℝ] ℝ} {p q : W} {e' : ℝ} {δ : I → ℝ}
    {T : Set ℝ} (hT : T ∈ 𝓝 0)
    (hlim : ∀ s ∈ T, Tendsto (fun i ↦ ℰ i (p + s • q)) l (𝓝 (e (p + s • q))))
    (he : HasDerivAt (fun s : ℝ ↦ e (p + s • q)) e' 0)
    (hle : ∀ᶠ i in l, ∀ s ∈ T, ℰ i (p + s • q) ≤ F i (p + s • q))
    (hge : ∀ᶠ i in l, F i p ≤ ℰ i p + δ i) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i ↦ F i q) l (𝓝 e') := by
  have h := (tendsto_of_supergradient (l := l) (G := fun i s ↦ ℰ i (p + s • q)) (σ := fun s ↦ s)
    (D := fun i ↦ F i q) (Q := fun i ↦ -F i p) hT hlim he (hasDerivAt_id 0) one_pos (by
      filter_upwards [hle] with i h s hs
      refine (h s hs).trans (le_of_eq ?_)
      rw [map_add, map_smul, smul_eq_mul]
      ring) (by
      filter_upwards [hge] with i h
      simpa using h) hδ).1
  rwa [div_one] at h

/-- **The energy density is concave in the couplings**, as a limit of infima of linear functions. -/
theorem concaveOn_energyDensity [l.NeBot] {S : Set W} (hS : Convex ℝ S)
    (hlim : ∀ p ∈ S, Tendsto (fun i ↦ ℰ i p) l (𝓝 (e p)))
    (h : ∀ i, ∀ p ∈ S, ∀ η > 0, ∃ F : W →ₗ[ℝ] ℝ, (∀ q ∈ S, ℰ i q ≤ F q) ∧ F p ≤ ℰ i p + η) :
    ConcaveOn ℝ S e := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz := hS hx hy ha hb hab
  refine le_of_tendsto_of_tendsto' (((hlim x hx).const_mul a).add ((hlim y hy).const_mul b))
    (hlim _ hz) fun i ↦ le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨F, h1, h2⟩ := h i _ hz η hη
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (h1 x hx) ha)
    (mul_le_mul_of_nonneg_left (h1 y hy) hb)) (le_trans (le_of_eq ?_) h2)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **On every line of couplings the energy density is differentiable at all points but countably
many.** -/
theorem countable_not_differentiableAt_line {S : Set W} (he : ConcaveOn ℝ S e) (p q : W)
    (hS : IsOpen {s : ℝ | p + s • q ∈ S}) :
    {s : ℝ | p + s • q ∈ S ∧ ¬DifferentiableAt ℝ (fun s : ℝ ↦ e (p + s • q)) s}.Countable := by
  have h1 : ConcaveOn ℝ {s : ℝ | p + s • q ∈ S} fun s : ℝ ↦ e (p + s • q) := by
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · have h2 := he.1 hx hy ha hb hab
      rw [Set.mem_ofPred_eq]
      convert h2 using 1
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul, smul_eq_mul, smul_eq_mul]
    · refine (he.2 hx hy ha hb hab).trans (le_of_eq (congrArg e ?_))
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul, smul_eq_mul, smul_eq_mul]
  have h2 := countable_not_differentiableAt_of_concaveOn h1
  rwa [hS.interior_eq] at h2

end Couplings

/-! ### The Kogut–Susskind parametrization -/

/-- **The electric and the magnetic energy from the energy density.** Let `e_i(t) → e(t)` for every
`t > 0`, let `e` have the derivative `e'` at `g > 0`, and let `D_i`, `Q_i` satisfy
`e_i(t) ≤ t² D_i - Q_i/t²` for all `t > 0`, with equality up to `δ_i → 0` at `g`, as the
densities of the electric and of the magnetic term in approximate ground states at `g` do. Then
`D_i → (2 e + g e')/(4 g²)` and `Q_i → g² (g e' - 2 e)/4`. -/
theorem tendsto_of_energyDensity {ℰ : I → ℝ → ℝ} {e : ℝ → ℝ} {g e' : ℝ} {D Q δ : I → ℝ}
    (hg : 0 < g) (hlim : ∀ t > 0, Tendsto (fun i ↦ ℰ i t) l (𝓝 (e t))) (he : HasDerivAt e e' g)
    (hle : ∀ᶠ i in l, ∀ t > 0, ℰ i t ≤ t ^ 2 * D i - Q i / t ^ 2)
    (hge : ∀ᶠ i in l, g ^ 2 * D i - Q i / g ^ 2 ≤ ℰ i g + δ i) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto D l (𝓝 ((2 * e g + g * e') / (4 * g ^ 2))) ∧
      Tendsto Q l (𝓝 (g ^ 2 * (g * e' - 2 * e g) / 4)) := by
  have h1 := tendsto_of_supergradient (l := l) (G := fun i t ↦ t ^ 2 * ℰ i t)
    (G₀ := fun t ↦ t ^ 2 * e t) (σ := fun t ↦ t ^ 4) (δ := fun i ↦ g ^ 2 * δ i) (D := D) (Q := Q)
    (Ioi_mem_nhds hg) (fun t ht ↦ (hlim t ht).const_mul _) ((hasDerivAt_pow 2 g).mul he)
    (hasDerivAt_pow 4 g) (by positivity) (by
      filter_upwards [hle] with i h t ht
      have ht' : 0 < t := ht
      calc t ^ 2 * ℰ i t ≤ t ^ 2 * (t ^ 2 * D i - Q i / t ^ 2) :=
            mul_le_mul_of_nonneg_left (h t ht) (by positivity)
        _ = t ^ 4 * D i - Q i := by field_simp) (by
      filter_upwards [hge] with i h
      calc g ^ 4 * D i - Q i = g ^ 2 * (g ^ 2 * D i - Q i / g ^ 2) := by field_simp
        _ ≤ g ^ 2 * (ℰ i g + δ i) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring) (by simpa using hδ.const_mul (g ^ 2))
  refine ⟨?_, ?_⟩
  · convert h1.1 using 2
    norm_num
    field_simp
  · convert h1.2 using 2
    norm_num
    field_simp
    ring

/-- **The exceptional couplings are countable.** Let `e_i(t) → e(t)` for every `t > 0`, where
`e_i(t)` is the infimum of functions `t² D - Q/t²`. Then `e` is differentiable at all `t > 0` but
countably many. -/
theorem countable_not_differentiableAt_energyDensity [l.NeBot] {ℰ : I → ℝ → ℝ} {e : ℝ → ℝ}
    (hlim : ∀ t > 0, Tendsto (fun i ↦ ℰ i t) l (𝓝 (e t)))
    (h : ∀ i, ∀ t > 0, ∀ η > 0, ∃ D Q : ℝ, (∀ s > 0, ℰ i s ≤ s ^ 2 * D - Q / s ^ 2) ∧
      t ^ 2 * D - Q / t ^ 2 ≤ ℰ i t + η) :
    {t | 0 < t ∧ ¬DifferentiableAt ℝ e t}.Countable := by
  set F : ℝ → ℝ := fun s ↦ √s * e √√s with hF
  have hr : ∀ s > 0, 0 < √√s := fun s hs ↦ Real.sqrt_pos.2 (Real.sqrt_pos.2 hs)
  have hr2 : ∀ s > 0, √√s ^ 2 = √s := fun s hs ↦ Real.sq_sqrt (Real.sqrt_nonneg s)
  have hlimF : ∀ s > 0, Tendsto (fun i ↦ √s * ℰ i √√s) l (𝓝 (F s)) := fun s hs ↦
    (hlim _ (hr s hs)).const_mul _
  have hconc : ConcaveOn ℝ (Ioi 0) F := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hz : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    set z := a • x + b • y with hzdef
    refine le_of_tendsto_of_tendsto' (((hlimF x hx).const_mul a).add ((hlimF y hy).const_mul b))
      (hlimF z hz) fun i ↦ le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨D, Q, h1, h2⟩ := h i √√z (hr z hz) (η / √z) (div_pos hη (Real.sqrt_pos.2 hz))
    have h3 : ∀ s > 0, √s * ℰ i √√s ≤ s * D - Q := fun s hs ↦ by
      have h4 := mul_le_mul_of_nonneg_left (h1 _ (hr s hs)) (Real.sqrt_nonneg s)
      rw [hr2 s hs, mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.2 hs).ne', ← mul_assoc,
        Real.mul_self_sqrt hs.le] at h4
      exact h4
    have h5 : z * D - Q ≤ √z * ℰ i √√z + η := by
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg z)
      rw [hr2 z hz, mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.2 hz).ne', ← mul_assoc,
        Real.mul_self_sqrt hz.le, mul_add, mul_div_cancel₀ _ (Real.sqrt_pos.2 hz).ne'] at h4
      exact h4
    refine le_trans ?_ h5
    have h6 := mul_le_mul_of_nonneg_left (h3 x hx) ha
    have h7 := mul_le_mul_of_nonneg_left (h3 y hy) hb
    have h8 : z * D - Q = a * (x * D - Q) + b * (y * D - Q) := by
      rw [hzdef, smul_eq_mul, smul_eq_mul]
      linear_combination Q * hab
    rw [h8]
    exact add_le_add h6 h7
  have hcount := countable_not_differentiableAt_of_concaveOn hconc
  rw [interior_Ioi] at hcount
  refine MapsTo.countable_of_injOn (f := fun t : ℝ ↦ t ^ 4) (t := _) ?_ ?_ hcount
  · rintro t ⟨ht, hd⟩
    refine ⟨pow_pos ht 4, fun h1 ↦ hd ?_⟩
    have h0 : DifferentiableAt ℝ (fun u : ℝ ↦ F (u ^ 4)) t :=
      DifferentiableAt.comp t (f := fun u : ℝ ↦ u ^ 4) h1 (by fun_prop)
    have h2 : DifferentiableAt ℝ (fun u ↦ F (u ^ 4) / u ^ 2) t :=
      by
      have : t ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := hu
    have h3 : √(u ^ 4) = u ^ 2 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hF]
    dsimp only
    rw [h3, Real.sqrt_sq hu'.le]
    field_simp
  · exact fun x hx y hy h1 ↦ (pow_left_inj₀ hx.1.le hy.1.le four_ne_zero).1 h1

end LGT
