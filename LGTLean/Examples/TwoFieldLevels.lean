/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GapDifferentiable
import LGTLean.Examples.LargeGroupHiggsLine
import LGTLean.Examples.TwoFieldRegimes

/-!
# At most two low levels for a gauge theory with matter, for finite groups of large order

Let `G` be a finite group with `q` elements, abelian or not, on the `L × L` torus, and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on all states of the links (`LGT.GroupElement.torusTwoFieldHamiltonian`): the gauge theory with a
matter field with values in `G`, in the unitary gauge, `h` the coupling of the hops of the matter.
For `2 a > b` the regimes of confinement (small `h`) and the Higgs regime (large `h`) are separated
by a corner of the energy at one field `h_c`.

* `LGT.GroupElement.finrank_le_two_torus`: **at most two levels** below `E₀ + g/2` on every torus
  of even size, for given `q` and couplings with explicit conditions.
* `LGT.GroupElement.exists_two_levels`: **for every `K` there is `q₀` such that for every finite
  group with at least `q₀` elements, all couplings `a`, `b`, `J ≥ s > 0` with `a, J ≤ K s` and
  `2 a - b ≥ s / K`, every `h ≥ 0` and every even `L ≥ 2`, a space of states with energies below
  `E₀ + s / (2 ^ 18 K)` has dimension at most two.** The bound does not depend on `L`, `q` or `h`,
  and the field `h_c` is included.
* `LGT.GroupElement.exists_two_levels_and_no_gap`: **near `h_c` one level is not enough**: in
  addition, for every `g > 0` there are couplings `h` arbitrarily near `h_c` and arbitrarily large
  tori on which there is not one ground state with a gap `g`.

* `LGT.GroupElement.exists_not_hasGap_of_corner`: the last statement for any corner of the energy.

Away from `h_c` there is only one level, see `LGTLean/Examples/TwoFieldGap.lean` for all even `L`
and `LGTLean/Examples/TwoFieldOneLevel.lean` for every `h ≠ h_c` and large even `L`. In the second
statement the tori may have an odd size.
-/

open Finset Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-- **At most two levels** on a torus of even size. -/
theorem finrank_le_two_torus {t a b J h τ M g E₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (horder : τ * b / 2 + Real.log (Fintype.card G) < 2 * (τ * a / 2)) (hg : 0 < g)
    (hsmall : 39690 * Real.exp (7 / 2 * (g * τ)) ≤ t)
    {f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)}
    (hf : IsLowest a b J h E₀ f)
    (W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)))
    (hW : ∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ <
      (E₀ + g / 2) * ‖f‖ ^ 2) : Module.finrank ℂ W ≤ 2 := by
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (G := G) (Λ := squareTorus (2 * ℓ))
    (plaq := squareTorusPlaquettes (2 * ℓ)) ha hb hJ.le hh
  have h1 := lowest_eq_sub ha.le hb hJ.le hh hΩ hl hf.ne_zero hf.energy hf.lowest
  have h2 := chainBound_torus (n := 2) le_rfl hτ ha hb hJ hh H
    (eventually_hasEnergy_two (by positivity) (by positivity) (by positivity) horder) hg.le hsmall
      hΩ hl
  rw [h1] at h2
  exact finrank_le_of_chainBound two_pos EventHistory.fewKinds_two ha hb hJ.le hh
    linkList_ne_nil Z2.squareTorus_connected hf.ne_zero hf.energy
    hf.lowest hg hτ h2 W (by exact_mod_cast hW)

end Torus

/-- The conditions on the order of the group. -/
theorem exists_order_two_levels {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    (1 : ℝ) < q ∧ 39690 * (q : ℝ) ^ (1 / 2048 : ℝ) ≤ (q : ℝ) ^ (1 / 1024 : ℝ) ∧
      51 * (8 * K ^ 2 * Real.log q) ≤ ((q : ℝ) ^ (1 / 1024 : ℝ)) ^ 8 := by
  have hq := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : ∀ᶠ q : ℕ in atTop, (39690 : ℝ) ≤ (q : ℝ) ^ (1 / 2048 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp hq).eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ q : ℕ in atTop, ‖Real.log q‖ ≤ (408 * K ^ 2)⁻¹ * ‖(q : ℝ) ^ (1 / 128 : ℝ)‖ :=
    hq.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 128)).def
      (by positivity : 0 < (408 * K ^ 2)⁻¹))
  obtain ⟨q₀, h3⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_gt_atTop 1)))
  refine ⟨q₀, fun q hq ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 q hq
  have h7 : (1 : ℝ) < q := by exact_mod_cast h6
  have h8 : (0 : ℝ) < q := by linarith
  refine ⟨h7, ?_, ?_⟩
  · rw [show (1 / 1024 : ℝ) = 1 / 2048 + 1 / 2048 by norm_num, Real.rpow_add h8]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · have h9 : ((q : ℝ) ^ (1 / 1024 : ℝ)) ^ 8 = (q : ℝ) ^ (1 / 128 : ℝ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 1024 : ℝ)) 8, ← Real.rpow_mul h8.le]
      norm_num
    rw [h9]
    rw [Real.norm_of_nonneg (Real.log_nonneg h7.le), Real.norm_of_nonneg (by positivity)] at h5
    have h10 : 0 < 408 * K ^ 2 := by positivity
    have h11 := mul_le_mul_of_nonneg_left h5 h10.le
    rw [mul_inv_cancel_left₀ h10.ne'] at h11
    linarith

/-- **The conditions on the couplings of half a slab**, for slabs of the length `16 K log q / s`. -/
theorem isLarge_scale {G : Type*} [Fintype G] {K s a b J τ : ℝ} (hK : 1 ≤ K)
    (h1 : (1 : ℝ) < Fintype.card G) (h3 : 51 * (8 * K ^ 2 * Real.log (Fintype.card G)) ≤
      ((Fintype.card G : ℝ) ^ (1 / 1024 : ℝ)) ^ 8) (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hsJ : s ≤ J) (haK : a ≤ K * s) (hJK : J ≤ K * s) (hab : s ≤ K * (2 * a - b))
    (hτ : τ = 16 * K * Real.log (Fintype.card G) / s) :
    IsLarge G ((Fintype.card G : ℝ) ^ (1 / 1024 : ℝ)) (τ * a / 2) (τ * b / 2) (τ * J / 2)
      (8 * K ^ 2 * Real.log (Fintype.card G)) ∧
        τ * b / 2 + Real.log (Fintype.card G) < 2 * (τ * a / 2) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  set lq := Real.log q with hlq
  have hq0 : 0 < q := by linarith
  have hlq0 : 0 < lq := Real.log_pos h1
  have hK0 : 0 < K := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτs : τ * s = 16 * K * lq := by rw [hτ]; field_simp
  have e1 : ∀ c, s ≤ c → 8 * lq ≤ τ * c / 2 := fun c hc ↦ by
    have h4 : τ * s ≤ τ * c := mul_le_mul_of_nonneg_left hc hτ0.le
    nlinarith
  have e2 : ∀ c, c ≤ K * s → τ * c / 2 ≤ 8 * K ^ 2 * lq := fun c hc ↦ by
    have h4 : τ * c ≤ τ * (K * s) := mul_le_mul_of_nonneg_left hc hτ0.le
    have h5 : τ * (K * s) = K * (16 * K * lq) := by rw [← hτs]; ring
    nlinarith
  refine ⟨?_, ?_⟩
  · exact
      { one_le := Real.one_le_rpow h1.le (by norm_num)
        card := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num; exact hq
        links := e1 a hsa
        links_le := e2 a haK
        vertices := e1 J hsJ
        vertices_le := e2 J hJK
        plaquettes := by have := e1 b hsb; linarith
        size := h3 }
  · have h4 : τ * s ≤ τ * (K * (2 * a - b)) := mul_le_mul_of_nonneg_left hab hτ0.le
    rw [hτs] at h4
    have h5 : 16 * lq ≤ τ * (2 * a - b) := by
      refine le_of_mul_le_mul_left ?_ hK0
      calc K * (16 * lq) = 16 * K * lq := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    have h6 : τ * (2 * a - b) = 2 * (τ * a) - τ * b := by ring
    linarith

/-- **At most two low levels, for every field `h ≥ 0`.** -/
theorem exists_two_levels {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∀ h : ℝ, 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)), IsLowest a b J h E₀ f →
      ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
        (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ <
          (E₀ + s / (2 ^ 18 * K)) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2 := by
  obtain ⟨q₀, hq₀⟩ := exists_order_two_levels hK
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h hh ℓ _ E₀ f hf W hW ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hq₀ _ hG
  set q : ℝ := (Fintype.card G : ℝ) with hq
  set lq := Real.log q with hlq
  have hq0 : 0 < q := by linarith
  have hlq0 : 0 < lq := Real.log_pos h1
  have hK0 : 0 < K := by linarith
  set τ := 16 * K * lq / s with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨H, horder⟩ := isLarge_scale hK h1 h3 hs hsa hsb hsJ haK hJK hab hτ
  refine finrank_le_two_torus (g := s / (2 ^ 17 * K)) hτ0 (hs.trans_le hsa) (hs.le.trans hsb)
    (hs.trans_le hsJ) hh H horder (by positivity) ?_ hf W fun f hfW hf0 ↦ (hW f hfW hf0).trans_eq ?_
  · refine le_trans ?_ h2
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.rpow_def_of_pos hq0]
    refine Real.exp_le_exp.2 ?_
    have h4 : s / (2 ^ 17 * K) * τ = lq / 2 ^ 13 := by
      rw [hτ]
      field_simp
      norm_num
    rw [h4]
    change _ ≤ lq * _
    linarith
  · congr 2
    field_simp

/-- A function with a jump of the slope is not differentiable. -/
theorem not_hasDerivAt_of_jump {e : ℝ → ℝ} {c A B e' : ℝ} (hc : 0 < c) (hAB : B < A)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → A * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ B * (y - x)) : ¬ HasDerivAt e e' c := fun h ↦ by
  have hcont := h.continuousAt
  have h3 : ∀ x ∈ Set.Ioo 0 c, A ≤ slope e c x := fun x hx ↦ by
    have h4 : A * (c - x) ≤ e c - e x := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[<] c) (f := fun y ↦ A * (y - x))
        (g := fun y ↦ e y - e x) ?_ ?_ ?_
      · exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto c).mono_left
          nhdsWithin_le_nhds
      · exact (hcont.tendsto.sub_const _).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
        exact h1 x y hx.1.le hy.1 hy.2
    rw [slope_comm, slope_def_field, le_div_iff₀ (by linarith [hx.2])]
    exact h4
  have h5 : ∀ x ∈ Set.Ioi c, slope e c x ≤ B := fun x hx ↦ by
    have h4 : e x - e c ≤ B * (x - c) := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[>] c) (f := fun y ↦ e x - e y)
        (g := fun y ↦ B * (x - y)) ?_ ?_ ?_
      · exact (hcont.tendsto.const_sub _).mono_left nhdsWithin_le_nhds
      · exact ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto c).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hx] with y hy
        exact h2 y x hy.1 hy.2
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hx)]
    exact h4
  have h6 := hasDerivAt_iff_tendsto_slope.1 h
  have h7 : A ≤ e' := ge_of_tendsto (h6.mono_left (nhdsWithin_mono c fun x hx ↦ ne_of_lt hx))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hc) h3)
  have h8 : e' ≤ B := le_of_tendsto (h6.mono_left (nhdsWithin_mono c fun x hx ↦ ne_of_gt hx))
    (Filter.eventually_of_mem self_mem_nhdsWithin h5)
  linarith

/-- **Near a corner of the energy there is not one ground state with a gap**, for any given gap. -/
theorem exists_not_hasGap_of_corner {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a b J h_c ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hε : ε < 1 / 2) {e : ℝ → ℝ}
    (he : ∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) (hc0 : 0 < h_c)
    (hj1 : ∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e y - e x)
    (hj2 : ∀ x y, h_c < x → x < y → e y - e x ≤ 2 * ε * (y - x)) {g r : ℝ} (hg : 0 < g)
    (hr : 0 < r) (L₀ : ℕ) : ∃ h : ℝ, |h - h_c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧ L ≠ 0 ∧
      ∀ [NeZero L], ¬ HasGap G L a b J h g := by
  by_contra! hno
  set r' := min r h_c with hr'
  have hr0 : 0 < r' := lt_min hr hc0
  have hgap : ∀ u, |u| < r' → ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L →
      HasGap G L (a + u * 0) b J (h_c + u * 1) g := fun u hu L hL hL' ↦ by
    obtain ⟨_, h1⟩ := hno (h_c + u)
      (by rw [add_sub_cancel_left]; exact hu.trans_le (min_le_left _ _)) L
        ((le_max_left _ _).trans hL') (NeZero.ne L)
    rwa [mul_zero, add_zero, mul_one]
  have hlim : ∀ u, |u| < r' → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G),
        IsLowest (a + u * 0) b J (h_c + u * 1) (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e (h_c + u))) := fun u hu E₀ hE ↦ by
    have h2 := (abs_lt.1 hu).1
    have h3 := min_le_right r h_c
    have h4 : 0 ≤ h_c + u := by linarith
    simp only [mul_zero, add_zero, mul_one] at hE
    -- the lowest energies of the small tori
    obtain ⟨E₁, hE₁⟩ := exists_states (G := G) ha hJ hb.le h4
    have h5 := he (h_c + u) h4 (fun L ↦ if max L₀ 2 ≤ L then E₀ L else E₁ L) fun L hL hL2 ↦ by
      split_ifs with h6
      exacts [hE L h6, hE₁ L hL2]
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop (max L₀ 2)] with L hL
    rw [ite_eq_left hL]
  obtain ⟨e', h1⟩ := exists_hasDerivAt_energy (e := fun u ↦ e (h_c + u)) hg hr0 hgap hlim
  refine not_hasDerivAt_of_jump hc0 (by linarith : 2 * ε < 2 * (1 - ε)) hj1 hj2
    (e' := e') ?_
  have h2 := HasDerivAt.comp_sub_const (x := h_c) (a := h_c) (f := fun u ↦ e (h_c + u))
    (f' := e') (by rwa [sub_self])
  simpa using h2

/-- **Two low levels near the transition.** At most two levels for every `h ≥ 0`, and one is not
enough in any neighbourhood of `h_c`. -/
theorem exists_two_levels_and_no_gap {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ h_c : ℝ, 0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      (∀ h : ℝ, 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ)
        (f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)), IsLowest a b J h E₀ f →
        ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
          (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ <
            (E₀ + s / (2 ^ 18 * K)) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2) ∧
      ∀ g r : ℝ, 0 < g → 0 < r → ∀ L₀ : ℕ, ∃ h : ℝ, |h - h_c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧ L ≠ 0 ∧
        ∀ [NeZero L], ¬ HasGap G L a b J h g := by
  obtain ⟨q₁, hq₁⟩ := exists_two_levels hK
  obtain ⟨q₂, hq₂⟩ := exists_corner_field (ε := 1 / 4) (by norm_num) le_rfl
  have h0 : ∀ᶠ q : ℕ in atTop, K ≤ (q : ℝ) ^ (1 / 200 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _)
  obtain ⟨q₃, hq₃⟩ := eventually_atTop.1 h0
  refine ⟨max q₁ (max q₂ q₃), fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  have hK0 : 0 < K := by linarith
  have hba : b ≤ 2 * a := by
    have := (pos_iff_pos_of_mul_pos (hs.trans_le hab)).1 hK0
    linarith
  obtain ⟨e, h_c, he, -, hc1, hc0, hj1, hj2, -⟩ := hq₂ G ((le_max_left _ _).trans
    ((le_max_right _ _).trans hG)) a b J (hs.trans_le hsa) (hs.trans_le hsb) (hs.trans_le hsJ) (by
      refine (max_le haK hJK).trans (mul_le_mul (hq₃ _ ((le_max_right _ _).trans
        ((le_max_right _ _).trans hG))) (le_min (le_min hsa hsb) hsJ) hs.le (by positivity)))
  rw [min_eq_right hba] at hc1
  refine ⟨h_c, hc0, hc1, hq₁ G ((le_max_left _ _).trans hG) s a b J hs hsa hsb hsJ haK hJK hab,
    fun g r hg hr L₀ ↦ ?_⟩
  exact exists_not_hasGap_of_corner (hs.trans_le hsa) (hs.trans_le hsb) (hs.trans_le hsJ)
    (by norm_num) he hc0 hj1 hj2 hg hr L₀

end LGT.GroupElement

end
