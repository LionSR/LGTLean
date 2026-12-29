/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleCosine

/-!
# Uniform heat-bath estimates for the periodic XY model

The chain opened at a single spin is a planar chart of width one.
The two vertical sides use the same boundary spin and cancel identically.
Two long overlapping segments control a large cycle. On a short cycle
one can instead rotate the entire chain at small cost. For comparison,
Caputo, Ott and Shapira, arXiv:2407.12610v1, lines 492–506, bound the
relaxation time of the gradient dynamics by a multiple of
`β^(3/2) exp(2β) N²`. In their normalization our estimate is of order
`β (1+β) exp(2β)`, independently of the length.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.XY

open HeatBath Landscape CircleHeatBath

variable {β : ℝ} {N : ℕ} [NeZero N]

/-- Gibbs weight of the periodic nearest-neighbor XY chain. -/
def gibbs (N : ℕ) [NeZero N] (β : ℝ) : Weight (ZMod N) Circle :=
  (angleCycle N).circleWeight β

theorem gibbs_apply (x : ZMod N → Circle) :
    (gibbs N β).val x = ∏ i : ZMod N, Real.exp (β * ((x i / x (i - 1) : Circle) : ℂ).re) := by
  simp only [gibbs, Lattice.circleWeight, ContinuousMap.coe_mk, AngleModel.weight,
    angleCycle_divergence]

theorem law : Law (angleCycle N).circleAction β N (gibbs N β) := by
  simpa only [ZMod.card, gibbs] using (angleCycle N).law_circleWeight (β := β)

private theorem cast_inj {i j : ℕ} (hi : i ≤ N) (hj₀ : 0 < j) (hj : j < N)
    (h : (i : ZMod N) = j) : i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj] at h
  rcases hi.lt_or_eq with hi | rfl
  · rwa [Nat.mod_eq_of_lt hi] at h
  · simp at h
    omega

/-- The vertical sides of the chart are identified and cancel in every face. -/
def chart (β : ℝ) (a : ZMod N) : PlanarChart (gibbs N β).val
    (fun z ↦ Real.exp (β * ((z⁻¹ : Circle) : ℂ).re)) 1 N where
  h _ j := a + j
  v _ _ := a
  rest _ := 1
  h_inj hi hj hi' hj₀ hj' he := ⟨by omega, cast_inj hj hj₀ hj' (add_left_cancel he)⟩
  v_inj := by intros; omega
  h_ne_v := by intros; omega
  v_ne_h := by
    intro i j i' j' _ _ _ hj₀ hj he
    exact hj₀.ne (cast_inj (Nat.zero_le N) hj₀ hj (add_left_cancel (a := a) (by simpa using he)))
  rest_pos _ := one_pos
  rest_congr _ _ _ := rfl
  weight_eq x := by
    rw [one_mul, prod_product, range_one, prod_singleton]
    rw [gibbs_apply]
    symm
    refine prod_nbij (fun j ↦ a + (j : ZMod N) + 1) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro i hi j hj h
      have he := add_left_cancel (add_right_cancel h)
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp hi),
        Nat.mod_eq_of_lt (mem_range.mp hj)] at he
      exact he
    · intro i _
      exact ⟨(i - 1 - a).val, mem_range.mpr (ZMod.val_lt _), by simp⟩
    · intro j _
      simp only [planarHolonomy, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
      rw [Circle.coe_inv_eq_conj, Complex.conj_re]
      have h (u v w : Circle) : u⁻¹ * v * w * v⁻¹ = w / u := by
        rw [mul_right_comm _ v w, mul_inv_cancel_right, mul_comm, div_eq_mul_inv]
      rw [h]

theorem dualPath_eq (a : ZMod N) :
    (chart β a).dualPath 0 1 0 N = univ.erase a := by
  let C := chart β a
  ext i
  have he : C.h 0 (i - a).val = i := by simp [C, chart]
  have hi := ZMod.val_lt (i - a)
  rw [mem_erase, and_iff_left (mem_univ _), ← sub_ne_zero, ← ZMod.val_ne_zero]
  constructor
  · intro h
    have hr := C.dualPath_subset_region le_rfl le_rfl h
    rw [← he, C.h_mem_region le_rfl le_rfl (by decide) hi.le] at hr
    omega
  · intro h
    have hd := C.h_mem_dualPath (i := 0) le_rfl (by decide : 0 < 1)
      (Nat.pos_of_ne_zero h) hi
    rwa [he] at hd

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

private theorem opened (hβ : 0 ≤ β) (a : ZMod N) :
    (gibbs N β).Poincare (fun _ ↦ ν) (univ.erase a)
      (16384 * (β + 1) * Real.exp (2 * β)) ∧
    (gibbs N β).Tensorizes (fun _ ↦ ν) (univ.erase a)
      (48000000 * ((β + 1) ^ 2 * Real.exp (2 * β))) := by
  rw [← dualPath_eq (β := β)]
  exact path_bounds ν hβ (chart β a)

private theorem large_cover (hβ : 0 ≤ β) {k : ℕ} (hk : 0 < k) (hN : 2 * k ≤ N) :
    let A := univ.erase (0 : ZMod N)
    let B := univ.erase (k : ZMod N)
    A ∪ B = univ ∧ ∃ J ⊆ A ∩ B,
      ((gibbs N β).marginal (fun _ ↦ ν) J).Cut A B (Real.exp (β * π ^ 2 / k) ^ 2) := by
  let C := chart β (0 : ZMod N)
  let A := univ.erase (0 : ZMod N)
  let B := univ.erase (k : ZMod N)
  have hlt : k < N := by omega
  have hn : (0 : ZMod N) ≠ k := by
    intro h
    have := congrArg ZMod.val h
    simp [ZMod.val_natCast_of_lt hlt] at this
    omega
  have hu : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro i
    simp only [A, B, mem_union, mem_erase, mem_univ, and_true]
    exact or_iff_not_imp_left.mpr fun h ↦ (not_not.mp h) ▸ hn
  have hsub (i j : ℕ) (h : i = 0 ∧ j = k ∨ i = k ∧ j = N) :
      C.region 0 1 i j ⊆ A ∩ B := by
    intro e he
    obtain ⟨l, t, ht, rfl⟩ | ⟨l, t, ht, rfl⟩ := C.exists_of_mem_region he
    · have ht' : t < N := by omega
      simp only [C, chart, zero_add, A, B, mem_inter, mem_erase, mem_univ, and_true]
      constructor
      · intro h0
        have := congrArg ZMod.val h0
        simp [ZMod.val_natCast_of_lt ht'] at this
        omega
      · intro hk'
        have := congrArg ZMod.val hk'
        simp [ZMod.val_natCast_of_lt ht', ZMod.val_natCast_of_lt hlt] at this
        omega
    · omega
  refine ⟨hu, _, union_subset (hsub 0 k (.inl ⟨rfl, rfl⟩))
    (hsub k N (.inr ⟨rfl, rfl⟩)), ?_⟩
  have ha := areaRatio ν hβ C hk
  have h1 := (ha 0 1 0 k le_rfl hlt.le (by simp)).integrated C _ ν le_rfl hlt.le
  have h2 := (ha 0 1 k N le_rfl le_rfl (by simp; omega)).integrated C _ ν le_rfl le_rfl
  have hd : Disjoint (Ico 0 1 ×ˢ Ico 0 k) (Ico 0 1 ×ˢ Ico k N) := by
    refine disjoint_left.mpr ?_
    simp only [mem_product, mem_Ico]
    omega
  have h := h1.union C _ ν h2 hd
  have he : (Ico 0 1 ×ˢ Ico 0 k) ∪ (Ico 0 1 ×ˢ Ico k N) = range 1 ×ˢ range N := by
    ext z
    simp only [mem_union, mem_product, mem_Ico, mem_range]
    omega
  rw [he, ← sq] at h
  refine h.cut C _ ν ?_ A B
  ext x
  rw [C.weight_eq, prod_apply]
  exact one_mul _

private def rotation (N : ℕ) [NeZero N] (β : ℝ) :
    Weight.Symmetry (fun _ ↦ ν) (gibbs N β) Circle univ where
  act _ g x := g * x
  continuous _ := continuous_mul
  mul _ _ _ _ := mul_assoc _ _ _
  fixed _ h := False.elim (h (mem_univ _))
  preserving _ g := measurePreserving_mul_left ν g
  invariant g x := by simp only [gibbs_apply, mul_div_mul_left_eq_div]

omit [IsProbabilityMeasure ν] in
private theorem rotation_steps (hβ : 0 ≤ β) :
    (rotation ν N β).SmallSteps (gibbs N β) univ (8 * N) (Real.exp (β * 1)) := by
  have hN := NeZero.pos N
  intro g
  obtain ⟨l, hl, hp, ht⟩ := factors (show 0 < 8 * N by omega) g
  refine ⟨l, hl, hp, fun t h B _ x ↦ ?_⟩
  let y := (rotation ν N β).move B t x
  have hy (i : ZMod N) : y i = if i ∈ B then t * x i else x i := by
    by_cases hi : i ∈ B <;>
      simp [y, Weight.Symmetry.move, Weight.Symmetry.shift, rotation, hi]
  have hc (i : ZMod N) : action (y i / y (i - 1)) - action (x i / x (i - 1)) ≤ π / ↑(8 * N) := by
    rw [hy, hy]
    split <;> split
    · rw [mul_div_mul_left_eq_div, sub_self]
      positivity
    · rw [mul_comm t _, mul_div_right_comm]
      exact (le_abs_self _).trans (single_change _ _ (ht t h))
    · rw [mul_comm t _, div_mul_eq_div_div, div_eq_mul_inv _ t]
      exact (le_abs_self _).trans (single_change _ _ (inv_mem_ball (ht t h)))
    · rw [sub_self]
      positivity
  have hh : (angleCycle N).circleAction y - (angleCycle N).circleAction x ≤ 1 := by
    rw [angleCycle_action, angleCycle_action, ← sum_sub_distrib]
    refine (sum_le_sum fun i _ ↦ hc i).trans ?_
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)) (line_step hN)
  rw [law x, law y, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh hβ]

private theorem cut_site (hβ : 0 ≤ β) (e : ZMod N) :
    (gibbs N β).Cut {e} {e} (Real.exp (2 * β) ^ 2) := by
  let F (i : ZMod N) : C(ZMod N → Circle, ℝ) :=
    ⟨fun x ↦ Real.exp (β * ((x i / x (i - 1) : Circle) : ℂ).re), by fun_prop⟩
  refine Weight.cut_of_product univ {e, e + 1} card_le_two (u := 1) (fun _ ↦ one_pos)
    (Off.one _) (φ := F) ?_ (wilson hβ).one_le
    (fun _ _ ↦ (wilson hβ).lower_pos) (fun i _ x ↦ (wilson hβ).bounds (x i / x (i - 1))) ?_
  · ext x
    rw [gibbs_apply, one_mul, prod_apply]
    rfl
  intro i _ h
  simp only [mem_insert, mem_singleton, not_or] at h
  left
  intro x y he
  have hi : x i = y i := he i (by simpa using h.1)
  have hj : x (i - 1) = y (i - 1) := he _ (by simpa [sub_eq_iff_eq_add] using h.2)
  simp only [F, ContinuousMap.coe_mk, hi, hj]

/-- **No length loss on a periodic XY chain.** The single-spin heat-bath
inverse gap costs one power of `1 + β` in addition to the Arrhenius factor.
Approximate tensorization costs two powers. -/
theorem estimates (N : ℕ) [NeZero N] (hβ : 0 ≤ β) :
    (gibbs N β).Poincare (fun _ ↦ ν) univ (10 ^ 8 * (β + 1) * Real.exp (2 * β)) ∧
    (gibbs N β).Tensorizes (fun _ ↦ ν) univ
      (2 * 10 ^ 10 * ((β + 1) ^ 2 * Real.exp (2 * β))) := by
  obtain ⟨k, hk, hlu, hq⟩ := length_scale hβ
  obtain ⟨ha, ha'⟩ := opened ν hβ (0 : ZMod N)
  by_cases hN : 2 * k ≤ N
  · obtain ⟨hu, J, hj, hc⟩ := large_cover ν hβ hk hN
    obtain ⟨hb, hb'⟩ := opened ν hβ (k : ZMod N)
    obtain ⟨h1, h2⟩ := subset_inter_iff.mp hj
    have hq' : 1 ≤ Real.exp (β * π ^ 2 / k) ^ 2 :=
      one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
    have hle : 2 * Real.exp (β * π ^ 2 / k) ^ 2 ≤ 18 := by
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.exp_pos _).le hq 2) (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)
    rw [← hu]
    constructor
    · refine (ha.union_of_marginal hb (by positivity) h1 h2 hc hq').mono ?_
      rw [← mul_assoc, ← mul_assoc]
      gcongr
      linarith
    · refine (ha'.union_of_marginal hb' (by positivity) h1 h2 hc hq').mono ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
  let σ := rotation ν N β
  have ht (a b : Circle) : ∃ g, σ.act 0 g a = b := ⟨b / a, div_mul_cancel _ _⟩
  have hN' : (N : ℝ) ≤ 45 * (β + 1) := by
    have hn : (N : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * k)
    linarith
  have hcost := line_cost hβ hN'
  have hs := rotation_steps ν hβ (N := N)
  have hm : insert 0 (univ.erase (0 : ZMod N)) = univ := insert_erase (mem_univ _)
  have hsub : univ ⊆ insert 0 (univ.erase (0 : ZMod N)) := hm.ge
  have hn := NeZero.pos N
  constructor
  · rw [← hm]
    refine σ.poincare_insert_of_smallSteps ν ht hsub (by positivity)
      (ha.mono ?_) (by positivity) hs ?_
    · gcongr
      norm_num
    · rwa [card_univ, ZMod.card]
  intro F
  have h := σ.entropy_insert_of_smallSteps ν ht (mem_univ _) hsub
    (one_le_pow₀ (wilson hβ).one_le) (cut_site hβ 0) (by positivity) (by positivity) hs F
  rw [hm, card_univ, ZMod.card] at h
  have hl := entropy_increment_cost hβ (C := 10 ^ 8)
    (x := (↑(8 * N) : ℝ) ^ 2 * N * Real.exp (β * 1)) (by positivity)
    (by simpa only [mul_assoc] using hcost)
  have hu := (ha' F).trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (erase_subset _ _) (fun _ _ _ ↦ (gibbs N β).entropy_nonneg _ _ _)) (by positivity))
  refine h.trans ((add_le_add_left hu _).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ (gibbs N β).entropy_nonneg _ _ _)
  simp only [mul_assoc] at hl ⊢
  linarith only [hl, show 0 < (β + 1) ^ 2 * Real.exp (2 * β) by positivity]


/-- The standard angular form has squared angular derivatives with no
temperature factor. The form in arXiv:2407.12610v1, lines 451–469,
is this form divided by `β`. -/
theorem gradient_poincare (hβ : 0 ≤ β)
    {f : C(ZMod N → Circle, ℝ)} {J : ZMod N → C(ZMod N → Circle, ℝ)}
    (hd : HasAngularGradient f J) :
    (gibbs N β).energy (fun _ ↦ ν) univ f ≤
      2 * π ^ 2 * 10 ^ 8 * (β + 1) * Real.exp (2 * β) *
        ∑ i, (gibbs N β).sq (fun _ ↦ ν) (J i) := by
  have h : FirstHarmonic (angleCycle N).circleAction := (angleCycle N).circleAction_harmonic
  simpa only [mul_assoc] using h.poincare ν law (by positivity) (estimates ν N hβ).1 hd

/-- The log-Sobolev bound also has no dependence on the chain length. -/
theorem gradient_logSobolev (hβ : 0 ≤ β)
    {f : C(ZMod N → Circle, ℝ)} {J : ZMod N → C(ZMod N → Circle, ℝ)}
    (hd : HasAngularGradient f J) :
    (gibbs N β).entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤
      2515200000000000 * (β + 1) ^ 2 * Real.exp (2 * β) *
        ∑ i, (gibbs N β).sq (fun _ ↦ ν) (J i) := by
  have h : FirstHarmonic (angleCycle N).circleAction := (angleCycle N).circleAction_harmonic
  refine (h.logSobolev ν law (by positivity) (estimates ν N hβ).2 hd).trans_eq ?_
  ring

/-- Test functions invariant under rotating every spin by the same angle. -/
def rotationInvariant (N : ℕ) := {f : C(ZMod N → Circle, ℝ) |
  ∀ (t : Circle) x, f (fun i ↦ t * x i) = f x}

omit [NeZero N] in
theorem rotationInvariant_add_const (f : C(ZMod N → Circle, ℝ)) (hf : f ∈ rotationInvariant N)
    (c : ℝ) : ContinuousMap.const _ c + f ∈ rotationInvariant N :=
  fun t x ↦ congrArg (c + ·) (hf t x)

theorem divergenceTests_subset_rotationInvariant :
    (angleCycle N).divergenceTests ⊆ rotationInvariant N := by
  intro f hf t x
  apply hf
  intro i
  simp only [angleCycle_divergence, mul_div_mul_left_eq_div]

/-- **Two-sided relaxation bounds in the normalization of Caputo, Ott
and Shapira**, arXiv:2407.12610v1, lines 451–469 and 492–506. The upper
bound eliminates the factor `N²` at the expense of a larger power of
`β`. The lower bound makes the size dependence explicit. We use continuous
angular partial derivatives for the variational definition. -/
theorem relaxation_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ {β : ℝ} {N : ℕ} [NeZero N] {S : Set C(ZMod N → Circle, ℝ)},
      52 ≤ β → 12 ≤ N → rotationInvariant N ⊆ S →
      c * β / (β + 1) ^ 2 * Real.exp (2 * β - max 1 (2 * π ^ 2 * β / N)) ≤
        β / (gibbs N β).gradientGap ν S ∧
      β / (gibbs N β).gradientGap ν S ≤
        2 * π ^ 2 * 10 ^ 8 * β * (β + 1) * Real.exp (2 * β) := by
  obtain ⟨C, hC, hu⟩ := Lattice.circleGradient_upper ν
  refine ⟨C⁻¹, by positivity, ?_⟩
  intro β N _ S hβ hN hS
  have h₀ : 0 ≤ β := by linarith
  have hn : 12 ≤ Fintype.card (ZMod N) := by rwa [ZMod.card]
  let p (v : ZMod N) := (angleCycle_connected v).some
  have hs := divergenceTests_subset_rotationInvariant.trans hS
  have hh : FirstHarmonic (angleCycle N).circleAction := (angleCycle N).circleAction_harmonic
  have hg := hh.gradientGap_spec ν (Lattice.exists_circleAction_pos p (by omega))
    ((Lattice.levelTests_subset_divergenceTests p).trans hs) (gibbs N β)
  let K := 2 * π ^ 2 * 10 ^ 8 * (β + 1) * Real.exp (2 * β)
  have hk : 0 < K := by unfold K; positivity
  have hl : K⁻¹ ≤ (gibbs N β).gradientGap ν S :=
    hg.2 fun _ _ _ hd ↦ (inv_mul_le_iff₀ hk).mpr (gradient_poincare ν h₀ hd)
  have hδ := lt_of_lt_of_le (inv_pos.mpr hk) hl
  have hp : (N : ℝ) ≠ 0 := by positivity
  have ht := hu p h₀ hβ hn (hs (Lattice.circleCharge_mem _))
  rw [ZMod.card, div_self hp, mul_one] at ht
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left h₀ hδ ht)
    rw [Real.exp_sub, Real.exp_sub]
    field_simp
  · refine (div_le_div_of_nonneg_left h₀ (inv_pos.mpr hk) hl).trans_eq ?_
    rw [div_inv_eq_mul]
    unfold K
    ring


/-- All rates have the same exponent at arbitrary relative rates of
growth of inverse temperature and chain length. -/
theorem tendsto_log_rates {ι : Type*} {l : Filter ι} {β : ι → ℝ} {N : ι → ℕ}
    [∀ i, NeZero (N i)] (hb : Tendsto β l atTop) (hn : Tendsto N l atTop)
    {θ : ℝ} (hθ : 0 ≤ θ) {S : ∀ i, Set C(ZMod (N i) → Circle, ℝ)}
    (hS : ∀ᶠ i in l, rotationInvariant (N i) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ a, ContinuousMap.const _ a + f ∈ S i) :
    let W (i) := gibbs (N i) (β i)
    Tendsto (fun i ↦ Real.log ((W i).gapL2 (fun _ ↦ ν)) / β i) l (𝓝 (-2)) ∧
    Tendsto (fun i ↦ Real.log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l (𝓝 (-2)) ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (-2)) ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i) l (𝓝 (-2)) := by
  refine Lattice.tendsto_log_circle_rates_of_tensorizes ν hb
    (Λ := fun i ↦ angleCycle (N i)) (fun _ v ↦ (angleCycle_connected v).some)
    (by simpa only [ZMod.card] using hn) (D := 1) one_pos ?_
    (c := 2 * 10 ^ 10) (by norm_num) 2 ?_ hθ
    (hS.mono fun _ hi ↦ divergenceTests_subset_rotationInvariant.trans hi) hs
  · refine Eventually.of_forall fun i ↦ ?_
    rw [ZMod.card, div_self (Nat.cast_ne_zero.mpr (NeZero.ne (N i)))]
  filter_upwards [hb.eventually (eventually_ge_atTop 0)] with i h
  rw [mul_assoc (2 * 10 ^ 10 : ℝ)]
  exact (estimates ν (N i) h).2

/-- The finite-size phase-slip barrier describes low temperature
uniformly over all periodic chains of length at least four. The sector
can be the full space or the class of rotation-invariant tests. -/
theorem uniform_activation {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {β : ℝ}, B ≤ β → ∀ {N : ℕ} [NeZero N], 4 ≤ N →
      ∀ {S : Set C(ZMod N → Circle, ℝ)}, rotationInvariant N ⊆ S →
      (∀ f ∈ S, ∀ a, ContinuousMap.const _ a + f ∈ S) →
      let W := gibbs N β
      let close (r : ℝ) := |Real.log r / β + AngleModel.activation N| < ε
      close (W.gapL2 (fun _ ↦ ν)) ∧ close (W.entropyRate (fun _ ↦ ν) univ θ) ∧
      close (W.gradientGap ν S) ∧ close (W.gradientEntropyRate ν S) := by
  let Q (b : ℝ) (n : ℕ) [NeZero n] (s : Set C(ZMod n → Circle, ℝ)) :=
    let W := gibbs n b
    let close (r : ℝ) := |Real.log r / b + AngleModel.activation n| < ε
    close (W.gapL2 (fun _ ↦ ν)) ∧ close (W.entropyRate (fun _ ↦ ν) univ θ) ∧
    close (W.gradientGap ν s) ∧ close (W.gradientEntropyRate ν s)
  let P (b : ℝ) (n : ℕ) := ∃ (_ : NeZero n) (s : Set C(ZMod n → Circle, ℝ)),
      rotationInvariant n ⊆ s ∧ (∀ f ∈ s, ∀ a, ContinuousMap.const _ a + f ∈ s) ∧ ¬Q b n s
  suffices hh : ∃ B : ℝ, 0 < B ∧ ∀ b ≥ B, ∀ n : ℕ, 4 ≤ n → ¬P b n by
    obtain ⟨B, hp, h⟩ := hh
    refine ⟨B, hp, ?_⟩
    intro b hb n _ hn S hS hs
    by_contra he
    exact h b hb n hn ⟨inferInstance, S, hS, hs, he⟩
  refine AngleModel.uniform_of_sequences id (4 ≤ ·) P
    (fun k ↦ (Set.finite_Iio k).subset fun _ h ↦ h.2) ?_ ?_
  · intro n hn b hb h
    unfold P at h
    choose en S hS hs he using h
    have := en 0
    let p (v : ZMod n) := (angleCycle_connected v).some
    have hlv := (Lattice.levelTests_subset_divergenceTests p).trans
      divergenceTests_subset_rotationInvariant
    have ht := Lattice.tendsto_log_circle_rates p (by rwa [ZMod.card]) ν hb
      (W := fun i ↦ gibbs n (b i)) (Eventually.of_forall fun _ ↦ ⟨_, law⟩) hθ
      (Eventually.of_forall fun i ↦ hlv.trans (hS i)) (Eventually.of_forall hs)
    rw [ZMod.card] at ht
    have hy : Tendsto (fun _ : ℕ ↦ AngleModel.activation n) atTop
        (𝓝 (AngleModel.activation n)) := tendsto_const_nhds
    obtain ⟨hg, ha, hd, hl⟩ := ht
    obtain ⟨i, hi⟩ := (AngleModel.eventually_close_rates hε hg ha hd hl hy).exists
    exact he i hi
  intro b n hb _ hn h
  unfold P at h
  choose en S hS hs he using h
  have : ∀ i, NeZero (n i) := en
  change Tendsto n atTop atTop at hn
  obtain ⟨hg, ha, hd, hl⟩ := tendsto_log_rates ν hb hn hθ
    (Eventually.of_forall hS) (Eventually.of_forall hs)
  have hy : Tendsto (fun i ↦ AngleModel.activation (n i)) atTop (𝓝 2) :=
    AngleModel.tendsto_activation.comp (tendsto_natCast_atTop_atTop.comp hn)
  obtain ⟨i, hi⟩ := (AngleModel.eventually_close_rates hε hg ha hd hl hy).exists
  exact he i hi

end LGT.XY
