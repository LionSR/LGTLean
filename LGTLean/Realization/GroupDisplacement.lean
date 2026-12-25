/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsExp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.OpenSubgroup
import QICLean.Analysis.Exponential.ProductFormula

/-!
# How far a compact group moves a vector

Let `D` be a continuous unitary representation of a compact group `G` by matrices and `L` an
isometric representation of `G` on a normed space `M`, possibly of infinite dimension, that is
trivial where `D` is. Let `q ≥ 0` be a function on `M` that bounds the infinitesimal motion of the
vectors: `‖L(γ(s)) f - f‖ ≤ K |s| ‖X‖ q(f)` for the one-parameter groups `D(γ(s)) = exp(isX)`. Then
the same holds for a whole neighbourhood of the identity, and hence there are an open subgroup `H`
and a constant `R` with

`‖L(g) f - f‖ ≤ R q(f)` for all `g ∈ H` and all `f`

(`LGT.RepFunctions.exists_openSubgroup_norm_sub_le`). For a connected group `H = G`.

The statement replaces the use of the surjectivity of the exponential map, or of coordinates near
the identity. Its proof is a minimization: among the elements `h` that move every `f` by at most
`r q(f)`, `r ≤ 1`, one that minimizes `M ‖D(h⁻¹ g) - 1‖ + r` has `D(h⁻¹ g) = 1` for `g` near the
identity, because otherwise a short step along a one-parameter group in the direction of `h⁻¹ g`
lowers the functional. The one-parameter group exists as a limit of powers
(`LGT.RepFunctions.exists_isOneParameter_of_tendsto`).

This file mentions no gauge field; it is stated with the representations of
`LGTLean/Realization/RepresentativeFunctionsExp.lean`.

## Main results

* `LGT.RepFunctions.exists_isOneParameter_of_tendsto` — tangent directions of a compact group
  generate one-parameter groups.
* `LGT.RepFunctions.exists_forall_mem_ball_of_isOneParameter` — the statement for the balls of a
  length on the group, with the radius `C ‖D(g) - 1‖`;
  `LGT.RepFunctions.exists_forall_mem_of_isOneParameter` with radius one.
* `LGT.RepFunctions.exists_norm_sub_le_mul` — the elements `g` near the identity move `f` by at most
  `C ‖D(g) - 1‖ q(f)`.
* `LGT.RepFunctions.eventually_norm_sub_le` — the elements near the identity move `f` by at most
  `ε q(f)`.
* `LGT.RepFunctions.exists_openSubgroup_norm_sub_le`.
-/

open Matrix NormedSpace Filter Topology

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

section Limit

open scoped Matrix.Norms.L2Operator

theorem norm_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim U 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

/-- The difference quotients of `exp(sY)` at `s = 0`. -/
theorem tendsto_inv_smul_exp_sub_one (Y : Matrix n n ℂ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ (δ k)⁻¹ • (exp (δ k • Y) - 1)) atTop (𝓝 Y) := by
  have h : HasDerivAt (fun t : ℝ ↦ exp (t • Y)) (exp ((0 : ℝ) • Y) * Y) 0 :=
    hasDerivAt_exp_smul_const Y (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul, hasDerivAt_iff_tendsto_slope_zero] at h
  have h1 : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hδ0, .of_forall fun k ↦ (hδ k).ne'⟩
  simpa [Function.comp_def] using h.comp h1

variable [TopologicalSpace G] [CompactSpace G]

/-- **Tangent directions of a compact matrix group generate one-parameter groups**: if
`(D(u_k) - 1)/δ_k → Y` with `δ_k → 0`, then `exp(tY)` is a value of `D` for every real `t`, the
limit of the powers `D(u_k)^m` with `m = ⌊t/δ_k⌋`. -/
theorem exists_isOneParameter_of_tendsto (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {u : ℕ → G} {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0)) {Y : Matrix n n ℂ}
    (hY : Tendsto (fun k ↦ (δ k)⁻¹ • (D (u k) - 1)) atTop (𝓝 Y)) :
    ∃ γ, IsOneParameter D (-Complex.I • Y) γ := by
  have hpos : ∀ t : ℝ, 0 ≤ t → ∃ g, D g = exp (t • Y) := fun t ht ↦ by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨1, Subsingleton.elim _ _⟩
    let m : ℕ → ℕ := fun k ↦ ⌊t / δ k⌋₊
    have hm : ∀ k, m k * δ k ≤ t := fun k ↦
      (le_div_iff₀ (hδ k)).1 (Nat.floor_le (div_nonneg ht (hδ k).le))
    have hm' : ∀ k, t - δ k ≤ m k * δ k := fun k ↦ by
      have := (div_lt_iff₀ (hδ k)).1 (Nat.lt_floor_add_one (t / δ k))
      change t < (m k + 1) * δ k at this
      linarith
    have hmt : Tendsto (fun k ↦ m k * δ k) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hδ0)
        tendsto_const_nhds hm' hm
    have h1 : Tendsto (fun k ↦ exp ((m k * δ k) • Y)) atTop (𝓝 (exp (t • Y))) :=
      (hasDerivAt_exp_smul_const Y t).continuousAt.tendsto.comp hmt
    have h2 : Tendsto (fun k ↦ D (u k ^ m k) - exp ((m k * δ k) • Y)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k ↦ t * Real.exp (t * ‖Y‖) *
          ‖(δ k)⁻¹ • (D (u k) - 1) - (δ k)⁻¹ • (exp (δ k • Y) - 1)‖) atTop (𝓝 0) := by
        simpa using ((hY.sub (tendsto_inv_smul_exp_sub_one Y hδ hδ0)).norm).const_mul
          (t * Real.exp (t * ‖Y‖))
      refine squeeze_zero_norm (fun k ↦ ?_) h3
      have h4 : ‖D (u k)‖ ≤ Real.exp (δ k * ‖Y‖) :=
        (norm_le_one_of_mem_unitaryGroup (hU _)).trans
          (Real.one_le_exp (mul_nonneg (hδ k).le (norm_nonneg _)))
      have h5 : ‖exp (δ k • Y)‖ ≤ Real.exp (δ k * ‖Y‖) := by
        refine (norm_exp_le_real_exp_norm _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg (hδ k).le]
      have h6 : exp ((m k * δ k) • Y) = exp (δ k • Y) ^ m k := by
        rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have h7 : Real.exp (δ k * ‖Y‖) ^ (m k - 1) ≤ Real.exp (t * ‖Y‖) := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (hm k)) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (hδ k).le
      have h8 : ‖D (u k) - exp (δ k • Y)‖ =
          δ k * ‖(δ k)⁻¹ • (D (u k) - 1) - (δ k)⁻¹ • (exp (δ k • Y) - 1)‖ := by
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
          Real.norm_of_nonneg (hδ k).le, mul_inv_cancel_left₀ (hδ k).ne']
      rw [h6, map_pow]
      refine (ProductFormula.norm_pow_sub_pow_le h4 h5 (m k)).trans ?_
      rw [h8]
      calc _ = (m k * δ k) * Real.exp (δ k * ‖Y‖) ^ (m k - 1) *
            ‖(δ k)⁻¹ • (D (u k) - 1) - (δ k)⁻¹ • (exp (δ k • Y) - 1)‖ := by ring
        _ ≤ _ := by
            gcongr
            exact hm k
    have h3 := h2.add h1
    simp only [sub_add_cancel, zero_add] at h3
    exact (isCompact_range hD).isClosed.mem_of_tendsto h3 (.of_forall fun k ↦ ⟨_, rfl⟩)
  have hall : ∀ t : ℝ, ∃ g, D g = exp (t • Y) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · obtain ⟨g, hg⟩ := hpos (-t) (by linarith)
      refine ⟨g⁻¹, ?_⟩
      have h1 : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have h2 : exp ((-t) • Y) * exp (t • Y) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_right _).smul_left _),
          ← add_smul, neg_add_cancel, zero_smul, exp_zero]
      rw [← Matrix.mul_one (D g⁻¹), ← h2, ← hg, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  choose γ hγ using hall
  refine ⟨fun t ↦ if t = 0 then 1 else γ t, by simp, fun t ↦ ?_⟩
  have h1 : ((t : ℂ) * Complex.I) • -Complex.I • Y = t • Y := by
    rw [smul_smul, mul_neg, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg, Complex.coe_smul]
  rw [h1]
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht, hγ]

end Limit

/-! ### Elements that move every vector little -/

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- The elements `g` of the group with `‖L(g) f - f‖ ≤ r q(f)` for every vector `f`. -/
def smallMotions (L : G →* Module.End ℂ M) (q : M → ℝ) (r : ℝ) : Set G :=
  {g | ∀ f, ‖L g f - f‖ ≤ r * q f}

section Balls

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

open scoped Matrix.Norms.L2Operator in
/-- **A length on the group is at most linear near the identity**: for every family of sets `B r`
that behaves like the balls of a length on the group, if the one-parameter groups move at most with
the speed `K ‖X‖`, an element `g` near the identity lies in the ball of radius `C ‖D(g) - 1‖`. -/
theorem exists_forall_mem_ball_of_isOneParameter (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {B : ℝ → Set G} (hmono : Monotone B)
    (hmul : ∀ {r s : ℝ} {g h : G}, g ∈ B r → h ∈ B s → g * h ∈ B (r + s))
    (hclosed : IsClosed {p : ℝ × G | p.2 ∈ B p.1}) (hker : ∀ g, D g = 1 → g ∈ B 0) {K : ℝ}
    (hK : 0 ≤ K) (hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ, γ s ∈ B (K * |s| * ‖X‖)) :
    ∃ C > 0, ∃ δ > 0, ∀ g, ‖D g - 1‖ < δ → g ∈ B (C * ‖D g - 1‖) := by
  set C := 2 * (K + 1) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  by_contra! hcon
  choose g hg hgn using fun k : ℕ ↦ hcon (1 / ((k : ℝ) + 1)) (by positivity)
  -- the compact set of small motions
  let S : Set (ℝ × G) := {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ B p.1}
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset ?_ fun p hp ↦ ⟨hp.1, trivial⟩
    have h1 : IsClosed ((Prod.fst : ℝ × G → ℝ) ⁻¹' Set.Icc 0 1) :=
      isClosed_Icc.preimage continuous_fst
    exact h1.inter hclosed
  have h01 : ((0 : ℝ), (1 : G)) ∈ S :=
    ⟨⟨le_rfl, zero_le_one⟩, hker _ (map_one D)⟩
  let J : ℕ → ℝ × G → ℝ := fun k p ↦ C * ‖D (p.2⁻¹ * g k) - 1‖ + p.1
  have hJ : ∀ k, Continuous (J k) := fun k ↦
    (continuous_const.mul ((hD.comp ((continuous_snd.inv).mul continuous_const)).sub
      continuous_const).norm).add continuous_fst
  choose p hpS hpmin using fun k ↦ hS.exists_isMinOn ⟨_, h01⟩ (hJ k).continuousOn
  let u : ℕ → G := fun k ↦ (p k).2⁻¹ * g k
  let a : ℕ → ℝ := fun k ↦ ‖D (u k) - 1‖
  have hle' : ∀ k, C * a k + (p k).1 ≤ C * ‖D (g k) - 1‖ := fun k ↦ by
    have h1 : J k (p k) ≤ J k (0, 1) := hpmin k h01
    simpa only [J, inv_one, one_mul, add_zero] using h1
  have hle : ∀ k, C * a k + (p k).1 ≤ C * (1 / ((k : ℝ) + 1)) := fun k ↦
    (hle' k).trans (mul_le_mul_of_nonneg_left (hg k).le hC0.le)
  have hlim : Tendsto (fun k : ℕ ↦ C * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have hr0 : Tendsto (fun k ↦ (p k).1) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hpS k).1.1) (fun k ↦ by
      have := hle k
      have : 0 ≤ C * a k := mul_nonneg hC0.le (norm_nonneg _)
      linarith) hlim
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 := hle k
    have h2 := (hpS k).1.1
    exact le_of_mul_le_mul_left (by linarith) hC0
  have ha : ∀ k, 0 < a k := fun k ↦ by
    refine (norm_nonneg _).lt_of_ne' fun h ↦ hgn k ?_
    have h1 : D (u k) = 1 := sub_eq_zero.1 (norm_eq_zero.1 h)
    have h2 := hmul (hpS k).2 (hker _ h1)
    rw [show (p k).2 * u k = g k from mul_inv_cancel_left _ _, add_zero] at h2
    refine hmono ?_ h2
    have h3 := hle' k
    have h4 : 0 ≤ C * a k := mul_nonneg hC0.le (norm_nonneg _)
    linarith
  -- the direction of the rest
  have hYs : ∀ k, (a k)⁻¹ • (D (u k) - 1) ∈ Metric.sphere (0 : Matrix n n ℂ) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (ha k).le]
    exact inv_mul_cancel₀ (ha k).ne'
  obtain ⟨Y, hY, φ, hφ, hlimY⟩ := (isCompact_sphere (0 : Matrix n n ℂ) 1).tendsto_subseq hYs
  have ha' : Tendsto (a ∘ φ) atTop (𝓝 0) := ha0.comp hφ.tendsto_atTop
  obtain ⟨γ, hγ⟩ := exists_isOneParameter_of_tendsto hD hU (u := u ∘ φ) (δ := a ∘ φ)
    (fun k ↦ ha _) ha' hlimY
  have hX : ‖-Complex.I • Y‖ = 1 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hY]
    simp
  have h1 := (hlimY.sub (tendsto_inv_smul_exp_sub_one Y (fun k ↦ ha (φ k)) ha')).norm
  rw [sub_self, norm_zero] at h1
  have h2 : Tendsto (fun k ↦ (p (φ k)).1 + K * a (φ k)) atTop (𝓝 0) := by
    simpa using (hr0.comp hφ.tendsto_atTop).add (ha'.const_mul K)
  obtain ⟨k, hk1, hk2⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (h2.eventually_lt_const zero_lt_one)).exists
  set j := φ k
  -- a step along the one-parameter group lowers the functional
  have hmem : ((p j).1 + K * a j, (p j).2 * γ (a j)) ∈ S := by
    refine ⟨⟨add_nonneg (hpS j).1.1 (mul_nonneg hK (ha j).le), hk2.le⟩, ?_⟩
    have h3 := hflow _ _ hγ (a j)
    rw [hX, mul_one, abs_of_pos (ha j)] at h3
    exact hmul (hpS j).2 h3
  have h3 : J j (p j) ≤ J j ((p j).1 + K * a j, (p j).2 * γ (a j)) := hpmin j hmem
  have h4 : D (γ (a j)) = exp (a j • Y) := by
    rw [hγ.apply, smul_smul, mul_neg, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg,
      Complex.coe_smul]
  have h5 : ‖D (((p j).2 * γ (a j))⁻¹ * g j) - 1‖ ≤ a j * (1 / 2) := by
    have h6 : D (((p j).2 * γ (a j))⁻¹ * g j) - 1 =
        D (γ (a j))⁻¹ * (D (u j) - D (γ (a j))) := by
      rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one, _root_.mul_inv_rev, mul_assoc]
    rw [h6]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_one_of_mem_unitaryGroup (hU _))).trans ?_)
    have h7 : ‖D (u j) - exp (a j • Y)‖ =
        a j * ‖(a j)⁻¹ • (D (u j) - 1) - (a j)⁻¹ • (exp (a j • Y) - 1)‖ := by
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
        Real.norm_of_nonneg (ha j).le, mul_inv_cancel_left₀ (ha j).ne']
    rw [h4, h7]
    exact mul_le_mul_of_nonneg_left hk1.le (ha j).le
  have h6 : C * a j + (p j).1 ≤ C * (a j * (1 / 2)) + ((p j).1 + K * a j) :=
    h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left h5 hC0.le) _)
  rw [hC] at h6
  nlinarith [ha j]

open scoped Matrix.Norms.L2Operator in
/-- **A neighbourhood of the identity lies in the ball of radius one**, for every family of sets
`B r` that behaves like the balls of a length on the group, if the one-parameter groups move at most
with the speed `K ‖X‖`. -/
theorem exists_forall_mem_of_isOneParameter (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {B : ℝ → Set G} (hmono : Monotone B)
    (hmul : ∀ {r s : ℝ} {g h : G}, g ∈ B r → h ∈ B s → g * h ∈ B (r + s))
    (hclosed : IsClosed {p : ℝ × G | p.2 ∈ B p.1}) (hker : ∀ g, D g = 1 → g ∈ B 0) {K : ℝ}
    (hK : 0 ≤ K) (hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ, γ s ∈ B (K * |s| * ‖X‖)) :
    ∃ δ > 0, ∀ g, ‖D g - 1‖ < δ → g ∈ B 1 := by
  obtain ⟨C, hC, δ, hδ, h⟩ :=
    exists_forall_mem_ball_of_isOneParameter hD hU hmono hmul hclosed hker hK hflow
  refine ⟨min δ C⁻¹, by positivity, fun g hg ↦ hmono ?_ (h g (hg.trans_le (min_le_left _ _)))⟩
  rw [← mul_inv_cancel₀ hC.ne']
  exact mul_le_mul_of_nonneg_left (hg.le.trans (min_le_right _ _)) hC.le

end Balls

section Motions

variable {L : G →* Module.End ℂ M} {q : M → ℝ} (hq : ∀ f, 0 ≤ q f) (hL : ∀ g f, ‖L g f‖ = ‖f‖)

include hq in
theorem smallMotions_mono {r s : ℝ} (h : r ≤ s) : smallMotions L q r ⊆ smallMotions L q s :=
  fun _ hg f ↦ (hg f).trans (mul_le_mul_of_nonneg_right h (hq f))

theorem mem_smallMotions_zero {g : G} (hg : L g = 1) : g ∈ smallMotions L q 0 := fun f ↦ by
  simp [hg]

include hL in
theorem mul_mem_smallMotions {r s : ℝ} {g h : G} (hg : g ∈ smallMotions L q r)
    (hh : h ∈ smallMotions L q s) : g * h ∈ smallMotions L q (r + s) := fun f ↦ by
  have h1 : L (g * h) f - f = L g (L h f - f) + (L g f - f) := by
    rw [map_mul, mul_apply_eq_comp, map_sub, sub_add_sub_cancel]
  rw [h1, add_mul, add_comm (r * q f)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hg f))
  rw [hL]
  exact hh f

include hL in
theorem inv_mem_smallMotions {r : ℝ} {g : G} (hg : g ∈ smallMotions L q r) :
    g⁻¹ ∈ smallMotions L q r := fun f ↦ by
  rw [← hL g, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self, norm_sub_rev]
  exact hg f

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

omit [CompactSpace G] [IsTopologicalGroup G] in
theorem isClosed_smallMotions (hLc : ∀ f, Continuous fun g ↦ L g f) :
    IsClosed {p : ℝ × G | p.2 ∈ smallMotions L q p.1} := by
  have h : {p : ℝ × G | p.2 ∈ smallMotions L q p.1} =
      ⋂ f, {p : ℝ × G | ‖L p.2 f - f‖ ≤ p.1 * q f} := by
    ext p
    simp [smallMotions]
  rw [h]
  exact isClosed_iInter fun f ↦ isClosed_le
    ((((hLc f).comp continuous_snd).sub continuous_const).norm) (continuous_fst.mul_const _)

open scoped Matrix.Norms.L2Operator in
include hq hL in
/-- **A neighbourhood of the identity moves every vector `f` by at most `q(f)`**, if the
one-parameter groups move it at most with the speed `K ‖X‖ q(f)`. -/
theorem exists_forall_mem_smallMotions (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hLc : ∀ f, Continuous fun g ↦ L g f) (hker : ∀ g, D g = 1 → L g = 1) {K : ℝ} (hK : 0 ≤ K)
    (hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ,
      γ s ∈ smallMotions L q (K * |s| * ‖X‖)) :
    ∃ δ > 0, ∀ g, ‖D g - 1‖ < δ → g ∈ smallMotions L q 1 :=
  exists_forall_mem_of_isOneParameter hD hU (fun _ _ h ↦ smallMotions_mono hq h)
    (mul_mem_smallMotions hL) (isClosed_smallMotions hLc)
    (fun g hg ↦ mem_smallMotions_zero (hker g hg)) hK hflow

open scoped Matrix.Norms.L2Operator in
include hq hL in
/-- **The elements `g` near the identity move every vector `f` by at most `C ‖D(g) - 1‖ q(f)`**, if
the one-parameter groups move it at most with the speed `K ‖X‖ q(f)`. -/
theorem exists_norm_sub_le_mul (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hLc : ∀ f, Continuous fun g ↦ L g f) (hker : ∀ g, D g = 1 → L g = 1) {K : ℝ} (hK : 0 ≤ K)
    (hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ,
      γ s ∈ smallMotions L q (K * |s| * ‖X‖)) :
    ∃ C > 0, ∃ δ > 0, ∀ g, ‖D g - 1‖ < δ → ∀ f, ‖L g f - f‖ ≤ C * ‖D g - 1‖ * q f :=
  exists_forall_mem_ball_of_isOneParameter hD hU (fun _ _ h ↦ smallMotions_mono hq h)
    (mul_mem_smallMotions hL) (isClosed_smallMotions hLc)
    (fun g hg ↦ mem_smallMotions_zero (hker g hg)) hK hflow

open scoped Matrix.Norms.L2Operator in
include hq hL in
/-- **The elements near the identity move every vector `f` by at most `ε q(f)`**, for every `ε > 0`,
if the one-parameter groups move it at most with the speed `K ‖X‖ q(f)`. -/
theorem eventually_norm_sub_le (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hLc : ∀ f, Continuous fun g ↦ L g f) (hker : ∀ g, D g = 1 → L g = 1) {K : ℝ} (hK : 0 ≤ K)
    (hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ,
      γ s ∈ smallMotions L q (K * |s| * ‖X‖)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ f, ‖L g f - f‖ ≤ ε * q f := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_mem_smallMotions (q := fun f ↦ ε * q f)
    (fun f ↦ mul_nonneg hε.le (hq f)) hL hD hU hLc hker (div_nonneg hK hε.le) fun X γ h s f ↦ by
      refine (hflow X γ h s f).trans (le_of_eq ?_)
      field_simp
  have h1 : ∀ᶠ g in 𝓝 (1 : G), ‖D g - 1‖ < δ :=
    (hD.sub continuous_const).norm.continuousAt.eventually_lt_const (by simpa using hδ)
  filter_upwards [h1] with g hg f
  simpa using hsmall g hg f

open scoped Matrix.Norms.L2Operator in
include hq hL in
/-- **An open subgroup of a compact group moves every vector `f` by at most `R q(f)`**, if the
one-parameter groups move it at most with the speed `K ‖X‖ q(f)`. -/
theorem exists_openSubgroup_norm_sub_le (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hLc : ∀ f, Continuous fun g ↦ L g f) (hker : ∀ g, D g = 1 → L g = 1) {K : ℝ} (hK : 0 ≤ K)
    (hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ,
      γ s ∈ smallMotions L q (K * |s| * ‖X‖)) :
    ∃ (H : Subgroup G) (R : ℝ), IsOpen (H : Set G) ∧ 0 < R ∧
      (∀ X γ, IsOneParameter D X γ → ∀ s, γ s ∈ H) ∧ ∀ g ∈ H, ∀ f, ‖L g f - f‖ ≤ R * q f := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_mem_smallMotions hq hL hD hU hLc hker hK hflow
  let H : Subgroup G :=
    { carrier := {g | ∃ r, g ∈ smallMotions L q r}
      mul_mem' := fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, mul_mem_smallMotions hL hr hs⟩
      one_mem' := ⟨0, mem_smallMotions_zero (map_one L)⟩
      inv_mem' := fun ⟨r, hr⟩ ↦ ⟨r, inv_mem_smallMotions hL hr⟩ }
  have hnhds : ∀ x : G, {g | ‖D (x⁻¹ * g) - 1‖ < δ} ∈ 𝓝 x := fun x ↦
    (isOpen_lt ((hD.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
      continuous_const).mem_nhds (by
        change ‖D (x⁻¹ * x) - 1‖ < δ
        rwa [inv_mul_cancel, map_one, sub_self, norm_zero])
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (g := 1) (by
    filter_upwards [hnhds 1] with g hg
    exact ⟨1, hsmall g (by simpa using hg)⟩)
  have hcomp : IsCompact (H : Set G) := (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨R, hR⟩ : ∃ R, ∀ g ∈ (H : Set G), g ∈ smallMotions L q R := by
    refine hcomp.induction_on (p := fun s ↦ ∃ R, ∀ g ∈ s, g ∈ smallMotions L q R) ⟨0, by simp⟩
      (fun s t hst ⟨R, h⟩ ↦ ⟨R, fun g hg ↦ h g (hst hg)⟩) ?_ ?_
    · rintro s t ⟨R, h⟩ ⟨R', h'⟩
      refine ⟨max R R', ?_⟩
      rintro g (hg | hg)
      · exact smallMotions_mono hq (le_max_left _ _) (h g hg)
      · exact smallMotions_mono hq (le_max_right _ _) (h' g hg)
    · rintro x ⟨r, hr⟩
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hnhds x), r + 1, fun g hg ↦ ?_⟩
      have := mul_mem_smallMotions hL hr (hsmall _ hg)
      rwa [mul_inv_cancel_left] at this
  exact ⟨H, max R 1, hH, by positivity, fun X γ h s ↦ ⟨_, hflow X γ h s⟩, fun g hg f ↦
    smallMotions_mono hq (le_max_left _ _) (hR g hg) f⟩

end Motions

end RepFunctions

end LGT

end
