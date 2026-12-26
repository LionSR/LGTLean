/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.LoopOrder

/-!
# The correlation of two Polyakov loops at small `s = a/T`

For a heat family `p` on `SU(N)` (`LGT.TransferMatrix.IsHeatFamily`) with the loop kernel `K_s`, and
in dimension `D ≥ 2`, the mean of `tr g_x (tr g_y)*` with the weight `Π K_s(g_x, g_y)` over the
links of the torus `(ℤ/L)^D` is at least `N² (1 - ε)` for ALL vertices `x`, `y`, for `s ≤ s₀(ε)`
and `L ≥ L₀(s)`, `4 ∣ L` (`LGT.TransferMatrix.IsHeatFamily.exists_polyakov_order`).

If `p_s` is the heat kernel of the electric energy of a link, this mean is `Z_{xy} / Z`, with the
partition functions of the strong-coupling Hamiltonian `a Σ_e E_e²` at the temperature `T = a/s`,
with a static quark at `x` and an antiquark at `y`, and without charges. This file is on the
classical spin model. The properties of the heat kernel are in
`LGTLean/Models/TransferMatrix/HeatKernelFamily.lean`, and the gauge theory in
`LGTLean/Examples/ElectricDeconfinement.lean`.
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

theorem norm_trace_sub_le (u v : specialUnitaryGroup n ℂ) :
    ‖(u : Matrix n n ℂ).trace - (v : Matrix n n ℂ).trace‖ ≤ Fintype.card n * dist1 (u * v⁻¹) := by
  have h1 : dist1 (u * v⁻¹) = ‖(u : Matrix n n ℂ) - v‖ := by
    have h2 := dist1_inv_mul v u
    have h3 := dist1_conj v (v⁻¹ * u)
    rw [← h2, ← h3]
    congr 1
    group
  have h4 : ‖(1 : Matrix n n ℂ)‖ ≤ Fintype.card n := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    rw [← Orbifold.inn_self, Orbifold.inn, conjTranspose_one, Matrix.one_mul, Matrix.trace_one,
      Complex.natCast_re]
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  have h5 := norm_trace_mul_le_frobenius_norm ((u : Matrix n n ℂ) - (v : Matrix n n ℂ)) 1
  rw [Matrix.mul_one] at h5
  rw [h1, ← Matrix.trace_sub, mul_comm]
  exact h5.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))

theorem norm_trace_le_card (u : specialUnitaryGroup n ℂ) :
    ‖(u : Matrix n n ℂ).trace‖ ≤ Fintype.card n := by
  have h1 := (mem_specialUnitaryGroup_iff.1 u.property).1
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    entry_norm_bound_of_unitary h1 i i).trans_eq ?_)
  simp

/-- The correlation of two loops near the same central element. -/
theorem le_re_trace_mul [Nonempty n] {δ : ℝ} {w u v : specialUnitaryGroup n ℂ}
    (hw : w ∈ Subgroup.center (specialUnitaryGroup n ℂ)) (hu : u ∈ nearCenter δ w)
    (hv : v ∈ nearCenter δ w) :
    (Fintype.card n : ℝ) ^ 2 * (1 - 2 * δ) ≤
      ((u : Matrix n n ℂ).trace * star (v : Matrix n n ℂ).trace).re := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨c, hc, hwc⟩ := exists_eq_smul_one_of_mem_center hw
  have hcn : ‖c‖ = 1 := by
    have h1 := congrArg norm hc
    rw [norm_pow, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) Fintype.card_ne_zero).1 h1
  set t := (w : Matrix n n ℂ).trace with ht
  have ht1 : t = c * N := by
    rw [ht, hwc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hN]
    push_cast
    rfl
  have htt : t * star t = (N ^ 2 : ℝ) := by
    rw [ht1, Complex.star_def, Complex.mul_conj', norm_mul, hcn, Complex.norm_real,
      Real.norm_of_nonneg hN0, one_mul]
    push_cast
    rfl
  have h1 : ‖(u : Matrix n n ℂ).trace - t‖ ≤ N * δ :=
    (norm_trace_sub_le u w).trans (mul_le_mul_of_nonneg_left (le_of_lt hu) hN0)
  have h2 : ‖(v : Matrix n n ℂ).trace - t‖ ≤ N * δ :=
    (norm_trace_sub_le v w).trans (mul_le_mul_of_nonneg_left (le_of_lt hv) hN0)
  have h3 : (u : Matrix n n ℂ).trace * star (v : Matrix n n ℂ).trace = (N ^ 2 : ℝ) +
      (((u : Matrix n n ℂ).trace - t) * star (v : Matrix n n ℂ).trace +
        t * star ((v : Matrix n n ℂ).trace - t)) := by
    rw [← htt, star_sub]
    ring
  have h4 : ‖((u : Matrix n n ℂ).trace - t) * star (v : Matrix n n ℂ).trace +
      t * star ((v : Matrix n n ℂ).trace - t)‖ ≤ 2 * N ^ 2 * δ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    have h5 := mul_le_mul h1 (norm_trace_le_card v) (norm_nonneg _) ((norm_nonneg _).trans h1)
    have h6 := mul_le_mul (norm_trace_le_card w) h2 (norm_nonneg _) hN0
    calc _ ≤ N * δ * N + N * (N * δ) := add_le_add h5 h6
      _ = _ := by ring
  rw [h3, Complex.add_re, Complex.ofReal_re]
  have h7 := (abs_le.1 (Complex.abs_re_le_norm (((u : Matrix n n ℂ).trace - t) *
    star (v : Matrix n n ℂ).trace + t * star ((v : Matrix n n ℂ).trace - t)))).1
  linarith

theorem abs_one_sub_centerSymbol (δ : ℝ) (z g : specialUnitaryGroup n ℂ) :
    (1 - ((centerSymbol δ z g : ℕ) : ℝ) = 1 ∧ centerSymbol δ z g = 0) ∨
      (1 - ((centerSymbol δ z g : ℕ) : ℝ) = 0 ∧ centerSymbol δ z g = 1) ∨
        (1 - ((centerSymbol δ z g : ℕ) : ℝ) = -1 ∧ centerSymbol δ z g = 2) := by
  rcases centerSymbol δ z g with ⟨k, hk⟩
  interval_cases k
  · left; norm_num
  · right; left; norm_num
  · right; right; norm_num

/-- **The correlation of the loops from the symbols**, for every configuration. -/
theorem le_re_trace_mul_of_symbols [Nonempty n] {δ : ℝ} (hδ : 0 ≤ δ)
    (u v : specialUnitaryGroup n ℂ) :
    (Fintype.card n : ℝ) ^ 2 * (1 - 2 * δ) - 2 * (Fintype.card n : ℝ) ^ 2 *
        ∑ z ∈ (finite_center (n := n)).toFinset, (1 - (1 - ((centerSymbol δ z u : ℕ) : ℝ)) *
          (1 - ((centerSymbol δ z v : ℕ) : ℝ))) ≤
      ((u : Matrix n n ℂ).trace * star (v : Matrix n n ℂ).trace).re := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set f : specialUnitaryGroup n ℂ → ℝ := fun z ↦ 1 - (1 - ((centerSymbol δ z u : ℕ) : ℝ)) *
    (1 - ((centerSymbol δ z v : ℕ) : ℝ)) with hf
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦ by
    simp only [hf]
    rcases abs_one_sub_centerSymbol δ z u with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases abs_one_sub_centerSymbol δ z v with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;>
        rw [h, h'] <;> norm_num
  by_cases hall : ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ), f z = 0
  · have h0 : ∑ z ∈ (finite_center (n := n)).toFinset, f z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hall z ((finite_center (n := n)).mem_toFinset.1 hz)
    rw [h0, mul_zero, sub_zero]
    -- both are near the same central element
    have key : ∀ z ∈ Subgroup.center (specialUnitaryGroup n ℂ),
        (centerSymbol δ z u = 0 ∧ centerSymbol δ z v = 0) ∨
          (centerSymbol δ z u = 2 ∧ centerSymbol δ z v = 2) := fun z hz ↦ by
      have h1 := hall z hz
      simp only [hf] at h1
      rcases abs_one_sub_centerSymbol δ z u with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;>
        rcases abs_one_sub_centerSymbol δ z v with ⟨h', h3⟩ | ⟨h', h3⟩ | ⟨h', h3⟩ <;>
          rw [h, h'] at h1 <;> norm_num at h1
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h2, h3⟩
    have hone := (Subgroup.center (specialUnitaryGroup n ℂ)).one_mem
    rcases key 1 hone with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact le_re_trace_mul hone (centerSymbol_eq_zero_iff.1 h1) (centerSymbol_eq_zero_iff.1 h2)
    · obtain ⟨w, hw, -, hwu⟩ := mem_of_centerSymbol_eq_two h1
      rcases key w hw with ⟨h3, h4⟩ | ⟨h3, -⟩
      · exact le_re_trace_mul hw (centerSymbol_eq_zero_iff.1 h3) (centerSymbol_eq_zero_iff.1 h4)
      · have h5 : centerSymbol δ w u = 0 := centerSymbol_eq_zero_iff.2 hwu
        rw [h5] at h3
        simp at h3
  · push Not at hall
    obtain ⟨z, hz, hzf⟩ := hall
    have h1 : 1 ≤ f z := by
      simp only [hf] at hzf ⊢
      rcases abs_one_sub_centerSymbol δ z u with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
        rcases abs_one_sub_centerSymbol δ z v with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;>
          rw [h, h'] at hzf ⊢ <;> first | (norm_num; done) | exact absurd (by norm_num) hzf
    have h2 : 1 ≤ ∑ z ∈ (finite_center (n := n)).toFinset, f z :=
      h1.trans (Finset.single_le_sum (fun z _ ↦ hf0 z) ((finite_center (n := n)).mem_toFinset.2 hz))
    have h3 : -N ^ 2 ≤ ((u : Matrix n n ℂ).trace * star (v : Matrix n n ℂ).trace).re := by
      have h4 := (abs_le.1 (Complex.abs_re_le_norm
        ((u : Matrix n n ℂ).trace * star (v : Matrix n n ℂ).trace))).1
      rw [norm_mul, norm_star] at h4
      have h5 := mul_le_mul (norm_trace_le_card u) (norm_trace_le_card v) (norm_nonneg _) hN0
      nlinarith
    have h6 : 0 ≤ N ^ 2 := sq_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left h2 h6, mul_nonneg h6 hδ]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {p : ℝ → specialUnitaryGroup n ℂ → ℝ}

/-- **Order of the Polyakov loops for a law comparable with the loop kernel.** The statement of
`LGT.TransferMatrix.IsHeatFamily.exists_polyakov_order` for every reflection positive law `W` with
`C₁^{L^D} Π K_s ≤ W ≤ C₂^{L^D} Π K_s`, `C₂ ≤ B C₁`. The number `s₀` depends on `B`, but
not on `W`. -/
theorem IsHeatFamily.exists_polyakov_order_law [Nonempty n] (hp : IsHeatFamily ν p) {D : ℕ}
    (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 < B) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ W : ((Fin D → ZMod L) → specialUnitaryGroup n ℂ) → ℝ, IsReflectedLaw ν W →
      ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 ≤ C₂ → C₂ ≤ B * C₁ →
      (∀ g, C₁ ^ L ^ D * kernelWeight (loopKernel ν p s) torusSrc torusDst g ≤ W g) →
      (∀ g, W g ≤ C₂ ^ L ^ D * kernelWeight (loopKernel ν p s) torusSrc torusDst g) →
      ∀ c : (Fin D → ZMod L) → Bool, (∀ x i, c (x + Pi.single i 1) = !c x) →
        ∀ x y : Fin D → ZMod L,
          0 < ∫ g, W g ∂Measure.pi (fun _ : Fin D → ZMod L ↦ ν) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) ≤
            (∫ g, W g ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν)⁻¹ *
            ∫ g, W g * ((g x : Matrix n n ℂ).trace * star (g y : Matrix n n ℂ).trace).re
                ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν := by
  obtain ⟨δ₁, hδ₁, hsep⟩ := exists_center_separation (n := n)
  set Z := (finite_center (n := n)).toFinset with hZ
  set m : ℝ := (Z.card : ℝ) with hm
  have hm1 : 1 ≤ m := by
    have h1 : (1 : specialUnitaryGroup n ℂ) ∈ Z :=
      (finite_center (n := n)).mem_toFinset.2 (Subgroup.center _).one_mem
    exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, h1⟩)
  set δ := min (δ₁ / 4) (ε / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ4 : 4 * δ ≤ δ₁ := by linarith [min_le_left (δ₁ / 4) (ε / 4)]
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨s₀, hs₀, h⟩ := hp.exists_loop_order_law hD hsep hδ0 hδ4 (ε := ε / (4 * m)) (by positivity)
    hB
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL hL4 W hWr C₁ C₂ hC₁ hC₂ hCB hW₁ hW₂ c hc x y ↦ ?_⟩
  have h1 := fun z hz ↦ hL₀ L hL hL4 W hWr C₁ C₂ hC₁ hC₂ hCB hW₁ hW₂ c hc z hz x y
  set π := Measure.pi fun _ : Fin D → ZMod L ↦ ν with hπ
  set I := ∫ g, W g ∂π with hI
  have hI0 : 0 < I := (h1 1 (Subgroup.center _).one_mem).1
  refine ⟨hI0, ?_⟩
  have hWi : Integrable W π := hWr.integrable
  have hW0 : ∀ g, 0 ≤ W g := hWr.nonneg
  -- the functions of the symbols
  set f : specialUnitaryGroup n ℂ → ((Fin D → ZMod L) → specialUnitaryGroup n ℂ) → ℝ := fun z g ↦
    (1 - ((centerSymbol δ z (g x) : ℕ) : ℝ)) * (1 - ((centerSymbol δ z (g y) : ℕ) : ℝ)) with hf
  have hfm : ∀ z, Measurable (f z) := fun z ↦ by
    have h2 : ∀ v : Fin D → ZMod L, Measurable
        fun g : (Fin D → ZMod L) → specialUnitaryGroup n ℂ ↦
          1 - ((centerSymbol δ z (g v) : ℕ) : ℝ) := fun v ↦
      (measurable_of_countable fun k : Fin 3 ↦ 1 - ((k : ℕ) : ℝ)).comp
        ((measurable_centerSymbol δ z).comp (measurable_pi_apply v))
    exact (h2 x).mul (h2 y)
  have hfb : ∀ z g, ‖f z g‖ ≤ 1 := fun z g ↦ by
    simp only [hf]
    rcases abs_one_sub_centerSymbol δ z (g x) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases abs_one_sub_centerSymbol δ z (g y) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;>
        rw [h, h'] <;> norm_num
  have hfi : ∀ z, Integrable (fun g ↦ W g * f z g) π := fun z ↦
    hWi.mul_bdd (c := 1) (hfm z).aestronglyMeasurable (.of_forall (hfb z))
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set q : ((Fin D → ZMod L) → specialUnitaryGroup n ℂ) → ℝ := fun g ↦
    ((g x : Matrix n n ℂ).trace * star (g y : Matrix n n ℂ).trace).re with hq
  have hqm : Measurable q := by
    have h2 : Measurable fun u : specialUnitaryGroup n ℂ ↦ (u : Matrix n n ℂ).trace :=
      (Continuous.matrix_trace continuous_subtypeVal).measurable
    have h3 : ∀ v : Fin D → ZMod L, Measurable
        fun g : (Fin D → ZMod L) → specialUnitaryGroup n ℂ ↦ (g v : Matrix n n ℂ).trace :=
      fun v ↦ h2.comp (measurable_pi_apply v)
    exact Complex.measurable_re.comp ((h3 x).mul (Complex.continuous_conj.measurable.comp (h3 y)))
  have hqb : ∀ g, ‖q g‖ ≤ N * N := fun g ↦ by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_trace_le_card _) (norm_trace_le_card _) (norm_nonneg _) hN0
  have hqi : Integrable (fun g ↦ W g * q g) π :=
    hWi.mul_bdd (c := N * N) hqm.aestronglyMeasurable (.of_forall hqb)
  -- the pointwise bound
  have hpt : ∀ g, (N ^ 2 * (1 - 2 * δ) - 2 * N ^ 2 * m) * W g +
      2 * N ^ 2 * ∑ z ∈ Z, W g * f z g ≤ W g * q g := fun g ↦ by
    have h2 := mul_le_mul_of_nonneg_left
      (le_re_trace_mul_of_symbols hδ0.le (g x) (g y)) (hW0 g)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [← Finset.mul_sum]
    ring
  have hsi : Integrable (fun g ↦ 2 * N ^ 2 * ∑ z ∈ Z, W g * f z g) π :=
    (integrable_finsetSum _ fun z _ ↦ hfi z).const_mul _
  have h2 := integral_mono ((hWi.const_mul (N ^ 2 * (1 - 2 * δ) - 2 * N ^ 2 * m)).add hsi) hqi hpt
  simp only [Pi.add_apply] at h2
  rw [integral_add (hWi.const_mul _) hsi, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun z _ ↦ hfi z] at h2
  have h3 : ∀ z ∈ Z, (1 - ε / (4 * m)) * I ≤ ∫ g, W g * f z g ∂π := fun z hz ↦ by
    have h4 := (h1 z ((finite_center (n := n)).mem_toFinset.1 hz)).2
    rwa [le_inv_mul_iff₀ hI0, mul_comm] at h4
  have h5 := Finset.sum_le_sum h3
  rw [Finset.sum_const, nsmul_eq_mul] at h5
  rw [le_inv_mul_iff₀ hI0]
  refine le_trans ?_ h2
  have h6 : m * ((1 - ε / (4 * m)) * I) = (m - ε / 4) * I := by
    field_simp
  have h7 : (m - ε / 4) * I ≤ ∑ z ∈ Z, ∫ g, W g * f z g ∂π := h6 ▸ h5
  have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
  have h8 : 2 * N ^ 2 * ((m - ε / 4) * I) ≤ 2 * N ^ 2 * ∑ z ∈ Z, ∫ g, W g * f z g ∂π :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : I * N ^ 2 * δ ≤ I * N ^ 2 * (ε / 4) :=
    mul_le_mul_of_nonneg_left hδε (by positivity)
  change I * (N ^ 2 * (1 - ε)) ≤ (N ^ 2 * (1 - 2 * δ) - 2 * N ^ 2 * m) * I +
    2 * N ^ 2 * ∑ z ∈ Z, ∫ g, W g * f z g ∂π
  linarith


/-- **Order of the Polyakov loops at small `s`.** Let `D ≥ 2`, `N ≥ 1`, and let `p` be a heat family
on `SU(N)` with the loop kernel `K_s`. For every `ε > 0` there is `s₀ > 0` such that for
`0 < s ≤ s₀` and all large `L` with `4 ∣ L` the mean of `Re (tr g_x (tr g_y)*)` with the weight
`Π K_s(g_x, g_y)` over the links of the torus `(ℤ/L)^D` is at least `N² (1 - ε)`, for ALL vertices
`x` and `y`. -/
theorem IsHeatFamily.exists_polyakov_order [Nonempty n] (hp : IsHeatFamily ν p) {D : ℕ}
    (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ c : (Fin D → ZMod L) → Bool, (∀ x i, c (x + Pi.single i 1) = !c x) →
        ∀ x y : Fin D → ZMod L,
          0 < ∫ g, kernelWeight (loopKernel ν p s) torusSrc torusDst g
              ∂Measure.pi (fun _ : Fin D → ZMod L ↦ ν) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) ≤
            (∫ g, kernelWeight (loopKernel ν p s) torusSrc torusDst g
              ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν)⁻¹ *
            ∫ g, kernelWeight (loopKernel ν p s) torusSrc torusDst g *
              ((g x : Matrix n n ℂ).trace * star (g y : Matrix n n ℂ).trace).re
                ∂Measure.pi fun _ : Fin D → ZMod L ↦ ν := by
  obtain ⟨s₀, hs₀, h⟩ := hp.exists_polyakov_order_law hD hε one_pos
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL hL4 ↦ hL₀ L hL hL4 _ ((hp.isLinkKernel hs).isReflectedLaw
    ((even_iff_two_dvd).2 ((by norm_num : 2 ∣ 4).trans hL4))) 1 1 one_pos zero_le_one (by norm_num)
    (fun g ↦ by rw [one_pow, one_mul]) fun g ↦ by rw [one_pow, one_mul]⟩

end LGT.TransferMatrix
