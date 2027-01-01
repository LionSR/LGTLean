/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassKernelOrder
import LGTLean.Net.TorusFold

/-!
# The weight of the gauge transformations with a bounded potential

Let `Z_v(g) = tr (e^{-s Σ_e h_e + v} S(g))` for configurations of a finite group on the links of a
finite graph (`LGT.GroupFold.twisted`), with the coefficients `c(g) ≤ 0`, `g ≠ 1`, of `h` and a real
function `v` with `|v| ≤ δ`. Then `Z_v(g)` is real and

`e^{-δ} Π_e K_s(g_{s(e)}, g_{t(e)}) ≤ Z_v(g) ≤ e^δ Π_e K_s(g_{s(e)}, g_{t(e)})`

with the loop kernel `K_s` (`LGT.GroupFold.exists_twisted_eq`). On the torus with
`v = b Σ_p (tr D(U_p) + tr D(U_p)‾)`, `b ≥ 0`, this and reflection positivity give a law to which
`LGT.ClassHeat.exists_loop_order` applies (`LGT.GroupFold.isReflectedLaw_twisted`,
`LGT.GroupFold.exists_twisted_order`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix Finset Function ManyBody
open scoped ComplexOrder

noncomputable section

namespace LGT

/-! ### Matrices with nonnegative entries off the diagonal -/

section Metzler

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential of a matrix shifted by a number. -/
theorem exp_add_smul_one (A : Matrix ι ι ℝ) (k : ℝ) :
    NormedSpace.exp (A + k • 1) = Real.exp k • NormedSpace.exp A := by
  have h5 : ∀ r : ℝ, r • (1 : Matrix ι ι ℝ) = diagonal fun _ ↦ r := fun r ↦ by
    rw [smul_one_eq_diagonal]
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right _)]
  have h4 : NormedSpace.exp (k • (1 : Matrix ι ι ℝ)) = Real.exp k • (1 : Matrix ι ι ℝ) := by
    rw [h5, h5, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h4, mul_smul_comm, Matrix.mul_one]

/-- **The exponential is monotone** in the entries, for matrices with nonnegative entries off the
diagonal. -/
theorem exp_apply_le (A B : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (i j : ι) :
    NormedSpace.exp A i j ≤ NormedSpace.exp B i j := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ i, 0 ≤ A i i + k := by
    refine ⟨∑ i, |A i i|, fun i ↦ ?_⟩
    have h1 := Finset.single_le_sum (f := fun i ↦ |A i i|) (fun i _ ↦ abs_nonneg _) (mem_univ i)
    linarith [neg_abs_le (A i i)]
  have hA0 : ∀ i j, 0 ≤ (A + k • (1 : Matrix ι ι ℝ)) i j := fun i j ↦ by
    by_cases h : i = j
    · subst h
      simpa using hk i
    · simpa [Matrix.one_apply_ne h] using hA i j h
  have hAB' : ∀ i j, (A + k • (1 : Matrix ι ι ℝ)) i j ≤ (B + k • (1 : Matrix ι ι ℝ)) i j :=
    fun i j ↦ by
      rw [Matrix.add_apply, Matrix.add_apply]
      exact add_le_add (hAB i j) le_rfl
  have hpow : ∀ m : ℕ, ∀ i j, 0 ≤ ((A + k • (1 : Matrix ι ι ℝ)) ^ m) i j ∧
      ((A + k • (1 : Matrix ι ι ℝ)) ^ m) i j ≤ ((B + k • (1 : Matrix ι ι ℝ)) ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact ⟨sum_nonneg fun l _ ↦ mul_nonneg (ih i l).1 (hA0 l j), sum_le_sum fun l _ ↦
        mul_le_mul (ih i l).2 (hAB' l j) (hA0 l j) ((ih i l).1.trans (ih i l).2)⟩
  have h1 : NormedSpace.exp (A + k • (1 : Matrix ι ι ℝ)) i j ≤
      NormedSpace.exp (B + k • (1 : Matrix ι ι ℝ)) i j := by
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A + k • (1 : Matrix ι ι ℝ))
    have h3 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (B + k • (1 : Matrix ι ι ℝ))
    refine hasSum_le (fun m ↦ ?_)
      (h2.map (Matrix.entryLinearMap ℝ ℝ i j) (continuous_id.matrix_elem i j))
      (h3.map (Matrix.entryLinearMap ℝ ℝ i j) (continuous_id.matrix_elem i j))
    exact mul_le_mul_of_nonneg_left (hpow m i j).2 (by positivity)
  rw [exp_add_smul_one, exp_add_smul_one] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos k)

/-- The exponential of a real matrix in the complex matrices. -/
theorem exp_map_ofReal (A : Matrix ι ι ℝ) :
    NormedSpace.exp (A.map ((↑) : ℝ → ℂ)) = (NormedSpace.exp A).map ((↑) : ℝ → ℂ) :=
  (NormedSpace.map_exp (Complex.ofRealHom.mapMatrix (m := ι))
    (continuous_id.matrix_map Complex.continuous_ofReal) A).symm

end Metzler

namespace GroupFold

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype E]
  [DecidableEq E] {c : G → ℝ} {s : ℝ}

/-- The real matrix `-s Σ_e h_e + v`. -/
def realEnergy (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) : Matrix (E → G) (E → G) ℝ :=
  .of fun U U' ↦ -(s * ∑ e, if ∀ e' ≠ e, U e' = U' e' then c (U e * (U' e)⁻¹) else 0) +
    if U = U' then v U else 0

theorem energy_eq_map (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) :
    energy c s v = (realEnergy c s v).map ((↑) : ℝ → ℂ) := by
  ext U U'
  have h1 : ∀ e, oneSite e (convolutionMatrix fun g ↦ (c g : ℂ)) U U' =
      ((if ∀ e' ≠ e, U e' = U' e' then c (U e * (U' e)⁻¹) else 0 : ℝ) : ℂ) := fun e ↦ by
    rw [oneSite, piKronecker_apply, ← mul_prod_erase _ _ (mem_univ e), ite_eq_left rfl]
    by_cases h : ∀ e' ≠ e, U e' = U' e'
    · rw [ite_eq_left h, prod_eq_one fun e' he' ↦ ?_, mul_one]
      · rfl
      · rw [ite_eq_right (ne_of_mem_erase he'), h e' (ne_of_mem_erase he'), Matrix.one_apply_eq]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨e', h2, h3⟩ := h
      rw [prod_eq_zero (mem_erase.2 ⟨h2, mem_univ e'⟩), mul_zero, Complex.ofReal_zero]
      rw [ite_eq_right h2, Matrix.one_apply_ne h3]
  rw [energy, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sum_apply, diagonal_apply, smul_eq_mul, realEnergy, of_apply]
  simp only [h1]
  push_cast
  split_ifs <;> simp

theorem realEnergy_nonneg (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s) (v : (E → G) → ℝ)
    (U U' : E → G) (hU : U ≠ U') : 0 ≤ realEnergy c s v U U' := by
  rw [realEnergy, of_apply, ite_eq_right hU, add_zero]
  refine neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hs (sum_nonpos fun e _ ↦ ?_))
  split_ifs with h1
  · refine h _ fun h2 ↦ hU (funext fun e' ↦ ?_)
    by_cases he : e' = e
    · rw [he]
      exact mul_inv_eq_one.1 h2
    · exact h1 e' he
  · exact le_rfl

/-- A constant potential. -/
theorem realEnergy_const (c : G → ℝ) (s δ : ℝ) :
    realEnergy (E := E) c s (fun _ ↦ δ) = realEnergy c s (fun _ ↦ 0) + δ • 1 := by
  ext U U'
  simp only [realEnergy, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem realEnergy_mono (c : G → ℝ) (s : ℝ) {v w : (E → G) → ℝ} (h : ∀ U, v U ≤ w U)
    (U U' : E → G) : realEnergy c s v U U' ≤ realEnergy c s w U U' := by
  simp only [realEnergy, of_apply]
  refine add_le_add le_rfl ?_
  split_ifs
  exacts [h U, le_rfl]

/-- The matrix elements without a potential. -/
theorem exp_realEnergy_zero (c : G → ℝ) (s : ℝ) (U U' : E → G) :
    NormedSpace.exp (realEnergy c s fun _ ↦ 0) U U' =
      ∏ e, ClassHeat.weight c s (U e * (U' e)⁻¹) := by
  have h1 : NormedSpace.exp (energy (E := E) c s fun _ ↦ 0) =
      piKronecker fun _ ↦ .of fun x y ↦ (ClassHeat.weight c s (x * y⁻¹) : ℂ) := by
    have h2 : energy (E := E) c s (fun _ ↦ 0) = ∑ e : E, oneSite e
        (-((s : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ))) := by
      have h3 : ∀ e : E, oneSite e (-((s : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ))) =
          -((s : ℂ) • oneSite e (convolutionMatrix fun g ↦ (c g : ℂ))) := fun e ↦ by
        change oneSiteHom e _ = -(_ • oneSiteHom e _)
        rw [map_neg, map_smul]
      simp only [h3, sum_neg_distrib, ← smul_sum]
      simp [energy]
    rw [h2, exp_sum_oneSite]
    simp only [ClassHeat.exp_convolutionMatrix]
  rw [energy_eq_map, exp_map_ofReal] at h1
  have h2 := congrFun (congrFun h1 U) U'
  rw [Matrix.map_apply, piKronecker_apply] at h2
  simp only [of_apply] at h2
  exact_mod_cast h2

variable (src dst : E → V)

theorem twisted_eq_sum (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (g : V → G) :
    twisted src dst c s v g =
      ((∑ U, NormedSpace.exp (realEnergy c s v) (act src dst g U) U : ℝ) : ℂ) := by
  rw [twisted, energy_eq_map, exp_map_ofReal, trace_mul_comm, trace, Complex.ofReal_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, sum_eq_single (act src dst g U)]
  · simp [pull]
  · intro U' _ h
    simp [pull, h.symm]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- Without a potential the weight is the product of the loop kernels. -/
theorem sum_exp_realEnergy_zero (hc : ClassHeat.IsReal c) (s : ℝ) (g : V → G) :
    ∑ U, NormedSpace.exp (realEnergy (E := E) c s fun _ ↦ 0) (act src dst g U) U =
      ∏ e, ClassHeat.loop c s (g (src e)) (g (dst e)) := by
  simp only [exp_realEnergy_zero, act, ClassHeat.loop]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun U _ ↦ prod_congr rfl fun e _ ↦ ?_
  rw [← ClassHeat.weight_inv hc, ← ClassHeat.weight_conj hc _ (g (src e))]
  congr 1
  group

/-- **The weight is real and lies between two multiples of the product of the loop kernels.** -/
theorem exists_twisted_eq (hc : ClassHeat.IsReal c) (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s)
    {v : (E → G) → ℝ} {δ : ℝ} (hv : ∀ U, |v U| ≤ δ) (g : V → G) :
    ∃ r : ℝ, twisted src dst c s v g = r ∧
      Real.exp (-δ) * ∏ e, ClassHeat.loop c s (g (src e)) (g (dst e)) ≤ r ∧
      r ≤ Real.exp δ * ∏ e, ClassHeat.loop c s (g (src e)) (g (dst e)) := by
  refine ⟨_, twisted_eq_sum src dst c s v g, ?_, ?_⟩
  · rw [← sum_exp_realEnergy_zero src dst hc, mul_sum]
    refine sum_le_sum fun U _ ↦ ?_
    have h1 := exp_apply_le _ _ (realEnergy_nonneg h hs fun _ ↦ -δ)
      (realEnergy_mono c s fun U ↦ (abs_le.1 (hv U)).1) (act src dst g U) U
    rw [realEnergy_const, exp_add_smul_one] at h1
    exact h1
  · rw [← sum_exp_realEnergy_zero src dst hc, mul_sum]
    refine sum_le_sum fun U _ ↦ ?_
    have h1 := exp_apply_le _ _ (realEnergy_nonneg h hs v)
      (realEnergy_mono c s fun U ↦ (abs_le.1 (hv U)).2) (act src dst g U) U
    rw [realEnergy_const, exp_add_smul_one] at h1
    exact h1

/-! ### The torus -/

section Torus

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {d L : ℕ} [NeZero L]
  [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Fintype G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem abs_squareSum_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (U : (Fin d → ZMod L) × Fin d → G) :
    |squareSum D U| ≤ L ^ d * (d ^ 2 * Fintype.card n) := by
  have h1 : ∀ x j k, |if j = k then 0 else square D U x j k| ≤ Fintype.card n := fun x j k ↦ by
    split_ifs
    · simp
    · refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦
        entry_norm_bound_of_unitary (hU _) i i).trans ?_))
      simp
  calc _ ≤ ∑ _x : Fin d → ZMod L, ∑ _j : Fin d, ∑ _k : Fin d, (Fintype.card n : ℝ) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ h1 x j k)))
    _ = _ := by
        have h2 : Fintype.card (Fin d → ZMod L) = L ^ d := by simp [ZMod.card]
        simp only [sum_const, card_univ, h2, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The weight of the gauge transformations is a reflection positive law.** -/
theorem isReflectedLaw_twisted (hc : ClassHeat.IsReal c) (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hL : Even L) {b : ℝ} (hb : 0 ≤ b) :
    IsReflectedLaw (D := d) (L := L) (ProbabilityTheory.uniformOn (Set.univ : Set G))
      fun g ↦ (twisted torusSrc torusDst c s (fun U ↦ b * squareSum D U) g).re := by
  have hr : ∀ g : (Fin d → ZMod L) → G, ∃ r : ℝ,
      twisted torusSrc torusDst c s (fun U ↦ b * squareSum D U) g = r ∧ 0 ≤ r := fun g ↦ by
    obtain ⟨r, h1, h2, -⟩ := exists_twisted_eq (V := Fin d → ZMod L) torusSrc torusDst hc h hs
      (v := fun U ↦ b * squareSum D U) (δ := b * (L ^ d * (d ^ 2 * Fintype.card n)))
      (fun U ↦ by
        rw [abs_mul, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left (abs_squareSum_le hU U) hb) g
    exact ⟨r, h1, le_trans (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun e _ ↦
      ClassHeat.loop_nonneg h hs _ _)) h2⟩
  refine ⟨.of_discrete, ?_, fun g ↦ ?_, fun i k F _ _ hF ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (Set.finite_range fun g : (Fin d → ZMod L) → G ↦
      |(twisted torusSrc torusDst c s (fun U ↦ b * squareSum D U) g).re|).bddAbove
    exact ⟨C, fun g ↦ hC ⟨g, rfl⟩⟩
  · obtain ⟨r, h1, h2⟩ := hr g
    rwa [h1, Complex.ofReal_re]
  · obtain ⟨r, h1, h2⟩ := (isFold_torus (d := d) hL i k).exists_sum_eq hc s
      (splits_squareSum hU hL i k hb) F hF
    refine ⟨(Fintype.card G : ℝ)⁻¹ ^ Fintype.card (Fin d → ZMod L) * r, by positivity, ?_⟩
    rw [integral_pi_uniform, Complex.real_smul, Complex.ofReal_mul, ← h2]
    refine congrArg (fun x : ℂ ↦ (((Fintype.card G : ℝ)⁻¹ ^
      Fintype.card (Fin d → ZMod L) : ℝ) : ℂ) * x) ?_
    refine sum_congr rfl fun g _ ↦ ?_
    obtain ⟨t, h3, -⟩ := hr g
    rw [h3, Complex.ofReal_re]

/-- **Order at high temperature with the magnetic term.** There are `s₀ > 0` and `L₀` such that for
`0 ≤ s ≤ s₀`, `0 ≤ b ≤ s₀`, `L ≥ L₀`, `4 ∣ L` and all vertices `x`, `y`, under the weight
`tr (e^{-s Σ_e h_e + b Σ_p (tr D(U_p) + tr D(U_p)‾)} S(g))` the probability that `g_x` and `g_y` are
not the same central element is at most `ε`. -/
theorem exists_twisted_order (hc : ClassHeat.IsReal c) (h : ∀ g, g ≠ 1 → c g ≤ 0)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ s b, 0 ≤ s → s ≤ s₀ → 0 ≤ b → b ≤ s₀ →
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {col : (Fin d → ZMod L) → Bool}, (∀ x i, col (x + Pi.single i 1) = !col x) →
      ∀ x y : Fin d → ZMod L, ∃ W : ((Fin d → ZMod L) → G) → ℝ,
        (∀ g, twisted torusSrc torusDst c s (fun U ↦ b * squareSum D U) g = W g) ∧
        (∀ g, 0 ≤ W g) ∧ 0 < ∑ g, W g ∧
        ∑ g, W g * (if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1) ≤ ε * ∑ g, W g := by
  obtain ⟨s₀, hs₀, L₀, ho⟩ := ClassHeat.exists_loop_order hc h hd hε
  set B : ℝ := d ^ 2 * Fintype.card n + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min s₀ (1 / (18 * B)), by positivity, L₀,
    fun s b hs hss hb hbs L _ hL h4 col hcol x y ↦ ?_⟩
  have hLe : Even L := (even_iff_two_dvd).2 ((by norm_num : 2 ∣ 4).trans h4)
  set W : ((Fin d → ZMod L) → G) → ℝ :=
    fun g ↦ (twisted torusSrc torusDst c s (fun U ↦ b * squareSum D U) g).re with hW
  have hlaw := isReflectedLaw_twisted (d := d) hc h hs hU hLe hb
  have hbB : b * B ≤ 1 / 18 := by
    calc _ ≤ 1 / (18 * B) * B := mul_le_mul_of_nonneg_right (hbs.trans (min_le_right _ _)) hB0.le
      _ = _ := by field_simp
  have hpt := fun g ↦ exists_twisted_eq (V := Fin d → ZMod L) torusSrc torusDst hc h hs
    (v := fun U ↦ b * squareSum D U) (δ := L ^ d * (b * B)) (fun U ↦ by
      rw [abs_mul, abs_of_nonneg hb]
      refine (mul_le_mul_of_nonneg_left (abs_squareSum_le hU U) hb).trans ?_
      have h1 : (0 : ℝ) ≤ b * L ^ d := by positivity
      calc b * (L ^ d * (d ^ 2 * Fintype.card n)) = b * L ^ d * (d ^ 2 * Fintype.card n) := by ring
        _ ≤ b * L ^ d * B := mul_le_mul_of_nonneg_left (by rw [hB]; linarith) h1
        _ = _ := by ring) g
  have hreal : ∀ g, twisted torusSrc torusDst c s (fun U ↦ b * squareSum D U) g = W g :=
    fun g ↦ by
      obtain ⟨r, h1, -⟩ := hpt g
      rw [hW]
      simp only [h1, Complex.ofReal_re]
  obtain ⟨h1, h2⟩ := ho s hs (hss.trans (min_le_left _ _)) L hL h4 hlaw
    (Real.exp_pos (-(b * B))) (Real.exp_pos (b * B)).le (by
      have h3 : Real.exp (b * B) = Real.exp (2 * (b * B)) * Real.exp (-(b * B)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h3]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h4 := Real.exp_bound_div_one_sub_of_interval (x := 2 * (b * B)) (by positivity)
        (by linarith)
      refine h4.trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith)
    (fun g ↦ by
      obtain ⟨r, h3, h5, -⟩ := hpt g
      have h6 : W g = r := by rw [hW]; simp only [h3, Complex.ofReal_re]
      change _ ≤ W g
      rw [h6, ← Real.exp_natCast_mul]
      refine le_trans (le_of_eq ?_) h5
      push_cast
      rw [mul_neg]
      rfl)
    (fun g ↦ by
      obtain ⟨r, h3, -, h5⟩ := hpt g
      have h6 : W g = r := by rw [hW]; simp only [h3, Complex.ofReal_re]
      change W g ≤ _
      rw [h6, ← Real.exp_natCast_mul]
      refine h5.trans (le_of_eq ?_)
      push_cast
      rfl) hcol x y
  exact ⟨W, hreal, hlaw.nonneg, h1, h2⟩

end Torus

end GroupFold

end LGT

end
