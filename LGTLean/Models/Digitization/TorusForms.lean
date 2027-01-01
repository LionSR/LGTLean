/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusGrid

/-!
# The energy forms of `U(1)` and `ℤ_N` lattice gauge theory

The gauge field on a finite set `L` of links is a point of the torus `UnitAddTorus L`, with angles
in units of `2 π`. For a coupling `a > 0` and a continuous potential `S ≥ 0` the forms are

* `U(1)`: `∫ (a/2) ∑_l (∂_l φ)² + S φ²` on `C¹` functions (`LGT.Digitization.circleForm`). With
  `E_l = -i ∂ / ∂θ_l` this is `(a (2π)² / 2) ∑ E_l² + S`.
* `ℤ_N`: the mean over the grid of `(a/2) ∑_l N² (f(x + e_l) - f(x))² + S(x/N) f(x)²`
  (`LGT.Digitization.gridForm`), the form of `(a N² / 2) ∑_l (2 - P_l - P_lᴴ) + S`, where `P_l` is
  the shift operator of the link and `S` is a function of the clock operators.

Sampling at the grid points is linear, and the forms of sampled functions converge
(`LGT.Digitization.tendsto_gridBilin_sample`).
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

open Orbifold

variable {L : Type*} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]

/-! ### `C¹` functions on the torus -/

/-- The shift by `r` in the direction `l`. -/
def shift (l : L) (r : ℝ) : UnitAddTorus L := Pi.single l (r : UnitAddCircle)

theorem shift_add (l : L) (r s : ℝ) : shift l (r + s) = shift l r + shift l s := by
  rw [shift, shift, shift, ← Pi.single_add, AddCircle.coe_add]

theorem shift_zero (l : L) : shift l 0 = 0 := by
  rw [shift, AddCircle.coe_zero, Pi.single_zero]

theorem continuous_shift (l : L) : Continuous (shift l) :=
  (continuous_single l).comp (AddCircle.continuous_mk' 1)

theorem shift_mem_smallBox (l : L) {r δ : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ δ) :
    shift l r ∈ smallBox L δ := fun l' ↦ by
  rcases eq_or_ne l' l with rfl | h
  · exact ⟨r, h0, h1, by rw [shift, Pi.single_eq_same]⟩
  · exact ⟨0, le_rfl, h0.trans h1, by rw [shift, Pi.single_eq_of_ne h, AddCircle.coe_zero]⟩

/-- The derivative in the direction `l`. -/
def pderiv (l : L) (φ : UnitAddTorus L → ℝ) (y : UnitAddTorus L) : ℝ :=
  deriv (fun r : ℝ ↦ φ (y + shift l r)) 0

/-- Continuously differentiable functions on the torus. -/
structure IsC1 (φ : UnitAddTorus L → ℝ) : Prop where
  continuous : Continuous φ
  hasDerivAt : ∀ l y, HasDerivAt (fun r : ℝ ↦ φ (y + shift l r)) (pderiv l φ y) 0
  continuous_pderiv : ∀ l, Continuous (pderiv l φ)

/-- A function with continuous directional derivatives is `C¹`. -/
theorem IsC1.of_hasDerivAt {φ : UnitAddTorus L → ℝ} (hφ : Continuous φ)
    {φ' : L → UnitAddTorus L → ℝ} (h : ∀ l y, HasDerivAt (fun r : ℝ ↦ φ (y + shift l r)) (φ' l y) 0)
    (hc : ∀ l, Continuous (φ' l)) : IsC1 φ ∧ ∀ l, pderiv l φ = φ' l := by
  have e : ∀ l, pderiv l φ = φ' l := fun l ↦ funext fun y ↦ (h l y).deriv
  exact ⟨⟨hφ, fun l y ↦ by rw [e]; exact h l y, fun l ↦ by rw [e]; exact hc l⟩, e⟩

theorem IsC1.hasDerivAt' {φ : UnitAddTorus L → ℝ} (h : IsC1 φ) (l : L) (y : UnitAddTorus L)
    (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ (y + shift l r)) (pderiv l φ (y + shift l s)) s := by
  have h1 := h.hasDerivAt l (y + shift l s)
  have h2 : (fun r : ℝ ↦ φ (y + shift l r)) =
      fun r ↦ (fun r : ℝ ↦ φ (y + shift l s + shift l r)) (r - s) := by
    funext r
    simp only [add_assoc, ← shift_add]
    congr 3; ring
  rw [h2]
  have h3 := HasDerivAt.comp_sub_const (f := fun r : ℝ ↦ φ (y + shift l s + shift l r)) s s
    (by rw [sub_self]; exact h1)
  exact h3

theorem isC1_combo {ι : Type*} [Fintype ι] (c : ι → ℝ) {φ : ι → UnitAddTorus L → ℝ}
    (hφ : ∀ i, IsC1 (φ i)) : IsC1 (combo c φ) ∧
      ∀ l, pderiv l (combo c φ) = combo c fun i ↦ pderiv l (φ i) :=
  IsC1.of_hasDerivAt (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hφ i).continuous)
    (fun l y ↦ HasDerivAt.fun_sum fun i _ ↦ ((hφ i).hasDerivAt l y).const_mul (c i))
    fun l ↦ continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((hφ i).continuous_pderiv l)

theorem pderiv_const_mul (l : L) (c : ℝ) (φ : UnitAddTorus L → ℝ) (y : UnitAddTorus L) :
    pderiv l (fun y ↦ c * φ y) y = c * pderiv l φ y :=
  deriv_const_mul_field c

/-! ### The forms -/

/-- The bilinear form of the `U(1)` theory. -/
def circleBilin (a : ℝ) (S φ ψ : UnitAddTorus L → ℝ) : ℝ :=
  ∫ y, (a / 2 * ∑ l, pderiv l φ y * pderiv l ψ y + S y * (φ y * ψ y))

/-- **The energy form of the `U(1)` theory.** -/
def circleForm (a : ℝ) (S φ : UnitAddTorus L → ℝ) : ℝ :=
  ∫ y, (a / 2 * ∑ l, pderiv l φ y ^ 2 + S y * φ y ^ 2)

/-- The squared norm on the torus. -/
def circleNorm (φ : UnitAddTorus L → ℝ) : ℝ := ∫ y, φ y ^ 2

/-- The difference quotient `N (f(x + e_l) - f(x))`. -/
def hop (l : L) (f : (L → ZMod N) → ℝ) (x : L → ZMod N) : ℝ := N * (f (x + Pi.single l 1) - f x)

/-- The bilinear form of the `ℤ_N` theory. -/
def gridBilin (a : ℝ) (S : UnitAddTorus L → ℝ) (f g : (L → ZMod N) → ℝ) : ℝ :=
  gridMean fun x ↦ a / 2 * ∑ l, hop l f x * hop l g x + S (gridPoint x) * (f x * g x)

/-- **The energy form of the `ℤ_N` theory.** -/
def gridForm (a : ℝ) (S : UnitAddTorus L → ℝ) (f : (L → ZMod N) → ℝ) : ℝ :=
  gridMean fun x ↦ a / 2 * ∑ l, hop l f x ^ 2 + S (gridPoint x) * f x ^ 2

/-- The squared norm on the grid. -/
def gridNorm (f : (L → ZMod N) → ℝ) : ℝ := gridMean fun x ↦ f x ^ 2

variable {a : ℝ} {S : UnitAddTorus L → ℝ}

theorem integrable_of_continuous {G : UnitAddTorus L → ℝ} (hG : Continuous G) : Integrable G :=
  hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem isQuadratic_circleNorm : IsQuadratic {φ : UnitAddTorus L → ℝ | IsC1 φ} circleNorm
    fun φ ψ ↦ ∫ y, φ y * ψ y where
  nonneg φ := integral_nonneg fun _ ↦ sq_nonneg _
  const_mul c φ := by
    rw [circleNorm, circleNorm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
  combo c φ hφ := by
    have hi : ∀ i j, Integrable fun y ↦ c i * c j * (φ i y * φ j y) := fun i j ↦
      integrable_of_continuous
        (continuous_const.mul ((hφ i).continuous.mul (hφ j).continuous))
    rw [circleNorm]
    simp only [combo_sq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- The density of the energy is a quadratic expression in the coefficients. -/
theorem density_combo {X ι : Type*} [Fintype ι] (c : ι → ℝ) (φ : ι → X → ℝ)
    (D : L → ι → X → ℝ) (a s : ℝ) (x : X) :
    a / 2 * ∑ l, combo c (D l) x ^ 2 + s * combo c φ x ^ 2 =
      ∑ i, ∑ j, c i * c j * (a / 2 * ∑ l, D l i x * D l j x + s * (φ i x * φ j x)) := by
  have h1 : ∑ l, combo c (D l) x ^ 2 = ∑ i, ∑ j, c i * c j * ∑ l, D l i x * D l j x := by
    simp only [combo_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
  rw [h1, combo_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem isQuadratic_circleForm (ha : 0 ≤ a) (hS : ∀ y, 0 ≤ S y) (hSc : Continuous S) :
    IsQuadratic {φ : UnitAddTorus L → ℝ | IsC1 φ} (circleForm a S) (circleBilin a S) where
  nonneg φ := integral_nonneg fun y ↦ add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (hS y) (sq_nonneg _))
  const_mul c φ := by
    rw [circleForm, circleForm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [pderiv_const_mul, mul_pow]
    rw [← Finset.mul_sum]; ring
  combo c φ hφ := by
    have hφ' : ∀ i, IsC1 (φ i) := hφ
    have hi : ∀ i j, Integrable fun y ↦ c i * c j * (a / 2 *
        ∑ l, pderiv l (φ i) y * pderiv l (φ j) y + S y * (φ i y * φ j y)) := fun i j ↦
      integrable_of_continuous (continuous_const.mul ((continuous_const.mul
        (continuous_finsetSum _ fun l _ ↦ ((hφ' i).continuous_pderiv l).mul
          ((hφ' j).continuous_pderiv l))).add
            (hSc.mul ((hφ' i).continuous.mul (hφ' j).continuous))))
    rw [circleForm]
    simp only [(isC1_combo c hφ').2]
    simp only [density_combo c φ (fun l i ↦ pderiv l (φ i))]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

theorem gridMean_quadratic {ι : Type*} [Fintype ι] (c : ι → ℝ) (G : ι → ι → (L → ZMod N) → ℝ) :
    gridMean (fun x ↦ ∑ i, ∑ j, c i * c j * G i j x) =
      ∑ i, ∑ j, c i * c j * gridMean (G i j) := by
  rw [gridMean_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gridMean_sum]
  exact Finset.sum_congr rfl fun j _ ↦ gridMean_const_mul _ _

theorem isQuadratic_gridNorm (𝒜 : Set ((L → ZMod N) → ℝ)) :
    IsQuadratic 𝒜 gridNorm fun f g ↦ gridMean fun x ↦ f x * g x where
  nonneg f := gridMean_nonneg fun _ ↦ sq_nonneg _
  const_mul c f := by
    rw [gridNorm, gridNorm, ← gridMean_const_mul]
    congr 1; funext x; ring
  combo c f _ := by
    rw [gridNorm]
    simp only [combo_sq]
    exact gridMean_quadratic c fun i j x ↦ f i x * f j x

theorem hop_combo {ι : Type*} [Fintype ι] (l : L) (c : ι → ℝ) (f : ι → (L → ZMod N) → ℝ)
    (x : L → ZMod N) : hop l (combo c f) x = combo c (fun i ↦ hop l (f i)) x := by
  simp only [hop, combo]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem isQuadratic_gridForm (𝒜 : Set ((L → ZMod N) → ℝ)) (ha : 0 ≤ a) (hS : ∀ y, 0 ≤ S y) :
    IsQuadratic 𝒜 (gridForm a S) (gridBilin a S) where
  nonneg f := gridMean_nonneg fun x ↦ add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (hS _) (sq_nonneg _))
  const_mul c f := by
    rw [gridForm, gridForm, ← gridMean_const_mul]
    congr 1; funext x
    have h : ∀ l, hop l (fun x ↦ c * f x) x = c * hop l f x := fun l ↦ by
      simp only [hop]; ring
    simp only [h, mul_pow]
    rw [← Finset.mul_sum]; ring
  combo c f _ := by
    rw [gridForm]
    simp only [hop_combo]
    simp only [density_combo c f (fun l i ↦ hop l (f i))]
    exact gridMean_quadratic c _

/-! ### Sampling -/

/-- The values at the grid points, as a linear map. -/
def sample (N : ℕ) [NeZero N] : (UnitAddTorus L → ℝ) →ₗ[ℝ] ((L → ZMod N) → ℝ) where
  toFun φ x := φ (gridPoint x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gridPoint_add_single (x : L → ZMod N) (l : L) :
    gridPoint (x + Pi.single l 1) = gridPoint x + shift l (1 / N) := by
  funext l'
  rw [Pi.add_apply, gridPoint, gridPoint, Pi.add_apply, map_add]
  congr 1
  rcases eq_or_ne l' l with rfl | h
  · rw [Pi.single_eq_same, shift, Pi.single_eq_same]
    have := ZMod.toAddCircle_intCast (N := N) 1
    rwa [Int.cast_one, Int.cast_one] at this
  · rw [Pi.single_eq_of_ne h, shift, Pi.single_eq_of_ne h, map_zero]

/-- The difference quotients of a sampled `C¹` function converge uniformly. -/
theorem eventually_abs_hop_sample_sub_le {φ : UnitAddTorus L → ℝ} (hφ : IsC1 φ) (l : L) {ω : ℝ}
    (hω : 0 < ω) : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x : L → ZMod N,
      |hop l (sample N φ) x - pderiv l φ (gridPoint x)| ≤ ω := by
  obtain ⟨δ, hδ, h⟩ := exists_uniform_shift (hφ.continuous_pderiv l) hω
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)]
    with N hN _ x
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  have h1 : (0 : ℝ) < 1 / N := by positivity
  obtain ⟨s, hs, hsd⟩ := exists_hasDerivAt_eq_slope (a := (0 : ℝ)) (b := 1 / N)
    (fun r : ℝ ↦ φ (gridPoint x + shift l r)) (fun s ↦ pderiv l φ (gridPoint x + shift l s)) h1
    (hφ.continuous.comp (continuous_const.add (continuous_shift l))).continuousOn
    (fun s _ ↦ hφ.hasDerivAt' l (gridPoint x) s)
  have h2 : hop l (sample N φ) x = pderiv l φ (gridPoint x + shift l s) := by
    rw [hsd, shift_zero, add_zero, hop]
    change (N : ℝ) * (φ (gridPoint (x + Pi.single l 1)) - φ (gridPoint x)) = _
    rw [gridPoint_add_single]
    field_simp
    simp
  rw [h2]
  exact h s (hs.2.le.trans hN.le) _ _ (shift_mem_smallBox l hs.1.le le_rfl)

/-- Means of functions close to a continuous function converge to its integral. -/
theorem tendsto_gridMean {G : UnitAddTorus L → ℝ} (hG : Continuous G)
    {H : ∀ m : ℕ, (L → ZMod (m + 1)) → ℝ}
    (hH : ∀ ω : ℝ, 0 < ω → ∀ᶠ m in atTop, ∀ x, |H m x - G (gridPoint x)| ≤ ω) :
    Tendsto (fun m ↦ gridMean (H m)) atTop (𝓝 (∫ y, G y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hH (ε / 4) (by positivity), (tendsto_add_atTop_nat 1).eventually
    (eventually_abs_gridMean_sub_le hG (show 0 < ε / 4 by positivity))] with m h1 h2
  have h2' : |gridMean (fun x : L → ZMod (m + 1) ↦ G (gridPoint x)) - ∫ y, G y| ≤ ε / 4 := h2
  have h3 : gridMean (H m) - gridMean (fun x : L → ZMod (m + 1) ↦ G (gridPoint x)) =
      gridMean fun x ↦ H m x - G (gridPoint x) := by
    simp only [gridMean]
    rw [Finset.sum_sub_distrib, mul_sub]
  have h4 := abs_gridMean_le h1
  rw [← h3] at h4
  rw [Real.dist_eq]
  calc _ ≤ |gridMean (H m) - gridMean (fun x : L → ZMod (m + 1) ↦ G (gridPoint x))| +
        |gridMean (fun x : L → ZMod (m + 1) ↦ G (gridPoint x)) - ∫ y, G y| := abs_sub_le _ _ _
    _ < ε := by linarith

theorem tendsto_gridMean_mul_sample {φ ψ : UnitAddTorus L → ℝ} (hφ : IsC1 φ) (hψ : IsC1 ψ) :
    Tendsto (fun m : ℕ ↦ gridMean fun x ↦ sample (m + 1) φ x * sample (m + 1) ψ x) atTop
      (𝓝 (∫ y, φ y * ψ y)) :=
  tendsto_gridMean (hφ.continuous.mul hψ.continuous) fun ω hω ↦ Eventually.of_forall fun m x ↦ by
    change |φ (gridPoint x) * ψ (gridPoint x) - φ (gridPoint x) * ψ (gridPoint x)| ≤ ω
    rw [sub_self, abs_zero]; exact hω.le

/-- **The forms of sampled functions converge.** -/
theorem tendsto_gridBilin_sample (hSc : Continuous S) {φ ψ : UnitAddTorus L → ℝ} (hφ : IsC1 φ)
    (hψ : IsC1 ψ) : Tendsto (fun m : ℕ ↦ gridBilin a S (sample (m + 1) φ) (sample (m + 1) ψ)) atTop
      (𝓝 (circleBilin a S φ ψ)) := by
  -- one direction
  have hdir : ∀ l, Tendsto (fun m : ℕ ↦ gridMean fun x ↦
      hop l (sample (m + 1) φ) x * hop l (sample (m + 1) ψ) x) atTop
        (𝓝 (∫ y, pderiv l φ y * pderiv l ψ y)) := by
    intro l
    refine tendsto_gridMean ((hφ.continuous_pderiv l).mul (hψ.continuous_pderiv l)) fun ω hω ↦ ?_
    obtain ⟨A, hA⟩ := (HasCompactSupport.of_compactSpace (pderiv l φ)).exists_bound_of_continuous
      (hφ.continuous_pderiv l)
    obtain ⟨B, hB⟩ := (HasCompactSupport.of_compactSpace (pderiv l ψ)).exists_bound_of_continuous
      (hψ.continuous_pderiv l)
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    set η := min 1 (ω / (A + B + 1)) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hη1 : η * (A + B + 1) ≤ ω := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    filter_upwards [
      (tendsto_add_atTop_nat 1).eventually (eventually_abs_hop_sample_sub_le hφ l hη0),
      (tendsto_add_atTop_nat 1).eventually (eventually_abs_hop_sample_sub_le hψ l hη0)]
      with m h1 h2 x
    have h1' : |hop l (sample (m + 1) φ) x - pderiv l φ (gridPoint x)| ≤ η := h1 x
    have h2' : |hop l (sample (m + 1) ψ) x - pderiv l ψ (gridPoint x)| ≤ η := h2 x
    set p := hop l (sample (m + 1) φ) x
    set q := hop l (sample (m + 1) ψ) x
    set p₀ := pderiv l φ (gridPoint x)
    set q₀ := pderiv l ψ (gridPoint x)
    have e : p * q - p₀ * q₀ = (p - p₀) * (q - q₀) + (p - p₀) * q₀ + p₀ * (q - q₀) := by ring
    have e1 : |p₀| ≤ A := hA _
    have e2 : |q₀| ≤ B := hB _
    change |p * q - p₀ * q₀| ≤ ω
    rw [e]
    calc _ ≤ |(p - p₀) * (q - q₀)| + |(p - p₀) * q₀| + |p₀ * (q - q₀)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ η * 1 + η * B + A * η := by
          rw [abs_mul, abs_mul, abs_mul]
          gcongr
          exact h2'.trans (min_le_left _ _)
      _ = η * (A + B + 1) := by ring
      _ ≤ ω := hη1
  have hpot : Tendsto (fun m : ℕ ↦ gridMean fun x : L → ZMod (m + 1) ↦ S (gridPoint x) *
      (sample (m + 1) φ x * sample (m + 1) ψ x)) atTop (𝓝 (∫ y, S y * (φ y * ψ y))) :=
    tendsto_gridMean (hSc.mul (hφ.continuous.mul hψ.continuous)) fun ω hω ↦
      Eventually.of_forall fun m x ↦ by
        change |S (gridPoint x) * (φ (gridPoint x) * ψ (gridPoint x)) -
          S (gridPoint x) * (φ (gridPoint x) * ψ (gridPoint x))| ≤ ω
        rw [sub_self, abs_zero]; exact hω.le
  have hi : ∀ l, Integrable fun y ↦ pderiv l φ y * pderiv l ψ y := fun l ↦
    integrable_of_continuous ((hφ.continuous_pderiv l).mul (hψ.continuous_pderiv l))
  have h := ((tendsto_finsetSum Finset.univ fun l _ ↦ hdir l).const_mul (a / 2)).add hpot
  have e1 : circleBilin a S φ ψ = a / 2 * ∑ l, (∫ y, pderiv l φ y * pderiv l ψ y) +
      ∫ y, S y * (φ y * ψ y) := by
    have hi2 : Integrable fun y ↦ S y * (φ y * ψ y) :=
      integrable_of_continuous (hSc.mul (hφ.continuous.mul hψ.continuous))
    rw [circleBilin, integral_add ((integrable_finsetSum _ fun l _ ↦ hi l).const_mul _) hi2,
      integral_const_mul,
      integral_finsetSum _ fun l _ ↦ hi l]
  rw [e1]
  refine h.congr fun m ↦ ?_
  rw [gridBilin, gridMean_add, gridMean_const_mul, gridMean_sum]

end LGT.Digitization
