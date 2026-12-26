/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.Basic

/-!
# Ginibre's inequality on a compact commutative group, by kernels of positive type

Let `Γ` be a compact commutative group in which every element is a square, for example a product of
circles, with the normalized invariant measure.

* A real symmetric kernel is of positive type (`LGT.IsPosKernel`) if its finite matrices are
  positive semidefinite. Sums, products, limits and exponentials of such kernels are of positive
  type, and so is every `f(x) f(y)`. The integral of the kernel is nonnegative
  (`LGT.IsPosKernel.integral_nonneg`).
* A weight `w` is admissible if `w(x y) w(x y⁻¹)` is of positive type (`LGT.IsGinibreWeight`), and
  a function `f` if `f(x y⁻¹) - f(x y)` and `f(x y⁻¹) + f(x y)` are (`LGT.IsGinibreFun`). Both
  classes are closed under products and under homomorphisms.
* **Ginibre's inequality** (`LGT.ginibre_inequality`): `∫ f w ∫ g w ≤ ∫ f g w ∫ w` for an admissible
  weight `w` and admissible functions `f`, `g`.

*Proof.* `2 (∫ f g w ∫ w - ∫ f w ∫ g w) = ∫∫ (f(a) - f(b)) (g(a) - g(b)) w(a) w(b)`, and the
substitution `a = x y`, `b = x y⁻¹`, which preserves the measure, gives the integral of a product of
three kernels of positive type.

The method of duplicate variables is that of J. Ginibre, *General formulation of Griffiths'
inequalities*, Commun. Math. Phys. 16, 310 (1970), which was not read.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix MeasureTheory Finset Filter
open scoped Topology

noncomputable section

namespace LGT

/-- **A real symmetric kernel of positive type**: all its finite matrices are positive
semidefinite. -/
def IsPosKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i) (x j)).PosSemidef

namespace IsPosKernel

variable {X Y : Type*} {k k' : X → X → ℝ}

theorem symm (h : IsPosKernel k) (x y : X) : k x y = k y x := by
  have h1 := (h 2 ![x, y]).isHermitian.apply 0 1
  simpa using h1.symm

theorem self_mul (f : X → ℝ) : IsPosKernel fun x y ↦ f x * f y := fun n x ↦ by
  have h := Matrix.posSemidef_vecMulVec_self_star fun i ↦ f (x i)
  simpa [Matrix.vecMulVec] using h

theorem const {c : ℝ} (hc : 0 ≤ c) : IsPosKernel fun _ _ : X ↦ c := by
  have h := self_mul (X := X) fun _ ↦ √c
  simpa only [Real.mul_self_sqrt hc] using h

theorem add (h : IsPosKernel k) (h' : IsPosKernel k') : IsPosKernel fun x y ↦ k x y + k' x y :=
  fun n x ↦ (h n x).add (h' n x)

theorem mul (h : IsPosKernel k) (h' : IsPosKernel k') : IsPosKernel fun x y ↦ k x y * k' x y :=
  fun n x ↦
  Matrix.PosSemidef.hadamard (h n x) (h' n x)

theorem comp (h : IsPosKernel k) (f : Y → X) : IsPosKernel fun x y ↦ k (f x) (f y) :=
  fun n x ↦ h n fun i ↦ f (x i)

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → X → X → ℝ}
    (h : ∀ i, IsPosKernel (K i)) (hk : ∀ x y, Tendsto (fun i ↦ K i x y) l (𝓝 (k x y))) :
    IsPosKernel k := fun n x ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · refine Matrix.ext fun i j ↦ ?_
    exact tendsto_nhds_unique (hk (x j) (x i))
      ((hk (x i) (x j)).congr fun m ↦ (h m).symm (x i) (x j))
  · have h1 : Tendsto (fun m ↦ star c ⬝ᵥ (Matrix.of fun i j ↦ K m (x i) (x j)) *ᵥ c) l
        (𝓝 (star c ⬝ᵥ (Matrix.of fun i j ↦ k (x i) (x j)) *ᵥ c)) := by
      simp only [dotProduct, mulVec, of_apply]
      exact tendsto_finsetSum _ fun i _ ↦ (tendsto_finsetSum _ fun j _ ↦
        (hk (x i) (x j)).mul_const _).const_mul _
    exact ge_of_tendsto' h1 fun m ↦ (h m n x).dotProduct_mulVec_nonneg c

theorem sum {ι : Type*} (s : Finset ι) {K : ι → X → X → ℝ} (h : ∀ i ∈ s, IsPosKernel (K i)) :
    IsPosKernel fun x y ↦ ∑ i ∈ s, K i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const le_rfl
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {K : ι → X → X → ℝ} (h : ∀ i ∈ s, IsPosKernel (K i)) :
    IsPosKernel fun x y ↦ ∏ i ∈ s, K i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const zero_le_one
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem of_hasSum {ι : Type*} {K : ι → X → X → ℝ} (h : ∀ i, IsPosKernel (K i))
    (hk : ∀ x y, HasSum (fun i ↦ K i x y) (k x y)) : IsPosKernel k :=
  of_tendsto (l := atTop) (fun s : Finset ι ↦ sum s fun i _ ↦ h i) hk

theorem pow (h : IsPosKernel k) (n : ℕ) : IsPosKernel fun x y ↦ k x y ^ n := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem smul (h : IsPosKernel k) {c : ℝ} (hc : 0 ≤ c) : IsPosKernel fun x y ↦ c * k x y :=
  (const hc).mul h

theorem exp (h : IsPosKernel k) : IsPosKernel fun x y ↦ Real.exp (k x y) :=
  of_hasSum (K := fun n x y ↦ ((n.factorial : ℝ)⁻¹) * k x y ^ n)
    (fun n ↦ (h.pow n).smul (by positivity)) fun x y ↦ by
      have h1 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (k x y)
      rw [← Real.exp_eq_exp_ℝ] at h1
      simpa only [div_eq_inv_mul] using h1

theorem sinh (h : IsPosKernel k) : IsPosKernel fun x y ↦ Real.sinh (k x y) :=
  of_hasSum (K := fun n x y ↦ (((2 * n + 1).factorial : ℝ)⁻¹) * k x y ^ (2 * n + 1))
    (fun n ↦ (h.pow _).smul (by positivity)) fun x y ↦ by
      have h1 := Real.hasSum_sinh (k x y)
      simpa only [div_eq_inv_mul] using h1

/-- **The integral of a kernel of positive type is nonnegative.** -/
theorem integral_nonneg [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : IsPosKernel k) (hm : Measurable (Function.uncurry k)) {C : ℝ} (hC : ∀ x y, |k x y| ≤ C) :
    0 ≤ ∫ p, k p.1 p.2 ∂μ.prod μ := by
  set I := ∫ p, k p.1 p.2 ∂μ.prod μ with hI
  have hC0 : ∀ x, k x x ≤ C := fun x ↦ (abs_le.1 (hC x x)).2
  -- the mean over `n` independent points
  have key : ∀ n : ℕ, 0 ≤ (n : ℝ) * (n - 1) * I + n * C := fun n ↦ by
    set π := Measure.pi fun _ : Fin n ↦ μ with hπ
    have hpair : ∀ i j : Fin n, Measurable fun x : Fin n → X ↦ (x i, x j) := fun i j ↦
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hmij : ∀ i j : Fin n, Measurable fun x : Fin n → X ↦ k (x i) (x j) := fun i j ↦ by
      have h2 := hm.comp (hpair i j)
      exact h2
    have hint : ∀ i j : Fin n, Integrable (fun x : Fin n → X ↦ k (x i) (x j)) π := fun i j ↦
      Integrable.of_bound (hmij i j).aestronglyMeasurable C (.of_forall fun x ↦ hC _ _)
    have h1 : ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, k (x i) (x j) := fun x ↦ by
      have h2 := (h n x).dotProduct_mulVec_nonneg fun _ ↦ 1
      simpa [dotProduct, mulVec] using h2
    have h2 := MeasureTheory.integral_nonneg (μ := π) h1
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j] at h2
    have h3 : ∀ i j : Fin n, i ≠ j → ∫ x, k (x i) (x j) ∂π = I := fun i j hij ↦ by
      have h4 := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ x ↦ x)
        fun _ ↦ aemeasurable_id).indepFun hij
      have h5 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 h4
      rw [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq,
        (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq] at h5
      have h6 := integral_map (μ := π) (hpair i j).aemeasurable
        (f := fun p : X × X ↦ k p.1 p.2) hm.aestronglyMeasurable
      rw [hI, ← h5]
      exact h6.symm
    have h4 : ∀ i : Fin n, ∫ x, ∑ j, k (x i) (x j) ∂π ≤ (n - 1) * I + C := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hint i j, ← add_sum_erase _ _ (mem_univ i), add_comm]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [sum_congr rfl fun j hj ↦ h3 i j (ne_of_mem_erase hj).symm, sum_const,
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pred (Nat.pos_of_ne_zero fun h ↦ (h ▸ i).elim0)]
      · refine (integral_mono (hint i i) (integrable_const C) fun x ↦ hC0 _).trans ?_
        simp
    refine h2.trans ((sum_le_sum fun i _ ↦ h4 i).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  by_contra! hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + |C| / -I)
  have h1 := key n
  have h2 : 0 ≤ |C| / -I := div_nonneg (abs_nonneg _) (by linarith)
  have h3 : |C| < (n - 1) * -I := by
    rw [← div_lt_iff₀ (by linarith)]
    linarith
  have h4 := le_abs_self C
  nlinarith

end IsPosKernel

/-! ### The inequality -/

section Group

variable {Γ : Type*} [CommGroup Γ]

/-- **The weights of Ginibre's inequality**: `w(x y) w(x y⁻¹)` is a kernel of positive type. -/
def IsGinibreWeight (w : Γ → ℝ) : Prop := IsPosKernel fun x y ↦ w (x * y) * w (x * y⁻¹)

/-- **The functions of Ginibre's inequality**: `f(x y⁻¹) - f(x y)` and `f(x y⁻¹) + f(x y)` are
kernels of positive type. -/
structure IsGinibreFun (f : Γ → ℝ) : Prop where
  sub : IsPosKernel fun x y ↦ f (x * y⁻¹) - f (x * y)
  add : IsPosKernel fun x y ↦ f (x * y⁻¹) + f (x * y)

namespace IsGinibreWeight

variable {w w' : Γ → ℝ}

theorem const (c : ℝ) : IsGinibreWeight fun _ : Γ ↦ c := IsPosKernel.const (mul_self_nonneg c)

theorem mul (h : IsGinibreWeight w) (h' : IsGinibreWeight w') :
    IsGinibreWeight fun x ↦ w x * w' x := by
  have h1 : (fun x y : Γ ↦ w (x * y) * w' (x * y) * (w (x * y⁻¹) * w' (x * y⁻¹))) =
      fun x y ↦ w (x * y) * w (x * y⁻¹) * (w' (x * y) * w' (x * y⁻¹)) := by
    funext x y
    ring
  rw [IsGinibreWeight, h1]
  exact IsPosKernel.mul h h'

theorem prod {ι : Type*} (s : Finset ι) {w : ι → Γ → ℝ} (h : ∀ i, IsGinibreWeight (w i)) :
    IsGinibreWeight fun x ↦ ∏ i ∈ s, w i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Γ := Γ) 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem comp {Γ' : Type*} [CommGroup Γ'] (h : IsGinibreWeight w) (φ : Γ' →* Γ) :
    IsGinibreWeight fun x ↦ w (φ x) := by
  have h1 := IsPosKernel.comp h φ
  simpa only [IsGinibreWeight, map_mul, map_inv] using h1

end IsGinibreWeight

namespace IsGinibreFun

variable {f g : Γ → ℝ}

theorem one : IsGinibreFun fun _ : Γ ↦ (1 : ℝ) := by
  constructor
  · simpa using IsPosKernel.const (X := Γ) le_rfl
  · exact IsPosKernel.const (by norm_num)

theorem mul (hf : IsGinibreFun f) (hg : IsGinibreFun g) : IsGinibreFun fun x ↦ f x * g x := by
  constructor
  · have h1 := ((hf.sub.mul hg.add).add (hf.add.mul hg.sub)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    convert h1 using 3
    ring
  · have h1 := ((hf.add.mul hg.add).add (hf.sub.mul hg.sub)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    convert h1 using 3
    ring

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Γ → ℝ} (h : ∀ i, IsGinibreFun (f i)) :
    IsGinibreFun fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (Γ := Γ)
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem comp {Γ' : Type*} [CommGroup Γ'] (h : IsGinibreFun f) (φ : Γ' →* Γ) :
    IsGinibreFun fun x ↦ f (φ x) := by
  constructor
  · simpa only [map_mul, map_inv] using h.sub.comp φ
  · simpa only [map_mul, map_inv] using h.add.comp φ

end IsGinibreFun

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [SecondCountableTopology Γ]
  [MeasurableSpace Γ] [BorelSpace Γ] {μ : Measure Γ} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The substitution `(x, y) ↦ (x y, x y⁻¹)` preserves the measure if every element is a square. -/
theorem measurePreserving_mul_mul_inv (hsq : ∀ z : Γ, ∃ w, w * w = z) :
    MeasurePreserving (fun p : Γ × Γ ↦ (p.1 * p.2, p.1 * p.2⁻¹)) (μ.prod μ) (μ.prod μ) := by
  set φ : Γ × Γ →* Γ × Γ :=
    { toFun := fun p ↦ (p.1 * p.2, p.1 * p.2⁻¹)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        ext
        · exact mul_mul_mul_comm _ _ _ _
        · simp only [Prod.fst_mul, Prod.snd_mul, mul_inv]
          exact mul_mul_mul_comm _ _ _ _ } with hφ
  refine φ.measurePreserving ?_ ?_ rfl
  · exact (continuous_fst.mul continuous_snd).prodMk (continuous_fst.mul continuous_snd.inv)
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hsq (a * b)
    refine ⟨(x, x⁻¹ * a), ?_⟩
    change (x * (x⁻¹ * a), x * (x⁻¹ * a)⁻¹) = (a, b)
    rw [mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, mul_comm a⁻¹ x, ← mul_assoc, hx,
      mul_comm a b,
      mul_inv_cancel_right]

/-- **Ginibre's inequality** `⟨f⟩ ⟨g⟩ ≤ ⟨f g⟩` on a compact commutative group in which every element
is a square. -/
theorem ginibre_inequality (hsq : ∀ z : Γ, ∃ w, w * w = z) {w f g : Γ → ℝ} (hwc : Continuous w)
    (hfc : Continuous f) (hgc : Continuous g) (hw : IsGinibreWeight w) (hf : IsGinibreFun f)
    (hg : IsGinibreFun g) :
    (∫ x, f x * w x ∂μ) * ∫ x, g x * w x ∂μ ≤ (∫ x, f x * g x * w x ∂μ) * ∫ x, w x ∂μ := by
  set G : Γ × Γ → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2) * (w p.1 * w p.2) with hG
  have hGc : Continuous G := (((hfc.comp continuous_fst).sub (hfc.comp continuous_snd)).mul
    ((hgc.comp continuous_fst).sub (hgc.comp continuous_snd))).mul
      ((hwc.comp continuous_fst).mul (hwc.comp continuous_snd))
  have hmp := measurePreserving_mul_mul_inv (μ := μ) hsq
  have hφc : Continuous fun p : Γ × Γ ↦ (p.1 * p.2, p.1 * p.2⁻¹) :=
    (continuous_fst.mul continuous_snd).prodMk (continuous_fst.mul continuous_snd.inv)
  -- the substituted integral
  have h1 : 0 ≤ ∫ p, G (p.1 * p.2, p.1 * p.2⁻¹) ∂μ.prod μ := by
    have hk : IsPosKernel fun x y : Γ ↦ G (x * y, x * y⁻¹) := by
      have h2 := (hf.sub.mul hg.sub).mul hw
      have h3 : (fun x y : Γ ↦ G (x * y, x * y⁻¹)) = fun x y ↦ (f (x * y⁻¹) - f (x * y)) *
          (g (x * y⁻¹) - g (x * y)) * (w (x * y) * w (x * y⁻¹)) := by
        funext x y
        rw [hG]
        ring
      rw [h3]
      exact h2
    have hc := hGc.comp hφc
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hk.integral_nonneg (μ := μ) hc.measurable fun x y ↦ hC (x, y) (Set.mem_univ _)
  have h2 : ∫ p, G (p.1 * p.2, p.1 * p.2⁻¹) ∂μ.prod μ = ∫ p, G p ∂μ.prod μ := by
    have h3 := integral_map (μ := μ.prod μ) hmp.measurable.aemeasurable (f := G)
      hGc.aestronglyMeasurable
    rw [hmp.map_eq] at h3
    exact h3.symm
  rw [h2] at h1
  have hi : ∀ {a b : Γ → ℝ}, Continuous a → Continuous b →
      Integrable (fun p : Γ × Γ ↦ a p.1 * b p.2) (μ.prod μ) := fun ha hb ↦
    ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h3 : ∀ p, G p = f p.1 * g p.1 * w p.1 * w p.2 + w p.1 * (f p.2 * g p.2 * w p.2) -
      f p.1 * w p.1 * (g p.2 * w p.2) - g p.1 * w p.1 * (f p.2 * w p.2) := fun p ↦ by
    rw [hG]
    ring
  have i1 : Integrable (fun p : Γ × Γ ↦ f p.1 * g p.1 * w p.1 * w p.2) (μ.prod μ) :=
    hi ((hfc.mul hgc).mul hwc) hwc
  have i2 : Integrable (fun p : Γ × Γ ↦ w p.1 * (f p.2 * g p.2 * w p.2)) (μ.prod μ) :=
    hi hwc ((hfc.mul hgc).mul hwc)
  have i3 : Integrable (fun p : Γ × Γ ↦ f p.1 * w p.1 * (g p.2 * w p.2)) (μ.prod μ) :=
    hi (hfc.mul hwc) (hgc.mul hwc)
  have i4 : Integrable (fun p : Γ × Γ ↦ g p.1 * w p.1 * (f p.2 * w p.2)) (μ.prod μ) :=
    hi (hgc.mul hwc) (hfc.mul hwc)
  have i12 : Integrable (fun p : Γ × Γ ↦ f p.1 * g p.1 * w p.1 * w p.2 +
      w p.1 * (f p.2 * g p.2 * w p.2)) (μ.prod μ) := i1.add i2
  have i123 : Integrable (fun p : Γ × Γ ↦ f p.1 * g p.1 * w p.1 * w p.2 +
      w p.1 * (f p.2 * g p.2 * w p.2) - f p.1 * w p.1 * (g p.2 * w p.2)) (μ.prod μ) := i12.sub i3
  simp only [h3] at h1
  rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
    integral_prod_mul (fun x ↦ f x * g x * w x) w, integral_prod_mul w fun x ↦ f x * g x * w x,
    integral_prod_mul (fun x ↦ f x * w x) fun x ↦ g x * w x,
    integral_prod_mul (fun x ↦ g x * w x) fun x ↦ f x * w x] at h1
  linarith

end Group

end LGT

end
