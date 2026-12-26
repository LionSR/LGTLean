/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelReflection
import LGTLean.Reduction.SiteResolution
import QICLean.Analysis.Exponential.MatrixFilter
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Probability.UniformOn

/-!
# The heat kernel of a finite group and its loop kernel

Let `c` be a real class function on a finite group `G` with `c(g⁻¹) = c(g)` and `Σ_g c(g) = 0`, and
`h = Σ_g c(g) Θ_g` with the left translations `Θ_g`. Then `e^{-s h} = Σ_g p_s(g) Θ_g`
(`LGT.ClassHeat.weight`) with

* `Σ_g p_s(g) = 1`, `p_s` a class function invariant under inversion, `p_{s+t} = p_s * p_t`;
* `p_s ≥ 0` for `s ≥ 0` if `c(g) ≤ 0` for `g ≠ 1`, that is
  `h = Σ_g w(g) (1 - Θ_g)` with `w ≥ 0` (`LGT.ClassHeat.weight_nonneg`). This is a condition on the
  electric energies of the irreducible representations. It can fail, for example for the energy
  `k²`, `|k| ≤ N/2`, on `ℤ_N`, `N ≥ 4`;
* `p_s(g) → δ_{g,1}` for `s → 0`.

The **loop kernel** `K_s(x, y) = Σ_u p_s(x u y⁻¹ u⁻¹)` (`LGT.ClassHeat.loop`) is the trace of
`e^{-s h}` times the translation `u ↦ x u y⁻¹`. It has mean one, `K_{s+t}` is the convolution of
`K_s` and `K_t`, and `K_s(z x, z y) = K_s(x, y)` for a central `z`. If `p_s ≥ 0` it is a positive
kernel with a square root (`LGT.ClassHeat.isLinkKernel_loop`).

If `h ≥ γ` on the functions of mean zero, `|K_s - 1| ≤ |G| e^{-s γ}`
(`LGT.ClassHeat.abs_loop_sub_one_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix Finset MeasureTheory Filter ManyBody
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace LGT

namespace ClassHeat

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The real matrix `c(x y⁻¹)`. -/
def conv (c : G → ℝ) : Matrix G G ℝ := .of fun x y ↦ c (x * y⁻¹)

/-- **The heat kernel** `p_s` of the class function `c`: `e^{-s h} = Σ_g p_s(g) Θ_g`. -/
def weight (c : G → ℝ) (s : ℝ) (g : G) : ℝ := NormedSpace.exp (-(s • conv c)) g 1

/-- **The loop kernel** `K_s(x, y) = Σ_u p_s(x u y⁻¹ u⁻¹)`. -/
def loop (c : G → ℝ) (s : ℝ) (x y : G) : ℝ := ∑ u, weight c s (x * u * y⁻¹ * u⁻¹)

/-- The hypotheses on the coefficients of the electric energy: a real class function, invariant
under inversion, with the sum zero. -/
structure IsReal (c : G → ℝ) : Prop where
  conj : ∀ g k, c (k * g * k⁻¹) = c g
  inv : ∀ g, c g⁻¹ = c g
  sum_eq_zero : ∑ g, c g = 0

section Exp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The exponential of a matrix with permuted indices. -/
theorem exp_submatrix_equiv (A : Matrix ι ι ℝ) (e : ι ≃ ι) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have h1 : Continuous (Matrix.reindexAlgEquiv ℝ ℝ e.symm) :=
    (continuous_id.matrix_reindex e.symm e.symm)
  have h2 := NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ e.symm) h1 A
  exact h2.symm

/-- The exponential of a matrix with nonnegative entries off the diagonal has nonnegative
entries. -/
theorem exp_apply_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : ι) :
    0 ≤ NormedSpace.exp A i j := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ i, 0 ≤ A i i + k := by
    refine ⟨∑ i, |A i i|, fun i ↦ ?_⟩
    have h1 := Finset.single_le_sum (f := fun i ↦ |A i i|) (fun i _ ↦ abs_nonneg _) (mem_univ i)
    linarith [neg_abs_le (A i i)]
  set B := A + k • (1 : Matrix ι ι ℝ) with hB
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    by_cases h : i = j
    · subst h
      simpa [hB] using hk i
    · simpa [hB, Matrix.one_apply_ne h] using hA i j h
  have hpow : ∀ m : ℕ, ∀ i j, 0 ≤ (B ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hB0 l j)
  have h1 : 0 ≤ NormedSpace.exp B i j := by
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
    refine (h2.map (Matrix.entryLinearMap ℝ ℝ i j)
      (continuous_id.matrix_elem i j)).nonneg fun m ↦ ?_
    exact mul_nonneg (by positivity) (hpow m i j)
  have h2 : NormedSpace.exp A = Real.exp (-k) • NormedSpace.exp B := by
    have h3 : A = (-k) • (1 : Matrix ι ι ℝ) + B := by rw [hB]; module
    have h4 : NormedSpace.exp ((-k) • (1 : Matrix ι ι ℝ)) =
        Real.exp (-k) • (1 : Matrix ι ι ℝ) := by
      have h5 : ∀ r : ℝ, r • (1 : Matrix ι ι ℝ) = diagonal fun _ ↦ r := fun r ↦ by
        rw [smul_one_eq_diagonal]
      rw [h5, h5, Matrix.exp_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    conv_lhs => rw [h3]
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left B).smul_left _), h4, smul_mul_assoc,
      one_mul]
  rw [h2]
  exact mul_nonneg (Real.exp_pos _).le h1

theorem exp_mulVec_of_mulVec_eq_zero (A : Matrix ι ι ℝ) {v : ι → ℝ} (h : A *ᵥ v = 0) :
    NormedSpace.exp A *ᵥ v = v := by
  funext i
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have h3 : HasSum (fun m : ℕ ↦ ∑ j, (((m.factorial : ℝ)⁻¹ • A ^ m) i j) * v j)
      (∑ j, NormedSpace.exp A i j * v j) :=
    hasSum_sum fun j _ ↦
      (h2.map (Matrix.entryLinearMap ℝ ℝ i j) (continuous_id.matrix_elem i j)).mul_right (v j)
  refine h3.unique ?_
  have h4 := hasSum_single (f := fun m : ℕ ↦ ∑ j, (((m.factorial : ℝ)⁻¹ • A ^ m) i j) * v j) 0
    fun m hm ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have h5 : (((m.succ.factorial : ℝ)⁻¹ • A ^ m.succ) *ᵥ v) i = 0 := by
        rw [smul_mulVec, pow_succ, ← mulVec_mulVec, h, mulVec_zero, smul_zero, Pi.zero_apply]
      exact h5
  simpa [Matrix.one_apply] using h4

end Exp

variable {c : G → ℝ} (hc : IsReal c) {s t : ℝ}

omit [Fintype G] [DecidableEq G] in
theorem neg_smul_conv_apply (c : G → ℝ) (s : ℝ) (x y : G) :
    (-(s • conv c)) x y = -(s * c (x * y⁻¹)) := rfl

theorem weight_zero (c : G → ℝ) (g : G) : weight c 0 g = if g = 1 then 1 else 0 := by
  rw [weight, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_apply]

theorem exp_apply_eq (c : G → ℝ) (s : ℝ) (x y : G) :
    NormedSpace.exp (-(s • conv c)) x y = weight c s (x * y⁻¹) := by
  have h1 : (-(s • conv c)).submatrix (Equiv.mulRight y⁻¹) (Equiv.mulRight y⁻¹) =
      -(s • conv c) := by
    ext a b
    rw [submatrix_apply, neg_smul_conv_apply, neg_smul_conv_apply]
    simp [mul_assoc]
  have h2 := exp_submatrix_equiv (-(s • conv c)) (Equiv.mulRight y⁻¹)
  rw [h1] at h2
  have h3 := congrFun (congrFun h2 x) y
  rw [h3, weight]
  simp

include hc in
theorem weight_conj (g k : G) : weight c s (k * g * k⁻¹) = weight c s g := by
  have h1 : (-(s • conv c)).submatrix (MulAut.conj k).toEquiv (MulAut.conj k).toEquiv =
      -(s • conv c) := by
    ext a b
    have h2 : k * a * k⁻¹ * (k * b * k⁻¹)⁻¹ = k * (a * b⁻¹) * k⁻¹ := by group
    rw [submatrix_apply, neg_smul_conv_apply, neg_smul_conv_apply]
    change -(s * c (k * a * k⁻¹ * (k * b * k⁻¹)⁻¹)) = _
    rw [h2, hc.conj]
  have h2 := exp_submatrix_equiv (-(s • conv c)) (MulAut.conj k).toEquiv
  rw [h1] at h2
  have h3 := congrFun (congrFun h2 g) 1
  rw [weight, weight, h3]
  simp

include hc in
theorem weight_inv (g : G) : weight c s g⁻¹ = weight c s g := by
  have h1 : (-(s • conv c))ᵀ = -(s • conv c) := by
    ext a b
    have h2 : b * a⁻¹ = (a * b⁻¹)⁻¹ := by group
    rw [transpose_apply, neg_smul_conv_apply, neg_smul_conv_apply, h2, hc.inv]
  have h2 := Matrix.exp_transpose (-(s • conv c))
  rw [h1] at h2
  have h3 := congrFun (congrFun h2 1) g
  rw [transpose_apply, exp_apply_eq, one_mul] at h3
  exact h3

include hc in
theorem weight_mul_comm (x y : G) : weight c s (x * y) = weight c s (y * x) := by
  rw [← weight_conj hc (y * x) x]
  congr 1
  group

/-- **The semigroup property.** -/
theorem weight_add (c : G → ℝ) (s t : ℝ) (x : G) :
    weight c (s + t) x = ∑ y, weight c s (x * y⁻¹) * weight c t y := by
  have h1 : NormedSpace.exp (-((s + t) • conv c)) =
      NormedSpace.exp (-(s • conv c)) * NormedSpace.exp (-(t • conv c)) := by
    rw [← Matrix.exp_add_of_commute]
    · rw [add_smul, neg_add]
    · exact ((Commute.refl _).smul_left _ |>.smul_right _).neg_left.neg_right
  rw [weight, h1, Matrix.mul_apply]
  simp only [exp_apply_eq, inv_one, mul_one]

include hc in
theorem sum_weight : ∑ g, weight c s g = 1 := by
  have h1 : (-(s • conv c)) *ᵥ (fun _ ↦ 1) = 0 := by
    funext x
    simp only [mulVec, dotProduct, neg_smul_conv_apply, mul_one, Pi.zero_apply,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    have h2 : ∑ y, c (x * y⁻¹) = 0 := by
      rw [← hc.sum_eq_zero]
      exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun y ↦ rfl
    rw [h2, mul_zero, neg_zero]
  have h2 := congrFun (exp_mulVec_of_mulVec_eq_zero _ h1) 1
  simp only [mulVec, dotProduct, exp_apply_eq, one_mul, mul_one] at h2
  rw [← h2]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun y ↦ by simp

/-- **The heat kernel is nonnegative** if the coefficients off the identity are not positive. -/
theorem weight_nonneg (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s) (g : G) : 0 ≤ weight c s g := by
  refine exp_apply_nonneg _ (fun x y hxy ↦ ?_) _ _
  have h1 := h (x * y⁻¹) fun h2 ↦ hxy (mul_inv_eq_one.1 h2)
  rw [neg_smul_conv_apply]
  nlinarith

theorem continuous_weight (c : G → ℝ) (g : G) : Continuous fun s ↦ weight c s g := by
  have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp (-(s • conv c)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
  exact h1.matrix_elem g 1

/-! ### The loop kernel -/

theorem continuous_loop (c : G → ℝ) (x y : G) : Continuous fun s ↦ loop c s x y :=
  continuous_finsetSum _ fun _ _ ↦ continuous_weight c _

/-- At `s = 0` the loop kernel counts the elements `u` with `x u = u y`. -/
theorem loop_zero (c : G → ℝ) (x y : G) :
    loop c 0 x y = ((univ.filter fun u ↦ x * u = u * y).card : ℝ) := by
  simp only [loop, weight_zero]
  rw [Finset.sum_boole]
  congr 2
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h)
  · intro h
    rw [h]
    group

include hc in
theorem loop_symm (x y : G) : loop c s x y = loop c s y x := by
  rw [loop, loop]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun u ↦ ?_
  rw [← weight_inv hc, ← weight_conj hc _ u⁻¹]
  congr 1
  simp only [Equiv.inv_apply]
  group

theorem loop_central {z : G} (hz : ∀ g, z * g = g * z) (x y : G) :
    loop c s (z * x) (z * y) = loop c s x y := by
  refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
  have h1 : z * x * u * (z * y)⁻¹ * u⁻¹ = z * (x * u * y⁻¹) * z⁻¹ * u⁻¹ := by group
  rw [h1, hz (x * u * y⁻¹)]
  group

theorem loop_nonneg (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s) (x y : G) : 0 ≤ loop c s x y :=
  Finset.sum_nonneg fun _ _ ↦ weight_nonneg h hs _

include hc in
theorem loop_le (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s) (x y : G) :
    loop c s x y ≤ Fintype.card G := by
  have h1 : ∀ g, weight c s g ≤ 1 := fun g ↦ by
    rw [← sum_weight hc (s := s)]
    exact Finset.single_le_sum (f := weight c s) (fun g _ ↦ weight_nonneg h hs g) (mem_univ g)
  calc _ ≤ ∑ _u : G, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ h1 _
    _ = _ := by simp

include hc in
/-- The loop kernel has mean one. -/
theorem sum_loop (x : G) : ∑ y, loop c s x y = Fintype.card G := by
  have h1 : ∀ u : G, ∑ y, weight c s (x * u * y⁻¹ * u⁻¹) = 1 := fun u ↦ by
    rw [← sum_weight hc (s := s)]
    refine Fintype.sum_equiv (((Equiv.inv G).trans (Equiv.mulLeft (x * u))).trans
      (Equiv.mulRight u⁻¹)) _ _ fun y ↦ rfl
  simp only [loop]
  rw [Finset.sum_comm]
  simp [h1]

include hc in
/-- **The loop kernels form a semigroup.** -/
theorem sum_loop_mul_loop (x y : G) :
    ∑ w, loop c s x w * loop c t w y = Fintype.card G * loop c (s + t) x y := by
  have h1 : ∀ u v : G, ∑ w, weight c s (x * u * w⁻¹ * u⁻¹) * weight c t (w * v * y⁻¹ * v⁻¹) =
      weight c (s + t) (x * (u * v) * y⁻¹ * (u * v)⁻¹) := fun u v ↦ by
    rw [weight_add]
    refine Fintype.sum_equiv ((MulAut.conj u).toEquiv.trans
      (Equiv.mulRight ((u * v) * y⁻¹ * (u * v)⁻¹))) _ _ fun w ↦ ?_
    simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply,
      Equiv.coe_mulRight]
    congr 1
    · congr 1
      group
    · rw [← weight_conj hc _ u]
      congr 1
      group
  have h2 : ∀ w, loop c s x w * loop c t w y =
      ∑ u, ∑ v, weight c s (x * u * w⁻¹ * u⁻¹) * weight c t (w * v * y⁻¹ * v⁻¹) := fun w ↦ by
    rw [loop, loop, Finset.sum_mul_sum]
  simp only [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ u : G, ∑ w, ∑ v, weight c s (x * u * w⁻¹ * u⁻¹) * weight c t (w * v * y⁻¹ * v⁻¹) =
      loop c (s + t) x y := fun u ↦ by
    rw [Finset.sum_comm]
    simp only [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v ↦ rfl
  simp [h3]

/-! ### The decay -/

section Decay

variable {γ : ℝ}

/-- The electric energy with a gap is one with real coefficients of this kind. -/
theorem isReal_of_isGappedKernel (h : IsGappedKernel (fun g ↦ (c g : ℂ)) γ) : IsReal c where
  conj g k := by exact_mod_cast h.conj g k
  inv g := by
    have h1 := h.inv g
    rw [Complex.star_def, Complex.conj_ofReal] at h1
    exact_mod_cast h1
  sum_eq_zero := by exact_mod_cast h.sum_eq_zero

/-- The heat kernel in the complex matrices. -/
theorem exp_convolutionMatrix (c : G → ℝ) (s : ℝ) :
    NormedSpace.exp (-((s : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ))) =
      .of fun x y ↦ (weight c s (x * y⁻¹) : ℂ) := by
  have h2 := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix (m := G))
    (continuous_id.matrix_map Complex.continuous_ofReal) (-(s • conv c))
  have h3 : Complex.ofRealHom.mapMatrix (-(s • conv c)) =
      -((s : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ)) := by
    ext a b
    change ((-(s * c (a * b⁻¹)) : ℝ) : ℂ) = -((s : ℂ) * (c (a * b⁻¹) : ℂ))
    push_cast
    rfl
  rw [← h3]
  refine h2.symm.trans ?_
  ext x y
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) (exp_apply_eq c s x y)

/-- The heat kernel in the spectral projections. -/
theorem weight_eq_sum {L : Type*} [Fintype L] [DecidableEq L]
    (R : SiteResolution L (fun g ↦ (c g : ℂ)) γ) (s : ℝ) (x y : G) :
    (weight c s (x * y⁻¹) : ℂ) = ∑ l, (Real.exp (-(s * R.energy l)) : ℂ) * R.proj l x y := by
  set A : Matrix G G ℂ := -((s : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ)) with hA
  have h1 := (exp_convolutionMatrix c s).symm
  have h2 : ∀ l, NormedSpace.exp A * R.proj l =
      (Real.exp (-(s * R.energy l)) : ℂ) • R.proj l := fun l ↦ by
    ext a b
    have h3 : A *ᵥ (fun a ↦ R.proj l a b) =
        ((-(s * R.energy l) : ℝ) : ℂ) • fun a ↦ R.proj l a b := by
      funext a
      have h4 := congrFun (congrFun (R.conv_mul l) a) b
      rw [Matrix.mul_apply] at h4
      rw [hA, neg_mulVec, smul_mulVec]
      change -((s : ℂ) * ∑ j, convolutionMatrix (fun g ↦ (c g : ℂ)) a j * R.proj l j b) = _
      rw [h4]
      simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have h5 := congrFun (SpectralFilter.exp_mulVec_of_mulVec_eq_smul A h3) a
    rw [← Complex.ofReal_exp] at h5
    exact h5
  have h3 : NormedSpace.exp A = ∑ l, (Real.exp (-(s * R.energy l)) : ℂ) • R.proj l := by
    rw [← mul_one (NormedSpace.exp A), ← R.sum_proj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ h2 l
  have h4 := congrFun (congrFun (h1.trans h3) x) y
  rw [Matrix.sum_apply] at h4
  exact h4

/-- The entries of the projections of a resolution. -/
theorem sum_norm_proj_le {L : Type*} [Fintype L] [DecidableEq L] {c : G → ℂ}
    (R : SiteResolution L c γ) (x y : G) : ∑ l, ‖R.proj l x y‖ ≤ 1 := by
  have h1 : ∀ l x, ((∑ z, ‖R.proj l x z‖ ^ 2 : ℝ) : ℂ) = R.proj l x x := fun l x ↦ by
    have h2 := congrFun (congrFun (R.mul_self l) x) x
    rw [Matrix.mul_apply] at h2
    rw [← h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h3 := congrFun (congrFun (R.isHermitian l) z) x
    rw [conjTranspose_apply] at h3
    rw [← h3, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  have h2 : ∀ x, ∑ l, ∑ z, ‖R.proj l x z‖ ^ 2 = (1 : ℝ) := fun x ↦ by
    have h3 := congrFun (congrFun R.sum_proj x) x
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at h3
    simp only [← h1] at h3
    exact_mod_cast h3
  have h3 : ∀ l, ‖R.proj l x y‖ ≤
      (∑ z, ‖R.proj l x z‖ ^ 2 + ∑ z, ‖R.proj l y z‖ ^ 2) / 2 := fun l ↦ by
    have h4 := congrFun (congrFun (R.mul_self l) x) y
    rw [Matrix.mul_apply] at h4
    rw [← h4, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    have h5 := congrFun (congrFun (R.isHermitian l) z) y
    rw [conjTranspose_apply] at h5
    rw [← h5, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖R.proj l x z‖ - ‖R.proj l y z‖)]
  calc _ ≤ ∑ l, (∑ z, ‖R.proj l x z‖ ^ 2 + ∑ z, ‖R.proj l y z‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun l _ ↦ h3 l
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, h2, h2]
        norm_num

/-- **The heat kernel tends to the uniform distribution**, with the gap as the rate. -/
theorem abs_weight_sub_le (h : IsGappedKernel (fun g ↦ (c g : ℂ)) γ) (hs : 0 ≤ s) (g : G) :
    |weight c s g - (Fintype.card G : ℝ)⁻¹| ≤ Real.exp (-(s * γ)) := by
  obtain ⟨L, _, _, ⟨R⟩⟩ := h.exists_siteResolution
  have h1 := weight_eq_sum R s g 1
  rw [inv_one, mul_one, ← Finset.add_sum_erase _ _ (mem_univ R.zero), R.proj_zero, R.energy_zero,
    mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
  have h2 : ((weight c s g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) =
      ∑ l ∈ univ.erase R.zero, (Real.exp (-(s * R.energy l)) : ℂ) * R.proj l g 1 := by
    push_cast
    rw [h1, add_sub_cancel_left]
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ l ∈ univ.erase R.zero, Real.exp (-(s * γ)) * ‖R.proj l g 1‖ := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (R.le_energy l (ne_of_mem_erase hl)) hs
    _ ≤ Real.exp (-(s * γ)) * ∑ l, ‖R.proj l g 1‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (sum_norm_proj_le R g 1)

/-- **The loop kernel tends to one**, with the gap as the rate. -/
theorem abs_loop_sub_one_le (h : IsGappedKernel (fun g ↦ (c g : ℂ)) γ) (hs : 0 ≤ s) (x y : G) :
    |loop c s x y - 1| ≤ Fintype.card G * Real.exp (-(s * γ)) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : loop c s x y - 1 =
      ∑ u, (weight c s (x * u * y⁻¹ * u⁻¹) - (Fintype.card G : ℝ)⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hG]
    rfl
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _u : G, Real.exp (-(s * γ)) :=
        Finset.sum_le_sum fun u _ ↦ abs_weight_sub_le h hs _
    _ = _ := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]

end Decay

/-! ### The uniform probability -/

section Measure

variable [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Group G] [DecidableEq G] in
/-- The mean over a finite group. -/
theorem integral_uniform (f : G → ℝ) :
    ∫ g, f g ∂(ProbabilityTheory.uniformOn (Set.univ : Set G)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g, f g := by
  rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton, smul_eq_mul]
  simp

include hc in
/-- **The loop kernel is a positive kernel with a square root.** -/
theorem isLinkKernel_loop (h : ∀ g, g ≠ 1 → c g ≤ 0) (hs : 0 ≤ s) :
    IsLinkKernel (ProbabilityTheory.uniformOn (Set.univ : Set G)) (loop c s) (loop c (s / 2)) where
  measurable := .of_discrete
  bounded := ⟨Fintype.card G, fun x u ↦ by
    rw [abs_of_nonneg (loop_nonneg h (by positivity) _ _)]
    exact loop_le hc h (by positivity) _ _⟩
  factor x y := by
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [integral_uniform]
    simp only [loop_symm hc y]
    rw [sum_loop_mul_loop hc, add_halves, inv_mul_cancel_left₀ hG]
  nonneg := loop_nonneg h hs
  integral_eq_one x := by
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [integral_uniform, sum_loop hc, inv_mul_cancel₀ hG]

end Measure

end ClassHeat

end LGT

end
