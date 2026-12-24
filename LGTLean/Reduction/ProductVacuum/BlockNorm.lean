/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ConfigAlgebra
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Norms that are additive over the sets of excited sites

Let `P_I f` be the part of a function `f` of the configuration on the configurations whose set of
excited sites is exactly `I`. For an exponent `p ≥ 1` the *block norm* is

`‖f‖ = Σ_I ‖P_I f‖_p`,

the `ℓ¹` norm over the finite sets `I` of sites of the `ℓ^p` norms of the blocks. For `p = 1` it is
the `ℓ¹` norm `Σ_x |f x|`, for which the norm of a matrix is its largest column sum. For `p = 2`
the blocks have the norm of the Hilbert space, and the norm of a matrix supported on `k` sites is
at most `2^{k/2}` times its operator norm (`LGTLean/Reduction/ProductVacuum/OperatorNorm.lean`),
whatever the number of states of a site.

Every block norm has the properties on which the perturbation theory of a product vacuum rests:
it is monotone in `|f|`, a sum of weights that depend on the excited sites only can be exchanged
with it, and it is a Banach algebra norm for the multiplication by creation operators,
`‖a†(T) f‖ ≤ ‖T‖ ‖f‖`, because the excitations of `T` and of `f` are at different sites. The
operators have the norm of the operators on this normed space.

This file mentions no gauge theory; it belongs in QICLean. It is stated here for the
perturbation of product vacua (`LGTLean/Reduction/ProductVacuum/Gap.lean`).

## Main definitions

* `LGT.ProductVacuum.weigh` — multiplication by a function of the set of excited sites.
* `LGT.ProductVacuum.blockNorm` — the norm `Σ_I ‖P_I f‖_p`.
* `LGT.ProductVacuum.blockOpNorm` — the norm of an operator for it.

## Main results

* `LGT.ProductVacuum.sum_blockNorm_weigh` — the norm is additive in the weights.
* `LGT.ProductVacuum.blockOpNorm_creation_le` — `‖a†(T)‖ ≤ ‖T‖`.
* `LGT.ProductVacuum.blockOpNorm_conjExp_le`, `LGT.ProductVacuum.blockOpNorm_conjExp_sub_le` —
  conjugation by exponentials.
* `LGT.ProductVacuum.blockNorm_one_eq` — the case `p = 1`.
-/

open ManyBody
open scoped ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### The `ℓ^p` norm of functions on a finite set -/

section Lp

variable {Ω : Type*} [Fintype Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `ℓ^p` norm of a function that is dominated by a product of two functions of two variables,
taken at pairs that determine the point, is at most the product of the norms. -/
theorem norm_toLp_le_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {g : Ω → ℂ} {a : Ω₁ → ℂ}
    {b : Ω₂ → ℂ} (φ : Ω → Ω₁ × Ω₂) (hφ : Set.InjOn φ {z | g z ≠ 0})
    (h : ∀ z, ‖g z‖ ≤ ‖a (φ z).1‖ * ‖b (φ z).2‖) :
    ‖WithLp.toLp p g‖ ≤ ‖WithLp.toLp p a‖ * ‖WithLp.toLp p b‖ := by
  classical
  by_cases hp : p = ⊤
  · subst hp
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun z ↦ (h z).trans ?_) (by positivity)
    exact mul_le_mul (PiLp.norm_apply_le (WithLp.toLp ⊤ a) _)
      (PiLp.norm_apply_le (WithLp.toLp ⊤ b) _) (norm_nonneg _) (norm_nonneg _)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    calc ∑ z, ‖g z‖ ^ p.toReal = ∑ z with g z ≠ 0, ‖g z‖ ^ p.toReal := by
          refine (Finset.sum_filter_of_ne (p := fun z ↦ g z ≠ 0) fun z _ hz h0 ↦ hz ?_).symm
          rw [h0, norm_zero, Real.zero_rpow hp0.ne']
      _ ≤ ∑ z with g z ≠ 0, ‖a (φ z).1‖ ^ p.toReal * ‖b (φ z).2‖ ^ p.toReal := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (h z) hp0.le
      _ = ∑ w ∈ (Finset.univ.filter fun z ↦ g z ≠ 0).image φ,
            ‖a w.1‖ ^ p.toReal * ‖b w.2‖ ^ p.toReal :=
          (Finset.sum_image (f := fun w : Ω₁ × Ω₂ ↦ ‖a w.1‖ ^ p.toReal * ‖b w.2‖ ^ p.toReal)
            (by simpa using hφ)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ by positivity

/-- The `ℓ^p` norm is monotone in the absolute values. -/
theorem norm_toLp_mono {f g : Ω → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    ‖WithLp.toLp p f‖ ≤ ‖WithLp.toLp p g‖ := by
  have h1 := norm_toLp_le_mul (p := p) (g := f) (a := g) (b := fun _ : Unit ↦ 1)
    (fun z ↦ (z, ())) (fun _ _ _ _ h ↦ congrArg Prod.fst h) fun z ↦ by simpa using h z
  refine h1.trans (mul_le_of_le_one_right (norm_nonneg _) (le_of_eq ?_))
  have h2 := PiLp.norm_single (p := p) (β := fun _ : Unit ↦ ℂ) () 1
  rw [norm_one] at h2
  rw [← h2]
  congr 1

end Lp

/-! ### Block norms -/

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (o : Config X)

omit [DecidableEq E] [∀ e, Fintype (X e)] in
/-- Multiplication by a function of the set of excited sites. -/
def weigh (w : Finset E → ℝ) (f : Config X → ℂ) (x : Config X) : ℂ :=
  (w (excited o x) : ℂ) * f x

/-- The part of `f` with excited set `I`, in the `ℓ^p` norm, for all `I`. -/
def blocks : (Config X → ℂ) →ₗ[ℂ]
    PiLp 1 fun _ : Finset E ↦ PiLp p fun _ : Config X ↦ ℂ where
  toFun f := WithLp.toLp 1 fun I ↦ WithLp.toLp p fun x ↦ if excited o x = I then f x else 0
  map_add' f g := by
    ext I x
    simp only [Pi.add_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    ext I x
    simp

/-- **The block norm** `Σ_I ‖P_I f‖_p` of a function of the configuration, `P_I f` its part on the
configurations with excited set `I`. -/
def blockNorm (f : Config X → ℂ) : ℝ :=
  ‖blocks p o f‖

theorem blockNorm_eq_sum (f : Config X → ℂ) :
    blockNorm p o f =
      ∑ I, ‖WithLp.toLp p fun x ↦ if excited o x = I then f x else 0‖ :=
  PiLp.norm_eq_of_L1 _

theorem blockNorm_nonneg (f : Config X → ℂ) : 0 ≤ blockNorm p o f :=
  norm_nonneg _

@[simp]
theorem blockNorm_zero : blockNorm p o 0 = 0 := by
  rw [blockNorm, map_zero, norm_zero]

theorem blockNorm_add_le (f g : Config X → ℂ) :
    blockNorm p o (f + g) ≤ blockNorm p o f + blockNorm p o g := by
  rw [blockNorm, map_add]
  exact norm_add_le _ _

theorem blockNorm_sum_le {κ : Type*} (s : Finset κ) (f : κ → Config X → ℂ) :
    blockNorm p o (∑ j ∈ s, f j) ≤ ∑ j ∈ s, blockNorm p o (f j) := by
  rw [blockNorm, map_sum]
  exact norm_sum_le _ _

theorem blockNorm_smul (c : ℂ) (f : Config X → ℂ) :
    blockNorm p o (c • f) = ‖c‖ * blockNorm p o f := by
  rw [blockNorm, map_smul, norm_smul, blockNorm]

theorem blockNorm_mono {f g : Config X → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    blockNorm p o f ≤ blockNorm p o g := by
  rw [blockNorm_eq_sum, blockNorm_eq_sum]
  refine Finset.sum_le_sum fun I _ ↦ norm_toLp_mono fun x ↦ ?_
  split_ifs
  · exact h x
  · exact le_rfl

theorem continuous_blockNorm : Continuous (blockNorm p o) :=
  (LinearMap.continuous_of_finiteDimensional (blocks p o)).norm

/-- A function with a single excited set has its `ℓ^p` norm. -/
theorem blockNorm_eq_norm {f : Config X → ℂ} {I : Finset E}
    (h : ∀ x, f x ≠ 0 → excited o x = I) : blockNorm p o f = ‖WithLp.toLp p f‖ := by
  rw [blockNorm_eq_sum, Finset.sum_eq_single I]
  · congr 2
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · rw [ite_eq_left (h x hx)]
  · intro J _ hJ
    rw [norm_eq_zero]
    ext x
    by_cases hx : f x = 0
    · simp [hx]
    · change (if excited o x = J then f x else 0) = 0
      rw [ite_eq_right fun h' ↦ hJ (h'.symm.trans (h x hx))]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem norm_apply_le_blockNorm (f : Config X → ℂ) (x : Config X) : ‖f x‖ ≤ blockNorm p o f := by
  have h1 := PiLp.norm_apply_le (blocks p o f) (excited o x)
  have h2 := PiLp.norm_apply_le (blocks p o f (excited o x)) x
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  simp [blocks]

theorem blockNorm_vacuum : blockNorm p o (WithLp.ofLp (ket o)) = 1 := by
  rw [blockNorm_eq_norm p o (I := excited o o) fun x hx ↦ by
    by_contra h
    exact hx (by rw [ket_apply, ite_eq_right fun h' ↦ h (by rw [h'])])]
  exact (PiLp.norm_single (p := p) (β := fun _ : Config X ↦ ℂ) o 1).trans norm_one

theorem blockNorm_weigh {w : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (f : Config X → ℂ) :
    blockNorm p o (weigh o w f) =
      ∑ I, w I * ‖WithLp.toLp p fun x ↦ if excited o x = I then f x else 0‖ := by
  rw [blockNorm_eq_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have h : (WithLp.toLp p fun x ↦ if excited o x = I then weigh o w f x else 0) =
      (w I : ℂ) • WithLp.toLp p fun x ↦ if excited o x = I then f x else 0 := by
    ext x
    change (if excited o x = I then weigh o w f x else 0) =
      (w I : ℂ) * if excited o x = I then f x else 0
    split_ifs with hx
    · rw [weigh, hx]
    · rw [mul_zero]
  rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw I)]

/-- **The block norm is additive in weights** that depend on the excited sites. -/
theorem sum_blockNorm_weigh {κ : Type*} (s : Finset κ) {w : κ → Finset E → ℝ}
    (hw : ∀ j I, 0 ≤ w j I) (f : Config X → ℂ) :
    ∑ j ∈ s, blockNorm p o (weigh o (w j) f) =
      blockNorm p o (weigh o (fun I ↦ ∑ j ∈ s, w j I) f) := by
  rw [blockNorm_weigh p o fun I ↦ Finset.sum_nonneg fun j _ ↦ hw j I]
  simp only [fun j ↦ blockNorm_weigh p o (hw j), Finset.sum_mul]
  exact Finset.sum_comm

theorem blockNorm_weigh_add {w w' : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (hw' : ∀ I, 0 ≤ w' I)
    (f : Config X → ℂ) :
    blockNorm p o (weigh o w f) + blockNorm p o (weigh o w' f) =
      blockNorm p o (weigh o (fun I ↦ w I + w' I) f) := by
  rw [blockNorm_weigh p o hw, blockNorm_weigh p o hw',
    blockNorm_weigh p o fun I ↦ add_nonneg (hw I) (hw' I), ← Finset.sum_add_distrib]
  simp only [add_mul]

theorem blockNorm_weigh_mul {w : Finset E → ℝ} {c : ℝ} (hc : 0 ≤ c) (f : Config X → ℂ) :
    blockNorm p o (weigh o (fun I ↦ c * w I) f) = c * blockNorm p o (weigh o w f) := by
  have h : weigh o (fun I ↦ c * w I) f = (c : ℂ) • weigh o w f := by
    funext x
    simp [weigh, mul_assoc]
  rw [h, blockNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

theorem blockNorm_weigh_mono {w w' : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (h : ∀ I, w I ≤ w' I)
    (f : Config X → ℂ) : blockNorm p o (weigh o w f) ≤ blockNorm p o (weigh o w' f) := by
  rw [blockNorm_weigh p o hw, blockNorm_weigh p o fun I ↦ (hw I).trans (h I)]
  gcongr with I
  exact h I

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem weigh_add (w : Finset E → ℝ) (f g : Config X → ℂ) :
    weigh o w (f + g) = weigh o w f + weigh o w g := by
  funext x
  simp [weigh, mul_add]

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem weigh_smul (w : Finset E → ℝ) (c : ℂ) (f : Config X → ℂ) :
    weigh o w (c • f) = c • weigh o w f := by
  funext x
  simp [weigh, mul_left_comm]

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem weigh_weigh (w w' : Finset E → ℝ) (f : Config X → ℂ) :
    weigh o w (weigh o w' f) = weigh o (fun I ↦ w I * w' I) f := by
  funext x
  simp [weigh, mul_assoc]

/-- **The block norm for `p = 1`** is the `ℓ¹` norm. -/
theorem blockNorm_one_eq (f : Config X → ℂ) : blockNorm 1 o f = ∑ x, ‖f x‖ := by
  rw [blockNorm_eq_sum]
  simp only [PiLp.norm_eq_of_L1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (excited o x)]
  · simp
  · intro I _ hI
    simp [Ne.symm hI]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-! ### Operators in a block norm -/

-- The norm of the target needs the finite type.
set_option linter.unusedFintypeInType false in
theorem blocks_injective : Function.Injective (blocks p o) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  funext x
  have h := norm_apply_le_blockNorm p o f x
  rwa [blockNorm, hf, norm_zero, norm_le_zero_iff] at h

/-- The functions of the configuration as a subspace of the space of families of blocks. -/
def blockEquiv : L1 (Config X) ≃L[ℂ] LinearMap.range (blocks p o) :=
  ((WithLp.linearEquiv 1 ℂ (Config X → ℂ)).trans
    (LinearEquiv.ofInjective (blocks p o) (blocks_injective p o))).toContinuousLinearEquiv

theorem norm_blockEquiv (f : L1 (Config X)) : ‖blockEquiv p o f‖ = blockNorm p o (WithLp.ofLp f) :=
  rfl

/-- **The norm of an operator** on the functions of the configuration with the block norm. -/
def blockOpNorm (A : L1 (Config X) →L[ℂ] L1 (Config X)) : ℝ :=
  ‖(blockEquiv p o).conjContinuousAlgEquiv A‖

theorem blockOpNorm_nonneg (A : L1 (Config X) →L[ℂ] L1 (Config X)) : 0 ≤ blockOpNorm p o A :=
  norm_nonneg _

theorem blockNorm_apply_le (A : L1 (Config X) →L[ℂ] L1 (Config X)) (f : L1 (Config X)) :
    blockNorm p o (WithLp.ofLp (A f)) ≤ blockOpNorm p o A * blockNorm p o (WithLp.ofLp f) := by
  have h := ((blockEquiv p o).conjContinuousAlgEquiv A).le_opNorm (blockEquiv p o f)
  rwa [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, norm_blockEquiv, norm_blockEquiv] at h

theorem blockNorm_apply_vacuum_le (A : L1 (Config X) →L[ℂ] L1 (Config X)) :
    blockNorm p o (WithLp.ofLp (A (ket o))) ≤ blockOpNorm p o A := by
  simpa [blockNorm_vacuum] using blockNorm_apply_le p o A (ket o)

theorem blockOpNorm_le {A : L1 (Config X) →L[ℂ] L1 (Config X)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : L1 (Config X),
      blockNorm p o (WithLp.ofLp (A f)) ≤ C * blockNorm p o (WithLp.ofLp f)) :
    blockOpNorm p o A ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  have h1 := h ((blockEquiv p o).symm f)
  rwa [← norm_blockEquiv, ← norm_blockEquiv, ContinuousLinearEquiv.apply_symm_apply] at h1

theorem blockOpNorm_mul_le (A B : L1 (Config X) →L[ℂ] L1 (Config X)) :
    blockOpNorm p o (A * B) ≤ blockOpNorm p o A * blockOpNorm p o B := by
  rw [blockOpNorm, map_mul]
  exact norm_mul_le _ _

theorem blockOpNorm_sub_le (A B : L1 (Config X) →L[ℂ] L1 (Config X)) :
    blockOpNorm p o (A - B) ≤ blockOpNorm p o A + blockOpNorm p o B := by
  rw [blockOpNorm, map_sub]
  exact norm_sub_le _ _

theorem conjContinuousAlgEquiv_conjExp (a V : L1 (Config X) →L[ℂ] L1 (Config X)) :
    (blockEquiv p o).conjContinuousAlgEquiv (conjExp a V) =
      conjExp ((blockEquiv p o).conjContinuousAlgEquiv a)
        ((blockEquiv p o).conjContinuousAlgEquiv V) := by
  let : NormedAlgebra ℚ (L1 (Config X) →L[ℂ] L1 (Config X)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (LinearMap.range (blocks p o) →L[ℂ] LinearMap.range (blocks p o)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have h : ∀ b, (blockEquiv p o).conjContinuousAlgEquiv (NormedSpace.exp b) =
      NormedSpace.exp ((blockEquiv p o).conjContinuousAlgEquiv b) :=
    NormedSpace.map_exp _ (blockEquiv p o).conjContinuousAlgEquiv.continuous
  rw [conjExp, conjExp, map_mul, map_mul, h, h, map_neg]

/-- `‖e^{-a} V e^a‖ ≤ ‖V‖ e^{2 ‖a‖}`. -/
theorem blockOpNorm_conjExp_le (a V : L1 (Config X) →L[ℂ] L1 (Config X)) :
    blockOpNorm p o (conjExp a V) ≤ blockOpNorm p o V * Real.exp (2 * blockOpNorm p o a) := by
  rw [blockOpNorm, conjContinuousAlgEquiv_conjExp]
  exact norm_conjExp_le ContinuousLinearMap.norm_id_le _ _

/-- The change of a conjugation, `LGT.ProductVacuum.norm_conj_exp_sub_le` in a block norm. -/
theorem blockOpNorm_conjExp_sub_le {a b : L1 (Config X) →L[ℂ] L1 (Config X)} (hab : Commute a b)
    (V : L1 (Config X) →L[ℂ] L1 (Config X)) :
    blockOpNorm p o (conjExp (a + b) V - conjExp b V) ≤ 2 * blockOpNorm p o a * blockOpNorm p o V *
      Real.exp (2 * (blockOpNorm p o a + blockOpNorm p o b)) := by
  rw [blockOpNorm, map_sub, conjContinuousAlgEquiv_conjExp, conjContinuousAlgEquiv_conjExp,
    map_add]
  exact norm_conj_exp_sub_le ContinuousLinearMap.norm_id_le
    (hab.map (blockEquiv p o).conjContinuousAlgEquiv) _

/-! ### Creation operators in a block norm -/

variable {o} (σ : ExchangeFactor o)

theorem creation_apply (T : Config X → ℂ) (f : L1 (Config X)) (z : Config X) :
    creation σ T f z =
      ∑ x, ∑ y, if Apart o x y ∧ join o x y = z then T x * f y * σ.factor x y else 0 := by
  rw [apply_eq_sum]
  simp only [creation_ket, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [create_ket]
  by_cases h : Apart o x y
  · rw [ite_eq_left h, PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases hz : join o x y = z
    · rw [ite_eq_left hz.symm, ite_eq_left ⟨h, hz⟩]
      ring
    · rw [ite_eq_right (Ne.symm hz), ite_eq_right fun h' ↦ hz h'.2, mul_zero, mul_zero, mul_zero]
  · simp [h]

/-- The product of two functions with one excited set each. -/
private theorem blockNorm_creation_le_of_block {T : Config X → ℂ} {f : L1 (Config X)}
    {I J : Finset E} (hT : ∀ x, T x ≠ 0 → excited o x = I) (hf : ∀ y, f y ≠ 0 → excited o y = J) :
    blockNorm p o (WithLp.ofLp (creation σ T f)) ≤
      ‖WithLp.toLp p T‖ * ‖WithLp.toLp p (WithLp.ofLp f)‖ := by
  set r : Finset E → Config X → Config X := fun I z e ↦ if e ∈ I then z e else o e with hr
  have key : ∀ x y z : Config X, T x ≠ 0 → f y ≠ 0 → Apart o x y → join o x y = z →
      x = r I z ∧ y = r J z := by
    rintro x y z hx hy hxy rfl
    have h1 : ∀ e, e ∈ I ↔ x e ≠ o e := fun e ↦ by rw [← hT x hx, mem_excited]
    have h2 : ∀ e, e ∈ J ↔ y e ≠ o e := fun e ↦ by rw [← hf y hy, mem_excited]
    constructor <;> funext e <;> have h3 := h1 e <;> have h4 := h2 e <;> have h5 := hxy e <;>
      grind [join]
  have hval : ∀ z, creation σ T f z =
      if Apart o (r I z) (r J z) ∧ join o (r I z) (r J z) = z then
        T (r I z) * f (r J z) * σ.factor (r I z) (r J z) else 0 := by
    intro z
    rw [creation_apply, Finset.sum_eq_single (r I z)]
    · rw [Finset.sum_eq_single (r J z)]
      · intro y _ hy
        by_contra h
        have h' := (ite_ne_right_iff.mp h)
        have h'' := left_ne_zero_of_mul h'.2
        exact hy (key _ y z (left_ne_zero_of_mul h'') (right_ne_zero_of_mul h'') h'.1.1
          h'.1.2).2
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_contra h
      have h' := (ite_ne_right_iff.mp h)
      have h'' := left_ne_zero_of_mul h'.2
      exact hx (key x y z (left_ne_zero_of_mul h'') (right_ne_zero_of_mul h'') h'.1.1 h'.1.2).1
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hne : ∀ z, creation σ T f z ≠ 0 →
      (Apart o (r I z) (r J z) ∧ join o (r I z) (r J z) = z) ∧ T (r I z) ≠ 0 ∧ f (r J z) ≠ 0 := by
    intro z hz
    rw [hval, ite_ne_right_iff] at hz
    have hz' := left_ne_zero_of_mul hz.2
    exact ⟨hz.1, left_ne_zero_of_mul hz', right_ne_zero_of_mul hz'⟩
  rw [blockNorm_eq_norm p o (I := I ∪ J) fun z hz ↦ ?_]
  · refine norm_toLp_le_mul (fun z ↦ (r I z, r J z)) (fun z hz z' hz' h ↦ ?_) fun z ↦ ?_
    · rw [← (hne z hz).1.2, ← (hne z' hz').1.2]
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
    · rw [hval]
      split_ifs
      · rw [norm_mul, norm_mul, σ.norm_factor, mul_one]
      · rw [norm_zero]
        positivity
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hne z hz
    have h5 := hT _ h3
    have h6 := hf _ h4
    ext e
    rw [Finset.mem_union, ← h5, ← h6, mem_excited, mem_excited, mem_excited]
    have h7 := h1 e
    have h8 := congrFun h2 e
    rw [join] at h8
    grind

/-- **Block norms are norms of the algebra of excitations**: `‖a†(T) f‖ ≤ ‖T‖ ‖f‖`. -/
theorem blockNorm_creation_le (T : Config X → ℂ) (f : L1 (Config X)) :
    blockNorm p o (WithLp.ofLp (creation σ T f)) ≤
      blockNorm p o T * blockNorm p o (WithLp.ofLp f) := by
  set P : Finset E → (Config X → ℂ) → Config X → ℂ :=
    fun I g x ↦ if excited o x = I then g x else 0 with hP
  have hsum : ∀ g : Config X → ℂ, g = ∑ I, P I g := fun g ↦ by
    funext x
    simp [hP]
  have h1 : creation σ T f =
      ∑ I, ∑ J, creation σ (P I T) (WithLp.toLp 1 (P J (WithLp.ofLp f))) := by
    have h2 : creation σ T = ∑ I, creation σ (P I T) := by
      conv_lhs => rw [hsum T]
      simp only [creation, Finset.sum_apply, Finset.sum_smul]
      exact Finset.sum_comm
    have h3 : f = ∑ J, WithLp.toLp 1 (P J (WithLp.ofLp f)) := by
      rw [← WithLp.toLp_sum, ← hsum]
    conv_lhs => rw [h2, h3]
    simp only [sum_apply, map_sum]
    rw [Finset.sum_comm]
  rw [h1, blockNorm_eq_sum p o T, blockNorm_eq_sum p o (WithLp.ofLp f), Finset.sum_mul_sum]
  simp only [WithLp.ofLp_sum]
  refine (blockNorm_sum_le p o _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  refine (blockNorm_sum_le p o _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
  refine blockNorm_creation_le_of_block p σ (I := I) (J := J) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (ite_ne_right_iff.mp hx).1
  · exact (ite_ne_right_iff.mp hx).1

/-- The norm of a creation operator. -/
theorem blockOpNorm_creation_le (T : Config X → ℂ) :
    blockOpNorm p o (creation σ T) ≤ blockNorm p o T :=
  blockOpNorm_le p o (blockNorm_nonneg p o T) (blockNorm_creation_le p σ T)

end ProductVacuum

end LGT

end
