/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.DiagonalRep
import LGTLean.Realization.RepresentativeFunctionsFourier

/-!
# The irreducible representations of `U(1)` and their electric energy

The irreducible representations of `U(1)` are the characters `z ↦ z^m`, `m ∈ ℤ`
(`LGT.CircleIrreps.chargeFamily`): the functions `z^m` span a dense subspace of `L²(U(1))`, since
they span the representative functions of the representation `z`. The quadratic Casimir operator of
the representation `z`, with the normalization `tr(T_a T_b) = δ_{ab} / 2` of this library, has the
value `m² / 2` on the character `z^m`
(`LGT.CircleIrreps.casimir_mul_leftAverage_chargeFamily`), so the square `-(d/dθ)²` of the electric
field, `z = e^{iθ}`, has the value `m²`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, line 559, for the value `j²`,
without proof.
-/

open Matrix MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace CircleIrreps

open CompactGroup RepFunctions

/-- The representation `z ↦ z^m` of `U(1)` by `1 × 1` matrices. -/
abbrev zpowHom (m : ℤ) : Circle →* Matrix Unit Unit ℂ :=
  chargeRep fun _ ↦ m

theorem zpowHom_apply (m : ℤ) (z : Circle) (a b : Unit) : zpowHom m z a b = (z : ℂ) ^ m := by
  change diagonal (fun _ ↦ ((z ^ m : Circle) : ℂ)) a b = _
  rw [diagonal_apply_eq, Circle.coe_zpow]

theorem injective_zpowHom_one : Function.Injective (zpowHom 1) := fun z w h ↦ by
  have := congrFun (congrFun h ()) ()
  rw [zpowHom_apply, zpowHom_apply, zpow_one, zpow_one] at this
  exact Circle.ext this

theorem isIrreducible_zpowHom (m : ℤ) : (mulVecRepresentation (zpowHom m)).IsIrreducible :=
  isIrreducible_of_forall_commute _ (chargeRep_mem_unitaryGroup _)
    fun X _ ↦ ⟨X () (), Matrix.ext fun _ _ ↦ by simp⟩

/-- **The functions `z^m` span the representative functions of the representation `z`.** -/
theorem mem_span_zpow (f : Space (zpowHom 1)) :
    (f.val : Circle → ℂ) ∈
      Submodule.span ℂ (Set.range fun (m : ℤ) (z : Circle) ↦ (z : ℂ) ^ m) := by
  have h : ∀ m : ℤ, (fun z : Circle ↦ (z : ℂ) ^ m) ∈
      Submodule.span ℂ (Set.range fun (m : ℤ) (z : Circle) ↦ (z : ℂ) ^ m) :=
    fun m ↦ Submodule.subset_span ⟨m, rfl⟩
  induction f using induction with
  | coeff a b =>
    convert h 1 using 1
    exact funext fun z ↦ zpowHom_apply 1 z a b
  | coeffInv a b =>
    convert h (-1) using 1
    refine funext fun z ↦ (zpowHom_apply 1 z⁻¹ a b).trans ?_
    simp
  | algebraMap r =>
    convert Submodule.smul_mem _ r (h 0) using 1
    exact funext fun z ↦ by simp
  | add f f' hf hf' => exact add_mem hf hf'
  | mul f f' hf hf' =>
    have h1 := Submodule.mul_mem_mul hf hf'
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨m', rfl⟩, rfl⟩
    exact ⟨m + m', funext fun z ↦ zpow_add₀ (Circle.coe_ne_zero z) m m'⟩

/-- A function in `L²(U(1))` orthogonal to every `z^m` vanishes. -/
theorem orthogonal_span_zpowHom (μ : Measure Circle) [IsProbabilityMeasure μ] :
    (Submodule.span ℂ (Set.range fun x : Σ _ : ℤ, Unit × Unit ↦ ContinuousMap.toLp 2 μ ℂ
      (matrixCoeff (zpowHom x.1) (continuous_chargeRep fun _ ↦ x.1) x.2.1 x.2.2)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ψ hψ ↦ ?_
  have h1 : ∀ f : Space (zpowHom 1), inner ℂ
      (ContinuousMap.toLp 2 μ ℂ (toContinuousMap (continuous_chargeRep fun _ ↦ 1) f)) ψ = 0 :=
        fun f ↦ by
    refine (Submodule.mem_orthogonal _ ψ).1 hψ _ ?_
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (mem_span_zpow f)
    have h2 : toContinuousMap (continuous_chargeRep fun _ ↦ 1) f =
        c.sum fun m a ↦ a • matrixCoeff (zpowHom m) (continuous_chargeRep fun _ ↦ m) () () := by
      refine ContinuousMap.ext fun z ↦ ?_
      have h3 := congrFun hc z
      rw [Finsupp.sum, Finset.sum_apply] at h3
      rw [Finsupp.sum, _root_.sum_apply]
      refine h3.symm.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
      exact congrArg (c m * ·) (zpowHom_apply m z () ()).symm
    rw [h2, Finsupp.sum, map_sum]
    exact sum_mem fun m _ ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, (), ()⟩, rfl⟩)
  have h2 : DenseRange fun f : Space (zpowHom 1) ↦
      ContinuousMap.toLp 2 μ ℂ (toContinuousMap (continuous_chargeRep fun _ ↦ 1) f) :=
    (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top).comp
      (denseRange_toContinuousMap (continuous_chargeRep fun _ ↦ 1) (chargeRep_mem_unitaryGroup _)
        injective_zpowHom_one) (ContinuousMap.toLp 2 μ ℂ).continuous
  exact h2.eq_zero_of_inner_right ℂ fun f ↦ h1 f

/-- **The irreducible representations of `U(1)` are the characters `z ↦ z^m`, `m ∈ ℤ`.** -/
def chargeFamily : IrrepFamily Circle fun _ : ℤ ↦ Unit where
  rep := zpowHom
  continuous_rep m := continuous_chargeRep _
  unitary m := chargeRep_mem_unitaryGroup _
  irreducible := isIrreducible_zpowHom
  inequivalent m m' hm := isEmpty_equiv_of_forall_intertwine _ _ fun X hX ↦ by
    by_contra hne
    have hne : X () () ≠ 0 := fun h ↦ hne (Matrix.ext fun _ _ ↦ h)
    have h1 : ∀ z : Circle, (z : ℂ) ^ (m' - m) = 1 := fun z ↦ by
      have h2 := congrFun (congrFun (hX z) ()) ()
      simp only [Matrix.mul_apply, Fintype.sum_unique, zpowHom_apply, mul_comm (X _ _)] at h2
      rw [zpow_sub₀ (Circle.coe_ne_zero z), mul_right_cancel₀ hne h2,
        div_self (zpow_ne_zero _ (Circle.coe_ne_zero z))]
    -- at `z = e^{iπ/k}` this gives `-1 = 1`
    have h3 : ((m' - m : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hm))
    have h4 := h1 (Circle.exp (Real.pi / ((m' - m : ℤ) : ℝ)))
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul, Complex.ofReal_div, Complex.ofReal_intCast,
      show ((m' - m : ℤ) : ℂ) * ((Real.pi : ℂ) / ((m' - m : ℤ) : ℂ) * Complex.I) =
        Real.pi * Complex.I by field_simp, Complex.exp_pi_mul_I] at h4
    norm_num at h4
  complete _ σ hσ _ hirr := exists_equiv_of_orthogonal_eq_bot haarCircle zpowHom
    (fun _ ↦ continuous_chargeRep _) (fun _ ↦ chargeRep_mem_unitaryGroup _) isIrreducible_zpowHom
      (orthogonal_span_zpowHom _) σ hσ hirr

@[simp]
theorem chargeFamily_rep (m : ℤ) : chargeFamily.rep m = zpowHom m :=
  rfl

/-! ### The electric energy -/

/-- The complexified Lie algebra of `U(1)` consists of all `1 × 1` matrices. -/
theorem mem_lieAlgebra_zpowHom (X : Matrix Unit Unit ℂ) : X ∈ lieAlgebra (zpowHom 1) := by
  have h : IsOneParameter (zpowHom 1) 1 Circle.exp := ⟨Circle.exp_zero, fun t ↦ by
    rw [smul_one_eq_diagonal, exp_diagonal]
    ext a b
    simp [zpowHom_apply, ← Complex.exp_eq_exp_ℂ]⟩
  have h1 : X = X () () • 1 := Matrix.ext fun _ _ ↦ by simp
  rw [h1]
  exact (lieAlgebra (zpowHom 1)).smul_mem _ h.mem_lieAlgebra

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra (zpowHom 1)}

/-- **The electric energy of the representation of charge `m` is `m² / 2`** in the normalization
`tr(T_a T_b) = δ_{ab} / 2`. -/
theorem casimir_mul_leftAverage_chargeFamily (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hT : IsColourBasis T) (m : ℤ) :
    casimir T * leftAverage μ (continuous_chargeRep fun _ : Unit ↦ 1) (isotypicCoeff chargeFamily m) =
      ((m ^ 2 / 2 : ℝ) : ℂ) •
        leftAverage μ (continuous_chargeRep fun _ : Unit ↦ 1) (isotypicCoeff chargeFamily m) := by
  have h0 : ∑ a, (T a).val () () ^ 2 = (1 / 2 : ℂ) := by
    have h := congrFun (congrFun (hT.sum_mul_self_of_top mem_lieAlgebra_zpowHom) ()) ()
    simpa [Matrix.sum_apply, Matrix.mul_apply, pow_two] using h
  obtain ⟨f, hf, hc⟩ : ∃ f : Space (zpowHom 1), (∀ z, f.val z = star (zpowHom m z () ())) ∧
      casimir T f = ((m ^ 2 / 2 : ℝ) : ℂ) • f := by
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · refine ⟨coeffInv _ () () ^ k, fun z ↦ ?_, ?_⟩
      · change (zpowHom 1 z⁻¹ () ()) ^ k = _
        rw [zpowHom_apply, zpowHom_apply, zpow_one, Circle.coe_inv_eq_conj, zpow_natCast,
          star_pow]
        rfl
      · rw [casimir_pow_of_eigen (c := fun a ↦ (T a).val () ()) (fun a ↦ ?_), h0]
        · push_cast; ring_nf
        · rw [leftGen_coeffInv]; simp
    · refine ⟨coeff _ () () ^ k, fun z ↦ ?_, ?_⟩
      · change (zpowHom 1 z () ()) ^ k = _
        have h : star (z : ℂ) = (z : ℂ)⁻¹ :=
          (Circle.coe_inv_eq_conj z).symm.trans (Circle.coe_inv z)
        rw [zpowHom_apply, zpowHom_apply, zpow_one, star_zpow₀, h, _root_.inv_zpow,
          _root_.zpow_neg, inv_inv, zpow_natCast]
      · rw [casimir_pow_of_eigen (c := fun a ↦ -(T a).val () ()) (fun a ↦ ?_)]
        · simp only [neg_sq, h0]; push_cast; ring_nf
        · rw [leftGen_coeff]; simp
  refine casimir_mul_leftAverage_of_apply μ _ chargeFamily (chargeRep_mem_unitaryGroup _)
    injective_zpowHom_one hT (fun h ↦ ?_)
      (leftAverage_isotypicCoeff_of_val_eq μ _ chargeFamily hf) hc
  have h1 := hf 1
  rw [h, map_one] at h1
  simp at h1

end CircleIrreps

end LGT

end
