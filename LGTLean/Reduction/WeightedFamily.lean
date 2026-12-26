/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.FreeStep
import LGTLean.Reduction.DiagonalPenalty
import LGTLean.Reduction.PatternGap

/-!
# Local operators conjugated with an exponential weight

Let `F` be a bounded real function of the configurations. The conjugation `A ↦ e^F A e^{-F}`
(`LGT.expConj`) multiplies the matrix element between `x` and `y` by `e^{F x - F y}`. Let `V_X` be
operators on sets `X` of sites that vanish on the configurations without energy inside `X`, with
bounds relative to the energy in `X`. If `|F x - F y| ≤ ε |X|` for two configurations with energy
inside `X` that agree outside `X`, then the conjugation costs the factor `e^{ε |X|}`
(`LGT.PatternGap.norm_inner_expConj_le`), and the conjugate of `∑_X V_X` is bounded relative to the
energy `H₀` with the weight `e^{ε |X|}` in the sum over the sets
(`LGT.PatternGap.norm_inner_expConj_sum_le`). So
`(H₀ + J)^{-1/2} e^F (∑_X V_X + W) e^{-F} (H₀ + J)^{-1/2}` has a small norm
(`LGT.PatternGap.norm_relative_expConj_le`), as the equation for the graph of a band
(`LGT.exists_invariant_graph`) requires.

An example of a function `F` is `ε` times the least size of a connected set that contains a given
site and all sites with energy.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### Conjugation with an exponential weight -/

section Conj

variable {X : Type*} {F : X → ℝ} {M : ℝ}

/-- Multiplication by `e^F` for a bounded function `F`. -/
def weightOp (F : X → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ Real.exp (F x)) (Real.exp M) fun x ↦ by
    rw [Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hF x))

@[simp]
theorem weightOp_apply (hF : ∀ x, |F x| ≤ M) (ψ : ℓ²(X, ℂ)) (x : X) :
    weightOp F M hF ψ x = (Real.exp (F x) : ℂ) * ψ x := rfl

theorem norm_weightOp_le (hF : ∀ x, |F x| ≤ M) : ‖weightOp F M hF‖ ≤ Real.exp M :=
  norm_mulOp_le _ _ _ (Real.exp_pos _).le

theorem mulOp_ketL2 {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) (y : X) :
    mulOp G C hG (ketL2 y) = (G y : ℂ) • ketL2 y := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  change (G x : ℂ) * ketL2 y x = (G y : ℂ) * ketL2 y x
  rw [ketL2_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

theorem weightOp_mul_neg (hF : ∀ x, |F x| ≤ M) (hF' : ∀ x, |-F x| ≤ M) :
    weightOp F M hF * weightOp (fun x ↦ -F x) M hF' = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change (Real.exp (F x) : ℂ) * ((Real.exp (-F x) : ℂ) * ψ x) = ψ x
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

theorem weightOp_neg_mul (hF : ∀ x, |F x| ≤ M) (hF' : ∀ x, |-F x| ≤ M) :
    weightOp (fun x ↦ -F x) M hF' * weightOp F M hF = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change (Real.exp (-F x) : ℂ) * ((Real.exp (F x) : ℂ) * ψ x) = ψ x
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

theorem abs_neg_le (hF : ∀ x, |F x| ≤ M) (x : X) : |-F x| ≤ M := by
  rw [abs_neg]
  exact hF x

/-- **The conjugation** `A ↦ e^F A e^{-F}` with a bounded function `F`, an endomorphism of the
algebra of the operators. -/
def expConj (F : X → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M) :
    (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) →+* (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) where
  toFun A := weightOp F M hF * A * weightOp (fun x ↦ -F x) M (abs_neg_le hF)
  map_one' := by rw [mul_one, weightOp_mul_neg]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc (weightOp (fun x ↦ -F x) M _) (weightOp F M hF), weightOp_neg_mul, one_mul]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' A B := by rw [mul_add, add_mul]

theorem expConj_eq (hF : ∀ x, |F x| ≤ M) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    expConj F M hF A = weightOp F M hF * A * weightOp (fun x ↦ -F x) M (abs_neg_le hF) := rfl

theorem continuous_expConj (hF : ∀ x, |F x| ≤ M) : Continuous (expConj F M hF) := by
  change Continuous fun A ↦ weightOp F M hF * A * weightOp (fun x ↦ -F x) M (abs_neg_le hF)
  fun_prop

/-- **The matrix elements of a conjugate.** -/
theorem expConj_ketL2_apply (hF : ∀ x, |F x| ≤ M) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (x y : X) :
    expConj F M hF A (ketL2 y) x = (Real.exp (F x - F y) : ℂ) * A (ketL2 y) x := by
  have h1 : weightOp (fun x ↦ -F x) M (abs_neg_le hF) (ketL2 y) =
      (Real.exp (-F y) : ℂ) • ketL2 y := mulOp_ketL2 _ y
  change (Real.exp (F x) : ℂ) * A (weightOp (fun x ↦ -F x) M (abs_neg_le hF) (ketL2 y)) x = _
  rw [h1, map_smul]
  change (Real.exp (F x) : ℂ) * ((Real.exp (-F y) : ℂ) * A (ketL2 y) x) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg]

/-- The conjugation with the weight one. -/
theorem expConj_zero (hM : ∀ _ : X, |(0 : ℝ)| ≤ M) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    expConj (fun _ ↦ 0) M hM A = A :=
  ext_ketL2_apply fun x y ↦ by
    rw [expConj_ketL2_apply, sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The multiplications by functions are fixed. -/
theorem expConj_mulOp (hF : ∀ x, |F x| ≤ M) {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) :
    expConj F M hF (mulOp G C hG) = mulOp G C hG := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [expConj_ketL2_apply, mulOp_apply, ketL2_apply]
  split_ifs with h
  · rw [h, sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]
  · rw [mul_zero, mul_zero]

theorem norm_expConj_le (hF : ∀ x, |F x| ≤ M) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖expConj F M hF A‖ ≤ Real.exp (2 * M) * ‖A‖ := by
  rw [expConj_eq]
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_weightOp_le hF) (norm_nonneg _))) (norm_weightOp_le _)
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  rw [two_mul, Real.exp_add]
  ring

end Conj

namespace PatternGap

/-! ### One local operator -/

section Single

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X : Finset 𝔼} {V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J v : ℝ}

/-- **The matrix elements of an operator that vanishes on the patterns are bounded by the
energy.** -/
theorem norm_inner_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hV : IsSelfAdjoint V)
    (hv : HasEnergyColumn h I J X V v) (hVP : V * patternCut h I X = 0)
    {φ ψ : ConfigL2 𝔼 κ}
    (hφ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2)
    (hψ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) :
    ‖⟪φ, V ψ⟫_ℂ‖ ≤ v * ((∑' x, labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2 +
      ∑' x, labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) / 2) := by
  classical
  let g : (B → ℝ) → ℝ := fun l ↦ if l = 0 then 0 else v * max (labelEnergy l) J
  have hcol : HasColumn (energyLabel h I X) 1 V g := fun l F ↦ by
    by_cases hl : l = 0
    · refine le_of_eq (Eq.trans (Finset.sum_eq_zero fun k _ ↦ ?_) (ite_eq_left hl).symm)
      rw [hl, mul_assoc]
      change _ * ‖labelCut _ k * (V * patternCut h I X)‖ = 0
      rw [hVP, mul_zero, norm_zero, mul_zero]
    · exact (hv l F).trans_eq (ite_eq_right hl).symm
  have hg : ∀ x, g (energyLabel h I X x) = v * labelEnergy (energyLabel h I X x) := fun x ↦ by
    rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h0 | h0
    · rw [h0, labelEnergy_zero, mul_zero]
      exact ite_eq_left rfl
    · by_cases h1 : energyLabel h I X x = 0
      · rw [h1, labelEnergy_zero, mul_zero]
        exact ite_eq_left rfl
      · exact (ite_eq_right h1).trans (by rw [max_eq_left h0])
  have h1 := hcol.norm_inner_le hV (φ := φ) (ψ := ψ)
    (by simpa only [hg, mul_assoc] using hφ.mul_left v)
    (by simpa only [hg, mul_assoc] using hψ.mul_left v)
  simp only [hg, mul_assoc, tsum_mul_left] at h1
  exact h1.trans_eq (by ring)

omit [Fintype B] in
/-- An operator that vanishes on the patterns has no matrix elements to configurations without
energy inside `X`. -/
theorem apply_ketL2_eq_zero_of_pattern (hVP : V * patternCut h I X = 0) {y : 𝔼 → κ}
    (hy : energyLabel h I X y = 0) : V (ketL2 y) = 0 := by
  have h1 := DFunLike.congr_fun hVP (ketL2 y)
  have h2 : patternCut h I X (ketL2 y) = ketL2 y := by
    classical
    refine lp.ext (funext fun x ↦ ?_)
    rw [patternCut, labelCut_apply, ketL2_apply]
    by_cases hx : x = y
    · rw [ite_eq_left (hx ▸ hy)]
    · rw [ite_eq_right hx, ite_self]
  change V (patternCut h I X (ketL2 y)) = 0 at h1
  rwa [h2] at h1

variable {F : (𝔼 → κ) → ℝ} {M t : ℝ}

/-- **A local operator conjugated with `e^F`.** Let `V` be self-adjoint, without matrix elements
between configurations that differ outside `X`, vanish on the configurations without energy inside
`X`, and have the bound `v` relative to the energy inside `X`. Let `|F x - F y| ≤ t` for all
configurations `x`, `y` with energy inside `X` that agree outside `X`. Then
`|⟨φ, e^F V e^{-F} ψ⟩| ≤ e^t v (⟨φ, E_X φ⟩ + ⟨ψ, E_X ψ⟩) / 2`. -/
theorem norm_inner_expConj_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hV : IsSelfAdjoint V)
    (hv : HasEnergyColumn h I J X V v) (hv0 : 0 ≤ v) (hVP : V * patternCut h I X = 0)
    (hloc : ∀ x y, (∃ e ∉ X, x e ≠ y e) → V (ketL2 y) x = 0) (hF : ∀ x, |F x| ≤ M)
    (ht : ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 → energyLabel h I X y ≠ 0 →
      |F x - F y| ≤ t)
    {φ ψ : ConfigL2 𝔼 κ}
    (hφ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2)
    (hψ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) :
    ‖⟪φ, expConj F M hF V ψ⟫_ℂ‖ ≤ Real.exp t * v *
      ((∑' x, labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2 +
        ∑' x, labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) / 2) := by
  classical
  -- the least value for a given configuration outside `X`
  let T : (𝔼 → κ) → Set ℝ := fun x ↦
    F '' {y | (∀ e ∉ X, y e = x e) ∧ energyLabel h I X y ≠ 0}
  let G : (𝔼 → κ) → ℝ := fun x ↦ sInf (T x)
  have hbdd : ∀ x, BddBelow (T x) := fun x ↦ ⟨-M, by
    rintro _ ⟨y, _, rfl⟩
    exact (abs_le.1 (hF y)).1⟩
  have hmem : ∀ x, energyLabel h I X x ≠ 0 → F x ∈ T x := fun x hx ↦
    ⟨x, ⟨fun _ _ ↦ rfl, hx⟩, rfl⟩
  have hG1 : ∀ x, energyLabel h I X x ≠ 0 → G x ≤ F x := fun x hx ↦
    csInf_le (hbdd x) (hmem x hx)
  have hG2 : ∀ x, energyLabel h I X x ≠ 0 → F x - t ≤ G x := fun x hx ↦ by
    refine le_csInf ⟨_, hmem x hx⟩ ?_
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    linarith [(abs_le.1 (ht x y (fun e he ↦ (hy e he).symm) hx hy0)).2]
  have hGc : ∀ x y, (∀ e ∉ X, x e = y e) → G x = G y := fun x y hxy ↦ by
    have h1 : T x = T y := by
      refine congrArg (F '' ·) (Set.ext fun z ↦ and_congr_left fun _ ↦ ?_)
      exact forall₂_congr fun e he ↦ by rw [hxy e he]
    exact congrArg sInf h1
  let u : (𝔼 → κ) → ℝ := fun x ↦
    if energyLabel h I X x = 0 then 0 else Real.exp (F x - G x - t / 2)
  let w : (𝔼 → κ) → ℝ := fun x ↦
    if energyLabel h I X x = 0 then 0 else Real.exp (t / 2 - (F x - G x))
  have hu : ∀ x, |u x| ≤ Real.exp (t / 2) := fun x ↦ by
    by_cases hx : energyLabel h I X x = 0
    · simp only [u, ite_eq_left hx, abs_zero]
      exact (Real.exp_pos _).le
    · simp only [u, ite_eq_right hx, Real.abs_exp]
      exact Real.exp_le_exp.2 (by linarith [hG2 x hx])
  have hw : ∀ x, |w x| ≤ Real.exp (t / 2) := fun x ↦ by
    by_cases hx : energyLabel h I X x = 0
    · simp only [w, ite_eq_left hx, abs_zero]
      exact (Real.exp_pos _).le
    · simp only [w, ite_eq_right hx, Real.abs_exp]
      exact Real.exp_le_exp.2 (by linarith [hG1 x hx])
  have h1 : expConj F M hF V = mulOp u _ hu * V * mulOp w _ hw := by
    refine ext_ketL2_apply fun x y ↦ ?_
    rw [expConj_ketL2_apply]
    change _ = (u x : ℂ) * V (mulOp w _ hw (ketL2 y)) x
    rw [mulOp_ketL2, map_smul]
    change _ = (u x : ℂ) * ((w y : ℂ) * V (ketL2 y) x)
    by_cases h0 : V (ketL2 y) x = 0
    · rw [h0, mul_zero, mul_zero, mul_zero]
    have hy : energyLabel h I X y ≠ 0 := fun hy ↦ h0 (by
      rw [apply_ketL2_eq_zero_of_pattern hVP hy]; rfl)
    have hx : energyLabel h I X x ≠ 0 := fun hx ↦ h0 (by
      have h2 := star_ketL2_apply V x y
      rw [hV.star_eq, apply_ketL2_eq_zero_of_pattern hVP hx] at h2
      rw [h2]
      exact star_zero ℂ)
    have hxy : ∀ e ∉ X, x e = y e := by
      by_contra! hne
      exact h0 (hloc x y hne)
    simp only [u, w, ite_eq_right hx, ite_eq_right hy]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, hGc x y hxy]
    congr 4
    ring
  have h2 : ⟪φ, expConj F M hF V ψ⟫_ℂ = ⟪mulOp u _ hu φ, V (mulOp w _ hw ψ)⟫_ℂ := by
    rw [h1]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_mulOp u _ hu)) φ (V (mulOp w _ hw ψ))).symm
  -- the energy of the products
  have hE : ∀ {G : (𝔼 → κ) → ℝ} (hG : ∀ x, |G x| ≤ Real.exp (t / 2)) {χ : ConfigL2 𝔼 κ},
      (Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2) →
      (Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖mulOp G _ hG χ x‖ ^ 2) ∧
      ∑' x, labelEnergy (energyLabel h I X x) * ‖mulOp G _ hG χ x‖ ^ 2 ≤
        Real.exp t * ∑' x, labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 := by
    intro G hG χ hχ
    have h3 : ∀ x, labelEnergy (energyLabel h I X x) * ‖mulOp G _ hG χ x‖ ^ 2 ≤
        Real.exp t * (labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2) := fun x ↦ by
      rw [mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
      refine (pow_le_pow_left₀ (abs_nonneg _) (hG x) 2).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h4 := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
      h3 (hχ.mul_left _)
    exact ⟨h4, (h4.tsum_le_tsum h3 (hχ.mul_left _)).trans_eq tsum_mul_left⟩
  obtain ⟨h5, h6⟩ := hE hu hφ
  obtain ⟨h7, h8⟩ := hE hw hψ
  rw [h2]
  refine (norm_inner_le hh hV hv hVP h5 h7).trans ?_
  calc _ ≤ v * ((Real.exp t * ∑' x, labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2 +
        Real.exp t * ∑' x, labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hv0
    _ = _ := by ring

end Single

/-! ### The sum over the sets -/

section Sum

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J c ε A M : ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {F : (𝔼 → κ) → ℝ}

/-- **The weighted sum of the local operators relative to the energy.** The operators `V_X` are
self-adjoint, vanish on the configurations without energy inside `X`, have no matrix elements
between configurations that differ outside `X`, and `∑_{X ∋ e} e^{c |X|} v_X ≤ A` for their bounds
`v_X`. For all `X` with `V_X ≠ 0`, let `|F x - F y| ≤ ε |X|`, `ε ≤ c`, for the configurations with
energy inside `X` that agree outside `X`. Then
`|⟨φ, e^F (∑_X V_X) e^{-F} ψ⟩| ≤ A (⟨φ, H₀ φ⟩ + ⟨ψ, H₀ ψ⟩) / 2`. -/
theorem norm_inner_expConj_sum_le (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) (hVP : ∀ X, V X * patternCut h I X = 0)
    (hloc : ∀ X x y, (∃ e ∉ X, x e ≠ y e) → V X (ketL2 y) x = 0)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hε : ε ≤ c)
    (hv : HasWeight c v A) (hF : ∀ x, |F x| ≤ M)
    (hFX : ∀ X, V X ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |F x - F y| ≤ ε * X.card)
    {φ ψ : ConfigL2 𝔼 κ} (hφ : Summable fun x ↦ (∑ b, h b x) * ‖φ x‖ ^ 2)
    (hψ : Summable fun x ↦ (∑ b, h b x) * ‖ψ x‖ ^ 2) :
    ‖⟪φ, expConj F M hF (∑ X, V X) ψ⟫_ℂ‖ ≤ A * ((∑' x, (∑ b, h b x) * ‖φ x‖ ^ 2 +
      ∑' x, (∑ b, h b x) * ‖ψ x‖ ^ 2) / 2) := by
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  let v' : Finset 𝔼 → ℝ := fun X ↦ Real.exp (ε * X.card) * v X
  have hv'0 : ∀ X, 0 ≤ v' X := fun X ↦ mul_nonneg (Real.exp_pos _).le (hV.nonneg X)
  have hv' : HasWeight (c - ε) v' A := fun e ↦ by
    refine (Finset.sum_le_sum fun X _ ↦ le_of_eq ?_).trans (hv e)
    change _ * (_ * _) = _
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [map_sum, _root_.sum_apply, inner_sum]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ X, ‖⟪φ, expConj F M hF (V X) ψ⟫_ℂ‖ ≤ v' X *
      ((∑' x, labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2 +
        ∑' x, labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) / 2) := fun X ↦ by
    by_cases h0 : V X = 0
    · rw [h0, map_zero]
      change ‖⟪φ, 0⟫_ℂ‖ ≤ _
      rw [inner_zero_right, norm_zero]
      refine mul_nonneg (hv'0 X) (div_nonneg (add_nonneg ?_ ?_) zero_le_two) <;>
      exact tsum_nonneg fun x ↦ mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _)
    · exact norm_inner_expConj_le hh (hVs X) (hV.column X) (hV.nonneg X) (hVP X) (hloc X) hF
        (hFX X h0) (summable_labelEnergy hpos hφ X) (summable_labelEnergy hpos hψ X)
  refine (Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_
  have h2 := sum_mul_labelEnergy_le hpos hI (sub_nonneg.2 hε) hv'0 hv' hφ
  have h3 := sum_mul_labelEnergy_le hpos hI (sub_nonneg.2 hε) hv'0 hv' hψ
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (add_le_add h2 h3)
    zero_le_two).trans (le_of_eq (by ring)))
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun X _ ↦ by ring

/-- The operator `(H₀ + J)^{-1/2}`, for a function `H₀ ≥ 0` of the configurations. -/
def rootOp {X : Type*} (d : X → ℝ) (J : ℝ) (hJ : 0 < J) (hd : ∀ x, 0 ≤ d x) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ (√(d x + J))⁻¹) (√J)⁻¹ fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.2 hJ) (Real.sqrt_le_sqrt (by linarith [hd x]))

theorem rootOp_apply {X : Type*} {d : X → ℝ} (hJ : 0 < J) (hd : ∀ x, 0 ≤ d x) (ψ : ℓ²(X, ℂ))
    (x : X) : rootOp d J hJ hd ψ x = ((√(d x + J))⁻¹ : ℝ) * ψ x := rfl

theorem norm_rootOp_le {X : Type*} {d : X → ℝ} (hJ : 0 < J) (hd : ∀ x, 0 ≤ d x) :
    ‖rootOp d J hJ hd‖ ≤ (√J)⁻¹ :=
  norm_mulOp_le _ _ _ (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- `(H₀ + J)^{-1/2} ψ` has a finite energy, at most `‖ψ‖²`. -/
theorem energy_rootOp_le {X : Type*} {d : X → ℝ} (hJ : 0 < J) (hd : ∀ x, 0 ≤ d x)
    (ψ : ℓ²(X, ℂ)) : (Summable fun x ↦ d x * ‖rootOp d J hJ hd ψ x‖ ^ 2) ∧
      ∑' x, d x * ‖rootOp d J hJ hd ψ x‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have h1 : ∀ x, d x * ‖rootOp d J hJ hd ψ x‖ ^ 2 ≤ ‖ψ x‖ ^ 2 := fun x ↦ by
    have h2 : 0 < d x + J := by linarith [hd x]
    rw [rootOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt h2.le, ← mul_assoc]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [← div_eq_mul_inv, div_le_one h2]
    linarith
  have h3 := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hd x) (sq_nonneg _)) h1
    (summable_norm_sq ψ)
  exact ⟨h3, (h3.tsum_le_tsum h1 (summable_norm_sq ψ)).trans_eq (tsum_norm_sq ψ)⟩

/-- An operator with `|⟨φ, T ψ⟩| ≤ C (‖φ‖² + ‖ψ‖²) / 2` has a norm at most `C`. -/
theorem norm_le_of_norm_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ φ ψ, ‖⟪φ, T ψ⟫_ℂ‖ ≤ C * ((‖φ‖ ^ 2 + ‖ψ‖ ^ 2) / 2)) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun ψ ↦ ?_
  rcases (norm_nonneg (T ψ)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  rcases (norm_nonneg ψ).eq_or_lt with h1 | h1
  · rw [norm_eq_zero.1 h1.symm, map_zero, norm_zero, mul_zero]
  have h2 := hT (((‖ψ‖ / ‖T ψ‖ : ℝ) : ℂ) • T ψ) ψ
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, div_mul_cancel₀ _ h0.ne'] at h2
  have h3 : ‖ψ‖ / ‖T ψ‖ * ‖T ψ‖ ^ 2 = ‖ψ‖ * ‖T ψ‖ := by field_simp
  rw [h3] at h2
  nlinarith

/-- **The weighted interaction relative to the energy**, in the setting of
`LGT.PatternGap.norm_inner_expConj_sum_le`: for a bounded operator `W`, and `|F| ≤ M`,
`‖(H₀ + J)^{-1/2} e^F (∑_X V_X + W) e^{-F} (H₀ + J)^{-1/2}‖ ≤ A + e^{2M} ‖W‖ / J`. -/
theorem norm_relative_expConj_le (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) (hVP : ∀ X, V X * patternCut h I X = 0)
    (hloc : ∀ X x y, (∃ e ∉ X, x e ≠ y e) → V X (ketL2 y) x = 0)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hε : ε ≤ c)
    (hv : HasWeight c v A) (hA : 0 ≤ A) (hF : ∀ x, |F x| ≤ M)
    (hFX : ∀ X, V X ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |F x - F y| ≤ ε * X.card)
    (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (hd : ∀ x, 0 ≤ ∑ b, h b x) :
    ‖expConj F M hF (rootOp (fun x ↦ ∑ b, h b x) J hJ hd * (∑ X, V X + W) *
      rootOp (fun x ↦ ∑ b, h b x) J hJ hd)‖ ≤ A + Real.exp (2 * M) * ‖W‖ / J := by
  set R := rootOp (fun x ↦ ∑ b, h b x) J hJ hd with hR
  have hRs : IsSelfAdjoint R := isSelfAdjoint_mulOp _ _ _
  have hRF : expConj F M hF R = R := expConj_mulOp hF _
  rw [map_mul, map_mul, hRF, map_add, mul_add, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_le_of_norm_inner_le hA fun φ ψ ↦ ?_
    have h1 : ⟪φ, (R * expConj F M hF (∑ X, V X) * R) ψ⟫_ℂ =
        ⟪R φ, expConj F M hF (∑ X, V X) (R ψ)⟫_ℂ :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hRs) φ _).symm
    obtain ⟨h2, h3⟩ := energy_rootOp_le hJ hd φ
    obtain ⟨h4, h5⟩ := energy_rootOp_le hJ hd ψ
    rw [h1]
    refine (norm_inner_expConj_sum_le hV hVs hVP hloc hh hJ hI hε hv hF hFX h2 h4).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  · have h1 : ‖R‖ ≤ (√J)⁻¹ := norm_rootOp_le hJ hd
    have h2 := norm_expConj_le hF W
    have h3 : 0 ≤ (√J)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) h3)) h1 (norm_nonneg _) (by positivity)).trans
        (le_of_eq ?_))
    have h4 : (√J)⁻¹ * (√J)⁻¹ = J⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hJ.le]
    calc _ = (√J)⁻¹ * (√J)⁻¹ * (Real.exp (2 * M) * ‖W‖) := by ring
      _ = _ := by rw [h4]; ring

end Sum

end PatternGap

end LGT

end
