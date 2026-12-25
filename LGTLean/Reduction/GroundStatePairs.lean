/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateExistence
import LGTLean.Reduction.GroundStateSector

/-!
# A spectral gap from the energies of pairs of trial states

Let `H = d + T` on `ℓ²(X)` with a real function `d` that tends to infinity and a bounded
self-adjoint operator `T` that preserves the functions supported in `S`, and let `E₀` be the least
energy of the functions of finite support in `S`. Let `κ > 0` and suppose that among the
combinations of any two functions of finite support in `S` there is one, with coefficients that are
not both zero, whose energy is at least `(E₀ + κ) ‖·‖²`. Then the ground state in `S` is unique and
has a gap of at least `κ` (`LGT.FluxTail.exists_groundState_of_pairs`): there is a normalized `ψ`
supported in `S` with `H ψ = E₀ ψ`, every function of finite support in `S` orthogonal to `ψ` has
energy at least `(E₀ + κ) ‖·‖²`, and every square-summable solution of `H u = E₀ u` supported in `S`
is a multiple of `ψ`.

The condition on pairs is the lower bound `E₀ + κ` of the second min-max value of `H`, in terms of
the functions of finite support alone.

*The proof.* The ground state exists since `d` tends to infinity
(`LGT.FluxTail.exists_apply_eq_groundEnergy`). If `w₁` and `w₂` are in the domain of `H`, both of
energy less than `(E₀ + κ) ‖·‖²`, and `⟨w₁, (H - E₀ - κ) w₂⟩ = 0`, then `H - E₀ - κ` is negative
definite on the span of their restrictions to a large finite set, against the condition on pairs
(`LGT.FluxTail.le_re_inner_of_pairs`). This is applied to `ψ` and a function orthogonal to it.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.exists_groundState_of_pairs` — **a unique ground state with a gap**.
-/

open scoped ENNReal ComplexConjugate lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

open Filter Topology

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The energy of a vector `w` in the domain of `H = d + T` is `Re ⟨w, H w⟩`. -/
theorem energy_eq_re_inner {w h : ℓ²(X, ℂ)} (hw : ∀ x, h x = d x * w x + T w x) :
    energy d T w = (⟪w, h⟫_ℂ).re := by
  have h1 : ⟪w, h - T w⟫_ℂ = ((∑' x, d x * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, hw, add_sub_cancel_right, RCLike.inner_apply, mul_assoc,
      Complex.mul_conj']
    push_cast
    rfl
  rw [inner_sub_right, sub_eq_iff_eq_add] at h1
  rw [h1, Complex.add_re, Complex.ofReal_re, energy]

/-- `H = d + T` is symmetric on its domain. -/
theorem inner_eq_conj_inner (hT : IsSelfAdjoint T) {w₁ h₁ w₂ h₂ : ℓ²(X, ℂ)}
    (hw₁ : ∀ x, h₁ x = d x * w₁ x + T w₁ x) (hw₂ : ∀ x, h₂ x = d x * w₂ x + T w₂ x) :
    ⟪w₂, h₁⟫_ℂ = conj ⟪w₁, h₂⟫_ℂ := by
  have h1 : ⟪w₂, h₁ - T w₁⟫_ℂ = ⟪h₂ - T w₂, w₁⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, hw₁, hw₂, add_sub_cancel_right,
      add_sub_cancel_right, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h2 : ⟪w₂, T w₁⟫_ℂ = ⟪T w₂, w₁⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
  rw [inner_sub_right, inner_sub_left, h2] at h1
  rw [inner_conj_symm]
  exact sub_left_inj.1 h1

/-- The energy of a combination of two vectors in the domain, relative to `c`. -/
theorem energy_add_smul (hT : IsSelfAdjoint T) {w₁ h₁ w₂ h₂ : ℓ²(X, ℂ)}
    (hw₁ : ∀ x, h₁ x = d x * w₁ x + T w₁ x) (hw₂ : ∀ x, h₂ x = d x * w₂ x + T w₂ x) (c : ℝ)
    (a b : ℂ) :
    energy d T (a • w₁ + b • w₂) - c * ‖a • w₁ + b • w₂‖ ^ 2 =
      ‖a‖ ^ 2 * ((⟪w₁, h₁⟫_ℂ).re - c * ‖w₁‖ ^ 2) + ‖b‖ ^ 2 * ((⟪w₂, h₂⟫_ℂ).re - c * ‖w₂‖ ^ 2) +
        2 * (conj a * b * (⟪w₁, h₂⟫_ℂ - c * ⟪w₁, w₂⟫_ℂ)).re := by
  have h1 := energy_eq_re_inner (d := d) (T := T) (w := a • w₁ + b • w₂) (h := a • h₁ + b • h₂)
    fun x ↦ by
      have h2 : ∀ u v : ℓ²(X, ℂ), (a • u + b • v) x = a * u x + b * v x := fun u v ↦ rfl
      rw [map_add, map_smul, map_smul, h2, h2, h2, hw₁, hw₂]
      ring
  have h3 : ∀ u : ℓ²(X, ℂ), ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := fun u ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    norm_num [← Complex.ofReal_pow]
  have h4 : ⟪w₂, w₁⟫_ℂ = conj ⟪w₁, w₂⟫_ℂ := (inner_conj_symm _ _).symm
  rw [h1, h3, h3, h3]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_eq_conj_inner hT hw₁ hw₂, h4]
  have h5 : (⟪w₁, w₁⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w₁
  have h6 : (⟪w₂, w₂⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w₂
  have h7 : (⟪w₁, h₁⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.1 (inner_eq_conj_inner hT hw₁ hw₁).symm
  have h8 : (⟪w₂, h₂⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.1 (inner_eq_conj_inner hT hw₂ hw₂).symm
  have h9 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [h9, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, h5, h6,
    h7, h8]
  ring

/-- **Two vectors of small energy.** Suppose that among the combinations of any two functions of
finite support in `S` there is one, with coefficients not both zero, of energy at least `c ‖·‖²`.
Let `w₁`, `w₂` be vectors in the domain of `H`, supported in `S`, with `⟨w₁, (H - c) w₂⟩ = 0`. If
the energy of `w₁` is less than `c ‖w₁‖²`, that of `w₂` is at least `c ‖w₂‖²`. -/
theorem le_re_inner_of_pairs (hT : IsSelfAdjoint T) {S : Set X} {c : ℝ}
    (hpair : ∀ y₁ ∈ trialStates S, ∀ y₂ ∈ trialStates S, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      c * ‖a • y₁ + b • y₂‖ ^ 2 ≤ energy d T (a • y₁ + b • y₂)) {w₁ h₁ w₂ h₂ : ℓ²(X, ℂ)}
    (hw₁ : ∀ x, h₁ x = d x * w₁ x + T w₁ x) (hw₂ : ∀ x, h₂ x = d x * w₂ x + T w₂ x)
    (hS₁ : ∀ x ∉ S, w₁ x = 0) (hS₂ : ∀ x ∉ S, w₂ x = 0) (h0 : ⟪w₁, h₂⟫_ℂ = c * ⟪w₁, w₂⟫_ℂ)
    (h1 : (⟪w₁, h₁⟫_ℂ).re < c * ‖w₁‖ ^ 2) : c * ‖w₂‖ ^ 2 ≤ (⟪w₂, h₂⟫_ℂ).re := by
  by_contra h2
  rw [not_le] at h2
  -- restrictions to finite sets
  set H : ℓ²(X, ℂ) → ℓ²(X, ℂ) → Finset X → ℓ²(X, ℂ) := fun w h F ↦
    cut (F : Set X) (h - T w) + T (cut (F : Set X) w) with hH
  have hHw : ∀ {w h : ℓ²(X, ℂ)}, (∀ x, h x = d x * w x + T w x) → ∀ (F : Finset X) x,
      H w h F x = d x * cut (F : Set X) w x + T (cut (F : Set X) w) x := fun {w h} hw F x ↦ by
    rw [hH]
    change cut (F : Set X) (h - T w) x + T (cut (F : Set X) w) x = _
    congr 1
    by_cases hx : x ∈ (F : Set X)
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, lp.coeFn_sub, Pi.sub_apply, hw,
        add_sub_cancel_right]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx, mul_zero]
  have hHlim : ∀ w h : ℓ²(X, ℂ), Tendsto (H w h) atTop (𝓝 h) := fun w h ↦ by
    have h3 := (tendsto_cut (h - T w)).add ((T.continuous.tendsto _).comp (tendsto_cut w))
    rwa [sub_add_cancel] at h3
  have htrial : ∀ {w : ℓ²(X, ℂ)}, (∀ x ∉ S, w x = 0) → ∀ F : Finset X,
      cut (F : Set X) w ∈ trialStates S := fun {w} hw F ↦
    ⟨finite_support_cut F w, fun x hx ↦ by
      by_contra h3
      refine hx ?_
      by_cases h4 : x ∈ (F : Set X)
      · rw [cut_apply_of_mem h4, hw x h3]
      · exact cut_apply_of_notMem h4 w⟩
  -- the three coefficients of the form
  set P : Finset X → ℝ := fun F ↦
    (⟪cut (F : Set X) w₁, H w₁ h₁ F⟫_ℂ).re - c * ‖cut (F : Set X) w₁‖ ^ 2 with hP
  set Q : Finset X → ℝ := fun F ↦
    (⟪cut (F : Set X) w₂, H w₂ h₂ F⟫_ℂ).re - c * ‖cut (F : Set X) w₂‖ ^ 2 with hQ
  set R : Finset X → ℂ := fun F ↦
    ⟪cut (F : Set X) w₁, H w₂ h₂ F⟫_ℂ - c * ⟪cut (F : Set X) w₁, cut (F : Set X) w₂⟫_ℂ with hR
  have hform : ∀ w h : ℓ²(X, ℂ), Tendsto (fun F : Finset X ↦
      (⟪cut (F : Set X) w, H w h F⟫_ℂ).re - c * ‖cut (F : Set X) w‖ ^ 2) atTop
        (𝓝 ((⟪w, h⟫_ℂ).re - c * ‖w‖ ^ 2)) := fun w h ↦
    ((Complex.continuous_re.tendsto _).comp ((tendsto_cut w).inner (hHlim w h))).sub
      (((tendsto_cut w).norm.pow 2).const_mul c)
  have hPlim : Tendsto P atTop (𝓝 ((⟪w₁, h₁⟫_ℂ).re - c * ‖w₁‖ ^ 2)) := hform w₁ h₁
  have hQlim : Tendsto Q atTop (𝓝 ((⟪w₂, h₂⟫_ℂ).re - c * ‖w₂‖ ^ 2)) := hform w₂ h₂
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h3 := ((tendsto_cut w₁).inner (𝕜 := ℂ) (hHlim w₂ h₂)).sub
      (((tendsto_cut w₁).inner (𝕜 := ℂ) (tendsto_cut w₂)).const_mul (c : ℂ))
    rwa [h0, sub_self] at h3
  have hdisc : Tendsto (fun F ↦ P F * Q F - ‖R F‖ ^ 2) atTop
      (𝓝 (((⟪w₁, h₁⟫_ℂ).re - c * ‖w₁‖ ^ 2) * ((⟪w₂, h₂⟫_ℂ).re - c * ‖w₂‖ ^ 2) - ‖(0 : ℂ)‖ ^ 2)) :=
    (hPlim.mul hQlim).sub (hRlim.norm.pow 2)
  have hpos : 0 < ((⟪w₁, h₁⟫_ℂ).re - c * ‖w₁‖ ^ 2) * ((⟪w₂, h₂⟫_ℂ).re - c * ‖w₂‖ ^ 2) -
      ‖(0 : ℂ)‖ ^ 2 := by
    rw [norm_zero, zero_pow two_ne_zero, sub_zero]
    exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 h2)
  obtain ⟨F, hF1, hF2⟩ :=
    ((hPlim.eventually_lt_const (sub_neg.2 h1)).and (hdisc.eventually_const_lt hpos)).exists
  obtain ⟨a, b, hab, h3⟩ := hpair _ (htrial hS₁ F) _ (htrial hS₂ F)
  have h4 := energy_add_smul hT (hHw hw₁ F) (hHw hw₂ F) c a b
  have h5 : (conj a * b * R F).re ≤ ‖a‖ * ‖b‖ * ‖R F‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have h6 : 0 ≤ ‖a‖ ^ 2 * P F + ‖b‖ ^ 2 * Q F + 2 * (‖a‖ * ‖b‖ * ‖R F‖) := by
    have h7 : 0 ≤ ‖a‖ ^ 2 * P F + ‖b‖ ^ 2 * Q F + 2 * (conj a * b * R F).re := by
      rw [← h4]
      exact sub_nonneg.2 h3
    linarith
  have h7 : (P F * ‖a‖ + ‖R F‖ * ‖b‖) ^ 2 + (P F * Q F - ‖R F‖ ^ 2) * ‖b‖ ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (neg_nonneg.2 hF1.le) h6]
  have hb : ‖b‖ = 0 := by
    by_contra h8
    have h9 : 0 < ‖b‖ ^ 2 := by positivity
    nlinarith [mul_pos hF2 h9, sq_nonneg (P F * ‖a‖ + ‖R F‖ * ‖b‖)]
  rw [hb, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h7
  have ha : P F * ‖a‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _))
  rcases hab with h8 | h8
  · exact h8 (norm_eq_zero.1 ((mul_eq_zero.1 ha).resolve_left hF1.ne))
  · exact h8 (norm_eq_zero.1 hb)

/-- **A unique ground state with a gap.** Let `H = d + T` with a real function `d` that tends to
infinity and a bounded self-adjoint operator `T` that preserves the functions supported in `S`, and
let `E₀` be the least energy of the functions of finite support in `S`. If among the combinations of
any two such functions there is one, with coefficients not both zero, of energy at least
`(E₀ + κ) ‖·‖²`, `κ > 0`, then there is a normalized `ψ` supported in `S` with `H ψ = E₀ ψ`, the
energy of the functions of finite support in `S` orthogonal to `ψ` is at least `(E₀ + κ) ‖·‖²`, and
every square-summable solution of `H u = E₀ u` supported in `S` is a multiple of `ψ`. -/
theorem exists_groundState_of_pairs (hd : Tendsto d cofinite atTop) (hT : IsSelfAdjoint T)
    {S : Set X} (hS : S.Nonempty)
    (hTS : ∀ y : ℓ²(X, ℂ), (∀ x ∉ S, y x = 0) → ∀ x ∉ S, T y x = 0) {κ : ℝ} (hκ : 0 < κ)
    (hpair : ∀ y₁ ∈ trialStates S, ∀ y₂ ∈ trialStates S, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      (groundEnergy d T S + κ) * ‖a • y₁ + b • y₂‖ ^ 2 ≤ energy d T (a • y₁ + b • y₂)) :
    ∃ ψ : ℓ²(X, ℂ), ‖ψ‖ = 1 ∧ (∀ x ∉ S, ψ x = 0) ∧
      (∀ x, d x * ψ x + T ψ x = groundEnergy d T S * ψ x) ∧
      (∀ y ∈ trialStates S, ⟪ψ, y⟫_ℂ = 0 →
        (groundEnergy d T S + κ) * ‖y‖ ^ 2 ≤ energy d T y) ∧
      ∀ u : ℓ²(X, ℂ), (∀ x ∉ S, u x = 0) →
        (∀ x, d x * u x + T u x = groundEnergy d T S * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd hT hS hTS
  set E₀ := groundEnergy d T S with hE₀
  have hE : ∀ {u : ℓ²(X, ℂ)}, (∀ x, d x * u x + T u x = E₀ * u x) →
      ∀ x, ((E₀ : ℂ) • u) x = d x * u x + T u x := fun hu x ↦ (hu x).symm
  have hself : ∀ u : ℓ²(X, ℂ), (⟪u, (E₀ : ℂ) • u⟫_ℂ).re = E₀ * ‖u‖ ^ 2 := fun u ↦ by
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_num [← Complex.ofReal_pow]
  have hψ : (⟪ψ, (E₀ : ℂ) • ψ⟫_ℂ).re < (E₀ + κ) * ‖ψ‖ ^ 2 := by
    rw [hself, h1]
    linarith
  -- a vector of the domain orthogonal to the ground state
  have key : ∀ {w h : ℓ²(X, ℂ)}, (∀ x, h x = d x * w x + T w x) → (∀ x ∉ S, w x = 0) →
      ⟪ψ, w⟫_ℂ = 0 → (E₀ + κ) * ‖w‖ ^ 2 ≤ (⟪w, h⟫_ℂ).re := fun {w h} hw hwS h0 ↦ by
    refine le_re_inner_of_pairs hT hpair (hE h3) hw h2 hwS ?_ hψ
    have h4 := inner_eq_conj_inner hT hw (hE h3)
    rw [h4, inner_smul_right, h0, mul_zero, ← inner_conj_symm, h0]
    simp
  refine ⟨ψ, h1, h2, h3, fun y hy h0 ↦ ?_, fun u huS hu ↦ ?_⟩
  · -- a function of finite support is in the domain
    have hmem : Memℓp (fun x ↦ (d x : ℂ) * y x) 2 :=
      memℓp_two_iff.2 (summable_of_hasFiniteSupport (hy.1.subset fun x hx hx' ↦
        hx (by simp [hx'])))
    have hw : ∀ x, ((⟨_, hmem⟩ : ℓ²(X, ℂ)) + T y) x = d x * y x + T y x := fun x ↦ rfl
    rw [energy_eq_re_inner hw]
    exact key hw (fun x hx ↦ by_contra fun h4 ↦ hx (hy.2 h4)) h0
  · set v : ℓ²(X, ℂ) := u - ⟪ψ, u⟫_ℂ • ψ with hv
    have hvx : ∀ x, v x = u x - ⟪ψ, u⟫_ℂ * ψ x := fun x ↦ rfl
    have hvE : ∀ x, d x * v x + T v x = E₀ * v x := fun x ↦ by
      have h4 : T v x = T u x - ⟪ψ, u⟫_ℂ * T ψ x := by
        rw [hv, map_sub, map_smul]
        rfl
      rw [h4, hvx]
      linear_combination hu x - ⟪ψ, u⟫_ℂ * h3 x
    have h4 := key (hE hvE) (fun x hx ↦ by rw [hvx, huS x hx, h2 x hx]; simp) (by
      rw [hv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
      simp)
    rw [hself] at h4
    refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm ?_ (sq_nonneg _))))
    rw [← hv]
    nlinarith

end FluxTail

end LGT
