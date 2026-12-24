/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.FluxShift

/-!
# Commutators of the electric and the magnetic energy bounded by the energy of the state

Notation of `LGTLean/Reduction/UniformTrotter/FluxShift.lean`: `A = (g²/2) Σ_e x_e²` and
`B = (1/(2g²)) Σ_p (2 - T_p - T_p†)` on `ℓ²(X)`, `X` a set of configurations with integer fluxes on
the links `E`. Let every link lie in at most `n` loops, let every loop have at most `q` links,
`N = |P|`. Then

* a state `ψ` with `‖(A + B) ψ‖ ≤ 𝓔 ‖ψ‖` has
  `‖A ψ‖² + ‖B ψ‖² + g² Σ_e ⟨x_e ψ, B x_e ψ⟩ ≤ (𝓔² + qN/2) ‖ψ‖²`
  (`LGT.UniformTrotter.IsFlux.energy_le`), so the energy bounds the terms separately;
* `‖[A, B] ψ‖² ≤ 2nq g² Σ_e ⟨x_e ψ, B x_e ψ⟩` up to `(qN/2) ‖ψ‖`
  (`LGT.UniformTrotter.norm_commutator_le`);
* the second differences of `A` along the translations, weighted by their coefficients, are bounded
  by `2nq ‖A ψ‖ + (3/4) g² q² N ‖ψ‖`, up to the factor `√2 ≤ 17/12`
  (`LGT.UniformTrotter.exists_secondDifference`).

The constants do not contain `1/g`: the large coefficient of `B` enters only through the energy of
the state.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

/-! ### Symmetry of the multiplication operators -/

section General

variable {X : Type*} {f : X → ℝ}

/-- `⟨f ψ, ψ'⟩ = ⟨ψ, f ψ'⟩`. -/
theorem IsMul.inner_eq {ψ φ ψ' φ' : ℓ²(X, ℂ)} (h : IsMul f ψ φ) (h' : IsMul f ψ' φ') :
    inner ℂ φ ψ' = inner ℂ ψ φ' := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [RCLike.inner_apply]
  rw [h x, h' x, map_mul, Complex.conj_ofReal]
  ring

/-- If `h` is bounded by a constant plus a multiple of `|f|`, the domain of `f` lies in the domain
of `h`. -/
theorem IsMul.exists_of_le {h : X → ℝ} {ψ φ : ℓ²(X, ℂ)} (H : IsMul f ψ φ) {C C' : ℝ}
    (hle : ∀ x, |h x| ≤ C + C' * |f x|) : ∃ η, IsMul h ψ η := by
  have hm : Memℓp (fun x ↦ (h x : ℂ) * ψ x) 2 := by
    rw [memℓp_two_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
      (((summable_norm_sq ψ).mul_left (2 * C ^ 2)).add
        ((summable_norm_sq φ).mul_left (2 * C' ^ 2)))
    rw [H x, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow]
    have h1 : |h x| ^ 2 ≤ 2 * C ^ 2 + 2 * C' ^ 2 * |f x| ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) (hle x) 2).trans
        (by nlinarith [sq_nonneg (C - C' * |f x|)])
    calc |h x| ^ 2 * ‖ψ x‖ ^ 2 ≤ (2 * C ^ 2 + 2 * C' ^ 2 * |f x| ^ 2) * ‖ψ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  exact ⟨⟨_, hm⟩, fun x ↦ rfl⟩

/-- **A weighted sum of translations is bounded by the weights after translation.** Let `ω_k ≥ 0`
and `Σ_k ω_k ≤ G`, and let `Σ_k G(σ_k⁻¹ y) ω_k(σ_k⁻¹ y) ≤ M(y)²`. Then
`‖Σ_k ω_k |u ∘ σ_k|‖ ≤ ‖M u‖`. -/
theorem exists_shiftSum_bound {K : Type*} [Fintype K] {σ : K → Equiv.Perm X} {ω : K → X → ℝ}
    (hω : ∀ k x, 0 ≤ ω k x) {G M : X → ℝ} (hG : ∀ x, ∑ k, ω k x ≤ G x)
    (hM : ∀ y, ∑ k, G ((σ k).symm y) * ω k ((σ k).symm y) ≤ M y ^ 2) {u η : ℓ²(X, ℂ)}
    (hη : ∀ y, |M y| * ‖u y‖ ≤ ‖η y‖) :
    ∃ D : ℓ²(X, ℂ), (∀ x, ∑ k, ω k x * ‖u (σ k x)‖ ≤ ‖D x‖) ∧ ‖D‖ ≤ ‖η‖ := by
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ (Finset.sum_nonneg fun k _ ↦ hω k x).trans (hG x)
  -- the summands after translation
  have hle : ∀ y, ∑ k, G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2 ≤ ‖η y‖ ^ 2 := fun y ↦ by
    rw [← Finset.sum_mul]
    calc _ ≤ M y ^ 2 * ‖u y‖ ^ 2 := mul_le_mul_of_nonneg_right (hM y) (by positivity)
      _ = (|M y| * ‖u y‖) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hη y) 2
  have hk0 : ∀ k y, 0 ≤ G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2 := fun k y ↦
    mul_nonneg (mul_nonneg (hG0 _) (hω _ _)) (by positivity)
  have hs' : ∀ k, Summable fun y ↦ G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2 := fun k ↦
    Summable.of_nonneg_of_le (hk0 k) (fun y ↦
      (Finset.single_le_sum (f := fun k ↦ G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2)
        (fun k _ ↦ hk0 k y) (Finset.mem_univ k)).trans (hle y)) (summable_norm_sq η)
  have he : ∀ k, (fun x ↦ G x * ω k x * ‖u (σ k x)‖ ^ 2) =
      (fun y ↦ G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2) ∘ σ k := fun k ↦ by
    funext x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hs : ∀ k, Summable fun x ↦ G x * ω k x * ‖u (σ k x)‖ ^ 2 := fun k ↦ by
    rw [he k]
    exact (σ k).summable_iff.2 (hs' k)
  -- the Cauchy–Schwarz inequality at one configuration
  have hcs : ∀ x, (∑ k, ω k x * ‖u (σ k x)‖) ^ 2 ≤ ∑ k, G x * ω k x * ‖u (σ k x)‖ ^ 2 := fun x ↦ by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun k ↦ ω k x * ‖u (σ k x)‖) (f := fun k ↦ ω k x)
      (g := fun k ↦ ω k x * ‖u (σ k x)‖ ^ 2) (fun k _ ↦ hω k x)
      (fun k _ ↦ mul_nonneg (hω k x) (by positivity))
      (fun k _ ↦ by rw [mul_pow, sq (ω k x), mul_assoc])
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_right (hG x)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hω k x) (by positivity))).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum : Summable fun x ↦ ∑ k, G x * ω k x * ‖u (σ k x)‖ ^ 2 := summable_sum fun k _ ↦ hs k
  have h0 : ∀ x, 0 ≤ ∑ k, ω k x * ‖u (σ k x)‖ := fun x ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hω k x) (norm_nonneg _)
  have hnorm : ∀ x, ‖((∑ k, ω k x * ‖u (σ k x)‖ : ℝ) : ℂ)‖ = ∑ k, ω k x * ‖u (σ k x)‖ := fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 x)]
  have hm : Memℓp (fun x ↦ ((∑ k, ω k x * ‖u (σ k x)‖ : ℝ) : ℂ)) 2 := by
    rw [memℓp_two_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) hsum
    rw [hnorm]
    exact hcs x
  refine ⟨⟨_, hm⟩, fun x ↦ (hnorm x).ge, ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← tsum_norm_sq, ← tsum_norm_sq η]
  calc ∑' x, ‖((∑ k, ω k x * ‖u (σ k x)‖ : ℝ) : ℂ)‖ ^ 2
      ≤ ∑' x, ∑ k, G x * ω k x * ‖u (σ k x)‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun x ↦ ?_) (memℓp_two_iff.1 hm) hsum
        rw [hnorm]
        exact hcs x
    _ = ∑ k, ∑' x, G x * ω k x * ‖u (σ k x)‖ ^ 2 := Summable.tsum_finsetSum fun k _ ↦ hs k
    _ = ∑ k, ∑' y, G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [he k]
        exact (σ k).tsum_eq fun y ↦ G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2
    _ = ∑' y, ∑ k, G ((σ k).symm y) * ω k ((σ k).symm y) * ‖u y‖ ^ 2 :=
        (Summable.tsum_finsetSum fun k _ ↦ hs' k).symm
    _ ≤ ∑' y, ‖η y‖ ^ 2 := Summable.tsum_le_tsum hle (summable_sum fun k _ ↦ hs' k)
        (summable_norm_sq η)

end General

variable {E P X : Type*} [Fintype E] [Fintype P] [FluxSpace E X] {w : P → E → ℤ} {g : ℝ} {n q : ℕ}

/-! ### The energy bounds the electric and the magnetic term -/

omit [Fintype P] in
/-- A state in the domain of the electric energy has the fluxes `x_e ψ` and `x_e² ψ`. -/
theorem exists_isFlux (hg : g ≠ 0) {ψ φ : ℓ²(X, ℂ)} (h : IsMul (electricEnergy g) ψ φ) :
    ∃ η ζ, IsFlux ψ η ζ ∧ φ = ((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hsq : ∀ e (x : X), (flux x e : ℝ) ^ 2 ≤ 2 / g ^ 2 * |electricEnergy g x| := fun e x ↦ by
    have h1 : (flux x e : ℝ) ^ 2 ≤ ∑ e, (flux x e : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun e ↦ (flux x e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ e)
    have h2 : 2 / g ^ 2 * electricEnergy g x = ∑ e, (flux x e : ℝ) ^ 2 := by
      rw [electricEnergy]
      field_simp
    rw [← h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  choose η hη using fun e ↦ h.exists_of_le (h := fun x : X ↦ (flux x e : ℝ)) (C := 1)
    (C' := 2 / g ^ 2) fun x ↦ by
      have := hsq e x
      nlinarith [sq_abs (flux x e : ℝ), sq_nonneg (|(flux x e : ℝ)| - 1)]
  choose ζ hζ using fun e ↦ h.exists_of_le (h := fun x : X ↦ (flux x e : ℝ) ^ 2) (C := 0)
    (C' := 2 / g ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), zero_add]
      exact hsq e x
  have hf : IsFlux ψ η ζ := ⟨hη, fun e x ↦ by
    rw [hζ e x, hη e x]
    push_cast
    ring⟩
  exact ⟨η, ζ, hf, h.unique hf.isMul_electricEnergy⟩

theorem IsSparse.sum_abs_le (hw : IsSparse w n q) (p : P) : ∑ e, |(w p e : ℝ)| ≤ q := by
  exact_mod_cast hw.sum_right_le p

theorem IsSparse.sum_abs_le' (hw : IsSparse w n q) (e : E) : ∑ p, |(w p e : ℝ)| ≤ n := by
  exact_mod_cast hw.sum_left_le e

theorem IsSparse.abs_le_one' (hw : IsSparse w n q) (p : P) (e : E) : |(w p e : ℝ)| ≤ 1 := by
  exact_mod_cast hw.abs_le_one p e

theorem IsSparse.sq_le_abs (hw : IsSparse w n q) (p : P) (e : E) :
    (w p e : ℝ) ^ 2 ≤ |(w p e : ℝ)| := by
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw.abs_le_one' p e)

/-- `‖(g²/2) Σ_e K_e ψ‖ ≤ (qN/2) ‖ψ‖`. -/
theorem norm_sum_fluxCurvature_le (hg : g ≠ 0) (hw : IsSparse w n q) (ψ : ℓ²(X, ℂ)) :
    ‖((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, fluxCurvature w g e ψ‖ ≤ q * Fintype.card P / 2 * ‖ψ‖ := by
  have hT : ∀ v : E → ℤ, ‖shift v ψ‖ ≤ ‖ψ‖ := fun v ↦ by
    have h := (norm_hopOp_le (fun _ : X ↦ (1 : ℂ)) (C := 1) (fun _ ↦ by simp)
      (translate v))
    rw [abs_one] at h
    simpa using (shift v).le_of_opNorm_le h ψ
  have h1 : ∀ e, ‖fluxCurvature w g e ψ‖ ≤
      (g ^ 2)⁻¹ / 2 * ∑ p, |(w p e : ℝ)| * (2 * ‖ψ‖) := fun e ↦ by
    rw [fluxCurvature, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), sum_apply]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun p _ ↦ ?_) (by positivity)
    rw [smul_apply, norm_smul, star_shift, add_apply, norm_neg, norm_pow, Complex.norm_intCast,
      sq_abs]
    refine mul_le_mul (hw.sq_le_abs p e) ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      (abs_nonneg _)
    linarith [hT (w p), hT (-w p)]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc g ^ 2 / 2 * ‖∑ e, fluxCurvature w g e ψ‖
      ≤ g ^ 2 / 2 * ∑ e, (g ^ 2)⁻¹ / 2 * ∑ p, |(w p e : ℝ)| * (2 * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun e _ ↦ h1 e) (by positivity)
    _ = 1 / 2 * (∑ p, ∑ e, |(w p e : ℝ)|) * ‖ψ‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.sum_mul]
        field_simp
    _ ≤ 1 / 2 * (∑ _p : P, (q : ℝ)) * ‖ψ‖ := by
        gcongr with p _
        exact hw.sum_abs_le p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

namespace IsFlux

variable {ψ : ℓ²(X, ℂ)} {η ζ : E → ℓ²(X, ℂ)}

/-- **The mixed term of the square of the energy**:
`2 Re ⟨A ψ, B ψ⟩ = g² Σ_e Re ⟨x_e ψ, B x_e ψ⟩ + Re ⟨ψ, (g²/2) Σ_e K_e ψ⟩`. -/
theorem two_mul_re_inner (h : IsFlux ψ η ζ) :
    2 * (inner ℂ (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e) (magneticEnergy w g ψ)).re =
      g ^ 2 * ∑ e, (inner ℂ (η e) (magneticEnergy w g (η e))).re +
        (inner ℂ ψ (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, fluxCurvature w g e ψ)).re := by
  have h1 : ∀ e, (inner ℂ (ζ e) (magneticEnergy w g ψ)).re =
      (inner ℂ (η e) (magneticEnergy w g (η e))).re +
        (inner ℂ ψ (fluxCurvature w g e ψ)).re / 2 := fun e ↦ by
    have e1 := (h.second e).inner_eq (UniformTrotter.isMul_magneticEnergy w g e _ _ (h.first e))
    have e2 := (h.first e).inner_eq (isMul_fluxCurrent w g e _ _ (h.first e))
    have e3 : (inner ℂ ψ (fluxCurrent w g e (η e))).re =
        -(inner ℂ (η e) (fluxCurrent w g e ψ)).re := by
      rw [← neg_neg (inner ℂ ψ (fluxCurrent w g e (η e))), fluxCurrent, ← inner_current_left,
        Complex.neg_re, ← inner_conj_symm, Complex.conj_re]
    rw [e1, inner_add_right, Complex.add_re]
    rw [inner_add_right] at e2
    have e4 := congrArg Complex.re e2
    rw [Complex.add_re, e3] at e4
    linarith
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, sum_inner, inner_sum, Complex.re_sum, Complex.re_sum,
    Finset.sum_congr rfl fun e _ ↦ h1 e, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- **The energy bounds the electric and the magnetic term separately**: if
`‖(A + B) ψ‖ ≤ 𝓔 ‖ψ‖`, then
`‖A ψ‖² + ‖B ψ‖² + g² Σ_e Re ⟨x_e ψ, B x_e ψ⟩ ≤ (𝓔² + qN/2) ‖ψ‖²`. -/
theorem energy_le (hg : g ≠ 0) (hw : IsSparse w n q) (h : IsFlux ψ η ζ) {𝓔 : ℝ}
    (hE : ‖((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e + magneticEnergy w g ψ‖ ≤ 𝓔 * ‖ψ‖) :
    ‖((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e‖ ^ 2 + ‖magneticEnergy w g ψ‖ ^ 2 +
        g ^ 2 * ∑ e, (inner ℂ (η e) (magneticEnergy w g (η e))).re ≤
      (𝓔 ^ 2 + q * Fintype.card P / 2) * ‖ψ‖ ^ 2 := by
  have h1 := h.two_mul_re_inner (w := w) (g := g)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
  rw [@norm_add_sq ℂ, mul_pow] at h2
  have h3 : -(q * Fintype.card P / 2 * ‖ψ‖ ^ 2) ≤
      (inner ℂ ψ (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, fluxCurvature w g e ψ)).re := by
    refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
    have := mul_le_mul_of_nonneg_left (norm_sum_fluxCurvature_le hg hw ψ) (norm_nonneg ψ)
    linarith
  simp only [RCLike.re_to_complex] at h2
  linarith

end IsFlux

/-- **The commutator is bounded by the energy**:
`‖[A, B] ψ‖ ≤ √(2 n q g² Σ_e Re ⟨x_e ψ, B x_e ψ⟩) + (qN/2) ‖ψ‖`, in the form of a bound by any
`a ≥ 0` whose square bounds the radicand. -/
theorem norm_commutator_le (hg : g ≠ 0) (hw : IsSparse w n q) {ψ : ℓ²(X, ℂ)}
    {η : E → ℓ²(X, ℂ)} {a : ℝ} (ha : 0 ≤ a)
    (hS : 2 * n * q * (g ^ 2 * ∑ e, (inner ℂ (η e) (magneticEnergy w g (η e))).re) ≤ a ^ 2) :
    ‖commutator w g ψ η‖ ≤ a + q * Fintype.card P / 2 * ‖ψ‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_fluxCurvature_le hg hw ψ))
  refine (sq_le_sq₀ (norm_nonneg _) ha).1 (le_trans ?_ hS)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  have h := norm_sq_sum_current_apply_le (isCommutingUnitary_shift w)
    (β := (g ^ 2)⁻¹) (by positivity) hw η
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [magneticEnergy]
  field_simp

/-- `‖g² Σ_e J_e² χ‖ ≤ 2nq ‖B χ‖`. -/
theorem norm_sum_fluxCurrent_sq_le (hg : g ≠ 0) (hw : IsSparse w n q) (χ : ℓ²(X, ℂ)) :
    ‖((g ^ 2 : ℝ) : ℂ) • ∑ e, fluxCurrent w g e (fluxCurrent w g e χ)‖ ≤
      2 * n * q * ‖magneticEnergy w g χ‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := norm_sum_current_sq_le (isCommutingUnitary_shift w) (β := (g ^ 2)⁻¹) (by positivity)
    hw χ
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [magneticEnergy]
  field_simp

/-! ### The sums of the fluxes and of the currents -/

/-- `(Σ a_e)² ≤ 4 b c` whenever `|E| Σ a_e² ≤ 4 b c`, hence `Σ a_e ≤ b + c`. -/
private theorem sum_le_add_of_card_mul_sum_sq_le {a : E → ℝ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Fintype.card E * ∑ e, a e ^ 2 ≤ 4 * b * c) : ∑ e, a e ≤ b + c := by
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg hb hc) |>.2
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [Finset.card_univ] at h1
  nlinarith [sq_nonneg (b - c)]

omit [Fintype P] in
/-- **The sum of the fluxes** is bounded by the electric energy:
`g² Σ_e ‖x_e ψ‖ ≤ ‖A ψ‖ + (g² |E| / 2) ‖ψ‖`. -/
theorem IsFlux.sum_norm_le {ψ : ℓ²(X, ℂ)} {η ζ : E → ℓ²(X, ℂ)} (h : IsFlux ψ η ζ) :
    g ^ 2 * ∑ e, ‖η e‖ ≤
      ‖((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e‖ + g ^ 2 / 2 * Fintype.card E * ‖ψ‖ := by
  have h1 : ∀ e, ‖η e‖ ^ 2 = (inner ℂ ψ (ζ e)).re := fun e ↦ by
    rw [← (h.first e).inner_eq (h.second e), inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : g ^ 2 / 2 * ∑ e, ‖η e‖ ^ 2 ≤ ‖ψ‖ * ‖((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e‖ := by
    refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _))
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    simp only [h1]
  rw [Finset.mul_sum]
  refine sum_le_add_of_card_mul_sum_sq_le (norm_nonneg _) (by positivity) ?_
  simp only [mul_pow, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ 2 * g ^ 2 * (Fintype.card E : ℝ))
  linarith

/-- **The sum of the currents** is bounded by the magnetic energy:
`g² Σ_e ‖J_e χ‖ ≤ n q ‖B χ‖ + (g² |E| / 2) ‖χ‖`. -/
theorem sum_norm_fluxCurrent_le (hg : g ≠ 0) (hw : IsSparse w n q) (χ : ℓ²(X, ℂ)) :
    g ^ 2 * ∑ e, ‖fluxCurrent w g e χ‖ ≤
      n * q * ‖magneticEnergy w g χ‖ + g ^ 2 / 2 * Fintype.card E * ‖χ‖ := by
  have h1 := sum_norm_sq_current_le (isCommutingUnitary_shift (X := X) w) (β := (g ^ 2)⁻¹)
    (by positivity) hw χ
  have h2 : (inner ℂ χ (magnetic (fun p ↦ shift (w p)) (g ^ 2)⁻¹ χ)).re ≤
      ‖χ‖ * ‖magneticEnergy w g χ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have h3 : g ^ 2 * ∑ e, ‖fluxCurrent w g e χ‖ ^ 2 ≤
      2 * n * q * (‖χ‖ * ‖magneticEnergy w g χ‖) := by
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
      (by positivity))) (sq_nonneg g)).trans (le_of_eq ?_)
    field_simp
  rw [Finset.mul_sum]
  refine sum_le_add_of_card_mul_sum_sq_le (by positivity) (by positivity) ?_
  simp only [mul_pow, ← Finset.mul_sum]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ g ^ 2 * (Fintype.card E : ℝ))
  linarith

end UniformTrotter

end LGT
