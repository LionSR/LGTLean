/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import LGTLean.Net.Leakage.Configurations
import LGTLean.Net.ProductFormula.Conjugation
import LGTLean.Net.ProductFormula.LocalTerms
import LGTLean.Net.ProductFormula.MomentGrowth
import LGTLean.Net.ProductFormula.Weights

/-!
# Moments of any order along product formulas

For a real function `f` of the configurations and a square-summable function `x`,
`ManyBody.MulNormLE f C x` says that `f x` is square summable with `‖f x‖ ≤ C`; with `f = w^p` this
is a bound of the moment of order `2 p` of `w` in the state `x`.

* `ManyBody.MulNormLE.prod_le`: products `∏_j u_{i_j}` of at most `p` nonnegative functions satisfy
  `‖∏_j u_{i_j} x‖ ≤ C` if `‖u_i^p x‖ ≤ C` and `‖x‖ ≤ C`, by the inequality of the arithmetic and
  the geometric mean.
* `ManyBody.MulNormLE.add_const_pow`: `‖w^p x‖ ≤ m^p ‖x‖` implies
  `‖(w + a)^p x‖ ≤ (m + a)^p ‖x‖`.
* `ManyBody.MulNormLE.of_mem_cutoffSpace`: a function that is at most `C` on a set of configurations
  satisfies `‖f x‖ ≤ C ‖x‖` for the states supported there.
* `ManyBody.MulNormLE.exp`: let `A` be bounded and symmetric and let `‖f A f⁻¹ - A‖ ≤ β`. Then
  `‖f e^{-isA} x‖ ≤ e^{|s| β} ‖f x‖`. The norm of `A` does not enter.
* `ProductFormula.OnPath.of_step`: bounds that grow by a factor `e^{|s| β_k}` under `e^{s A_k}`,
  along the path of a product formula.

These statements mention no gauge theory and belong in QICLean. They are not in the sources of this
directory.
-/

open NormedSpace Set
open scoped lp

noncomputable section

namespace ProductFormula

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {E : Type*} [NormedAddCommGroup E]
  [Module 𝔸 E] {κ : Type*} {A : κ → 𝔸} {β : κ → ℝ} {Φ : E → ℝ → Prop}

/-- **Growth along the path of a product formula.** Let `Φ z C` be a bound of the vector `z` by `C`
such that `Φ z C` implies `Φ (e^{s A_k} z) (C e^{|s| β_k})`. On the path of `y` under the product
formula `l` at the time `t` the bound grows at most by `e^{|t| ∑_j |a_j| β_{k_j}}`. -/
theorem OnPath.of_step (hβ : ∀ k, 0 ≤ β k)
    (hmono : ∀ z C C', C ≤ C' → Φ z C → Φ z C')
    (hstep : ∀ k s z C, Φ z C → Φ (exp (s • A k) • z) (C * Real.exp (|s| * β k)))
    (l : List (ℝ × κ)) (t : ℝ) {y z : E} (hz : OnPath t (exponents A l) y z) {C : ℝ} (hC : 0 ≤ C)
    (hy : Φ y C) : Φ z (C * Real.exp (|t| * (l.map fun x ↦ |x.1| * β x.2).sum)) := by
  induction l generalizing y C with
  | nil =>
    cases hz
    simpa using hy
  | cons x l ih =>
    have h0 : 0 ≤ (l.map fun x ↦ |x.1| * β x.2).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (abs_nonneg _) (hβ _)
    have h1 := mul_nonneg (abs_nonneg x.1) (hβ x.2)
    rw [exponents_cons] at hz
    rw [List.map_cons, List.sum_cons]
    cases hz with
    | @here _ _ _ u hu =>
      rw [smul_smul]
      refine hmono _ _ _ ?_ (hstep x.2 (t * u * x.1) y C hy)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      rw [abs_mul, abs_mul, abs_of_nonneg hu.1]
      calc |t| * u * |x.1| * β x.2 = |t| * (u * (|x.1| * β x.2)) := by ring
        _ ≤ |t| * (1 * (|x.1| * β x.2)) := by gcongr; exact hu.2
        _ ≤ _ := by rw [one_mul]; gcongr; linarith
    | later h =>
      rw [smul_smul] at h
      refine hmono _ _ _ (le_of_eq ?_) (ih h (by positivity) (hstep x.2 (t * x.1) y C hy))
      rw [mul_assoc, ← Real.exp_add, abs_mul]
      ring_nf

end ProductFormula

namespace ManyBody

variable {κ : Type*}

/-! ### Bounds of products of functions -/

/-- The product of the square-summable function `x` with the function `f` is square summable, with
norm at most `C`. -/
def MulNormLE (f : κ → ℝ) (C : ℝ) (x : ℓ²(κ, ℂ)) : Prop :=
  ∃ y : ℓ²(κ, ℂ), (∀ k, y k = (f k : ℂ) * x k) ∧ ‖y‖ ≤ C

namespace MulNormLE

variable {f g : κ → ℝ} {C C' : ℝ} {x : ℓ²(κ, ℂ)}

theorem mono (h : MulNormLE f C x) (hC : C ≤ C') : MulNormLE f C' x := by
  obtain ⟨y, h1, h2⟩ := h; exact ⟨y, h1, h2.trans hC⟩

theorem nonneg (h : MulNormLE f C x) : 0 ≤ C := by
  obtain ⟨y, -, h⟩ := h; exact (norm_nonneg y).trans h

theorem one (h : ‖x‖ ≤ C) : MulNormLE (fun _ ↦ 1) C x := ⟨x, fun k ↦ by simp, h⟩

theorem add (h : MulNormLE f C x) (h' : MulNormLE g C' x) :
    MulNormLE (fun k ↦ f k + g k) (C + C') x := by
  obtain ⟨y, h1, h2⟩ := h
  obtain ⟨y', h3, h4⟩ := h'
  refine ⟨y + y', fun k ↦ ?_, (norm_add_le _ _).trans (add_le_add h2 h4)⟩
  rw [lp.coeFn_add, Pi.add_apply, h1, h3]
  push_cast; ring

theorem const_mul {a : ℝ} (ha : 0 ≤ a) (h : MulNormLE f C x) :
    MulNormLE (fun k ↦ a * f k) (a * C) x := by
  obtain ⟨y, h1, h2⟩ := h
  refine ⟨(a : ℂ) • y, fun k ↦ ?_, ?_⟩
  · rw [lp.coeFn_smul, Pi.smul_apply, h1, smul_eq_mul]
    push_cast; ring
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left h2 ha

theorem of_abs_le (h : MulNormLE g C x) (hf : ∀ k, |f k| ≤ |g k|) : MulNormLE f C x := by
  obtain ⟨y, h1, h2⟩ := h
  have h3 : ∀ k, ‖(f k : ℂ) * x k‖ ≤ ‖y k‖ := fun k ↦ by
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)
  let z : ℓ²(κ, ℂ) := ⟨fun k ↦ (f k : ℂ) * x k, y.property.mono' h3⟩
  exact ⟨z, fun _ ↦ rfl, (norm_le_norm_of_apply_le h3).trans h2⟩

/-- A function that is at most `C` on the configurations satisfying `p` has the moment `C ‖x‖` on
the states supported there. -/
theorem of_mem_cutoffSpace {p : κ → Prop} (hx : x ∈ cutoffSpace p) (hf : ∀ k, p k → |f k| ≤ C)
    (hC : 0 ≤ C) : MulNormLE f (C * ‖x‖) x := by
  classical
  obtain ⟨y, h1, h2⟩ := ((one le_rfl).const_mul hC).of_abs_le (x := x)
    (f := fun k ↦ if p k then f k else 0) fun k ↦ by
      split_ifs with hk
      · simpa [abs_of_nonneg hC] using hf k hk
      · simp
  refine ⟨y, fun k ↦ (h1 k).trans ?_, h2⟩
  by_cases hk : p k
  · simp only [hk, ite_true]
  · rw [hx k hk, mul_zero, mul_zero]

/-- **The inequality of the arithmetic and the geometric mean** for at most `p` factors. -/
private theorem prod_le_sum {p : ℕ} (hp : 1 ≤ p) (v : List ℝ) (hv : ∀ a ∈ v, 0 ≤ a)
    (hvp : v.length ≤ p) :
    v.prod ≤ (p : ℝ)⁻¹ * ((v.map (· ^ p)).sum + (p - v.length : ℕ)) := by
  set L := v ++ List.replicate (p - v.length) (1 : ℝ) with hL
  have hLl : L.length = p := by rw [hL, List.length_append, List.length_replicate]; omega
  have hL0 : ∀ j : Fin L.length, 0 ≤ L[j.val] := fun j ↦ by
    have := List.getElem_mem (l := L) j.isLt
    rcases List.mem_append.1 this with h | h
    · exact hv _ h
    · rw [List.eq_of_mem_replicate h]; exact zero_le_one
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin L.length ↦ (p : ℝ)⁻¹) (fun j ↦ L[j.val] ^ p) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hLl, nsmul_eq_mul,
      mul_inv_cancel₀ hp0]) fun j _ ↦ pow_nonneg (hL0 j) p
  have h2 : ∏ j : Fin L.length, (L[j.val] ^ p) ^ (p : ℝ)⁻¹ = L.prod := by
    rw [← Fin.prod_univ_getElem L]
    exact Finset.prod_congr rfl fun j _ ↦ Real.pow_rpow_inv_natCast (hL0 j) (by omega)
  have h3 : L.prod = v.prod := by rw [hL, List.prod_append, List.prod_replicate]; simp
  rw [h2, h3, ← Finset.mul_sum, Fin.sum_univ_fun_getElem L (· ^ p)] at h1
  refine h1.trans_eq ?_
  rw [hL, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]
  simp

/-- **Products of functions with bounded moments of order `p`**: at most `p` nonnegative factors
`u_i` with `‖u_i^p x‖ ≤ C`, where `‖x‖ ≤ C`, satisfy `‖∏_j u_{i_j} x‖ ≤ C`. -/
theorem prod_le {I : Type*} {u : I → κ → ℝ} (hu : ∀ i k, 0 ≤ u i k) {p : ℕ} (hp : 1 ≤ p)
    (hx : ‖x‖ ≤ C) (v : List I) (hvp : v.length ≤ p)
    (h : ∀ i ∈ v, MulNormLE (fun k ↦ u i k ^ p) C x) :
    MulNormLE (fun k ↦ (v.map fun i ↦ u i k).prod) C x := by
  have h1 : ∀ v : List I, (∀ i ∈ v, MulNormLE (fun k ↦ u i k ^ p) C x) → ∀ n : ℕ,
      MulNormLE (fun k ↦ (v.map fun i ↦ u i k ^ p).sum + n) (v.length * C + n * C) x := by
    intro v hv n
    induction v with
    | nil => simpa using (one hx).const_mul (Nat.cast_nonneg n)
    | cons i v ih =>
      have h2 := (hv i List.mem_cons_self).add (ih fun j hj ↦ hv j (List.mem_cons_of_mem _ hj))
      convert h2 using 1
      · funext k; rw [List.map_cons, List.sum_cons]; ring
      · rw [List.length_cons]; push_cast; ring
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have h2 := (h1 v h (p - v.length)).const_mul (a := (p : ℝ)⁻¹) (by positivity)
  refine (h2.of_abs_le fun k ↦ ?_).mono (le_of_eq ?_)
  · have h3 : ∀ a ∈ v.map fun i ↦ u i k, 0 ≤ a := fun a ha ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact hu i k
    rw [abs_of_nonneg (List.prod_nonneg h3)]
    refine le_trans ?_ (le_abs_self _)
    simpa [List.map_map, Function.comp_def] using
      prod_le_sum hp (v.map fun i ↦ u i k) h3 (by rwa [List.length_map])
  · rw [← add_mul, Nat.cast_sub hvp]
    field_simp
    ring

/-- **Shifting the function**: `‖f^p x‖ ≤ m^p ‖x‖` implies `‖(f + a)^p x‖ ≤ (m + a)^p ‖x‖`, for
`f, a ≥ 0`. -/
theorem add_const_pow (hf : ∀ k, 0 ≤ f k) {m a : ℝ} (hm : 0 ≤ m) (ha : 0 < a) {p : ℕ}
    (h : MulNormLE (fun k ↦ f k ^ p) (m ^ p * ‖x‖) x) :
    MulNormLE (fun k ↦ (f k + a) ^ p) ((m + a) ^ p * ‖x‖) x := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using one (x := x) le_rfl
  have hma : 0 < m + a := by linarith
  rcases hm.eq_or_lt with rfl | hm
  · -- `f` vanishes where `x` does not
    obtain ⟨y, h1, h2⟩ := h
    rw [zero_pow hp.ne', zero_mul] at h2
    have h3 : y = 0 := norm_le_zero_iff.1 h2
    refine ⟨((a ^ p : ℝ) : ℂ) • x, fun k ↦ ?_, ?_⟩
    · have h4 := h1 k
      rw [h3, lp.coeFn_zero, Pi.zero_apply] at h4
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases mul_eq_zero.1 h4.symm with h5 | h5
      · have h6 : f k = 0 := (pow_eq_zero_iff hp.ne').1 (Complex.ofReal_eq_zero.1 h5)
        change _ = (((f k + a) ^ p : ℝ) : ℂ) * x k
        rw [h6, zero_add]
      · rw [h5, mul_zero, mul_zero]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), zero_add]
  · have h1 := (h.const_mul (a := (m + a) ^ p / m ^ p * (m / (m + a))) (by positivity)).add
      ((one (x := x) le_rfl).const_mul (a := (m + a) ^ p * (a / (m + a))) (by positivity))
    refine (h1.of_abs_le fun k ↦ ?_).mono (le_of_eq (by field_simp))
    have hk := hf k
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h2 := (convexOn_pow (𝕜 := ℝ) p).2 (show f k / m ∈ Ici 0 from mem_Ici.2 (by positivity))
      (show (1 : ℝ) ∈ Ici 0 from mem_Ici.2 zero_le_one) (show 0 ≤ m / (m + a) by positivity)
      (show 0 ≤ a / (m + a) by positivity) (by field_simp)
    simp only [smul_eq_mul, mul_one, one_pow] at h2
    have h3 : m / (m + a) * (f k / m) + a / (m + a) = (f k + a) / (m + a) := by field_simp
    rw [h3, div_pow, div_pow, div_le_iff₀ (by positivity)] at h2
    refine h2.trans_eq ?_
    field_simp

/-! ### Growth under a unitary group -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **Growth of a moment.** Let `f` be a function with `f ≥ δ > 0` and let `A` be bounded and
symmetric with `‖f A f⁻¹ - A‖ ≤ β`. Then `‖f e^{-isA} x‖ ≤ e^{|s| β} ‖f x‖`. -/
theorem exp {δ : ℝ} (hδ : 0 < δ) (hf : ∀ k, δ ≤ f k) {A : Module.End ℂ M} {a β : ℝ} (ha : 0 ≤ a)
    (hA : IsL2Bounded b A a) (hAs : IsSelfAdjoint (extendL2 b A)) (hβ : 0 ≤ β)
    (h : IsL2Bounded b ((diagonalEnd b fun k ↦ (f k : ℂ)) * A *
      (diagonalEnd b fun k ↦ (((f k)⁻¹ : ℝ) : ℂ)) - A) β) (hx : MulNormLE f C x) (s : ℝ) :
    MulNormLE f (C * Real.exp (|s| * β))
      (NormedSpace.exp (s • (-Complex.I) • extendL2 b A) x) := by
  obtain ⟨y, hy, hyC⟩ := hx
  have hf0 : ∀ k, 0 < f k := fun k ↦ hδ.trans_le (hf k)
  set G : Module.End ℂ M := diagonalEnd b fun k ↦ (f k : ℂ)
  set Q : Module.End ℂ M := diagonalEnd b fun k ↦ (((f k)⁻¹ : ℝ) : ℂ) with hQ
  have hQn : ∀ k, ‖(((f k)⁻¹ : ℝ) : ℂ)‖ ≤ δ⁻¹ := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hf0 k).le)]
    exact inv_anti₀ hδ (hf k)
  have hQb : IsL2Bounded b Q δ⁻¹ := isL2Bounded_diagonalEnd (by positivity) hQn
  have hQG : Q * G = 1 := by
    rw [(commute_diagonalEnd _ _ : Commute Q G).eq]
    exact diagonalEnd_mul_inv fun k ↦ (hf0 k).ne'
  have hB : IsL2Bounded b (G * A * Q) (β + a) := by
    have := h.add hA; rwa [sub_add_cancel] at this
  set P := extendL2 b Q with hP
  have hPx : ∀ (z : ℓ²(κ, ℂ)) k, P z k = ((f k)⁻¹ : ℝ) * z k := fun z k ↦
    extendL2_diagonalEnd_apply (by positivity) hQn z k
  have h1 : A * Q = Q * (G * A * Q) := by
    rw [mul_assoc G, ← mul_assoc Q, hQG, one_mul]
  have h2 : SemiconjBy P (extendL2 b (G * A * Q)) (extendL2 b A) := by
    change P * _ = _ * P
    rw [hP, ← extendL2_mul (by positivity) hQb hB, ← extendL2_mul ha hA hQb, h1]
  have h3 : SemiconjBy P (s • (-Complex.I) • extendL2 b (G * A * Q))
      (s • (-Complex.I) • extendL2 b A) := by
    change P * _ = _ * P
    rw [mul_smul_comm, mul_smul_comm, h2.eq, smul_mul_assoc, smul_mul_assoc]
  have h4 : extendL2 b (G * A * Q) = extendL2 b A + extendL2 b (G * A * Q - A) := by
    rw [extendL2_eq_of_toL2 hB fun z ↦ ?_]
    rw [add_apply, extendL2_toL2 hA, extendL2_toL2 h, LinearMap.sub_apply, map_sub,
      add_sub_cancel]
  have h5 : ProductFormula.ExpGrowth ((-Complex.I) • extendL2 b (G * A * Q)) β := by
    have h6 := ProductFormula.expGrowth_sum (r := [(-Complex.I) • extendL2 b A,
      (-Complex.I) • extendL2 b (G * A * Q - A)]) (ws := [0, ‖(-Complex.I) •
        extendL2 b (G * A * Q - A)‖]) ContinuousLinearMap.norm_id_le
      (.cons (ProductFormula.expGrowth_neg_I_smul (𝔸 := ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) hAs)
        (.cons (ProductFormula.expGrowth_norm ContinuousLinearMap.norm_id_le _) .nil))
    simp only [List.sum_cons, List.sum_nil, add_zero, zero_add, ← smul_add, ← h4] at h6
    intro u
    refine (h6 u).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)))
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact norm_extendL2_le hβ h
  have hxy : x = P y := lp.ext (funext fun k ↦ by
    rw [hPx, hy, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hf0 k).ne',
      Complex.ofReal_one, one_mul])
  refine ⟨NormedSpace.exp (s • (-Complex.I) • extendL2 b (G * A * Q)) y, fun k ↦ ?_, ?_⟩
  · let _ : NormedAlgebra ℚ (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
    have h6 : NormedSpace.exp (s • (-Complex.I) • extendL2 b A) x =
        P (NormedSpace.exp (s • (-Complex.I) • extendL2 b (G * A * Q)) y) := by
      rw [hxy]
      exact (DFunLike.congr_fun h3.exp_right.eq y).symm
    rw [h6, hPx, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hf0 k).ne',
      Complex.ofReal_one, one_mul]
  · refine (ContinuousLinearMap.le_of_opNorm_le _ (h5 s) y).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hyC (Real.exp_pos _).le

end MulNormLE

end ManyBody

end
