/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DominantEigenvalue
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Quotients of powers of a linear map with a line inserted

Let `V` be a finite-dimensional complex vector space, `Φ` a linear map on `V`, and `P` an involution
that commutes with `Φ`. Let `I` be a finite set of labels, `𝕋` a matrix over `I` whose entries are
linear maps on `V`, that is, a linear map on `V^I` (`ManyBody.lineMap`), and `a_y`, `b_z` two
families of linear maps on `V`. The quotients

`w(t, s) = Σ_{yz} Tr(P a_y (𝕋^t)_{yz} b_z Φ^s) / Tr(P Φ^{t+2+s})`

(`ManyBody.lineQuotient`) are the expectation values of a loop of height `t + 1` in a translation
invariant tensor network on a ring of `t + 2 + s` layers, with `𝕋` the transfer operator of a layer
that the two lines of the loop cross.

Suppose that `Φ` has a simple dominant eigenvalue `λ₀`, with the right and left eigenvectors `v` and
`u`, `u(v) = 1`. For `s → ∞` at fixed `t`

`w(t, s) → w(t) = ⟨α, 𝕋^t β⟩ / λ₀^{t+2}`, `⟨α, x⟩ = Σ_y u(a_y x_y)`, `β_z = b_z v`

(`ManyBody.tendsto_lineQuotient`). Then, without a hypothesis on overlaps,

* `|w(t)| ≤ C (r / |λ₀|)^t` for every `r` larger than the moduli of the eigenvalues of `𝕋`
  (`ManyBody.exists_norm_lineLimit_le`).

If `𝕋` has a simple dominant eigenvalue `λ_R`, with the right and left eigenvectors `v_R` and
`u_R`, and the overlaps `⟨α, v_R⟩` and `u_R(β)` do not vanish, then

* `w(t) (λ₀ / λ_R)^t → ⟨α, v_R⟩ u_R(β) / λ₀²`, exponentially fast
  (`ManyBody.isDominantExp_lineLimit`), and
* `-log |w(t)| / t → -log (|λ_R| / |λ₀|)` (`ManyBody.tendsto_neg_log_lineLimit`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Filter Topology Module.End

noncomputable section

namespace ManyBody

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {I : Type*} [Fintype I]
  [DecidableEq I]

omit [FiniteDimensional ℂ V] in
/-- A matrix of linear maps on `V` as a linear map on `V^I`. -/
def lineMap (K : Matrix I I (Module.End ℂ V)) : Module.End ℂ (I → V) :=
  (endVecAlgEquivMatrixEnd I ℂ ℂ V).symm K

omit [FiniteDimensional ℂ V] in
theorem lineMap_apply (K : Matrix I I (Module.End ℂ V)) (x : I → V) (y : I) :
    lineMap K x y = ∑ z, K y z (x z) := rfl

omit [FiniteDimensional ℂ V] in
theorem lineMap_pow (K : Matrix I I (Module.End ℂ V)) (t : ℕ) :
    lineMap (K ^ t) = lineMap K ^ t :=
  map_pow (endVecAlgEquivMatrixEnd I ℂ ℂ V).symm K t

/-- **The quotient of two supertraces of powers**, the numerator with a line inserted. -/
def lineQuotient (P Φ : Module.End ℂ V) (K : Matrix I I (Module.End ℂ V))
    (a b : I → Module.End ℂ V) (t s : ℕ) : ℂ :=
  (∑ y, ∑ z, LinearMap.trace ℂ V (P * (a y * (K ^ t) y z * b z * Φ ^ s))) /
    LinearMap.trace ℂ V (P * Φ ^ (t + 2 + s))

/-- The functional of the lower end of the line. -/
def lineBra (u : Module.Dual ℂ V) (a : I → Module.End ℂ V) : Module.Dual ℂ (I → V) :=
  ∑ y, u ∘ₗ a y ∘ₗ LinearMap.proj y

omit [FiniteDimensional ℂ V] [DecidableEq I] in
theorem lineBra_apply (u : Module.Dual ℂ V) (a : I → Module.End ℂ V) (x : I → V) :
    lineBra u a x = ∑ y, u (a y (x y)) := by
  simp [lineBra, LinearMap.sum_apply]

/-- **The quotient for an infinite number of layers**, `⟨α, 𝕋^t β⟩ / λ₀^{t+2}`. -/
def lineLimit (l : ℂ) (v : V) (u : Module.Dual ℂ V) (K : Matrix I I (Module.End ℂ V))
    (a b : I → Module.End ℂ V) (t : ℕ) : ℂ :=
  lineBra u a ((lineMap K ^ t) fun z ↦ b z v) / l ^ (t + 2)

section Limit

variable {P Φ : Module.End ℂ V} {l : ℂ} {v : V} {u : Module.Dual ℂ V}

omit [FiniteDimensional ℂ V] in
/-- An involution that commutes with a linear map acts on the eigenvectors of a simple dominant
eigenvalue by a sign. -/
theorem exists_sign (hP : P * P = 1) (hc : Commute P Φ) (h : Φ.IsDominantPair l v u) :
    ∃ ε : ℂ, ε * ε = 1 ∧ P v = ε • v ∧ u ∘ₗ P = ε • u := by
  have hε := h.eq_smul (w := P v) (by
    rw [← map_smul, ← h.apply_eq]; exact (LinearMap.congr_fun hc.eq v).symm)
  have hε' := h.eq_smul_dual (w := u ∘ₗ P) (LinearMap.ext fun w ↦ by
    change u (P (Φ w)) = l * u (P w)
    rw [show P (Φ w) = Φ (P w) from LinearMap.congr_fun hc.eq w]
    exact LinearMap.congr_fun h.comp_eq (P w))
  have hε'' : u ∘ₗ P = u (P v) • u := hε'
  generalize u (P v) = ε at hε hε''
  refine ⟨ε, ?_, hε, hε''⟩
  have h2 : P (P v) = v := LinearMap.congr_fun hP v
  rw [hε, map_smul, hε, smul_smul] at h2
  have h3 := congrArg u h2
  rwa [map_smul, h.apply_one, smul_eq_mul, mul_one] at h3

/-- **The number of layers tends to infinity**: the quotient with a line of fixed length converges
to `⟨α, 𝕋^t β⟩ / λ₀^{t+2}`. -/
theorem tendsto_lineQuotient (hP : P * P = 1) (hc : Commute P Φ) (h : Φ.IsDominantPair l v u)
    (K : Matrix I I (Module.End ℂ V)) (a b : I → Module.End ℂ V) (t : ℕ) :
    Tendsto (fun s ↦ lineQuotient P Φ K a b t s) atTop (𝓝 (lineLimit l v u K a b t)) := by
  obtain ⟨ε, hε, hPv, hPu⟩ := exists_sign hP hc h
  have hε0 : ε ≠ 0 := fun h0 ↦ by simp [h0] at hε
  have hPu' : ∀ w, u (P w) = ε * u w := fun w ↦ LinearMap.congr_fun hPu w
  let Z : Module.End ℂ V := ∑ y, ∑ z, P * (a y * (K ^ t) y z * b z)
  have h1 := (h.isDominantExp (LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ Z)).tendsto
  have h2 := (h.isDominantExp (LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ P)).tendsto_add (t + 2)
  have hl : l ≠ 0 := (h.isDominantExp 0).1
  have h3 : (LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ P) (rankOne v u) = ε := by
    refine (trace_mul_rankOne P v u).trans ?_
    rw [hPu', h.apply_one, mul_one]
  have h4 : (LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ Z) (rankOne v u) =
      ε * lineBra u a ((lineMap K ^ t) fun z ↦ b z v) := by
    refine (trace_mul_rankOne Z v u).trans ?_
    rw [lineBra_apply, ← lineMap_pow, Finset.mul_sum]
    simp only [Z, LinearMap.sum_apply, map_sum, lineMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hPu' _
  rw [h3] at h2
  rw [h4] at h1
  have h5 := h1.div h2 (mul_ne_zero hε0 (pow_ne_zero _ hl))
  rw [mul_div_mul_left _ _ hε0] at h5
  refine h5.congr fun s ↦ ?_
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero s hl), lineQuotient, add_comm (t + 2) s]
  refine congrArg (· / _) ?_
  change LinearMap.trace ℂ V (Z * Φ ^ s) = _
  simp only [Z, Finset.sum_mul, map_sum, mul_assoc]

/-- **A bound without hypotheses on overlaps**: the quotient decays with the length of the line at
every rate larger than `ρ(𝕋) / |λ₀|`. -/
theorem exists_norm_lineLimit_le (hl : l ≠ 0) (K : Matrix I I (Module.End ℂ V))
    (a b : I → Module.End ℂ V) {r : ℝ} (hr : 0 < r)
    (h : ∀ μ, (lineMap K).HasEigenvalue μ → ‖μ‖ < r) :
    ∃ C : ℝ, ∀ t, ‖lineLimit l v u K a b t‖ ≤ C * (r / ‖l‖) ^ t := by
  obtain ⟨C, hC⟩ := exists_norm_apply_pow_le (lineMap K) hr h
    (lineBra u a ∘ₗ LinearMap.applyₗ fun z ↦ b z v)
  have hl' : 0 < ‖l‖ := norm_pos_iff.mpr hl
  refine ⟨C / ‖l‖ ^ 2, fun t ↦ ?_⟩
  rw [lineLimit, norm_div, norm_pow, div_pow, div_mul_div_comm, ← pow_add, add_comm 2 t]
  exact div_le_div_of_nonneg_right (hC t) (by positivity)

omit [FiniteDimensional ℂ V] in
/-- **The dominant exponential of a long line**: if `λ_R` is a simple dominant eigenvalue of the
linear map with the line, then `w(t) = (λ_R / λ₀)^t (⟨α, v_R⟩ u_R(β) / λ₀² + O(q^t))`. -/
theorem isDominantExp_lineLimit (hl : l ≠ 0) {K : Matrix I I (Module.End ℂ V)}
    (a b : I → Module.End ℂ V) {k : ℂ} {vK : I → V} {uK : Module.Dual ℂ (I → V)}
    (h : (lineMap K).IsDominantPair k vK uK) :
    IsDominantExp (fun t ↦ lineLimit l v u K a b t) (k / l)
      (lineBra u a vK * uK (fun z ↦ b z v) / l ^ 2) := by
  obtain ⟨hk, C, q, hq0, hq1, hC⟩ := h.isDominantExp
    (lineBra u a ∘ₗ LinearMap.applyₗ fun z ↦ b z v)
  have hl' : 0 < ‖l‖ := norm_pos_iff.mpr hl
  refine ⟨div_ne_zero hk hl, C / ‖l‖ ^ 2, q, hq0, hq1, fun t ↦ ?_⟩
  have h1 : (lineBra u a ∘ₗ LinearMap.applyₗ fun z ↦ b z v) (rankOne vK uK) =
      lineBra u a vK * uK fun z ↦ b z v := by
    change lineBra u a (uK (fun z ↦ b z v) • vK) = _
    rw [map_smul, smul_eq_mul, mul_comm]
  have h2 := hC t
  rw [h1] at h2
  have h3 : lineLimit l v u K a b t - (k / l) ^ t * (lineBra u a vK * uK (fun z ↦ b z v) / l ^ 2) =
      (lineBra u a ((lineMap K ^ t) fun z ↦ b z v) -
        k ^ t * (lineBra u a vK * uK fun z ↦ b z v)) / l ^ (t + 2) := by
    rw [lineLimit, div_pow, div_mul_div_comm, ← pow_add, ← sub_div]
  rw [h3, norm_div, norm_pow, norm_div, ← mul_div_assoc, div_pow, div_mul_div_comm, ← pow_add,
    add_comm 2 t]
  exact div_le_div_of_nonneg_right h2 (by positivity)

omit [FiniteDimensional ℂ V] in
/-- **The rate of decay of a long line**: if the two overlaps with the eigenvectors of the dominant
eigenvalue `λ_R` do not vanish, then `-log |w(t)| / t → -log (|λ_R| / |λ₀|)`. -/
theorem tendsto_neg_log_lineLimit (hl : l ≠ 0) {K : Matrix I I (Module.End ℂ V)}
    (a b : I → Module.End ℂ V) {k : ℂ} {vK : I → V} {uK : Module.Dual ℂ (I → V)}
    (h : (lineMap K).IsDominantPair k vK uK) (ha : lineBra u a vK ≠ 0)
    (hb : uK (fun z ↦ b z v) ≠ 0) :
    Tendsto (fun t : ℕ ↦ -Real.log ‖lineLimit l v u K a b t‖ / t) atTop
      (𝓝 (-Real.log (‖k‖ / ‖l‖))) := by
  have h1 := (isDominantExp_lineLimit (v := v) (u := u) hl a b h).tendsto_log_div
    (div_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hl))
  rw [norm_div] at h1
  simpa only [neg_div] using h1.neg

end Limit

end ManyBody

end
