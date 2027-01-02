/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# From a real quadratic form bound to complex eigenvectors of a given parity

Let `M` be a real symmetric matrix on functions on a finite set `X`, let `π : X → X` be a map and
`ε` a real number; functions with `f (π x) = ε f x` are said to have parity `ε`. Let `q ≠ 0` be a
real function of parity `ε` with `M q = s q`, and suppose that `⟨f, M f⟩ ≤ (s − d) ‖f‖²` for all
real functions `f` of parity `ε` orthogonal to `q`. Then a complex eigenvector of `M` of parity `ε`
is a multiple of `q`, with eigenvalue `s`, or its eigenvalue is at most `s − d`.

The eigenvalue is real because `M` is symmetric, so the real and the imaginary part of the
eigenvector are eigenvectors as well. The result is used to transfer gaps from the real Ising matrix
to the complex state space of a gauge theory.

## Main results

* `LGT.Ising.Boundary.parity_separation`: the alternative for complex eigenvectors.
* `LGT.Ising.Boundary.parity_eigenvalue_le`: an upper bound for complex eigenvalues.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open FieldResponse

variable {X : Type*} [Fintype X] {M : Matrix X X ℝ}
  {π : X → X} {q : X → ℝ} {s d ε : ℝ}

private theorem real_line (hM : M.IsHermitian) (hq : q ≠ 0)
    (hp : ∀ x, q (π x) = ε * q x) (hs : M *ᵥ q = s • q)
    (h : ∀ f : X → ℝ, (∀ x, f (π x) = ε * f x) → q ⬝ᵥ f = 0 →
      form M f ≤ (s - d) * ∑ x, f x ^ 2)
    {t : ℝ} (ht : s - d < t) (f : X → ℝ)
    (hf : ∀ x, f (π x) = ε * f x) (he : M *ᵥ f = t • f) :
    ∃ c : ℝ, f = c • q := by
  let c := (q ⬝ᵥ f) / (q ⬝ᵥ q)
  let g := f - c • q
  have hc : c * (q ⬝ᵥ q) = q ⬝ᵥ f :=
    div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hq)
  have hg : q ⬝ᵥ g = 0 := by
    unfold g
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, sub_self]
  have hπ (x : X) : g (π x) = ε * g x := by
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf, hp]
    ring
  have hsymm : Mᵀ = M := by
    ext x y
    simpa only [star_trivial, transpose_apply] using hM.apply x y
  have hu : t * c = s * c := by
    have hu := dotProduct_mulVec q M f
    rw [← mulVec_transpose, hsymm, hs, he, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at hu
    unfold c
    rw [← mul_div_assoc, ← mul_div_assoc, hu]
  have hm : M *ᵥ g = t • g := by
    unfold g
    rw [mulVec_sub, mulVec_smul, hs, he, smul_sub, smul_smul, smul_smul, hu, mul_comm c s]
  have hb := h g hπ hg
  have hw : form M g = t * ∑ x, g x ^ 2 := by
    rw [form, hm, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hw] at hb
  have hz : ∑ x, g x ^ 2 = 0 := le_antisymm
    (le_of_not_gt fun hh ↦ (mul_lt_mul_of_pos_right ht hh).not_ge hb)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨c, sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by simpa only [dotProduct, ← sq] using hz))⟩

/-- Let `M` be real symmetric, and let `q ≠ 0` have parity `ε` and satisfy `M q = s q`. Suppose that
`⟨f, M f⟩ ≤ (s − d) ‖f‖²` for the real functions `f` of parity `ε` orthogonal to `q`. Then every
eigenvalue `μ` of `M` at a complex eigenvector `z` of parity `ε` is real, and either `μ = s` and `z`
is a complex multiple of `q`, or `μ ≤ s − d`. -/
theorem parity_separation (hM : M.IsHermitian) (hq : q ≠ 0)
    (hp : ∀ x, q (π x) = ε * q x) (hs : M *ᵥ q = s • q)
    (h : ∀ f : X → ℝ, (∀ x, f (π x) = ε * f x) → q ⬝ᵥ f = 0 →
      form M f ≤ (s - d) * ∑ x, f x ^ 2)
    {z : X → ℂ} {μ : ℂ} (hz : z ≠ 0) (hzπ : ∀ x, z (π x) = ε * z x)
    (he : M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z) :
    ∃ t : ℝ, μ = t ∧ (t = s ∧ (∃ c : ℂ, z = c • (fun x ↦ (q x : ℂ))) ∨ t ≤ s - d) := by
  classical
  obtain ⟨i, rfl, _⟩ := hM.eq_eigenvalue_of_complex hz he
  let t := hM.eigenvalues i
  refine ⟨t, rfl, ?_⟩
  rcases le_or_gt t (s - d) with h₁ | h₁
  · exact Or.inr h₁
  have hu (p : ℂ →ₗ[ℝ] ℝ) : ∃ c : ℝ, (fun x ↦ p (z x)) = c • q := by
    apply real_line hM hq hp hs h h₁
    · intro x
      rw [hzπ, ← Complex.real_smul, map_smul, smul_eq_mul]
    funext x
    have hv := congrArg p (congrFun he x)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      ← Complex.real_smul, map_smul, t] using hv
  obtain ⟨a, ha⟩ := hu Complex.reLm
  obtain ⟨b, hb⟩ := hu Complex.imLm
  let c := (a : ℂ) + b * Complex.I
  let v (x) := (q x : ℂ)
  have hc : z = c • v := by
    funext x
    apply Complex.ext
    · simpa [c, v] using congrFun ha x
    · simpa [c, v] using congrFun hb x
  have hv : M.map ((↑) : ℝ → ℂ) *ᵥ v = (s : ℂ) • v := by
    funext x
    have hw := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hs x)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, v,
      Complex.ofReal_sum, Complex.ofReal_mul] using hw
  have hw : M.map ((↑) : ℝ → ℂ) *ᵥ z = (s : ℂ) • z := by
    rw [hc, mulVec_smul, hv, smul_comm]
  exact Or.inl ⟨Complex.ofReal_injective (smul_left_injective ℂ hz (he.symm.trans hw)), c, hc⟩

/-- If `⟨f, M f⟩ ≤ u ‖f‖²` for all real functions `f` of parity `ε`, then every eigenvalue of `M` at
a nonzero complex eigenvector of parity `ε` is real and at most `u`. -/
theorem parity_eigenvalue_le (hM : M.IsHermitian) {u : ℝ}
    (h : ∀ f : X → ℝ, (∀ x, f (π x) = ε * f x) → form M f ≤ u * ∑ x, f x ^ 2)
    {z : X → ℂ} {μ : ℂ} (hz : z ≠ 0) (hzπ : ∀ x, z (π x) = ε * z x)
    (he : M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z) :
    ∃ t : ℝ, μ = t ∧ t ≤ u := by
  classical
  obtain ⟨i, rfl, _⟩ := hM.eq_eigenvalue_of_complex hz he
  refine ⟨hM.eigenvalues i, rfl, ?_⟩
  by_contra! hlt
  have hp (p : ℂ →ₗ[ℝ] ℝ) : ∀ x, p (z x) = 0 := by
    let f (x) := p (z x)
    have hs (x) : f (π x) = ε * f x := by
      rw [show f (π x) = p (z (π x)) from rfl, hzπ, ← Complex.real_smul, map_smul]
      rfl
    have hm : M *ᵥ f = hM.eigenvalues i • f := by
      funext x
      have hv := congrArg p (congrFun he x)
      simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum,
        ← Complex.real_smul, map_smul, f] using hv
    have hu := h f hs
    have hf : form M f = hM.eigenvalues i * ∑ x, f x ^ 2 := by
      rw [form, hm, mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [hf] at hu
    intro x
    by_contra hh
    have ht : 0 < ∑ y, f y ^ 2 :=
      sum_pos' (fun y _ ↦ sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hh⟩
    exact (mul_lt_mul_of_pos_right hlt ht).not_ge hu
  exact hz (funext fun x ↦ Complex.ext (hp Complex.reLm x) (hp Complex.imLm x))

end LGT.Ising.Boundary
