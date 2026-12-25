/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTailDynamics

/-!
# Exponential tails for operators that shift a coordinate

The tail theorem of `LGT.FluxTail.tsum_tail_le` is about hopping terms given by permutations of the
configurations, as for `U(1)` links. The link variable of a nonabelian group is not a permutation of
the representation basis: it is a sum over representations with Clebsch–Gordan coefficients. What
survives is that every entry of the link variable shifts the weight of the representation, the
coordinate `m = 2 L_z` for `SU(2)`, by a definite amount.

Let `H = d + Σ_k (A_k + A_k†)` on `ℓ²(X)`, with an unbounded real diagonal term `d` and bounded
operators `A_k` that shift a coordinate `m : X → ℤ` by `l_k`: `A_k` maps functions supported on
`m = n` to functions supported on `m = n + l_k` (`LGT.FluxTail.IsShift`). If every state supported
on `m > Λ₀` has energy at least `E₀ + δ`, then on a low-energy window of width `ω < δ`

`‖1_{Λ₀ + M ≤ m} ψ‖ ≤ 2 e^{-s M} ‖ψ‖`, for `4 Σ_k ‖A_k‖ (2 cosh(s l_k) - 2) ≤ δ - ω`

(`LGT.FluxTail.tsum_tail_le_of_shift`). Terms with `l_k = 0` do not enter the condition, whatever
their norm. The proof is the weighted energy estimate of Agmon: for the weight `G` of
`LGT.FluxTail.expWeight`, a function of `m`, the double commutator of `G` with `A_k` is
`(G(m) - G(m - l_k))² A_k`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.IsShift` — a bounded operator that shifts the coordinate `m` by `l`.

## Main results

* `LGT.FluxTail.re_commutator_le` — the double commutator of the weight.
* `LGT.FluxTail.weighted_gap_le` — the weighted energy inequality, with no condition on the domain
  of the unbounded term.
* `LGT.FluxTail.tsum_tail_le_of_shift` — **the exponential tail bound**.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace FluxTail

variable {X K : Type*}

/-- **A bounded operator that shifts the coordinate `m` by `l`**: `A g(m) = g(m - l) A` for every
bounded function `g`. -/
def IsShift (m : X → ℤ) (l : ℤ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop :=
  ∀ (g : ℤ → ℝ) (C : ℝ) (hg : ∀ n, |g n| ≤ C) (ψ : ℓ²(X, ℂ)),
    A (mulOp (fun x ↦ g (m x)) C (fun _ ↦ hg _) ψ) =
      mulOp (fun x ↦ g (m x - l)) C (fun _ ↦ hg _) (A ψ)

/-! ### The double commutator -/

section Commutator

variable {s : ℝ} (hs : 0 ≤ s) {m : X → ℤ} (Λ₀ : ℤ) (M : ℕ)

include hs

/-- **The double commutator of the weight** `G`, a function of `m`, with an operator `A` that shifts
`m` by `l`: `⟨G ψ, (A + A†) G ψ⟩ - re ⟨G² ψ, (A + A†) ψ⟩ = - re ⟨ψ, (G(m) - G(m - l))² A ψ⟩`, at
most `‖A‖ (2 cosh(s l) - 2) ‖(G + 1) ψ‖²`. -/
theorem re_commutator_le {l : ℤ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {β : ℝ} (hA : ‖A‖ ≤ β)
    (hsh : IsShift m l A) (ψ : ℓ²(X, ℂ)) :
    (inner ℂ (mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) ψ)
        ((A + ContinuousLinearMap.adjoint A)
          (mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) ψ))).re -
      (inner ℂ (mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M)
          (mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) ψ))
        ((A + ContinuousLinearMap.adjoint A) ψ)).re ≤
      β * (2 * Real.cosh (s * l) - 2) *
        (‖mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) ψ‖ + ‖ψ‖) ^ 2 := by
  set T := mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) with hT
  set m' : X → ℤ := fun x ↦ m x - l with hm'
  set T' := mulOp (expWeight s m' Λ₀ M) _ (abs_expWeight_le hs m' Λ₀ M) with hT'
  have hTT : ∀ χ, A (T χ) = T' (A χ) := fun χ ↦
    hsh (expWeight s id Λ₀ M) _ (abs_expWeight_le hs id Λ₀ M) χ
  have hβ : 0 ≤ β := (norm_nonneg A).trans hA
  have hθ : 0 ≤ 2 * Real.cosh (s * l) - 2 := by linarith [Real.one_le_cosh (s * l)]
  set a := A ψ with ha
  -- the four inner products
  have e1 : (inner ℂ (T ψ) ((A + ContinuousLinearMap.adjoint A) (T ψ))).re =
      (inner ℂ (T ψ) (T' a)).re + (inner ℂ (T' a) (T ψ)).re := by
    rw [add_apply, inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right, hTT]
  have e2 : (inner ℂ (T (T ψ)) ((A + ContinuousLinearMap.adjoint A) ψ)).re =
      (inner ℂ (T (T ψ)) a).re + (inner ℂ (T' (T' a)) ψ).re := by
    rw [add_apply, inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right, hTT,
      hTT]
  have hre : ∀ u v : ℓ²(X, ℂ), HasSum (fun x ↦ (conj (u x) * v x).re) (inner ℂ u v).re :=
    fun u v ↦ by
      have h := Complex.hasSum_re (lp.hasSum_inner u v)
      convert h using 2 with x
      rw [mul_comm]
      rfl
  have hsum := (((hre (T ψ) (T' a)).add (hre (T' a) (T ψ))).sub
    ((hre (T (T ψ)) a).add (hre (T' (T' a)) ψ)))
  rw [← e1, ← e2] at hsum
  have hhol := lp.tsum_mul_le_mul_norm (p := 2) (q := 2) (by
    simpa using Real.HolderConjugate.two_two) (T ψ + ψ) (T' a + a)
  have hle := hasSum_le (fun x ↦ ?_) hsum (hhol.1.hasSum.mul_left (2 * Real.cosh (s * l) - 2))
  · refine hle.trans ?_
    have hAF : ‖T' a + a‖ ≤ β * ‖T ψ + ψ‖ := by
      rw [← hTT, ha, ← map_add]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hF : ‖T ψ + ψ‖ ^ 2 ≤ (‖T ψ‖ + ‖ψ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    calc (2 * Real.cosh (s * l) - 2) * ∑' x, ‖(T ψ + ψ) x‖ * ‖(T' a + a) x‖
        ≤ (2 * Real.cosh (s * l) - 2) * (‖T ψ + ψ‖ * (β * ‖T ψ + ψ‖)) :=
          mul_le_mul_of_nonneg_left (hhol.2.trans
            (mul_le_mul_of_nonneg_left hAF (norm_nonneg _))) hθ
      _ = β * (2 * Real.cosh (s * l) - 2) * ‖T ψ + ψ‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (mul_nonneg hβ hθ)
  -- the pointwise bound
  · have hx1 : (T ψ + ψ) x = ((Real.exp (ramp s m Λ₀ M x) : ℝ) : ℂ) * ψ x := by
      rw [lp.coeFn_add, Pi.add_apply, hT, mulOp_apply, expWeight]
      push_cast
      ring
    have hx2 : (T' a + a) x = ((Real.exp (ramp s m' Λ₀ M x) : ℝ) : ℂ) * a x := by
      rw [lp.coeFn_add, Pi.add_apply, hT', mulOp_apply, expWeight]
      push_cast
      ring
    rw [hx1, hx2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hsq := sq_exp_sub_exp_le (abs_ramp_sub_ramp_le hs m Λ₀ M (m' := m') (w := |(l : ℝ)|)
      (x := x) (y := x) (by simp [hm']))
    have hcosh : Real.cosh (s * |(l : ℝ)|) = Real.cosh (s * l) := by
      rw [← Real.cosh_abs (s * l), abs_mul, abs_of_nonneg hs]
    rw [hcosh] at hsq
    have hexp : (conj ((T ψ) x) * (T' a) x).re + (conj ((T' a) x) * (T ψ) x).re -
        ((conj ((T (T ψ)) x) * a x).re + (conj ((T' (T' a)) x) * ψ x).re) =
        -((Real.exp (ramp s m Λ₀ M x) - Real.exp (ramp s m' Λ₀ M x)) ^ 2 *
          (conj (ψ x) * a x).re) := by
      simp only [hT, hT', mulOp_apply, expWeight, map_mul, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hexp]
    have habs : |(conj (ψ x) * a x).re| ≤ ‖ψ x‖ * ‖a x‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    calc -((Real.exp (ramp s m Λ₀ M x) - Real.exp (ramp s m' Λ₀ M x)) ^ 2 *
          (conj (ψ x) * a x).re)
        ≤ (Real.exp (ramp s m Λ₀ M x) - Real.exp (ramp s m' Λ₀ M x)) ^ 2 * (‖ψ x‖ * ‖a x‖) := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) (sq_nonneg _)
      _ ≤ Real.exp (ramp s m Λ₀ M x) * Real.exp (ramp s m' Λ₀ M x) *
          (2 * Real.cosh (s * l) - 2) * (‖ψ x‖ * ‖a x‖) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring

end Commutator

/-! ### The weighted energy inequality -/

/-- The finite truncations of a square-summable function converge to it. -/
theorem tendsto_cut (u : ℓ²(X, ℂ)) :
    Tendsto (fun S : Finset X ↦ cut (S : Set X) u) atTop (𝓝 u) := by
  classical
  have h := lp.hasSum_single (by norm_num) u
  refine h.congr fun S ↦ lp.ext <| funext fun x ↦ ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem (by simpa using hx), Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy.symm]
    · exact fun h ↦ (h hx).elim
  · rw [cut_apply_of_notMem (by simpa using hx)]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have : x ≠ y := fun h ↦ hx (h ▸ hy)
    simp [this]

theorem inner_cut (S : Finset X) (u v : ℓ²(X, ℂ)) :
    inner ℂ (cut (S : Set X) u) v = ∑ x ∈ S, conj (u x) * v x := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [cut_apply_of_mem (by simpa using hx)]
    exact mul_comm _ _
  · intro x hx
    rw [cut_apply_of_notMem (by simpa using hx), inner_zero_left]

/-- **The weighted energy inequality.** Let `φ = (d + V - E₀) ψ` with `d` real and unbounded and `V`
bounded, let `G` be a bounded real weight, and let every state of finite support in `{G ≠ 0}` have
energy at least `E₀ + δ`. Then
`δ ‖G ψ‖² ≤ re ⟨G ψ, G φ⟩ + re ⟨G ψ, V G ψ⟩ - re ⟨G² ψ, V ψ⟩`. The unbounded term has disappeared;
no summability of `d |G ψ|²` is assumed. -/
theorem weighted_gap_le {d : X → ℝ} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E₀ δ : ℝ} {G : X → ℝ} {C : ℝ}
    (hG : ∀ x, |G x| ≤ C)
    (hgap : ∀ (S : Finset X) (y : ℓ²(X, ℂ)), (∀ x ∉ S, y x = 0) → (∀ x, G x = 0 → y x = 0) →
      (E₀ + δ) * ‖y‖ ^ 2 ≤ ∑ x ∈ S, d x * ‖y x‖ ^ 2 + (inner ℂ y (V y)).re)
    {ψ φ : ℓ²(X, ℂ)} (hφ : ∀ x, φ x = d x * ψ x + V ψ x - E₀ * ψ x) :
    δ * ‖mulOp G C hG ψ‖ ^ 2 ≤ (inner ℂ (mulOp G C hG ψ) (mulOp G C hG φ)).re +
      ((inner ℂ (mulOp G C hG ψ) (V (mulOp G C hG ψ))).re -
        (inner ℂ (mulOp G C hG (mulOp G C hG ψ)) (V ψ)).re) := by
  set T := mulOp G C hG with hT
  have key : ∀ S : Finset X, δ * ‖cut (S : Set X) (T ψ)‖ ^ 2 ≤
      (inner ℂ (cut (S : Set X) (T ψ)) (T φ)).re +
        ((inner ℂ (cut (S : Set X) (T ψ)) (V (cut (S : Set X) (T ψ)))).re -
          (inner ℂ (cut (S : Set X) (T (T ψ))) (V ψ)).re) := fun S ↦ by
    have h0 := hgap S (cut (S : Set X) (T ψ))
      (fun x hx ↦ cut_apply_of_notMem (by simpa using hx) _) fun x hx ↦ by
        by_cases hS : x ∈ (S : Set X)
        · rw [cut_apply_of_mem hS, hT, mulOp_apply, hx, Complex.ofReal_zero, zero_mul]
        · exact cut_apply_of_notMem hS _
    have h1 : ‖cut (S : Set X) (T ψ)‖ ^ 2 = ∑ x ∈ S, ‖(T ψ) x‖ ^ 2 := by
      have h : (inner ℂ (cut (S : Set X) (T ψ)) (cut (S : Set X) (T ψ))).re =
          ‖cut (S : Set X) (T ψ)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [← h, inner_cut, Complex.re_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [cut_apply_of_mem (by simpa using hx), Complex.conj_mul']
      norm_cast
    have h2 : ∑ x ∈ S, d x * ‖cut (S : Set X) (T ψ) x‖ ^ 2 =
        (inner ℂ (cut (S : Set X) (T ψ)) (T φ)).re + E₀ * ‖cut (S : Set X) (T ψ)‖ ^ 2 -
          (inner ℂ (cut (S : Set X) (T (T ψ))) (V ψ)).re := by
      rw [h1, inner_cut, inner_cut, Complex.re_sum, Complex.re_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [cut_apply_of_mem (by simpa using hx)]
      simp only [hT, mulOp_apply, hφ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, map_mul,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im]
      ring
    rw [h2] at h0
    linarith
  have t1 := tendsto_cut (T ψ)
  have t2 := tendsto_cut (T (T ψ))
  refine le_of_tendsto_of_tendsto' (((t1.norm).pow 2).const_mul δ) ?_ key
  have r : ∀ {f : Finset X → ℂ} {z : ℂ}, Tendsto f atTop (𝓝 z) →
      Tendsto (fun S ↦ (f S).re) atTop (𝓝 z.re) := fun h ↦
    (Complex.continuous_re.tendsto _).comp h
  exact (r (t1.inner tendsto_const_nhds)).add ((r (t1.inner ((V.continuous.tendsto _).comp t1))).sub
    (r (t2.inner tendsto_const_nhds)))

/-! ### The tail bound -/

variable [Fintype K]

/-- **Exponential tails for operators that shift a coordinate.** Let
`H = d + Σ_k (A_k + A_k†)` on `ℓ²(X)`, with `d` real and unbounded and `A_k` an operator of norm at
most `β_k` that shifts the coordinate `m` by `l_k`. Let every state of finite support in `{Λ₀ < m}`
have energy at least `E₀ + δ`, and let `W` be a low-energy window of `H` of width `ω < δ` above
`E₀`. If `4 Σ_k β_k (2 cosh(s l_k) - 2) ≤ δ - ω`, then for every `M` and every `ψ ∈ W`
`‖1_{Λ₀ + M ≤ m} ψ‖ ≤ 2 e^{-s M} ‖ψ‖`. -/
theorem tsum_tail_le_of_shift {d : X → ℝ} {A : K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {β : K → ℝ}
    (hA : ∀ k, ‖A k‖ ≤ β k) {m : X → ℤ} {l : K → ℤ} (hsh : ∀ k, IsShift m (l k) (A k))
    {W : Submodule ℂ ℓ²(X, ℂ)} {E₀ ω δ s : ℝ}
    (hW : IsWindow (fun ψ x ↦ d x * ψ x +
      (∑ k, (A k + ContinuousLinearMap.adjoint (A k))) ψ x) W E₀ ω)
    (hω : ω < δ) (hs : 0 ≤ s) {Λ₀ : ℤ}
    (hgap : ∀ (S : Finset X) (y : ℓ²(X, ℂ)), (∀ x ∉ S, y x = 0) → (∀ x, y x ≠ 0 → Λ₀ < m x) →
      (E₀ + δ) * ‖y‖ ^ 2 ≤ ∑ x ∈ S, d x * ‖y x‖ ^ 2 +
        (inner ℂ y ((∑ k, (A k + ContinuousLinearMap.adjoint (A k))) y)).re)
    (hη : 4 * ∑ k, β k * (2 * Real.cosh (s * l k) - 2) ≤ δ - ω) (M : ℕ)
    {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ∑' x, {x | Λ₀ + M ≤ m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      (2 * Real.exp (-(s * M)) * ‖ψ‖) ^ 2 := by
  have hη0 : 0 ≤ ∑ k, β k * (2 * Real.cosh (s * l k) - 2) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg ((norm_nonneg _).trans (hA k))
      (by linarith [Real.one_le_cosh (s * l k)])
  refine tsum_tail_le_of_weight hs m Λ₀ M hω hη0 hη (fun χ hχ ↦ ?_) hψ
  obtain ⟨φ, hφW, hφ, hφx⟩ := hW χ hχ
  refine ⟨φ, hφW, hφ, (weighted_gap_le (abs_expWeight_le hs m Λ₀ M) (fun S y h1 h2 ↦
    hgap S y h1 fun x hx ↦ not_le.1 fun h ↦ hx (h2 x (expWeight_of_le m Λ₀ M h))) hφx).trans ?_⟩
  set T := mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) with hT
  refine add_le_add ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) ?_
  rw [sum_apply, sum_apply, inner_sum, inner_sum, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ re_commutator_le hs Λ₀ M (hA k) (hsh k) χ

end FluxTail

end LGT
