/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Propagator
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The spreading of a flux under the dynamics

Let `H = d + Σ_k (A_k + A_k†)` be one of the operators of `LGT.FluxTail.HopData` on `ℓ²(X)`: a
diagonal term `d`, bounded or not, and weighted permutations, `(A_k ψ)(x) = c_k(x) ψ(σ_k x)`,
`|c_k| ≤ B_k`. Let `f` be a bounded real function on `X` that the permutation `σ_k` changes by at
most `w_k`. Every solution `u` of `u' = -i H u` in `ℓ²(X)` satisfies

`‖e^f u(t)‖ ≤ exp(2 |t| Σ_k B_k sinh w_k) ‖e^f u(0)‖`

(`LGT.FluxTail.norm_weight_le`). The diagonal term commutes with `e^f` and does not enter, nor does
a term that leaves `f` unchanged. For `f` a function of the flux of one link, only the terms that
contain this link contribute: the flux of a link spreads at a rate that depends neither on the
size of the lattice, nor on the electric energy, nor on the energy of the state.

With `f` a ramp of slope one between the heights `a` and `a + D`, the state that starts below the
height `a` is found above `a + D` with amplitude at most `exp(2 |t| sinh(1) v - D)`, `v` the sum of
the `B_k` over the terms that move the height (`LGT.FluxTail.norm_cut_le_of_support`). For the
dynamics `U(t) = e^{-i t H}` of `LGTLean/Reduction/Propagator.lean` this holds for every initial
state below the height `a`, whether or not it has a finite energy
(`LGT.FluxTail.norm_cut_propagator_le`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.weight` — the multiplication by `e^f`.

## Main results

* `LGT.FluxTail.abs_im_inner_weight_le` — the commutator of the hopping with a weight.
* `LGT.FluxTail.norm_weight_le` — **the growth of a weight under the dynamics**.
* `LGT.FluxTail.norm_cut_le_of_support`, `LGT.FluxTail.norm_cut_propagator_le`,
  `LGT.FluxTail.IsFluxCoordinate.norm_cut_propagator_le` — **the spreading of a flux**.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace FluxTail

variable {X K : Type*} [Fintype K]

/-! ### A bound of Grönwall type -/

/-- A nonnegative function whose derivative is at most `2κ` times itself in absolute value grows
at most as `e^{2κ|t|}`. -/
theorem le_exp_mul_of_abs_deriv_le {N N' : ℝ → ℝ} {κ : ℝ} (hN : ∀ t, HasDerivAt N (N' t) t)
    (h : ∀ t, |N' t| ≤ 2 * κ * N t) (t : ℝ) : N t ≤ Real.exp (2 * κ * |t|) * N 0 := by
  rcases le_total 0 t with ht | ht
  · have hanti : Antitone fun s ↦ Real.exp (-(2 * κ) * s) * N s := by
      refine antitone_of_hasDerivAt_nonpos (f' := fun s ↦
        Real.exp (-(2 * κ) * s) * (N' s - 2 * κ * N s)) (fun s ↦ ?_) fun s ↦ ?_
      · refine (((hasDerivAt_id s).const_mul (-(2 * κ))).exp.mul (hN s)).congr_deriv ?_
        simp only [id]
        ring
      · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [(abs_le.1 (h s)).2])
    have h1 := hanti ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h1
    rw [abs_of_nonneg ht]
    calc N t = Real.exp (2 * κ * t) * (Real.exp (-(2 * κ) * t) * N t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  · have hmono : Monotone fun s ↦ Real.exp (2 * κ * s) * N s := by
      refine monotone_of_hasDerivAt_nonneg (f' := fun s ↦
        Real.exp (2 * κ * s) * (N' s + 2 * κ * N s)) (fun s ↦ ?_) fun s ↦ ?_
      · refine (((hasDerivAt_id s).const_mul (2 * κ)).exp.mul (hN s)).congr_deriv ?_
        simp only [id]
        ring
      · exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.1 (h s)).1])
    have h1 := hmono ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h1
    rw [abs_of_nonpos ht]
    calc N t = Real.exp (2 * κ * -t) * (Real.exp (2 * κ * t) * N t) := by
          rw [← mul_assoc, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-! ### Weights -/

/-- The multiplication by `e^f` on `ℓ²(X)`, for a function `f ≤ C`. -/
def weight (f : X → ℝ) {C : ℝ} (hf : ∀ x, f x ≤ C) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ Real.exp (f x)) (Real.exp C) fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (hf x)

@[simp]
theorem weight_apply (f : X → ℝ) {C : ℝ} (hf : ∀ x, f x ≤ C) (ψ : ℓ²(X, ℂ)) (x : X) :
    weight f hf ψ x = (Real.exp (f x) : ℂ) * ψ x :=
  mulOp_apply _ _ _ _ _

theorem isSelfAdjoint_weight (f : X → ℝ) {C : ℝ} (hf : ∀ x, f x ≤ C) :
    IsSelfAdjoint (weight f hf) :=
  isSelfAdjoint_mulOp _ _ _

omit [Fintype K] in
/-- **The commutator of a weighted permutation with a weight.** If `σ` changes `f` by at most `w`,
the imaginary part of `⟨e^f χ, e^f (A + A†) χ⟩` is at most `2 |C'| sinh(w) ‖e^f χ‖²`. -/
theorem abs_im_inner_hop_le {f : X → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C) (c : X → ℂ) {C' : ℝ}
    (hc : ∀ x, ‖c x‖ ≤ C') (σ : Equiv.Perm X) {w : ℝ} (hw : ∀ x, |f (σ x) - f x| ≤ w)
    (χ : ℓ²(X, ℂ)) :
    |(inner ℂ (weight f hf χ) (weight f hf ((hopOp c hc σ +
        ContinuousLinearMap.adjoint (hopOp c hc σ)) χ))).im| ≤
      2 * |C'| * Real.sinh w * ‖weight f hf χ‖ ^ 2 := by
  set W := weight f hf with hW
  set ξ := W χ with hξ
  have hexp : ∀ (s : ℝ), |s| ≤ 1 → ∀ x, ‖c x * (Real.exp (s * (f x - f (σ x))) : ℂ)‖ ≤
      C' * Real.exp w := fun s hs x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hc x) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hc x))
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul hs (hw x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- the two terms, written for the weighted state
  set A₁ := hopOp _ (hexp 1 (by simp)) σ with hA₁
  set A₂ := hopOp _ (hexp (-1) (by simp)) σ with hA₂
  have h1 : W (hopOp c hc σ χ) = A₁ ξ := lp.ext <| funext fun x ↦ by
    rw [hW, weight_apply, hopOp_apply, hA₁, hopOp_apply, hξ, hW, weight_apply, one_mul,
      Real.exp_sub]
    have h0 : Complex.exp (f (σ x)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
  have h2 : ∀ η, hopOp c hc σ (W η) = W (A₂ η) := fun η ↦ lp.ext <| funext fun x ↦ by
    rw [hopOp_apply, hW, weight_apply, weight_apply, hA₂, hopOp_apply, neg_one_mul, neg_sub,
      Real.exp_sub]
    have h0 : Complex.exp (f x) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
  have h3 : inner ℂ ξ (W (ContinuousLinearMap.adjoint (hopOp c hc σ) χ)) =
      conj (inner ℂ ξ (A₂ ξ)) := by
    have hWs : ∀ a b : ℓ²(X, ℂ), inner ℂ a (W b) = inner ℂ (W a) b := fun a b ↦
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_weight f hf)) a b).symm
    rw [hWs, ContinuousLinearMap.adjoint_inner_right, h2, ← hWs, ← hξ, inner_conj_symm]
  -- their difference
  have hdiff : ‖(A₁ - A₂) ξ‖ ≤ 2 * |C'| * Real.sinh w * ‖ξ‖ := by
    have hw0 : ∀ x : X, 0 ≤ w := fun x ↦ (abs_nonneg _).trans (hw x)
    have hc2 : ∀ x, ‖c x * ((2 * Real.sinh (f x - f (σ x)) : ℝ) : ℂ)‖ ≤
        2 * |C'| * Real.sinh w := fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two' ℝ),
        Real.abs_sinh]
      have hs : Real.sinh |f x - f (σ x)| ≤ Real.sinh w :=
        Real.sinh_le_sinh.2 (by rw [abs_sub_comm]; exact hw x)
      have hs0 : 0 ≤ Real.sinh |f x - f (σ x)| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
      have := mul_le_mul ((hc x).trans (le_abs_self C')) hs hs0 (abs_nonneg C')
      linarith
    have heq : (A₁ - A₂) ξ = hopOp _ hc2 σ ξ := lp.ext <| funext fun x ↦ by
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hA₁, hA₂, hopOp_apply, hopOp_apply, hopOp_apply,
        Real.sinh_eq, neg_one_mul, one_mul]
      push_cast
      ring
    rw [heq]
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · have h0 : ∀ a : ℓ²(X, ℂ), a = 0 := fun a ↦ lp.ext <| funext fun x ↦ (hX.false x).elim
      rw [h0 ξ, map_zero]
      simp
    · refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_hopOp_le _ _ _).trans_eq (abs_of_nonneg ?_))
          (norm_nonneg _))
      have := Real.sinh_nonneg_iff.2 (hw0 x₀)
      positivity
  rw [add_apply, map_add, inner_add_right, h1, h3, Complex.add_im, Complex.conj_im,
    ← sub_eq_add_neg, ← Complex.sub_im, ← inner_sub_right, ← sub_apply]
  refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖ξ‖ * ‖(A₁ - A₂) ξ‖ ≤ ‖ξ‖ * (2 * |C'| * Real.sinh w * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
    _ = _ := by ring

variable (𝓗 : HopData X K)

/-- **The commutator of the hopping with a weight.** If the permutation `σ_k` changes `f` by at
most `w_k`, then `|Im ⟨e^f χ, e^f T χ⟩| ≤ 2 Σ_k B_k sinh(w_k) ‖e^f χ‖²`. -/
theorem abs_im_inner_weight_le {f : X → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C) {w : K → ℝ}
    (hw : ∀ k x, |f (𝓗.perm k x) - f x| ≤ w k) (χ : ℓ²(X, ℂ)) :
    |(inner ℂ (weight f hf χ) (weight f hf (hoppingPart 𝓗 χ))).im| ≤
      (2 * ∑ k, |𝓗.bound k| * Real.sinh (w k)) * ‖weight f hf χ‖ ^ 2 := by
  rw [hoppingPart, sum_apply, map_sum, inner_sum, Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦
    (abs_im_inner_hop_le hf _ (𝓗.norm_coeff_le k) (𝓗.perm k) (hw k) χ).trans_eq (by ring)

/-- **The growth of a weight under the dynamics.** Let `u` solve `u' = -i H u` in `ℓ²(X)`, and let
`f ≤ C` be a function that the permutation of the `k`-th hopping term changes by at most `w_k`.
Then `‖e^f u(t)‖ ≤ exp(2 |t| Σ_k B_k sinh(w_k)) ‖e^f u(0)‖`. The diagonal term does not enter. -/
theorem norm_weight_le {f : X → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C) {w : K → ℝ}
    (hw : ∀ k x, |f (𝓗.perm k x) - f x| ≤ w k) {u h : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t) (hh : ∀ t x, h t x = 𝓗.act (u t) x) (t : ℝ) :
    ‖weight f hf (u t)‖ ≤
      Real.exp (2 * (∑ k, |𝓗.bound k| * Real.sinh (w k)) * |t|) * ‖weight f hf (u 0)‖ := by
  set κ := ∑ k, |𝓗.bound k| * Real.sinh (w k) with hκ
  set W := weight f hf with hW
  -- the diagonal term gives a real number
  have hreal : ∀ s, (inner ℂ (W (u s)) (W (h s - hoppingPart 𝓗 (u s)))).im = 0 := fun s ↦ by
    have hsum := lp.hasSum_inner (𝕜 := ℂ) (W (u s)) (W (h s - hoppingPart 𝓗 (u s)))
    refine (Complex.hasSum_im hsum).unique ?_
    have h0 : ∀ x, (inner ℂ (W (u s) x) (W (h s - hoppingPart 𝓗 (u s)) x)).im = 0 := fun x ↦ by
      have h1 : (h s - hoppingPart 𝓗 (u s) : ℓ²(X, ℂ)) x = 𝓗.diag x * u s x := by
        rw [lp.coeFn_sub, Pi.sub_apply, hh, act_eq, add_sub_cancel_right]
      rw [hW, weight_apply, weight_apply, h1, RCLike.inner_apply]
      have h2 : (Real.exp (f x) : ℂ) * (𝓗.diag x * u s x) * conj ((Real.exp (f x) : ℂ) * u s x) =
          ((Real.exp (f x) ^ 2 * 𝓗.diag x * ‖u s x‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_ofReal]
        have h3 := Complex.mul_conj' (u s x)
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        linear_combination (Real.exp (f x) : ℂ) ^ 2 * 𝓗.diag x * h3
      rw [h2, Complex.ofReal_im]
    simp only [h0]
    exact hasSum_zero
  have hderiv : ∀ s, HasDerivAt (fun s ↦ ‖W (u s)‖ ^ 2)
      (2 * (inner ℂ (W (u s)) (W (hoppingPart 𝓗 (u s)))).im) s := fun s ↦ by
    have h1 : HasDerivAt (fun s ↦ W (u s)) (W (-Complex.I • h s)) s :=
      (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    let : InnerProductSpace ℝ ℓ²(X, ℂ) := InnerProductSpace.rclikeToReal ℂ _
    refine h1.norm_sq.congr_deriv ?_
    rw [real_inner_eq_re_inner ℂ, map_smul, inner_smul_right]
    have h2 : (inner ℂ (W (u s)) (W (h s))).im =
        (inner ℂ (W (u s)) (W (hoppingPart 𝓗 (u s)))).im := by
      have h3 := hreal s
      rw [map_sub, inner_sub_right, Complex.sub_im] at h3
      linarith
    rw [← h2]
    simp
  have hbound : ∀ s, |2 * (inner ℂ (W (u s)) (W (hoppingPart 𝓗 (u s)))).im| ≤
      2 * (2 * κ) * ‖W (u s)‖ ^ 2 := fun s ↦ by
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_im_inner_weight_le 𝓗 hf hw _) zero_le_two
  have h := le_exp_mul_of_abs_deriv_le hderiv hbound t
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans_eq ?_)
  rw [mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-! ### Ramps -/

/-- The ramp of slope one in the height `m`, zero below `a` and `D` above `a + D`. -/
def climb (m : X → ℤ) (a : ℤ) (D : ℕ) (x : X) : ℝ :=
  ((max 0 (min (m x - a) D) : ℤ) : ℝ)

theorem climb_le (m : X → ℤ) (a : ℤ) (D : ℕ) (x : X) : climb m a D x ≤ D := by
  have h : max 0 (min (m x - a) D) ≤ (D : ℤ) := max_le (by positivity) (min_le_right _ _)
  exact (Int.cast_le (R := ℝ)).2 h |>.trans_eq (Int.cast_natCast D)

theorem climb_nonneg (m : X → ℤ) (a : ℤ) (D : ℕ) (x : X) : 0 ≤ climb m a D x := by
  have h : 0 ≤ max 0 (min (m x - a) D) := le_max_left _ _
  exact Int.cast_nonneg h

theorem climb_of_lt {m : X → ℤ} {a : ℤ} {D : ℕ} {x : X} (h : m x < a) : climb m a D x = 0 := by
  rw [climb, max_eq_left ((min_le_left _ _).trans (by linarith)), Int.cast_zero]

theorem climb_of_le {m : X → ℤ} {a : ℤ} {D : ℕ} {x : X} (h : a + D ≤ m x) :
    climb m a D x = D := by
  rw [climb, min_eq_right (by linarith), max_eq_right (by positivity), Int.cast_natCast]

/-- The ramp changes by at most the change of the height. -/
theorem abs_climb_sub_le (m : X → ℤ) (a : ℤ) (D : ℕ) (x y : X) :
    |climb m a D y - climb m a D x| ≤ |(m y - m x : ℤ)| := by
  rw [climb, climb, ← Int.cast_sub, ← Int.cast_abs, Int.cast_le]
  calc |max 0 (min (m y - a) (D : ℤ)) - max 0 (min (m x - a) (D : ℤ))|
      ≤ max |(0 : ℤ) - 0| |min (m y - a) (D : ℤ) - min (m x - a) (D : ℤ)| :=
        abs_max_sub_max_le_max _ _ _ _
    _ ≤ max |(0 : ℤ) - 0| (max |m y - a - (m x - a)| |(D : ℤ) - D|) :=
        max_le_max le_rfl (abs_min_sub_min_le_max _ _ _ _)
    _ = |m y - m x| := by simp

/-- **The spreading of a flux.** Let `u` solve `u' = -i H u` in `ℓ²(X)`, let the permutations of
the hopping terms change the height `m` by at most one, and let `v` be at least the sum of the
bounds `B_k` over the terms that change the height at all. If `u(0)` is supported below the height
`a`, the part of `u(t)` above the height `a + D` has norm at most
`exp(2 sinh(1) v |t| - D) ‖u(0)‖`. -/
theorem norm_cut_le_of_support {m : X → ℤ} (hm : ∀ k x, |m (𝓗.perm k x) - m x| ≤ 1) {v : ℝ}
    {S : Finset K} (hS : ∀ k ∉ S, ∀ x, m (𝓗.perm k x) = m x) (hv : ∑ k ∈ S, |𝓗.bound k| ≤ v)
    {u h : ℝ → ℓ²(X, ℂ)} (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t x, h t x = 𝓗.act (u t) x) {a : ℤ} (h0 : ∀ x, a ≤ m x → u 0 x = 0) (D : ℕ) (t : ℝ) :
    ‖cut {x | a + D ≤ m x} (u t)‖ ≤ Real.exp (2 * Real.sinh 1 * v * |t| - D) * ‖u 0‖ := by
  classical
  set f := climb m a D with hf
  have hfD : ∀ x, f x ≤ D := climb_le m a D
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hw : ∀ k x, |f (𝓗.perm k x) - f x| ≤ if k ∈ S then 1 else 0 := fun k x ↦ by
    split_ifs with hk
    · exact (abs_climb_sub_le m a D x _).trans (by exact_mod_cast hm k x)
    · rw [hf, climb, climb, hS k hk, sub_self, abs_zero]
  have h1 := norm_weight_le 𝓗 hfD hw hu hh t
  have hκ : ∑ k, |𝓗.bound k| * Real.sinh (if k ∈ S then 1 else 0) ≤ Real.sinh 1 * v := by
    have : ∀ k, |𝓗.bound k| * Real.sinh (if k ∈ S then 1 else 0) =
        if k ∈ S then |𝓗.bound k| * Real.sinh 1 else 0 := fun k ↦ by split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hv hsinh.le
  have h2 : weight f hfD (u 0) = u 0 := lp.ext <| funext fun x ↦ by
    rw [weight_apply]
    rcases lt_or_ge (m x) a with hx | hx
    · rw [hf, climb_of_lt hx, Real.exp_zero, Complex.ofReal_one, one_mul]
    · rw [h0 x hx, mul_zero]
  have h3 : Real.exp D * ‖cut {x | a + D ≤ m x} (u t)‖ ≤ ‖weight f hfD (u t)‖ := by
    rw [← abs_of_pos (Real.exp_pos (D : ℝ)), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul]
    refine lp.norm_mono two_ne_zero fun x ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, weight_apply]
    by_cases hx : x ∈ {x | a + D ≤ m x}
    · rw [cut_apply_of_mem hx, hf, climb_of_le hx, smul_eq_mul]
    · rw [cut_apply_of_notMem hx, smul_zero, norm_zero]
      positivity
  rw [h2] at h1
  have h4 : Real.exp D * ‖cut {x | a + D ≤ m x} (u t)‖ ≤
      Real.exp (2 * Real.sinh 1 * v * |t|) * ‖u 0‖ := by
    refine h3.trans (h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)))
    have := mul_le_mul_of_nonneg_right hκ (abs_nonneg t)
    linarith
  rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h4

/-- **The spreading of a flux under the dynamics** `U(t) = e^{-i t H}`. Let the permutations of the
hopping terms change the height `m` by at most one, and let `v` be at least the sum of the bounds
`B_k` over the terms that change the height at all. For every state `ψ ∈ ℓ²(X)` supported below the
height `a`, the part of `U(t) ψ` above the height `a + D` has norm at most
`exp(2 sinh(1) v |t| - D) ‖ψ‖`. The diagonal term need not be bounded on the support of `ψ`: the
states in its domain are dense, and both sides are continuous in `ψ`. -/
theorem norm_cut_propagator_le {m : X → ℤ} (hm : ∀ k x, |m (𝓗.perm k x) - m x| ≤ 1) {v : ℝ}
    {S : Finset K} (hS : ∀ k ∉ S, ∀ x, m (𝓗.perm k x) = m x) (hv : ∑ k ∈ S, |𝓗.bound k| ≤ v)
    {a : ℤ} {ψ : ℓ²(X, ℂ)} (h0 : ∀ x, a ≤ m x → ψ x = 0) (D : ℕ) (t : ℝ) :
    ‖cut {x | a + D ≤ m x} (𝓗.propagator t ψ)‖ ≤
      Real.exp (2 * Real.sinh 1 * v * |t| - D) * ‖ψ‖ := by
  have key : ∀ χ : ℓ²(X, ℂ), ‖cut {x | a + D ≤ m x} (𝓗.propagator t (cut {x | m x < a} χ))‖ ≤
      Real.exp (2 * Real.sinh 1 * v * |t| - D) * ‖cut {x | m x < a} χ‖ := by
    refine isClosed_property (UniformTrotter.IsMul.dense_domain 𝓗.diag).denseRange_val
      (isClosed_le ?_ ?_) ?_
    · exact ((cut _).continuous.comp ((𝓗.propagator t).continuous.comp (cut _).continuous)).norm
    · exact (cut _).continuous.norm.const_mul _
    · rintro ⟨χ, φ, hφ⟩
      obtain ⟨h, hh⟩ := HopData.exists_act_iff.2 (UniformTrotter.IsMul.exists_iff.1
        ⟨cut {x | m x < a} φ, (fun x ↦ by
          by_cases hx : x ∈ {x | m x < a}
          · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hφ]
          · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx, mul_zero] :
          UniformTrotter.IsMul 𝓗.diag (cut {x | m x < a} χ) (cut {x | m x < a} φ))⟩)
      have h1 := norm_cut_le_of_support 𝓗 hm hS hv (HopData.hasDerivAt_propagator hh)
        (HopData.propagator_act hh) (a := a) (fun x hx ↦ by
          rw [propagator_zero]
          exact cut_apply_of_notMem (by simpa using hx) χ) D t
      rwa [propagator_zero] at h1
  have hψ : cut {x | m x < a} ψ = ψ := lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ {x | m x < a}
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, h0 x (by simpa using hx)]
  simpa only [hψ] using key ψ

variable {𝓗} in
/-- **The spreading of the flux of a link**, for a flux coordinate `m` in the sense of
`LGT.FluxTail.IsFluxCoordinate`, `v` the total bound of the terms that change it. For every state
`ψ ∈ ℓ²(X)` supported on `|m| < a`, whatever its energy, the part of `U(t) ψ` with `|m| ≥ a + D` has
norm at most `√2 exp(2 sinh(1) v |t| - D) ‖ψ‖`. -/
theorem IsFluxCoordinate.norm_cut_propagator_le {m : X → ℤ} {c v : ℝ}
    (h : IsFluxCoordinate 𝓗 m c v) {a : ℤ} {ψ : ℓ²(X, ℂ)} (h0 : ∀ x, a ≤ |m x| → ψ x = 0) (D : ℕ)
    (t : ℝ) : ‖cut {x | a + D ≤ |m x|} (𝓗.propagator t ψ)‖ ≤
      √2 * Real.exp (2 * Real.sinh 1 * v * |t| - D) * ‖ψ‖ := by
  obtain ⟨S, hS, hv⟩ := h.exists_sum_le
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rw [show cut {x | a + D ≤ |m x|} (𝓗.propagator t ψ) = 0 from
      lp.ext <| funext fun x ↦ hX.elim x, norm_zero]
    positivity
  have hv' : ∑ k ∈ S, |𝓗.bound k| ≤ v := le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦
    abs_of_nonneg ((norm_nonneg _).trans (𝓗.norm_coeff_le k x₀)))) hv
  have hp := FluxTail.norm_cut_propagator_le 𝓗 (m := m)
    (fun k x ↦ by rw [abs_sub_comm]; exact h.abs_sub_le k x) hS hv'
    (fun x hx ↦ h0 x (hx.trans (le_abs_self _))) D t
  have hm := FluxTail.norm_cut_propagator_le 𝓗 (m := fun x ↦ -m x)
    (fun k x ↦ by rw [neg_sub_neg]; exact h.abs_sub_le k x) (fun k hk x ↦ by rw [hS k hk x]) hv'
    (fun x hx ↦ h0 x (hx.trans (neg_le_abs _))) D t
  have hsq := norm_sq_cut_le_sum (L := Bool) (B := {x | a + D ≤ |m x|})
    (S := fun i ↦ {x | a + D ≤ if i then m x else -m x}) (fun x hx ↦ by
      rcases le_abs.1 (show a + D ≤ |m x| from hx) with h1 | h1
      · exact ⟨true, by simpa using h1⟩
      · exact ⟨false, by simpa using h1⟩) (𝓗.propagator t ψ)
  rw [Fintype.sum_bool] at hsq
  simp only [ite_true, Bool.false_eq_true, ite_false] at hsq
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_assoc, mul_pow, Real.sq_sqrt zero_le_two]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hm 2]

end FluxTail

end LGT
