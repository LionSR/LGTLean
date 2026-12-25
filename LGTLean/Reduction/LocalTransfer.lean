/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateGap

/-!
# The energies of two sectors that differ by a local change

Let `H = d + T` be a diagonal operator plus weighted permutations of a set of configurations
(`LGT.FluxTail.HopData`), and let `ψ` be a normalized eigenvector in a set `S` of configurations
with the eigenvalue `E`. Let `τ` be a permutation of the configurations that maps the configurations
of `S` in a set `W` to a set `S'`, that changes the diagonal energy on `W` by `a(x)`, and that
commutes with all terms of `H` but those in a finite set `J`, up to phases of the basis states; the
terms of `J` have no matrix elements between the configurations of `W`, nor between those of
`τ(W)`. Then the least energy `E'` on `S'` satisfies

`E' ≤ E + ā + (Σ_{k ∈ J} b_k) √((1 - w)/w)`,

`w = Σ_{x ∈ W} |ψ(x)|²` the probability of `W`, `ā = Σ_{x ∈ W} a(x) |ψ(x)|² / w` the mean value of
`a` and `b_k` the bound of the term `k`
(`LGT.FluxTail.HopData.IsLocalTransfer.groundEnergy_le_mean`): it depends on the terms near the
change and on two mean values in the state `ψ`, on nothing else. For a gauge theory `τ` creates or
removes matter at some vertices, and flux on some links, which changes the static charges by a
finite amount.

*The argument.* The trial state is `ψ` restricted to `W` and transported by `τ`. Its energy is
`(E + ā) w` minus the matrix elements of the terms of `J` between the restrictions of `ψ` to `W` and
to the complement.

The statement is the library's own and mentions no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.FluxTail.HopData.IsLocalTransfer` — the permutations `τ` described above.

## Main results

* `LGT.FluxTail.HopData.IsLocalTransfer.groundEnergy_le_mean` — **the comparison of the energies**.
* `LGT.FluxTail.HopData.IsLocalTransfer.groundEnergy_le` — the same if `a` is constant.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

variable {X K : Type*}

/-- **A local change of the configurations.** The permutation `τ` changes the diagonal energy on `W`
by `a x` and, with the phases `η` of the basis states, commutes on `W` with the terms
that are not in `J`; the terms in `J` have no matrix elements between configurations of `W`, nor
between those of `τ(W)`, and each of them lowers or raises on `W`, but does not do both. -/
structure HopData.IsLocalTransfer (𝓗 : HopData X K) (W : Set X) (τ : Equiv.Perm X) (η : X → ℂ)
    (a : X → ℝ) (J : Finset K) : Prop where
  norm_phase : ∀ x, ‖η x‖ = 1
  diag : ∀ x ∈ W, 𝓗.diag (τ x) = 𝓗.diag x + a x
  perm : ∀ k ∉ J, ∀ x, 𝓗.perm k (τ x) = τ (𝓗.perm k x)
  perm_mem : ∀ k ∉ J, ∀ x, 𝓗.perm k x ∈ W ↔ x ∈ W
  coeff : ∀ k ∉ J, ∀ x ∈ W, 𝓗.coeff k (τ x) * η (𝓗.perm k x) = η x * 𝓗.coeff k x
  notMem : ∀ k ∈ J, ∀ x ∈ W, 𝓗.coeff k x ≠ 0 → 𝓗.perm k x ∉ W
  notMem_image : ∀ k ∈ J, ∀ x ∈ W, 𝓗.coeff k (τ x) ≠ 0 → τ.symm (𝓗.perm k (τ x)) ∉ W
  exclusive : ∀ k ∈ J, (∀ x ∈ W, 𝓗.coeff k x = 0) ∨
    ∀ x ∈ W, 𝓗.coeff k ((𝓗.perm k).symm x) = 0

namespace HopData.IsLocalTransfer

variable {𝓗 : HopData X K} {S S' W : Set X} {τ : Equiv.Perm X} {η : X → ℂ} {a : X → ℝ}
  {J : Finset K} {ψ : ℓ²(X, ℂ)} {E : ℝ}

open Classical in
/-- The weighted permutation `(A ψ)(τ x) = 1_W(x) η(x) ψ(x)`. -/
private def op (h : 𝓗.IsLocalTransfer W τ η a J) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (fun x ↦ if τ.symm x ∈ W then η (τ.symm x) else 0) (C := 1) (fun x ↦ by
    split_ifs
    · exact (h.norm_phase _).le
    · simp) τ.symm

private theorem op_apply_of_mem (h : 𝓗.IsLocalTransfer W τ η a J) (φ : ℓ²(X, ℂ)) {x : X}
    (hx : x ∈ W) : h.op φ (τ x) = η x * φ x := by
  rw [op, hopOp_apply, Equiv.symm_apply_apply, ite_eq_left hx]

private theorem op_apply_of_notMem (h : 𝓗.IsLocalTransfer W τ η a J) (φ : ℓ²(X, ℂ)) {x : X}
    (hx : x ∉ W) : h.op φ (τ x) = 0 := by
  rw [op, hopOp_apply, Equiv.symm_apply_apply, ite_eq_right hx, zero_mul]

private theorem inner_op (h : 𝓗.IsLocalTransfer W τ η a J) (φ χ : ℓ²(X, ℂ)) :
    inner ℂ (h.op φ) (h.op χ) = inner ℂ (cut W φ) χ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← τ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ W
  · rw [h.op_apply_of_mem φ hx, h.op_apply_of_mem χ hx, cut_apply_of_mem hx, RCLike.inner_apply,
      RCLike.inner_apply, map_mul]
    have h1 : η x * conj (η x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_phase, one_pow, Complex.ofReal_one]
    linear_combination (χ x * conj (φ x)) * h1
  · rw [h.op_apply_of_notMem φ hx, h.op_apply_of_notMem χ hx, cut_apply_of_notMem hx,
      inner_zero_left, inner_zero_left]

private theorem inner_cut_cut (φ : ℓ²(X, ℂ)) : inner ℂ (cut W φ) φ = ((‖cut W φ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : inner ℂ (cut W φ) φ = inner ℂ (cut W φ) (cut W φ) := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ W
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, inner_zero_left, inner_zero_left]
  rw [h1, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The two parts of the term `k`. -/
private def term (𝓗 : HopData X K) (k : K) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k) +
    ContinuousLinearMap.adjoint (hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k))

private theorem term_apply (𝓗 : HopData X K) (k : K) (φ : ℓ²(X, ℂ)) (x : X) :
    term 𝓗 k φ x = 𝓗.coeff k x * φ (𝓗.perm k x) +
      conj (𝓗.coeff k ((𝓗.perm k).symm x)) * φ ((𝓗.perm k).symm x) := by
  rw [term, adjoint_hopOp]
  rfl

private theorem hoppingPart_eq [Fintype K] (𝓗 : HopData X K) : hoppingPart 𝓗 = ∑ k, term 𝓗 k := rfl

/-- The terms that are not in `J` commute with the transport. -/
private theorem term_op (h : 𝓗.IsLocalTransfer W τ η a J) {k : K} (hk : k ∉ J) (φ : ℓ²(X, ℂ))
    {x : X} (hx : x ∈ W) : term 𝓗 k (h.op φ) (τ x) = η x * term 𝓗 k φ x := by
  rw [term_apply, term_apply, h.perm k hk, h.op_apply_of_mem φ ((h.perm_mem k hk x).2 hx)]
  set z := (𝓗.perm k).symm x with hz
  have h1 : 𝓗.perm k z = x := Equiv.apply_symm_apply _ _
  have h2 : z ∈ W := (h.perm_mem k hk z).1 (h1 ▸ hx)
  have h3 : (𝓗.perm k).symm (τ x) = τ z := by
    rw [Equiv.symm_apply_eq, h.perm k hk, h1]
  rw [h3, h.op_apply_of_mem φ h2]
  have h4 := h.coeff k hk x hx
  have h5 := h.coeff k hk z h2
  rw [h1] at h5
  have hu : ∀ y, η y * conj (η y) = 1 := fun y ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_phase, one_pow, Complex.ofReal_one]
  have h6 := congrArg conj h5
  rw [map_mul, map_mul] at h6
  linear_combination φ (𝓗.perm k x) * h4 + (η x * η z * φ z) * h6 -
    conj (𝓗.coeff k (τ z)) * η z * φ z * hu x + η x * conj (𝓗.coeff k z) * φ z * hu z

/-- The terms in `J` vanish between the transported configurations. -/
private theorem term_op_eq_zero (h : 𝓗.IsLocalTransfer W τ η a J) {k : K} (hk : k ∈ J)
    (φ : ℓ²(X, ℂ)) {x : X} (hx : x ∈ W) : term 𝓗 k (h.op φ) (τ x) = 0 := by
  have h0 : ∀ y, τ.symm y ∉ W → h.op φ y = 0 := fun y hy ↦ by
    have h1 := h.op_apply_of_notMem φ hy
    rwa [Equiv.apply_symm_apply] at h1
  rw [term_apply]
  have h1 : 𝓗.coeff k (τ x) * h.op φ (𝓗.perm k (τ x)) = 0 := by
    by_cases h2 : 𝓗.coeff k (τ x) = 0
    · rw [h2, zero_mul]
    · rw [h0 _ (h.notMem_image k hk x hx h2), mul_zero]
  have h2 : conj (𝓗.coeff k ((𝓗.perm k).symm (τ x))) * h.op φ ((𝓗.perm k).symm (τ x)) = 0 := by
    by_cases h3 : τ.symm ((𝓗.perm k).symm (τ x)) ∈ W
    · by_cases h4 : 𝓗.coeff k ((𝓗.perm k).symm (τ x)) = 0
      · rw [h4, _root_.map_zero, zero_mul]
      · refine absurd ?_ (h.notMem_image k hk _ h3 (by rwa [Equiv.apply_symm_apply]))
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · rw [h0 _ h3, mul_zero]
  rw [h1, h2, add_zero]

/-- The matrix element of a term in `J` between the two parts of `ψ`. -/
private theorem norm_inner_term_le (h : 𝓗.IsLocalTransfer W τ η a J) {k : K} (hk : k ∈ J)
    (φ : ℓ²(X, ℂ)) :
    ‖inner ℂ (cut W φ) (term 𝓗 k φ)‖ ≤ 𝓗.bound k * (‖cut W φ‖ * ‖cut Wᶜ φ‖) := by
  set A := hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k) with hA
  have hb : ∀ x : X, 0 ≤ 𝓗.bound k := fun x ↦ (norm_nonneg _).trans (𝓗.norm_coeff_le k x)
  have hnA : ∀ x : X, ‖A‖ ≤ 𝓗.bound k := fun x ↦
    (norm_hopOp_le _ _ _).trans_eq (abs_of_nonneg (hb x))
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h1 : cut W φ = 0 := lp.ext (funext fun x ↦ (hX.false x).elim)
    rw [h1, inner_zero_left, norm_zero, norm_zero, zero_mul, mul_zero]
  have key : ∀ B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), ‖B‖ ≤ 𝓗.bound k →
      (∀ x ∈ W, term 𝓗 k φ x = B (cut Wᶜ φ) x) →
      ‖inner ℂ (cut W φ) (term 𝓗 k φ)‖ ≤ 𝓗.bound k * (‖cut W φ‖ * ‖cut Wᶜ φ‖) := fun B hB h1 ↦ by
    have h2 : inner ℂ (cut W φ) (term 𝓗 k φ) = inner ℂ (cut W φ) (B (cut Wᶜ φ)) := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ W
      · rw [h1 x hx]
      · rw [cut_apply_of_notMem hx, inner_zero_left, inner_zero_left]
    rw [h2]
    calc _ ≤ ‖cut W φ‖ * (𝓗.bound k * ‖cut Wᶜ φ‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _))
      _ = _ := by ring
  -- a hop from `W` leads out of `W`
  have hf : ∀ x ∈ W, 𝓗.coeff k x * φ (𝓗.perm k x) = A (cut Wᶜ φ) x := fun x hx ↦ by
    rw [hA, hopOp_apply]
    by_cases h1 : 𝓗.coeff k x = 0
    · rw [h1, zero_mul, zero_mul]
    · rw [cut_apply_of_mem (Set.mem_compl (h.notMem k hk x hx h1))]
  have hg : ∀ x ∈ W, conj (𝓗.coeff k ((𝓗.perm k).symm x)) * φ ((𝓗.perm k).symm x) =
      ContinuousLinearMap.adjoint A (cut Wᶜ φ) x := fun x hx ↦ by
    rw [hA, adjoint_hopOp, hopOp_apply]
    by_cases h1 : 𝓗.coeff k ((𝓗.perm k).symm x) = 0
    · rw [h1, _root_.map_zero, zero_mul, zero_mul]
    · rw [cut_apply_of_mem (Set.mem_compl fun h2 ↦ h.notMem k hk _ h2 h1 (by
        rwa [Equiv.apply_symm_apply]))]
  rcases h.exclusive k hk with h1 | h1
  · refine key (ContinuousLinearMap.adjoint A) ?_ fun x hx ↦ ?_
    · rw [LinearIsometryEquiv.norm_map]
      exact hnA x₀
    · rw [term_apply, h1 x hx, zero_mul, zero_add, hg x hx]
  · refine key A (hnA x₀) fun x hx ↦ ?_
    rw [term_apply, h1 x hx, _root_.map_zero, zero_mul, add_zero, hf x hx]

variable [Fintype K]

/-- **The comparison of the energies of two sets of configurations that differ by a local change**,
multiplied by the probability of `W`. -/
theorem groundEnergy_mul_le (h : 𝓗.IsLocalTransfer W τ η a J) {d₀ : ℝ} (hd : ∀ x, d₀ ≤ 𝓗.diag x)
    (hS : ∀ x ∈ S, x ∈ W → τ x ∈ S') (hψS : ∀ x ∉ S, ψ x = 0)
    (hψ : ∀ x, 𝓗.diag x * ψ x + hoppingPart 𝓗 ψ x = E * ψ x)
    (ha : Summable (W.indicator fun x ↦ a x * ‖ψ x‖ ^ 2)) :
    𝓗.groundEnergy S' * ‖cut W ψ‖ ^ 2 ≤ E * ‖cut W ψ‖ ^ 2 +
      ∑' x, W.indicator (fun x ↦ a x * ‖ψ x‖ ^ 2) x +
        (∑ k ∈ J, 𝓗.bound k) * (‖cut W ψ‖ * ‖cut Wᶜ ψ‖) := by
  classical
  set φ : ℓ²(X, ℂ) := (E : ℂ) • ψ - ∑ k ∈ J, term 𝓗 k ψ with hφ
  set y := h.op ψ with hy
  -- the transported state is an eigenvector up to the terms in `J` and the change of the energy
  have h1 : ∀ x ∈ W, 𝓗.diag (τ x) * y (τ x) + hoppingPart 𝓗 y (τ x) =
      h.op φ (τ x) + a x * y (τ x) := fun x hx ↦ by
      have h2 : hoppingPart 𝓗 y (τ x) = η x * (hoppingPart 𝓗 ψ x - ∑ k ∈ J, term 𝓗 k ψ x) := by
        rw [hoppingPart_eq, _root_.sum_apply, _root_.sum_apply, lp.coeFn_sum, lp.coeFn_sum,
          Finset.sum_apply, Finset.sum_apply, ← sum_sdiff (subset_univ J),
          ← sum_sdiff (subset_univ J), add_sub_cancel_right,
          sum_eq_zero fun k hk ↦ h.term_op_eq_zero hk ψ hx, add_zero, mul_sum]
        exact sum_congr rfl fun k hk ↦ h.term_op (mem_sdiff.1 hk).2 ψ hx
      have h3 : φ x = (E : ℂ) * ψ x - ∑ k ∈ J, term 𝓗 k ψ x := by
        rw [hφ, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_sum, Finset.sum_apply]
      rw [h2, h.op_apply_of_mem φ hx, h.op_apply_of_mem ψ hx, h3, h.diag x hx]
      push_cast
      linear_combination η x * hψ x
  set u : X → ℝ := fun x ↦ W.indicator (fun x ↦ a x * ‖ψ x‖ ^ 2) (τ.symm x) with hu
  have hus : Summable u := (τ.symm.summable_iff (f := W.indicator fun x ↦ a x * ‖ψ x‖ ^ 2)).2 ha
  have hut : ∑' x, u x = ∑' x, W.indicator (fun x ↦ a x * ‖ψ x‖ ^ 2) x :=
    τ.symm.tsum_eq (W.indicator fun x ↦ a x * ‖ψ x‖ ^ 2)
  have h2 : ∀ x, 𝓗.diag x * ‖y x‖ ^ 2 =
      (inner ℂ (y x) (h.op φ x)).re - (inner ℂ (y x) (hoppingPart 𝓗 y x)).re + u x := fun x ↦ by
    obtain ⟨x, rfl⟩ := τ.surjective x
    by_cases hx : x ∈ W
    · have h3 : u (τ x) = a x * ‖y (τ x)‖ ^ 2 := by
        simp only [hu]
        rw [Equiv.symm_apply_apply, Set.indicator_of_mem hx, hy, h.op_apply_of_mem ψ hx, norm_mul,
          h.norm_phase, one_mul]
      have h4 : h.op φ (τ x) = 𝓗.diag (τ x) * y (τ x) + hoppingPart 𝓗 y (τ x) - a x * y (τ x) :=
        eq_sub_of_add_eq (h1 x hx).symm
      have h5 : ∀ c : ℝ, (inner ℂ (y (τ x)) ((c : ℂ) * y (τ x))).re = c * ‖y (τ x)‖ ^ 2 :=
        fun c ↦ by
          rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h4, h3, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re, h5, h5]
      ring
    · have h3 : u (τ x) = 0 := by
        simp only [hu]
        rw [Equiv.symm_apply_apply, Set.indicator_of_notMem hx]
      rw [h3, hy, h.op_apply_of_notMem ψ hx]
      simp
  have h3 : Summable fun x ↦ 𝓗.diag x * ‖y x‖ ^ 2 :=
    ((((Complex.hasSum_re (lp.summable_inner (𝕜 := ℂ) y (h.op φ)).hasSum).summable).sub
      ((Complex.hasSum_re (lp.summable_inner (𝕜 := ℂ) y
        (hoppingPart 𝓗 y)).hasSum).summable)).add hus).congr fun x ↦ (h2 x).symm
  have h4 : energy 𝓗.diag (hoppingPart 𝓗) y = (inner ℂ y (h.op φ)).re + ∑' x, u x := by
    have h5 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) y (h.op φ))
    have h6 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) y (hoppingPart 𝓗 y))
    rw [energy, tsum_congr h2, ((h5.sub h6).add hus.hasSum).tsum_eq]
    ring
  have h5 : energy 𝓗.diag (hoppingPart 𝓗) y = E * ‖cut W ψ‖ ^ 2 -
      ∑ k ∈ J, (inner ℂ (cut W ψ) (term 𝓗 k ψ)).re +
        ∑' x, W.indicator (fun x ↦ a x * ‖ψ x‖ ^ 2) x := by
    rw [h4, hut, hy, h.inner_op, hφ, inner_sub_right, inner_smul_right, inner_cut_cut, inner_sum,
      Complex.sub_re, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h6 : ‖y‖ ^ 2 = ‖cut W ψ‖ ^ 2 := by
    have h7 : ‖y‖ ^ 2 = (inner ℂ y y).re := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    rw [h7, hy, h.inner_op, inner_cut_cut, Complex.ofReal_re]
  have h7 : ∀ x ∉ S', y x = 0 := fun x hx ↦ by
    obtain ⟨x, rfl⟩ := τ.surjective x
    by_cases h8 : x ∈ W
    · rw [hy, h.op_apply_of_mem ψ h8, hψS x fun h9 ↦ hx (hS x h9 h8), mul_zero]
    · exact h.op_apply_of_notMem ψ h8
  have h8 := add_mul_norm_sq_le_energy_of_trialStates (χ := 0) (m := 0) (S := S')
    (E := 𝓗.groundEnergy S') (fun z hz ↦ by
      rw [zero_mul, add_zero]
      exact FluxTail.groundEnergy_mul_le hd _ hz) h7 h3
  rw [zero_mul, add_zero, h6, h5] at h8
  refine h8.trans ?_
  rw [sub_eq_add_neg, ← sum_neg_distrib, sum_mul, add_right_comm]
  refine add_le_add le_rfl (sum_le_sum fun k hk ↦ ?_)
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h.norm_inner_term_le hk ψ))

/-- **The energies of two sets of configurations that differ by a local change.** If `ψ` is a
normalized eigenvector in `S` with the eigenvalue `E` and `w = Σ_{x ∈ W} |ψ(x)|² > 0`, the least
energy on `S'` is at most `E + Σ_{x ∈ W} a(x) |ψ(x)|² / w + (Σ_{k ∈ J} b_k) √((1 - w)/w)`. -/
theorem groundEnergy_le_mean (h : 𝓗.IsLocalTransfer W τ η a J) {d₀ : ℝ} (hd : ∀ x, d₀ ≤ 𝓗.diag x)
    (hS : ∀ x ∈ S, x ∈ W → τ x ∈ S') (hψ1 : ‖ψ‖ = 1) (hψS : ∀ x ∉ S, ψ x = 0)
    (hψ : ∀ x, 𝓗.diag x * ψ x + hoppingPart 𝓗 ψ x = E * ψ x)
    (ha : Summable (W.indicator fun x ↦ a x * ‖ψ x‖ ^ 2)) (hw : 0 < ‖cut W ψ‖ ^ 2) :
    𝓗.groundEnergy S' ≤ E + (∑' x, W.indicator (fun x ↦ a x * ‖ψ x‖ ^ 2) x) / ‖cut W ψ‖ ^ 2 +
      (∑ k ∈ J, 𝓗.bound k) * √((1 - ‖cut W ψ‖ ^ 2) / ‖cut W ψ‖ ^ 2) := by
  have h1 := h.groundEnergy_mul_le hd hS hψS hψ ha
  have h2 : 0 < ‖cut W ψ‖ := by
    rcases (norm_nonneg (cut W ψ)).eq_or_lt with h3 | h3
    · rw [← h3] at hw
      norm_num at hw
    · exact h3
  have h3 : ‖cut Wᶜ ψ‖ ^ 2 = 1 - ‖cut W ψ‖ ^ 2 := by
    have h4 : ‖cut W ψ‖ ^ 2 + ‖cut Wᶜ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_cut_sq, norm_cut_sq, ← tsum_norm_sq, ← Summable.tsum_add
        ((summable_norm_sq ψ).indicator _) ((summable_norm_sq ψ).indicator _)]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ W <;> simp [hx]
    rw [hψ1, one_pow] at h4
    linarith
  have h4 : √((1 - ‖cut W ψ‖ ^ 2) / ‖cut W ψ‖ ^ 2) = ‖cut Wᶜ ψ‖ / ‖cut W ψ‖ := by
    rw [← h3, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h2.le]
  rw [h4]
  refine le_of_mul_le_mul_right (h1.trans_eq ?_) hw
  field_simp

/-- `LGT.FluxTail.HopData.IsLocalTransfer.groundEnergy_le_mean` for a change of the diagonal energy
that is constant on `W`: the least energy on `S'` is at most
`E + a₀ + (Σ_{k ∈ J} b_k) √((1 - w)/w)`. -/
theorem groundEnergy_le (h : 𝓗.IsLocalTransfer W τ η a J) {a₀ : ℝ} (ha₀ : ∀ x ∈ W, a x = a₀)
    {d₀ : ℝ} (hd : ∀ x, d₀ ≤ 𝓗.diag x)
    (hS : ∀ x ∈ S, x ∈ W → τ x ∈ S') (hψ1 : ‖ψ‖ = 1) (hψS : ∀ x ∉ S, ψ x = 0)
    (hψ : ∀ x, 𝓗.diag x * ψ x + hoppingPart 𝓗 ψ x = E * ψ x) (hw : 0 < ‖cut W ψ‖ ^ 2) :
    𝓗.groundEnergy S' ≤ E + a₀ +
      (∑ k ∈ J, 𝓗.bound k) * √((1 - ‖cut W ψ‖ ^ 2) / ‖cut W ψ‖ ^ 2) := by
  have h1 : (W.indicator fun x ↦ a x * ‖ψ x‖ ^ 2) =
      fun x ↦ a₀ * W.indicator (fun x ↦ ‖ψ x‖ ^ 2) x := funext fun x ↦ by
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ha₀ x hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have h2 := h.groundEnergy_le_mean hd hS hψ1 hψS hψ
    (by rw [h1]; exact ((summable_norm_sq ψ).indicator W).mul_left a₀) hw
  rwa [h1, tsum_mul_left, ← norm_cut_sq, mul_div_cancel_right₀ _ hw.ne'] at h2

end HopData.IsLocalTransfer

end FluxTail

end LGT
