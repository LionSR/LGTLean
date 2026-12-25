/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateExistence
import LGTLean.Reduction.GroundStateSector

/-!
# The gap above a ground state from states of finite support

Let `H = d + T` on `ℓ²(X)` with a real function `d` and a bounded operator `T`, and let `S` be a set
of configurations. The gap `m` above a normalized eigenvector `ψ₀` in `S` with the eigenvalue `E₀`
is the inequality

`(E₀ + m) ‖y‖² ≤ ⟨y, H y⟩ + m |⟨ψ₀, y⟩|²`   for the states `y` in `S`.

If the inequality holds for the states of finite support it holds for all states with a finite mean
value of `d` (`LGT.FluxTail.add_mul_norm_sq_le_energy_of_trialStates`). It is sufficient that it
holds for every state `y` of finite support with a vector `χ_i` in place of `ψ₀`, `‖χ_i‖ ≤ 1`, for
all large `i` (`LGT.FluxTail.add_mul_norm_sq_le_energy_of_eventually`), for example the ground
states of a sequence of finite truncations: no convergence of the `χ_i` is assumed.

*The argument.* Along an ultrafilter the `χ_i` converge pointwise to a vector `χ` with `‖χ‖ ≤ 1`.
The inequality for `χ` and `y = ψ₀` gives `|⟨χ, ψ₀⟩| ≥ 1`, so that `χ` and `ψ₀` differ by a phase.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.energy_eq_of_apply_eq` — the energy of an eigenvector.
* `LGT.FluxTail.tendsto_energy_cut` — the energies of the restrictions to finite sets.
* `LGT.FluxTail.add_mul_norm_sq_le_energy_of_eventually` — **the gap from finite truncations**.
* `LGT.FluxTail.HopData.isGappedGroundStateOn_of_le` — the inequality gives a gapped ground state
  of a sector.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset Filter Topology

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The mean value of `d` in an eigenvector of `d + T` is finite. -/
theorem summable_diag_of_apply_eq {ψ : ℓ²(X, ℂ)} {E : ℝ}
    (hψ : ∀ x, d x * ψ x + T ψ x = E * ψ x) : Summable fun x ↦ d x * ‖ψ x‖ ^ 2 := by
  have h1 : Summable fun x ↦ inner ℂ (ψ x) (((E : ℂ) • ψ - T ψ) x) := lp.summable_inner ψ _
  refine (Complex.hasSum_re h1.hasSum).summable.congr fun x ↦ ?_
  have h2 : ((E : ℂ) • ψ - T ψ) x = (d x : ℂ) * ψ x := by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hψ x]
    ring
  rw [h2, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The energy of an eigenvector** of `d + T` with the eigenvalue `E` is `E ‖ψ‖²`. -/
theorem energy_eq_of_apply_eq {ψ : ℓ²(X, ℂ)} {E : ℝ}
    (hψ : ∀ x, d x * ψ x + T ψ x = E * ψ x) : energy d T ψ = E * ‖ψ‖ ^ 2 := by
  have h1 := summable_diag_of_apply_eq hψ
  have h2 : ∀ x, (inner ℂ (ψ x) (T ψ x)).re = E * ‖ψ x‖ ^ 2 - d x * ‖ψ x‖ ^ 2 := fun x ↦ by
    have h3 : T ψ x = (E : ℂ) * ψ x - d x * ψ x := by rw [← hψ x]; ring
    rw [h3, RCLike.inner_apply, sub_mul, mul_assoc, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re]
  rw [energy, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner ψ (T ψ)), tsum_congr h2,
    ((summable_norm_sq ψ).mul_left E).tsum_sub h1, tsum_mul_left, tsum_norm_sq]
  ring

/-- **The energies of the restrictions to finite sets** converge to the energy of the state. -/
theorem tendsto_energy_cut {y : ℓ²(X, ℂ)} (hy : Summable fun x ↦ d x * ‖y x‖ ^ 2) :
    Tendsto (fun F : Finset X ↦ energy d T (cut (F : Set X) y)) atTop (𝓝 (energy d T y)) := by
  have h1 := tendsto_cut y
  refine Tendsto.add ?_ ?_
  · refine (hy.hasSum : Tendsto _ _ _).congr fun F ↦ ?_
    rw [tsum_eq_sum (s := F) fun x hx ↦ by rw [cut_apply_of_notMem (by simpa using hx)]; simp]
    exact sum_congr rfl fun x hx ↦ by rw [cut_apply_of_mem (by simpa using hx)]
  · exact (Complex.continuous_re.tendsto _).comp (h1.inner ((T.continuous.tendsto _).comp h1))

/-- An inequality between the energy, the norm and the overlap with a vector holds for all states
with a finite mean value of `d` if it holds for the states of finite support. -/
theorem add_mul_norm_sq_le_energy_of_trialStates {S : Set X} {χ : ℓ²(X, ℂ)} {E m : ℝ}
    (h : ∀ y ∈ trialStates S, E * ‖y‖ ^ 2 ≤ energy d T y + m * ‖inner ℂ χ y‖ ^ 2) {y : ℓ²(X, ℂ)}
    (hyS : ∀ x ∉ S, y x = 0) (hy : Summable fun x ↦ d x * ‖y x‖ ^ 2) :
    E * ‖y‖ ^ 2 ≤ energy d T y + m * ‖inner ℂ χ y‖ ^ 2 := by
  have h1 := tendsto_cut y
  refine le_of_tendsto_of_tendsto ((h1.norm.pow 2).const_mul E) ((tendsto_energy_cut hy).add
    (((tendsto_const_nhds.inner h1).norm.pow 2).const_mul m)) (Eventually.of_forall fun F ↦ ?_)
  refine h _ ⟨F.finite_toSet.subset fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra h2
    exact hx (cut_apply_of_notMem h2 y)
  · by_contra h2
    refine hx ?_
    by_cases h3 : x ∈ (F : Set X)
    · rw [cut_apply_of_mem h3, hyS x h2]
    · exact cut_apply_of_notMem h3 y

/-- **The gap from finite truncations.** Let `ψ₀` be a normalized state in `S` with the energy `E₀`,
and let `‖χ_i‖ ≤ 1`, such that every state `y` of finite support in `S` satisfies
`(E₀ + m) ‖y‖² ≤ ⟨y, H y⟩ + m |⟨χ_i, y⟩|²` eventually, `m > 0`. Then every state `y` in `S` with a
finite mean value of `d` satisfies the inequality with `ψ₀` in place of `χ_i`. -/
theorem add_mul_norm_sq_le_energy_of_eventually {S : Set X} {ι : Type*} {U : Filter ι} [U.NeBot]
    {χ : ι → ℓ²(X, ℂ)} (hχ : ∀ i, ‖χ i‖ ≤ 1) {E₀ m : ℝ} (hm : 0 < m)
    (h : ∀ y ∈ trialStates S, ∀ᶠ i in U,
      (E₀ + m) * ‖y‖ ^ 2 ≤ energy d T y + m * ‖inner ℂ (χ i) y‖ ^ 2)
    {ψ₀ : ℓ²(X, ℂ)} (h1 : ‖ψ₀‖ = 1) (hS : ∀ x ∉ S, ψ₀ x = 0)
    (hs : Summable fun x ↦ d x * ‖ψ₀ x‖ ^ 2) (hE : energy d T ψ₀ ≤ E₀) {y : ℓ²(X, ℂ)}
    (hyS : ∀ x ∉ S, y x = 0) (hy : Summable fun x ↦ d x * ‖y x‖ ^ 2) :
    (E₀ + m) * ‖y‖ ^ 2 ≤ energy d T y + m * ‖inner ℂ ψ₀ y‖ ^ 2 := by
  -- a pointwise limit along an ultrafilter
  set W : Ultrafilter ι := Ultrafilter.of U with hW
  have hWU : (W : Filter ι) ≤ U := Ultrafilter.of_le U
  obtain ⟨f, -, hf⟩ := (isCompact_univ_pi fun _ : X ↦ isCompact_closedBall (0 : ℂ) 1)
    |>.ultrafilter_le_nhds (W.map fun i ↦ (χ i : X → ℂ)) (by
      rw [le_principal_iff]
      refine Filter.mem_map.2 (univ_mem' fun n x _ ↦ ?_)
      rw [mem_closedBall_zero_iff]
      exact (lp.norm_apply_le_norm two_ne_zero (χ n) x).trans (hχ n))
  have hf' : Tendsto (fun i ↦ (χ i : X → ℂ)) (W : Filter ι) (𝓝 f) := hf
  have hfm : Memℓp f 2 := lp.memℓp_of_tendsto (F := χ) (l := (W : Filter ι))
    (isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; exact hχ n⟩) hf'
  set χ₀ : ℓ²(X, ℂ) := ⟨f, hfm⟩ with hχ₀
  have hχx : ∀ x, Tendsto (fun i ↦ χ i x) (W : Filter ι) (𝓝 (χ₀ x)) := tendsto_pi_nhds.1 hf'
  have hχ1 : ‖χ₀‖ ≤ 1 := lp.norm_le_of_tendsto (F := χ) (l := (W : Filter ι))
    (Eventually.of_forall hχ) hf'
  -- the inequality for the limit
  have h2 : ∀ y ∈ trialStates S,
      (E₀ + m) * ‖y‖ ^ 2 ≤ energy d T y + m * ‖inner ℂ χ₀ y‖ ^ 2 := fun y hy ↦ by
    have h3 : ∀ χ : ℓ²(X, ℂ), inner ℂ χ y = ∑ x ∈ hy.1.toFinset, inner ℂ (χ x) (y x) := fun χ ↦ by
      rw [lp.inner_eq_tsum]
      refine tsum_eq_sum fun x hx ↦ ?_
      rw [Function.notMem_support.1 (mt hy.1.mem_toFinset.2 hx), inner_zero_right]
    have h4 : Tendsto (fun i ↦ inner ℂ (χ i) y) (W : Filter ι) (𝓝 (inner ℂ χ₀ y)) := by
      simp only [h3]
      exact tendsto_finsetSum _ fun x _ ↦ (hχx x).inner tendsto_const_nhds
    exact ge_of_tendsto (((h4.norm.pow 2).const_mul m).const_add _) (hWU (h y hy))
  -- the limit is the ground state up to a phase
  have h3 := add_mul_norm_sq_le_energy_of_trialStates h2 hS hs
  rw [h1] at h3
  have h4 : 1 ≤ ‖inner ℂ χ₀ ψ₀‖ ^ 2 := by
    by_contra h5
    nlinarith
  have h5 : ‖inner ℂ χ₀ ψ₀‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [h1, mul_one]; exact hχ1)
  have h6 : ‖inner ℂ χ₀ ψ₀‖ = 1 := le_antisymm h5 (by nlinarith [norm_nonneg (inner ℂ χ₀ ψ₀)])
  have h7 : ψ₀ = inner ℂ χ₀ ψ₀ • χ₀ := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    have h8 := @norm_sub_sq ℂ _ _ _ _ ψ₀ (inner ℂ χ₀ ψ₀ • χ₀)
    rw [inner_smul_right, ← inner_conj_symm ψ₀ χ₀, RCLike.mul_conj, h6, norm_smul, h6, h1] at h8
    rw [h8]
    norm_num
    nlinarith [norm_nonneg χ₀]
  have h8 : ‖inner ℂ ψ₀ y‖ = ‖inner ℂ χ₀ y‖ := by
    rw [h7, inner_smul_left, norm_mul, RCLike.norm_conj, h6, one_mul]
  rw [h8]
  exact add_mul_norm_sq_le_energy_of_trialStates h2 hyS hy

/-- **A gapped ground state of a sector** in the form with the finitely supported functions
orthogonal to it. -/
theorem HopData.isGappedGroundStateOn_of_le {K : Type*} [Fintype K] {𝓗 : HopData X K} {S : Set X}
    {ψ₀ : ℓ²(X, ℂ)} {E₀ m : ℝ} (h1 : ‖ψ₀‖ = 1) (hS : ∀ x ∉ S, ψ₀ x = 0)
    (h0 : ∀ x, 𝓗.diag x * ψ₀ x + hoppingPart 𝓗 ψ₀ x = E₀ * ψ₀ x)
    (h : ∀ y ∈ trialStates S, (E₀ + m) * ‖y‖ ^ 2 ≤
      energy 𝓗.diag (hoppingPart 𝓗) y + m * ‖inner ℂ ψ₀ y‖ ^ 2) :
    𝓗.IsGappedGroundStateOn S ψ₀ E₀ m where
  norm_eq_one := h1
  eigen x := by
    rw [← h0 x, hoppingPart_apply]
    rfl
  eq_zero := hS
  gap y hyS hy := by
    have hfin : (Function.support y).Finite := by simp [Finsupp.fun_support_eq]
    set Y : ℓ²(X, ℂ) := ⟨fun x ↦ y x, memℓp_two_iff.2 (summable_of_hasFiniteSupport
      (hfin.subset fun x hx hx' ↦ hx (by simp [hx'])))⟩ with hY
    have h2 := h Y ⟨hfin, fun x hx ↦ by_contra fun h3 ↦ hx (hyS x h3)⟩
    have h3 : inner ℂ ψ₀ Y = 0 := by
      rw [← hy, lp.inner_eq_tsum]
      refine (tsum_eq_sum fun x hx ↦ ?_).trans (sum_congr rfl fun x _ ↦ ?_)
      · change inner ℂ (ψ₀ x) (y x) = 0
        rw [Finsupp.notMem_support_iff.1 hx, inner_zero_right]
      · change inner ℂ (ψ₀ x) (y x) = _
        rw [RCLike.inner_apply, mul_comm]
    rw [h3, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, ← tsum_norm_sq] at h2
    exact h2.trans_eq (form_eq 𝓗 Y).symm

end FluxTail

end LGT
