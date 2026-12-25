/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LinkNet

/-!
# The energy density of a truncated theory

On `ℓ²(X)`, `X` a set of configurations of a finite set of indices `E` such as the links of a
lattice, let `H = d + Σ_k h_k` with a real diagonal term `d`, unbounded in general, and bounded
terms `h_k`, each local in the indices of a set `S k`. The *level* `n_e(x)` of an index `e` is a
natural number, for a lattice gauge theory the electric flux or the spin of the representation on
the link `e`; every `h_k` changes it by at most one. The truncated theory keeps the configurations
with `n_e ≤ M` for all `e`. Let resetting an index of level larger than `L` to its reference value,
of level `0`, lower `d` by at least `G`, and let `Σ_{k : e ∈ S k} ‖h_k‖ ≤ v` for every `e`,
`4 v ≤ G`. Then the ground state energies satisfy

`E₀ ≤ E₀(M) ≤ E₀ + |E| 4 v (4 v / G)^w`, `M = L + w`

(`LGT.FluxTail.Resets.IsLocal.groundEnergy_sub_le`). **The error for each index depends neither on
the number of indices nor on the lattice**, and falls exponentially in the number of levels; if `G`
grows as `L²`, choosing `w = L` makes it smaller than any exponential.

*The argument.* On each index acts a channel that is the identity on the low levels and resets the
index if its level is large: its Kraus operators are `√(1 - f(n_e)²)` and `|0⟩⟨z| f(n_e)` for the
values `z` of the index, with a profile `f` that is `0` for `n ≤ L`, `1` for `n > M` and grows
geometrically in between. The channel sends every state to one of the truncated theory. The terms
that do not contain `e` keep their expectation values, because they commute with the Kraus
operators; the others change by at most `4 ‖h_k‖ ⟨f(n_e + 1)²⟩`, and resetting gains
`G ⟨f(n_e)²⟩`. For `f(n + 1)² ≤ (G / 4v) f(n)²` the gain covers the loss except for the first step
of `f`, which costs `4 v (4 v / G)^w`. The channels of the different indices act one after the
other. No ground state has to exist, no gap is assumed, and no property of low-energy states is
used: the bound is on the infimum of the energies of the states of finite support, and holds for
these states one by one (`LGT.FluxTail.Resets.IsLocal.lowerBound`).

In a gauge theory resetting the flux of one link creates static charges at its ends. The ground
state energies compared here are the least energies over all static charges, those of the
Hamiltonian on the space of all link states with no Gauss law imposed.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.energy`, `LGT.FluxTail.trialStates`, `LGT.FluxTail.groundEnergy` — energies of
  states of finite support and their infimum over a set of configurations.
* `LGT.FluxTail.Resets` — the operators `|0⟩⟨z|` of an index.
* `LGT.FluxTail.Resets.IsLocal` — a Hamiltonian with bounded local terms that change the levels by
  at most one.

## Main results

* `LGT.FluxTail.re_inner_keep_le` — the commutator term of a slowly varying weight.
* `LGT.FluxTail.Resets.IsLocal.lowerBound_step` — resetting one index.
* `LGT.FluxTail.Resets.IsLocal.groundEnergy_sub_le` — **the truncation error of the ground state
  energy per index does not depend on the volume**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

variable {X : Type*}

/-! ### Energies of states of finite support -/

/-- **The energy** `Σ_x d(x) |y(x)|² + Re ⟨y, A y⟩` of a state in the Hamiltonian `d + A`, `d`
diagonal and unbounded in general, `A` bounded. -/
def energy (d : X → ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (y : ℓ²(X, ℂ)) : ℝ :=
  ∑' x, d x * ‖y x‖ ^ 2 + (inner ℂ y (A y)).re

/-- The states of finite support in a set `S` of configurations. -/
def trialStates (S : Set X) : Set ℓ²(X, ℂ) :=
  {y | (Function.support y).Finite ∧ Function.support y ⊆ S}

theorem summable_of_mem_trialStates {S : Set X} {y : ℓ²(X, ℂ)} (hy : y ∈ trialStates S)
    {g : X → ℝ} (hg : ∀ x, y x = 0 → g x = 0) : Summable g :=
  summable_of_hasFiniteSupport (hy.1.subset fun x hx h ↦ hx (hg x h))

/-! ### Resetting one index -/

/-- **The operators that reset one index**: `reset e x` is the configuration `x` with the index `e`
set to its reference value, `label e x` the value of `x` at `e`, and `unit e z` the operator
`|0⟩⟨z|` on the index `e`. -/
structure Resets (E Z X : Type*) [DecidableEq X] where
  /-- the configuration with the index `e` set to its reference value -/
  reset : E → X → X
  /-- the value at the index `e` -/
  label : E → X → Z
  /-- the operator `|0⟩⟨z|` of the index `e` -/
  unit : E → Z → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)
  eq_of_reset_eq : ∀ e x x', reset e x = reset e x' → label e x = label e x' → x = x'
  kernel_unit_eq_one : ∀ e x, kernel (unit e (label e x)) (reset e x) x = 1
  kernel_unit_eq_zero : ∀ e z x₀ x, (label e x = z → reset e x ≠ x₀) → kernel (unit e z) x₀ x = 0

namespace Resets

variable {E Z : Type*} [DecidableEq X] (𝓡 : Resets E Z X) (e : E)

theorem unit_apply_reset {z : Z} {x : X} (hx : 𝓡.label e x = z) (u : ℓ²(X, ℂ)) :
    𝓡.unit e z u (𝓡.reset e x) = u x := by
  subst hx
  rw [apply_eq_of_kernel (y₀ := x), 𝓡.kernel_unit_eq_one, one_mul]
  intro y hy
  rw [𝓡.kernel_unit_eq_zero e _ _ y fun h1 h2 ↦ hy (𝓡.eq_of_reset_eq e y x h2 h1), zero_mul]

theorem unit_apply_eq_zero (z : Z) (u : ℓ²(X, ℂ)) {x₀ : X}
    (h : ∀ x, 𝓡.label e x = z → 𝓡.reset e x ≠ x₀) : 𝓡.unit e z u x₀ = 0 := by
  rw [apply_eq_of_kernel (y₀ := x₀), 𝓡.kernel_unit_eq_zero e z x₀ x₀ (h x₀), zero_mul]
  intro y _
  rw [𝓡.kernel_unit_eq_zero e z x₀ y (h y), zero_mul]

/-- Sums over the configurations in the image of `|0⟩⟨z|`. -/
theorem tsum_unit {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (z : Z) (g : X → β)
    (hg : ∀ x₀, (∀ x, 𝓡.label e x = z → 𝓡.reset e x ≠ x₀) → g x₀ = 0) :
    ∑' x₀, g x₀ = ∑' x : {x | 𝓡.label e x = z}, g (𝓡.reset e x) := by
  refine (Function.Injective.tsum_eq (g := fun x : {x | 𝓡.label e x = z} ↦ 𝓡.reset e x)
    (fun x x' h ↦ Subtype.ext
      (𝓡.eq_of_reset_eq e x x' h (x.property.trans x'.property.symm))) ?_).symm
  intro x₀ hx₀
  by_contra h
  exact hx₀ (hg x₀ fun x hx h1 ↦ h ⟨⟨x, hx⟩, h1⟩)

/-- **The reset is trace preserving**, also between two states: for `u` supported on the labels in
the finite set `C`, `Σ_{z ∈ C} ⟨V_z u, V_z u'⟩ = ⟨u, u'⟩` with `V_z = |0⟩⟨z|`. -/
theorem sum_tsum_unit {β : Type*} [AddCommGroup β] [UniformSpace β] [IsUniformAddGroup β]
    [CompleteSpace β] [T2Space β] [DecidableEq Z] (C : Finset Z) {g : X → β}
    (hg : (Function.support g).Finite) (hC : ∀ x, g x ≠ 0 → 𝓡.label e x ∈ C) :
    ∑ z ∈ C, ∑' x : {x | 𝓡.label e x = z}, g x = ∑' x, g x := by
  have h1 : ∀ z, ∑' x : {x | 𝓡.label e x = z}, g x =
      ∑' x, {x | 𝓡.label e x = z}.indicator g x := fun z ↦ _root_.tsum_subtype _ _
  have h2 : ∀ z ∈ C, Summable ({x | 𝓡.label e x = z}.indicator g) := fun z _ ↦
    summable_of_hasFiniteSupport (hg.subset fun x hx h ↦ hx (by simp [Set.indicator_apply, h]))
  rw [sum_congr rfl fun z _ ↦ h1 z, ← Summable.tsum_finsetSum h2]
  refine tsum_congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [sum_ite_eq]
  by_cases hx : g x = 0
  · simp [hx]
  · rw [ite_eq_left (hC x hx)]

theorem sum_inner_unit [DecidableEq Z] (C : Finset Z) {u : ℓ²(X, ℂ)}
    (hu : (Function.support u).Finite) (hC : ∀ x, u x ≠ 0 → 𝓡.label e x ∈ C) (u' : ℓ²(X, ℂ)) :
    ∑ z ∈ C, inner ℂ (𝓡.unit e z u) (𝓡.unit e z u') = inner ℂ u u' := by
  rw [lp.inner_eq_tsum, ← 𝓡.sum_tsum_unit e C (g := fun x ↦ inner ℂ (u x) (u' x))
    (hu.subset fun x hx h ↦ hx (by simp [h])) fun x hx ↦ hC x fun h ↦ hx (by simp [h])]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [lp.inner_eq_tsum, 𝓡.tsum_unit e z _ fun x₀ h ↦ by
    rw [𝓡.unit_apply_eq_zero e z u h, inner_zero_left]]
  refine tsum_congr fun x ↦ ?_
  rw [𝓡.unit_apply_reset e x.property, 𝓡.unit_apply_reset e x.property]

theorem sum_norm_sq_unit [DecidableEq Z] (C : Finset Z) {u : ℓ²(X, ℂ)}
    (hu : (Function.support u).Finite) (hC : ∀ x, u x ≠ 0 → 𝓡.label e x ∈ C) :
    ∑ z ∈ C, ‖𝓡.unit e z u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := congrArg Complex.re (𝓡.sum_inner_unit e C hu hC u)
  rw [Complex.re_sum] at h
  simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] using h

theorem sum_diag_unit [DecidableEq Z] (C : Finset Z) {u : ℓ²(X, ℂ)}
    (hu : (Function.support u).Finite) (hC : ∀ x, u x ≠ 0 → 𝓡.label e x ∈ C) (d : X → ℝ) :
    ∑ z ∈ C, ∑' x, d x * ‖𝓡.unit e z u x‖ ^ 2 = ∑' x, d (𝓡.reset e x) * ‖u x‖ ^ 2 := by
  rw [← 𝓡.sum_tsum_unit e C (g := fun x ↦ d (𝓡.reset e x) * ‖u x‖ ^ 2)
    (hu.subset fun x hx h ↦ hx (by simp [h])) fun x hx ↦ hC x fun h ↦ hx (by simp [h])]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [𝓡.tsum_unit e z _ fun x₀ h ↦ by simp [𝓡.unit_apply_eq_zero e z u h]]
  refine tsum_congr fun x ↦ ?_
  rw [𝓡.unit_apply_reset e x.property]

theorem support_unit_subset (z : Z) (u : ℓ²(X, ℂ)) :
    Function.support (𝓡.unit e z u) ⊆ 𝓡.reset e '' Function.support u := fun x₀ hx₀ ↦ by
  by_contra h
  refine hx₀ ?_
  by_cases h1 : ∃ x, 𝓡.label e x = z ∧ 𝓡.reset e x = x₀
  · obtain ⟨x, rfl, rfl⟩ := h1
    rw [𝓡.unit_apply_reset e rfl]
    by_contra h2
    exact h ⟨x, h2, rfl⟩
  · push Not at h1
    exact 𝓡.unit_apply_eq_zero e z u h1

end Resets

/-! ### The commutator with a slowly varying weight -/

/-- The part of a state at the level `i`. -/
theorem sum_cut_level {n : X → ℕ} {y : ℓ²(X, ℂ)} {N : ℕ} (hN : ∀ x, y x ≠ 0 → n x < N) (g : ℕ → ℝ)
    {C : ℝ} (hg : ∀ x, |g (n x)| ≤ C) :
    mulOp (fun x ↦ g (n x)) C hg y = ∑ i ∈ range N, (g i : ℂ) • cut {x | n x = i} y := by
  refine lp.ext <| funext fun x ↦ ?_
  rw [mulOp_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : y x = 0
  · rw [hx, mul_zero]
    refine (sum_eq_zero fun i _ ↦ ?_).symm
    by_cases h : x ∈ {x | n x = i}
    · rw [cut_apply_of_mem h, hx, mul_zero]
    · rw [cut_apply_of_notMem h, mul_zero]
  · rw [sum_eq_single (n x) (fun i _ hi ↦ by
      rw [cut_apply_of_notMem (B := {x | n x = i}) fun h ↦ hi (Eq.symm h), mul_zero])
      fun h ↦ absurd (mem_range.2 (hN x hx)) h, cut_apply_of_mem (B := {x' | n x' = n x}) rfl]

theorem norm_sq_cut (B : Set X) (y : ℓ²(X, ℂ)) :
    ‖cut B y‖ ^ 2 = ∑' x, B.indicator (fun x ↦ ‖y x‖ ^ 2) x := by
  rw [← tsum_norm_sq]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx, Set.indicator_of_mem hx]
  · rw [cut_apply_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]

theorem sum_norm_sq_cut_level {n : X → ℕ} {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) {N : ℕ}
    (hN : ∀ x, y x ≠ 0 → n x < N) (g : ℕ → ℝ) :
    ∑ i ∈ range N, g i * ‖cut {x | n x = i} y‖ ^ 2 = ∑' x, g (n x) * ‖y x‖ ^ 2 := by
  have h2 : ∀ i ∈ range N, Summable fun x ↦ g i * {x | n x = i}.indicator (fun x ↦ ‖y x‖ ^ 2) x :=
    fun i _ ↦ summable_of_hasFiniteSupport
      (hy.subset fun x hx h ↦ hx (by simp [Set.indicator_apply, h]))
  rw [sum_congr rfl fun i _ ↦ by rw [norm_sq_cut, ← tsum_mul_left], ← Summable.tsum_finsetSum h2]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : y x = 0
  · simp [Set.indicator_apply, hx]
  · rw [sum_eq_single (n x) (fun i _ hi ↦ by
      rw [Set.indicator_of_notMem (s := {x | n x = i}) fun h ↦ hi (Eq.symm h), mul_zero])
      fun h ↦ absurd (mem_range.2 (hN x hx)) h, Set.indicator_of_mem (s := {x' | n x' = n x}) rfl]

theorem inner_cut_eq_zero [DecidableEq X] {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {B C : Set X}
    (h : ∀ x ∈ B, ∀ x' ∈ C, kernel A x x' = 0) (y y' : ℓ²(X, ℂ)) :
    inner ℂ (cut B y) (A (cut C y')) = 0 := by
  have h1 : cut B * A * cut C = 0 := by
    refine ext_kernel fun x z ↦ ?_
    change cut B (A (cut C (lp.single 2 z 1))) x = 0
    by_cases hx : x ∈ B
    · by_cases hz : z ∈ C
      · rw [cut_apply_of_mem hx, show cut C (lp.single 2 z (1 : ℂ)) = lp.single 2 z 1 from ?_]
        · exact h x hx z hz
        · refine lp.ext <| funext fun w ↦ ?_
          by_cases hw : w = z
          · rw [hw, cut_apply_of_mem hz]
          · by_cases hw' : w ∈ C
            · rw [cut_apply_of_mem hw']
            · rw [cut_apply_of_notMem hw', lp.single_apply_ne _ _ _ hw]
      · rw [show cut C (lp.single 2 z (1 : ℂ)) = 0 from ?_, map_zero, map_zero]
        · rfl
        · refine lp.ext <| funext fun w ↦ ?_
          by_cases hw' : w ∈ C
          · rw [cut_apply_of_mem hw', lp.single_apply_ne _ _ _ fun hw : w = z ↦ hz (hw ▸ hw')]
            rfl
          · rw [cut_apply_of_notMem hw']
            rfl
    · rw [cut_apply_of_notMem hx]
  have h2 : inner ℂ (cut B y) (A (cut C y')) = inner ℂ y ((cut B * A * cut C) y') := by
    change _ = inner ℂ y (cut B (A (cut C y')))
    have h3 : IsSelfAdjoint (cut B) := isSelfAdjoint_mulOp _ _ _
    rw [← ContinuousLinearMap.adjoint_inner_left (cut B), h3.adjoint_eq]
  rw [h2, h1]
  simp

/-- The levels at distance at most one. -/
theorem sum_sum_adjacent_le (N : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i ≤ j + 1 ∧ j ≤ i + 1 then a i * a j else 0) ≤
      3 * ∑ i ∈ range N, a i ^ 2 := by
  have h1 : ∑ i ∈ range N, ∑ j ∈ range N, (if i ≤ j + 1 ∧ j ≤ i + 1 then a j ^ 2 else 0) =
      ∑ i ∈ range N, ∑ j ∈ range N, (if i ≤ j + 1 ∧ j ≤ i + 1 then a i ^ 2 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [and_comm]
  have h2 : ∑ i ∈ range N, ∑ j ∈ range N, (if i ≤ j + 1 ∧ j ≤ i + 1 then a i ^ 2 else 0) ≤
      ∑ i ∈ range N, 3 * a i ^ 2 := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : ((range N).filter fun j ↦ i ≤ j + 1 ∧ j ≤ i + 1) ⊆ Icc (i - 1) (i + 1) :=
      fun j hj ↦ by
        rw [mem_filter] at hj
        rw [mem_Icc]
        omega
    have h4 := card_le_card h3
    rw [Nat.card_Icc] at h4
    have h5 : ((range N).filter fun j ↦ i ≤ j + 1 ∧ j ≤ i + 1).card ≤ 3 := by omega
    exact_mod_cast h5
  have h3 : ∑ i ∈ range N, ∑ j ∈ range N, (if i ≤ j + 1 ∧ j ≤ i + 1 then a i * a j else 0) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, ((if i ≤ j + 1 ∧ j ≤ i + 1 then a i ^ 2 else 0) / 2 +
        (if i ≤ j + 1 ∧ j ≤ i + 1 then a j ^ 2 else 0) / 2) := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    split_ifs
    · nlinarith [sq_nonneg (a i - a j)]
    · simp
  simp only [sum_add_distrib, ← sum_div] at h3
  rw [h1] at h3
  rw [mul_sum]
  linarith

/-- The weight `√(1 - f²)`, `0 ≤ f ≤ 1`, of the levels that are kept. -/
def keep (f : ℕ → ℝ) (n : X → ℕ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ √(1 - f (n x) ^ 2)) 1 fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    nlinarith [sq_nonneg (f (n x))]

theorem one_sub_sqrt_mul_sqrt_le {f : ℕ → ℝ} (hf : Monotone f) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1) {i j : ℕ} (hij : i ≤ j + 1) (hji : j ≤ i + 1) :
    0 ≤ 1 - √(1 - f i ^ 2) * √(1 - f j ^ 2) ∧
      1 - √(1 - f i ^ 2) * √(1 - f j ^ 2) ≤ f (i + 1) * f (j + 1) := by
  have key : ∀ i j : ℕ, i ≤ j → j ≤ i + 1 → 0 ≤ 1 - √(1 - f i ^ 2) * √(1 - f j ^ 2) ∧
      1 - √(1 - f i ^ 2) * √(1 - f j ^ 2) ≤ f (i + 1) * f (j + 1) := fun i j hij hji ↦ by
    have h1 : ∀ k, 0 ≤ 1 - f k ^ 2 := fun k ↦ by nlinarith [hf0 k, hf1 k]
    have h2 : √(1 - f j ^ 2) ≤ √(1 - f i ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hf hij, hf0 i, hf0 j])
    have h3 := Real.mul_self_sqrt (h1 j)
    have h4 : √(1 - f i ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (f i)])
    have h5 : √(1 - f j ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (f j)])
    have h6 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (1 - f j ^ 2))
    have h7 := mul_le_mul h4 h5 (Real.sqrt_nonneg _) zero_le_one
    have h8 : f j * f j ≤ f (i + 1) * f (j + 1) :=
      mul_le_mul (hf hji) (hf (Nat.le_succ j)) (hf0 j) (hf0 _)
    constructor <;> nlinarith
  rcases le_total i j with h | h
  · exact key i j h hji
  · have := key j i h hij
    rwa [mul_comm (√_), mul_comm (f (j + 1))] at this

/-- **The commutator term**: an operator that changes the level by at most one gains at most
`3 ‖A‖ Σ_x f(n(x) + 1)² |y(x)|²` from the weight `√(1 - f(n)²)`. -/
theorem re_inner_keep_le [DecidableEq X] {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {n : X → ℕ} {f : ℕ → ℝ}
    (hf : Monotone f) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hA : ∀ x x', kernel A x x' ≠ 0 → n x ≤ n x' + 1 ∧ n x' ≤ n x + 1) {y : ℓ²(X, ℂ)}
    (hy : (Function.support y).Finite) :
    (inner ℂ (keep f n y) (A (keep f n y))).re ≤
      (inner ℂ y (A y)).re + 3 * ‖A‖ * ∑' x, f (n x + 1) ^ 2 * ‖y x‖ ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ x, y x ≠ 0 → n x < N := by
    obtain ⟨N, hN⟩ := (hy.image n).bddAbove
    exact ⟨N + 1, fun x hx ↦ Nat.lt_succ_of_le (hN ⟨x, hx, rfl⟩)⟩
  set u : ℕ → ℓ²(X, ℂ) := fun i ↦ cut {x | n x = i} y with hu
  have h1 : y = ∑ i ∈ range N, u i := by
    have h := sum_cut_level hN (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp)
    simp only [Complex.ofReal_one, one_smul] at h
    rw [hu, ← h]
    exact lp.ext <| funext fun x ↦ by simp
  have h2 : keep f n y = ∑ i ∈ range N, (√(1 - f i ^ 2) : ℂ) • u i :=
    sum_cut_level hN (fun i ↦ √(1 - f i ^ 2)) (C := 1) _
  have h0 : ∀ i j, ¬(i ≤ j + 1 ∧ j ≤ i + 1) → inner ℂ (u i) (A (u j)) = 0 := fun i j hij ↦
    inner_cut_eq_zero (fun x hx x' hx' ↦ by
      by_contra h
      have h3 := hA x x' h
      rw [show n x = i from hx, show n x' = j from hx'] at h3
      exact hij h3) y y
  have h3 : inner ℂ (keep f n y) (A (keep f n y)) = ∑ i ∈ range N, ∑ j ∈ range N,
      ((√(1 - f i ^ 2) * √(1 - f j ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (A (u j)) := by
    rw [h2, map_sum, sum_inner]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  have h4 : inner ℂ y (A y) = ∑ i ∈ range N, ∑ j ∈ range N, inner ℂ (u i) (A (u j)) := by
    conv_lhs => rw [h1]
    rw [map_sum, sum_inner]
    exact sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have h5 : (inner ℂ (keep f n y) (A (keep f n y))).re - (inner ℂ y (A y)).re ≤
      ∑ i ∈ range N, ∑ j ∈ range N, ‖A‖ * (if i ≤ j + 1 ∧ j ≤ i + 1 then
        (f (i + 1) * ‖u i‖) * (f (j + 1) * ‖u j‖) else 0) := by
    rw [h3, h4, ← Complex.sub_re, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    rw [Complex.re_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs with hij
    · obtain ⟨h6, h7⟩ := one_sub_sqrt_mul_sqrt_le hf hf0 hf1 hij.1 hij.2
      refine (Complex.re_le_norm _).trans ?_
      have h8 : ((√(1 - f i ^ 2) * √(1 - f j ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (A (u j)) -
          inner ℂ (u i) (A (u j)) =
          -(((1 - √(1 - f i ^ 2) * √(1 - f j ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (A (u j))) := by
        push_cast
        ring
      rw [h8, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h6]
      have h9 : ‖(inner ℂ (u i) (A (u j)) : ℂ)‖ ≤ ‖u i‖ * (‖A‖ * ‖u j‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
      calc _ ≤ f (i + 1) * f (j + 1) * (‖u i‖ * (‖A‖ * ‖u j‖)) :=
            mul_le_mul h7 h9 (norm_nonneg _) (mul_nonneg (hf0 _) (hf0 _))
        _ = _ := by ring
    · rw [h0 i j hij]
      simp
  simp only [← mul_sum] at h5
  have h6 := mul_le_mul_of_nonneg_left (sum_sum_adjacent_le N fun i ↦ f (i + 1) * ‖u i‖)
    (norm_nonneg A)
  have h7 := sum_norm_sq_cut_level hy hN fun i ↦ f (i + 1) ^ 2
  simp only [mul_pow] at h6
  rw [h7] at h6
  linarith

/-! ### Resetting the large values of one index -/

/-- **A Hamiltonian** `d + Σ_k h_k` **with bounded terms local in the indices** `S k`, seen from the
reset operators: the term `h_k` commutes with the functions of the labels `e ∉ S k` and with the
operators `|0⟩⟨z|` of these indices, and changes the level `n_e`, a function of the label, by at
most one. -/
structure Resets.IsLocal {E Z K : Type*} [DecidableEq X] (𝓡 : Resets E Z X)
    (h : K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (S : K → Finset E) (n : E → X → ℕ) : Prop where
  level_eq : ∀ e x x', 𝓡.label e x = 𝓡.label e x' → n e x = n e x'
  level_reset : ∀ e x, n e (𝓡.reset e x) = 0
  level_reset_of_ne : ∀ e e' x, e' ≠ e → n e' (𝓡.reset e x) = n e' x
  level_le : ∀ k e x x', kernel (h k) x x' ≠ 0 → n e x ≤ n e x' + 1 ∧ n e x' ≤ n e x + 1
  commute_mulOp : ∀ k e, e ∉ S k → ∀ (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
    (∀ x x', 𝓡.label e x = 𝓡.label e x' → G x = G x') → Commute (h k) (mulOp G C hG)
  commute_unit : ∀ k e, e ∉ S k → ∀ z, Commute (h k) (𝓡.unit e z)

section Step

variable {E Z K : Type*} [DecidableEq X] {𝓡 : Resets E Z X}
  {h : K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {S : K → Finset E} {n : E → X → ℕ}

/-- The energy of a term does not change if an index outside its support is reset. -/
theorem Resets.IsLocal.sum_inner_reset [DecidableEq Z] (H : 𝓡.IsLocal h S n) {k : K} {e : E}
    (hk : e ∉ S k) {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) {y : ℓ²(X, ℂ)}
    (hy : (Function.support y).Finite) (hF : ∀ x, |f (n e x)| ≤ 1) {C : Finset Z}
    (hC : ∀ x, y x ≠ 0 → 𝓡.label e x ∈ C) :
    inner ℂ (keep f (n e) y) (h k (keep f (n e) y)) +
      ∑ z ∈ C, inner ℂ (𝓡.unit e z (mulOp (fun x ↦ f (n e x)) 1 hF y))
        (h k (𝓡.unit e z (mulOp (fun x ↦ f (n e x)) 1 hF y))) = inner ℂ y (h k y) := by
  set F := mulOp (fun x ↦ f (n e x)) 1 hF with hFdef
  have hcF : Commute (h k) F := H.commute_mulOp k e hk _ _ _ fun x x' hx ↦ by
    rw [H.level_eq e x x' hx]
  have hcJ : Commute (h k) (keep f (n e)) := H.commute_mulOp k e hk _ _ _ fun x x' hx ↦ by
    rw [H.level_eq e x x' hx]
  have hsF : IsSelfAdjoint F := isSelfAdjoint_mulOp _ _ _
  have hsJ : IsSelfAdjoint (keep f (n e)) := isSelfAdjoint_mulOp _ _ _
  have h1 : ∀ z ∈ C, inner ℂ (𝓡.unit e z (F y)) (h k (𝓡.unit e z (F y))) =
      inner ℂ (𝓡.unit e z (F y)) (𝓡.unit e z (h k (F y))) := fun z _ ↦ by
    rw [show h k (𝓡.unit e z (F y)) = 𝓡.unit e z (h k (F y)) from
      congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (F y)) (H.commute_unit k e hk z).eq]
  have hFy : ∀ x, F y x ≠ 0 → y x ≠ 0 := fun x hx h0 ↦ hx (by
    rw [hFdef, mulOp_apply, h0, mul_zero])
  rw [sum_congr rfl h1, 𝓡.sum_inner_unit e C (hy.subset hFy) fun x hx ↦ hC x (hFy x hx)]
  rw [show h k (keep f (n e) y) = keep f (n e) (h k y) from
      congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T y) hcJ.eq,
    show h k (F y) = F (h k y) from
      congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T y) hcF.eq,
    ← ContinuousLinearMap.adjoint_inner_right (keep f (n e)), hsJ.adjoint_eq,
    ← ContinuousLinearMap.adjoint_inner_right F, hsF.adjoint_eq, ← inner_add_right]
  congr 1
  refine lp.ext <| funext fun x ↦ ?_
  rw [lp.coeFn_add, Pi.add_apply, keep, hFdef, mulOp_apply, mulOp_apply, mulOp_apply, mulOp_apply,
    ← mul_assoc, ← mul_assoc, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Real.mul_self_sqrt (by nlinarith [hf0 (n e x), hf1 (n e x)]),
    show 1 - f (n e x) ^ 2 + f (n e x) * f (n e x) = 1 by ring, Complex.ofReal_one, one_mul]

/-- **Resetting one index** costs at most the energy `ε`. Let `T` contain the configurations of `T'`
with `f(n_e) ≠ 1` and those of `T'` with the index `e` reset. If `E₁` is a lower bound of the
energies of the states supported in `T`, then `E₁ - ε` is one for the states supported in `T'`. -/
theorem Resets.IsLocal.lowerBound_step [Fintype K] [DecidableEq E] (H : 𝓡.IsLocal h S n) {e : E}
    {f : ℕ → ℝ} (hf : Monotone f) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) {d : X → ℝ} {G v ε : ℝ}
    (hd : ∀ x, f (n e x) ≠ 0 → d (𝓡.reset e x) + G ≤ d x)
    (hv : ∑ k with e ∈ S k, ‖h k‖ ≤ v) (hε : ∀ i, 4 * v * f (i + 1) ^ 2 ≤ ε + G * f i ^ 2)
    {T T' : Set X} (h1 : ∀ x ∈ T', f (n e x) ≠ 1 → x ∈ T) (h2 : ∀ x ∈ T', 𝓡.reset e x ∈ T)
    {E₁ : ℝ} (hE : ∀ y ∈ trialStates T, E₁ * ‖y‖ ^ 2 ≤ energy d (∑ k, h k) y) {y : ℓ²(X, ℂ)}
    (hy : y ∈ trialStates T') : (E₁ - ε) * ‖y‖ ^ 2 ≤ energy d (∑ k, h k) y := by
  classical
  obtain ⟨hy, hyT⟩ := hy
  have hF : ∀ x, |f (n e x)| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hf0 _)]; exact hf1 _
  set F := mulOp (fun x ↦ f (n e x)) 1 hF with hFdef
  set J := keep f (n e) with hJ
  set C : Finset Z := hy.toFinset.image (𝓡.label e) with hCdef
  have hC : ∀ x, y x ≠ 0 → 𝓡.label e x ∈ C := fun x hx ↦
    mem_image_of_mem _ (hy.mem_toFinset.2 hx)
  have hFy : ∀ x, F y x ≠ 0 → y x ≠ 0 := fun x hx h0 ↦ hx (by
    rw [hFdef, mulOp_apply, h0, mul_zero])
  have hJy : ∀ x, J y x ≠ 0 → y x ≠ 0 := fun x hx h0 ↦ hx (by
    rw [hJ, keep, mulOp_apply, h0, mul_zero])
  have hFs : (Function.support (F y)).Finite := hy.subset hFy
  have hf2 : ∀ x, 0 ≤ 1 - f (n e x) ^ 2 := fun x ↦ by nlinarith [hf0 (n e x), hf1 (n e x)]
  have hJn : ∀ x, ‖J y x‖ ^ 2 = (1 - f (n e x) ^ 2) * ‖y x‖ ^ 2 := fun x ↦ by
    rw [hJ, keep, mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hf2 x)]
  have hFn : ∀ x, ‖F y x‖ ^ 2 = f (n e x) ^ 2 * ‖y x‖ ^ 2 := fun x ↦ by
    rw [hFdef, mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- the kept part and the reset parts are trial states
  have hJt : J y ∈ trialStates T := ⟨hy.subset hJy, fun x hx ↦ h1 x (hyT (hJy x hx)) fun h ↦ hx (by
    have := hJn x
    rw [h, one_pow, sub_self, zero_mul] at this
    simpa using this)⟩
  have hFt : ∀ z, 𝓡.unit e z (F y) ∈ trialStates T := fun z ↦
    ⟨(hFs.image _).subset (𝓡.support_unit_subset e z _), fun x₀ hx₀ ↦ by
      obtain ⟨x, hx, rfl⟩ := 𝓡.support_unit_subset e z _ hx₀
      exact h2 x (hyT (hFy x hx))⟩
  have hs : ∀ g : X → ℝ, Summable fun x ↦ g x * ‖y x‖ ^ 2 := fun g ↦
    summable_of_hasFiniteSupport (hy.subset fun x hx h ↦ hx (by simp [h]))
  -- the norms
  have hnorm : ‖J y‖ ^ 2 + ∑ z ∈ C, ‖𝓡.unit e z (F y)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [𝓡.sum_norm_sq_unit e C hFs fun x hx ↦ hC x (hFy x hx), ← tsum_norm_sq, ← tsum_norm_sq,
      ← tsum_norm_sq, tsum_congr hJn, tsum_congr hFn, ← (hs _).tsum_add (hs _)]
    exact tsum_congr fun x ↦ by ring
  -- the diagonal energies
  have hdiag : ∑' x, d x * ‖J y x‖ ^ 2 + ∑ z ∈ C, ∑' x, d x * ‖𝓡.unit e z (F y) x‖ ^ 2 ≤
      ∑' x, d x * ‖y x‖ ^ 2 - ∑' x, G * f (n e x) ^ 2 * ‖y x‖ ^ 2 := by
    rw [𝓡.sum_diag_unit e C hFs (fun x hx ↦ hC x (hFy x hx)),
      tsum_congr fun x ↦ show d x * ‖J y x‖ ^ 2 = d x * (1 - f (n e x) ^ 2) * ‖y x‖ ^ 2 by
        rw [hJn, mul_assoc],
      tsum_congr fun x ↦ show d (𝓡.reset e x) * ‖F y x‖ ^ 2 =
        d (𝓡.reset e x) * f (n e x) ^ 2 * ‖y x‖ ^ 2 by rw [hFn, mul_assoc],
      ← (hs _).tsum_add (hs _), ← (hs _).tsum_sub (hs _)]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) ((hs _).add (hs _)) ((hs _).sub (hs _))
    rw [← add_mul, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases h0 : f (n e x) = 0
    · simp [h0]
    · nlinarith [mul_le_mul_of_nonneg_right (hd x h0) (sq_nonneg (f (n e x)))]
  -- the terms
  set W := ∑' x, f (n e x + 1) ^ 2 * ‖y x‖ ^ 2 with hW
  have hterm : ∀ k, (inner ℂ (J y) (h k (J y))).re +
      ∑ z ∈ C, (inner ℂ (𝓡.unit e z (F y)) (h k (𝓡.unit e z (F y)))).re ≤
      (inner ℂ y (h k y)).re + if e ∈ S k then 4 * ‖h k‖ * W else 0 := fun k ↦ by
    split_ifs with hk
    · have h3 := re_inner_keep_le hf hf0 hf1 (fun x x' ↦ H.level_le k e x x') hy
      have h4 : ∑ z ∈ C, (inner ℂ (𝓡.unit e z (F y)) (h k (𝓡.unit e z (F y)))).re ≤
          ‖h k‖ * W := by
        calc _ ≤ ∑ z ∈ C, ‖h k‖ * ‖𝓡.unit e z (F y)‖ ^ 2 := by
              refine sum_le_sum fun z _ ↦ (Complex.re_le_norm _).trans ?_
              refine (norm_inner_le_norm _ _).trans ?_
              calc _ ≤ ‖𝓡.unit e z (F y)‖ * (‖h k‖ * ‖𝓡.unit e z (F y)‖) :=
                    mul_le_mul_of_nonneg_left ((h k).le_opNorm _) (norm_nonneg _)
                _ = _ := by ring
          _ = ‖h k‖ * ∑' x, f (n e x) ^ 2 * ‖y x‖ ^ 2 := by
              rw [← mul_sum, 𝓡.sum_norm_sq_unit e C hFs fun x hx ↦ hC x (hFy x hx), ← tsum_norm_sq,
                tsum_congr hFn]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              refine Summable.tsum_le_tsum (fun x ↦ ?_) (hs _) (hs _)
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hf0 _) (hf (Nat.le_succ _)) 2) (by positivity)
      linarith
    · have h3 := congrArg Complex.re (H.sum_inner_reset hk hf0 hf1 hy hF hC)
      rw [Complex.add_re, Complex.re_sum] at h3
      rw [add_zero]
      exact h3.le
  have hterms := sum_le_sum fun k (_ : k ∈ univ) ↦ hterm k
  rw [sum_add_distrib, sum_add_distrib, sum_comm, ← sum_filter] at hterms
  have hvW : ∑ k with e ∈ S k, 4 * ‖h k‖ * W ≤ 4 * v * W := by
    rw [← sum_mul, ← mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun x ↦ by positivity)
    linarith
  have hsum : ∀ u : ℓ²(X, ℂ), (inner ℂ u ((∑ k, h k) u)).re = ∑ k, (inner ℂ u (h k u)).re :=
    fun u ↦ by rw [_root_.sum_apply, inner_sum, Complex.re_sum]
  have hlow : E₁ * ‖y‖ ^ 2 ≤ energy d (∑ k, h k) (J y) +
      ∑ z ∈ C, energy d (∑ k, h k) (𝓡.unit e z (F y)) := by
    rw [← hnorm, mul_add, mul_sum]
    exact add_le_add (hE _ hJt) (sum_le_sum fun z _ ↦ hE _ (hFt z))
  have hbal : 4 * v * W ≤ ε * ‖y‖ ^ 2 + ∑' x, G * f (n e x) ^ 2 * ‖y x‖ ^ 2 := by
    rw [hW, ← tsum_norm_sq, ← tsum_mul_left, ← tsum_mul_left, ← (hs fun _ ↦ ε).tsum_add (hs _)]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) ((hs _).mul_left _) ((hs fun _ ↦ ε).add (hs _))
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hε _) (by positivity)
  simp only [energy, hsum, sum_add_distrib] at hlow ⊢
  linarith

end Step

/-! ### All indices -/

section Ground

variable {E Z K : Type*} [DecidableEq X] [DecidableEq E] [Fintype K] {𝓡 : Resets E Z X}
  {h : K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {S : K → Finset E} {n : E → X → ℕ}

/-- The weight of the levels that are reset: `0` below `L`, `r^{L + w - i}` for `L ≤ i ≤ L + w`, and
`1` above. -/
def profile (L w : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  if i < L then 0 else r ^ (L + w - i)

theorem profile_nonneg (L w : ℕ) {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : 0 ≤ profile L w r i := by
  rw [profile]
  split_ifs
  exacts [le_rfl, pow_nonneg hr _]

theorem profile_le_one (L w : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (i : ℕ) :
    profile L w r i ≤ 1 := by
  rw [profile]
  split_ifs
  exacts [zero_le_one, pow_le_one₀ hr hr1]

theorem monotone_profile (L w : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Monotone (profile L w r) := fun i j hij ↦ by
  by_cases hi : i < L
  · rw [profile, ite_eq_left hi]
    exact profile_nonneg L w hr j
  · rw [profile, profile, ite_eq_right hi, ite_eq_right (by omega)]
    exact pow_le_pow_of_le_one hr hr1 (by omega)

/-- The balance of the commutator term and the gain of energy. -/
theorem profile_balance (L w : ℕ) {r c G : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c)
    (hG : 0 ≤ G) (hrG : c ≤ G * r ^ 2) (i : ℕ) :
    c * profile (L + 1) w r (i + 1) ^ 2 ≤ c * r ^ (2 * w) + G * profile (L + 1) w r i ^ 2 := by
  have hc' : 0 ≤ c * r ^ (2 * w) := by positivity
  rcases lt_trichotomy i L with h | rfl | h
  · rw [profile, profile, ite_eq_left (by omega), ite_eq_left (by omega)]
    simpa using hc'
  · rw [profile, profile, ite_eq_right (by omega), ite_eq_left (by omega),
      show i + 1 + w - (i + 1) = w by omega, ← pow_mul, mul_comm w 2]
    simp
  · rw [profile, profile, ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases Nat.lt_or_ge i (L + 1 + w) with h1 | h1
    · obtain ⟨j, hj⟩ : ∃ j, L + 1 + w - i = j + 1 := ⟨L + 1 + w - i - 1, by omega⟩
      rw [hj, show L + 1 + w - (i + 1) = j by omega, pow_succ r j, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hrG (sq_nonneg (r ^ j))]
    · rw [show L + 1 + w - i = 0 by omega, show L + 1 + w - (i + 1) = 0 by omega]
      have hG' : c ≤ G := hrG.trans (mul_le_of_le_one_right hG (pow_le_one₀ hr hr1))
      simpa using hG'.trans (le_add_of_nonneg_left hc')

/-- **A lower bound of the energy of the truncated theory is one of the untruncated theory, up to
an error proportional to the number of indices**, for every state of finite support. -/
theorem Resets.IsLocal.lowerBound [Fintype E] (H : 𝓡.IsLocal h S n) {d : X → ℝ} {L w : ℕ}
    {G v : ℝ} (hv0 : 0 < v) (hd : ∀ e x, L < n e x → d (𝓡.reset e x) + G ≤ d x)
    (hv : ∀ e, ∑ k with e ∈ S k, ‖h k‖ ≤ v) (hG : 4 * v ≤ G) {E₁ : ℝ}
    (hE : ∀ y ∈ trialStates {x | ∀ e, n e x ≤ L + w}, E₁ * ‖y‖ ^ 2 ≤ energy d (∑ k, h k) y)
    {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) :
    (E₁ - Fintype.card E * (4 * v * (4 * v / G) ^ w)) * ‖y‖ ^ 2 ≤ energy d (∑ k, h k) y := by
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  set r := √(4 * v / G) with hrdef
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hG0).2 hG)
  have hr2 : r ^ 2 = 4 * v / G := Real.sq_sqrt (by positivity)
  set ε := 4 * v * (4 * v / G) ^ w with hε
  have hb := profile_balance L w (r := r) (c := 4 * v) (G := G) hr hr1 (by positivity)
    hG0.le (by rw [hr2]; field_simp; exact le_rfl)
  rw [pow_mul, hr2, ← hε] at hb
  have key : ∀ A : Finset E, ∀ y ∈ trialStates {x : X | ∀ e ∉ A, n e x ≤ L + w},
      (E₁ - A.card * ε) * ‖y‖ ^ 2 ≤ energy d (∑ k, h k) y := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using hE
    | insert e A he ih =>
      intro y hy
      have h1 := H.lowerBound_step (e := e) (monotone_profile (L + 1) w hr hr1)
        (profile_nonneg _ _ hr) (profile_le_one _ _ hr hr1) (d := d) (G := G) (v := v) (ε := ε)
        (fun x hx ↦ hd e x (by
          by_contra h
          exact hx (by rw [profile, ite_eq_left (by omega)]))) (hv e) hb
        (T := {x : X | ∀ e ∉ A, n e x ≤ L + w}) (T' := {x : X | ∀ e' ∉ insert e A, n e' x ≤ L + w})
        (fun x hx h e' he' ↦ ?_) (fun x hx e' he' ↦ ?_) ih hy
      · rw [card_insert_of_notMem he]
        push_cast
        refine le_of_eq_of_le ?_ h1
        ring
      · by_cases hee : e' = e
        · subst hee
          by_contra h2
          exact h (by rw [profile, ite_eq_right (by omega), show L + 1 + w - n e' x = 0 by omega,
            pow_zero])
        · exact hx e' (by simp [hee, he'])
      · by_cases hee : e' = e
        · subst hee
          rw [H.level_reset]
          exact Nat.zero_le _
        · rw [H.level_reset_of_ne e e' x hee]
          exact hx e' (by simp [hee, he'])
  have h2 := key univ y ⟨hy, fun x _ e he ↦ absurd (mem_univ e) he⟩
  rwa [card_univ] at h2

end Ground

/-! ### Ground state energies -/

/-- **The ground state energy** of the Hamiltonian `d + A` on the states supported in a set `S` of
configurations: the infimum of the energies of the normalized states of finite support in `S`. -/
def groundEnergy (d : X → ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (S : Set X) : ℝ :=
  sInf (energy d A '' {y | y ∈ trialStates S ∧ ‖y‖ = 1})

theorem sub_norm_mul_le_energy {d : X → ℝ} {d₀ : ℝ} (hd : ∀ x, d₀ ≤ d x)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {S : Set X} {y : ℓ²(X, ℂ)} (hy : y ∈ trialStates S) :
    (d₀ - ‖A‖) * ‖y‖ ^ 2 ≤ energy d A y := by
  have h1 : d₀ * ‖y‖ ^ 2 ≤ ∑' x, d x * ‖y x‖ ^ 2 := by
    rw [← tsum_norm_sq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hd x) (by positivity))
      ((summable_norm_sq y).mul_left _)
      (summable_of_mem_trialStates hy fun x hx ↦ by simp [hx])
  have h2 : ‖(inner ℂ y (A y) : ℂ)‖ ≤ ‖y‖ * (‖A‖ * ‖y‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg y))
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  rw [energy]
  nlinarith

theorem energy_smul (d : X → ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (c : ℝ) (y : ℓ²(X, ℂ)) :
    energy d A ((c : ℂ) • y) = c ^ 2 * energy d A y := by
  have h1 : ∀ x, d x * ‖((c : ℂ) • y) x‖ ^ 2 = c ^ 2 * (d x * ‖y x‖ ^ 2) := fun x ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [energy, energy, tsum_congr h1, tsum_mul_left, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem bddBelow_energy {d : X → ℝ} {d₀ : ℝ} (hd : ∀ x, d₀ ≤ d x)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (S : Set X) :
    BddBelow (energy d A '' {y | y ∈ trialStates S ∧ ‖y‖ = 1}) := by
  refine ⟨d₀ - ‖A‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [hy.2] using sub_norm_mul_le_energy hd A hy.1

theorem nonempty_energy (d : X → ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {S : Set X} (hS : S.Nonempty) :
    (energy d A '' {y | y ∈ trialStates S ∧ ‖y‖ = 1}).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hS
  have h : Function.support (lp.single 2 x (1 : ℂ) : ℓ²(X, ℂ)) ⊆ {x} := fun z hz ↦ by
    by_contra h
    exact hz (lp.single_apply_ne _ _ _ h)
  refine ⟨_, lp.single 2 x 1,
    ⟨⟨(Set.finite_singleton x).subset h, h.trans (by simpa using hx)⟩, ?_⟩, rfl⟩
  rw [lp.norm_single (by norm_num), norm_one]

/-- The ground state energy is a lower bound of the energy. -/
theorem groundEnergy_mul_le {d : X → ℝ} {d₀ : ℝ} (hd : ∀ x, d₀ ≤ d x)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {S : Set X} {y : ℓ²(X, ℂ)} (hy : y ∈ trialStates S) :
    groundEnergy d A S * ‖y‖ ^ 2 ≤ energy d A y := by
  by_cases h0 : y = 0
  · simp [h0, energy]
  have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
  have h1 := csInf_le (bddBelow_energy hd A S) ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
  · rw [energy_smul] at h1
    calc _ ≤ (‖y‖⁻¹ ^ 2 * energy d A y) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by field_simp
  · exact hy.1.subset fun x hx h ↦ hx (by rw [lp.coeFn_smul, Pi.smul_apply, h, smul_zero])
  · exact fun x hx ↦ hy.2 fun h ↦ hx (by rw [lp.coeFn_smul, Pi.smul_apply, h, smul_zero])
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']

theorem le_groundEnergy {d : X → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {S : Set X} (hS : S.Nonempty)
    {E₁ : ℝ} (h : ∀ y ∈ trialStates S, E₁ * ‖y‖ ^ 2 ≤ energy d A y) : E₁ ≤ groundEnergy d A S := by
  refine le_csInf (nonempty_energy d A hS) ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa [hy.2] using h y hy.1

theorem groundEnergy_anti {d : X → ℝ} {d₀ : ℝ} (hd : ∀ x, d₀ ≤ d x)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {S T : Set X} (hS : S.Nonempty) (hST : S ⊆ T) :
    groundEnergy d A T ≤ groundEnergy d A S :=
  le_groundEnergy hS fun _ hy ↦ groundEnergy_mul_le hd A ⟨hy.1, hy.2.trans hST⟩

/-- **The truncation error of the ground state energy per index does not depend on the volume.** Let
every term `h_k` be local in the indices `S k` and change the levels by at most one, let resetting
an index of level larger than `L` lower the diagonal energy by at least `G`, and let the terms at an
index have total norm at most `v`, `4 v ≤ G`. The ground state energy of the theory truncated to the
levels `n_e ≤ L + w` exceeds that of the untruncated theory by at most `|E| 4 v (4 v / G)^w`. -/
theorem Resets.IsLocal.groundEnergy_sub_le {E Z K : Type*} [DecidableEq X] [DecidableEq E]
    [Fintype E] [Fintype K] {𝓡 : Resets E Z X} {h : K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {S : K → Finset E} {n : E → X → ℕ} (H : 𝓡.IsLocal h S n) {d : X → ℝ} {d₀ : ℝ}
    (hd0 : ∀ x, d₀ ≤ d x)
    {L w : ℕ} {G v : ℝ} (hv0 : 0 < v) (hd : ∀ e x, L < n e x → d (𝓡.reset e x) + G ≤ d x)
    (hv : ∀ e, ∑ k with e ∈ S k, ‖h k‖ ≤ v) (hG : 4 * v ≤ G)
    (hne : {x | ∀ e, n e x ≤ L + w}.Nonempty) :
    groundEnergy d (∑ k, h k) Set.univ ≤ groundEnergy d (∑ k, h k) {x | ∀ e, n e x ≤ L + w} ∧
      groundEnergy d (∑ k, h k) {x | ∀ e, n e x ≤ L + w} ≤ groundEnergy d (∑ k, h k) Set.univ +
        Fintype.card E * (4 * v * (4 * v / G) ^ w) := by
  refine ⟨groundEnergy_anti hd0 _ hne (Set.subset_univ _), ?_⟩
  have h1 := le_groundEnergy (S := Set.univ) (hne.mono (Set.subset_univ _)) fun y hy ↦
    H.lowerBound (w := w) hv0 hd hv hG (fun y hy ↦ groundEnergy_mul_le hd0 _ hy) hy.1
  linarith

end FluxTail

end LGT
