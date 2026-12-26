/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlockOperators
import LGTLean.Reduction.GroundStatePairs
import LGTLean.Reduction.UniformSystem

/-!
# The gap of a Hamiltonian from its gaps on finite sets of configurations

Let `H = d + W` on the space with the basis `|x⟩`, with a real function `d` that tends to infinity
and a bounded symmetric operator `W` that does not mix the configurations in a set `T` with others.
A *gapped vacuum* of `H` on a subset `T'` (`LGT.IsGappedVacuum`) is an eigenvector `Ω` of the
compression of `H` to `T'`, with the component one on a configuration `x₀` and the eigenvalue `E₁`,
such that the energy of the vectors on `T'` orthogonal to `Ω` is at least `(E₁ + κ) ‖·‖²`. Such
vectors result from a convergent expansion around `x₀`, which needs finitely many labels at every
site. Suppose that every finite subset of `T` is contained in a set `T' ⊆ T` with a gapped vacuum,
with the same `x₀` and `κ > 0`. Then

* the ground state `ψ` of `H` on the square-summable functions on `T` exists, is unique, and the
  energy of the states orthogonal to it is at least `(E₀ + κ) ‖·‖²`
  (`LGT.exists_gapped_groundState_of_exhaustion`);
* a unitary operator that commutes with `H`, does not mix the configurations in the sets `T'` with
  others and preserves the component on `x₀` fixes `ψ`, and it fixes the vectors `Ω`
  (`LGT.extend_eq_of_exhaustion`, `LGT.IsGappedVacuum.apply_eq`). No unitarity is needed for `Ω`.

In a lattice gauge theory these operators are the gauge transformations.

*The proof.* Among the combinations of two states of finite support there is one orthogonal to `Ω`,
for a set `T'` that contains both supports; since `E₀ ≤ E₁` its energy is at least
`(E₀ + κ) ‖·‖²`, and `LGT.FluxTail.exists_groundState_of_pairs` applies. The image of `Ω` under a
symmetry is an eigenvector with the same eigenvalue and the same component on `x₀`, hence equal to
`Ω`. If `E₁ < E₀ + κ`, then `Ω` is not orthogonal to `ψ`, so that a symmetry that fixes `Ω` fixes
`ψ`.

The statements are the library's own and mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.IsGappedVacuum` — gapped vacua.
* `LGT.IsGappedGroundStateIn` — the ground state on a set of configurations, unique and with a gap.

## Main results

* `LGT.IsGappedVacuum.groundEnergyOn_eq`, `LGT.IsGappedVacuum.apply_eq` — the energy and the
  symmetries of a gapped vacuum.
* `LGT.extend_eq_of_commute` — symmetries of a unique eigenvector.
* `LGT.exists_gapped_groundState_of_exhaustion` — **the gap without truncation**.
* `LGT.extend_eq_of_exhaustion` — **the ground state is fixed by the symmetries**.
-/

open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open Finset ManyBody FluxTail Filter

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

/-! ### Coordinates of the images of vectors -/

/-- The coordinates of the image of a vector. -/
theorem repr_apply_eq_sum (b : Module.Basis X ℂ M) (U : Module.End ℂ M) (y : M) (x : X) :
    b.repr (U y) x = ∑ x' ∈ (b.repr y).support, b.repr y x' * b.repr (U (b x')) x := by
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun x' _ ↦ by rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- An operator that does not map basis vectors outside `T` into `T` preserves the vectors without
components in `T`. -/
theorem repr_apply_eq_zero {U : Module.End ℂ M} {T : Set X}
    (hU : ∀ x x', b.repr (U (b x')) x ≠ 0 → x ∈ T → x' ∈ T) {y : M} (hy : ∀ x ∈ T, b.repr y x = 0)
    {x : X} (hx : x ∈ T) : b.repr (U y) x = 0 := by
  rw [repr_apply_eq_sum]
  refine sum_eq_zero fun x' _ ↦ ?_
  by_cases h : b.repr (U (b x')) x = 0
  · rw [h, mul_zero]
  · rw [hy x' (hU x x' h hx), zero_mul]

theorem mem_of_repr_sub_smul {T : Set X} {y y' : M} (hy : ∀ x, b.repr y x ≠ 0 → x ∈ T)
    (hy' : ∀ x, b.repr y' x ≠ 0 → x ∈ T) (a : ℂ) (x : X) (hx : b.repr (y - a • y') x ≠ 0) :
    x ∈ T := by
  by_contra h1
  refine hx ?_
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, not_not.1 fun h2 ↦ h1 (hy x h2),
    not_not.1 fun h2 ↦ h1 (hy' x h2), smul_zero, sub_zero]

/-! ### Gapped vacua -/

/-- **A gapped vacuum of `H` on a set `T` of configurations**: a vector `Ω` on `T` with the
component one on the configuration `x₀` which is an eigenvector of the compression of `H` to `T`,
with the eigenvalue `E₁`, such that the energy of the vectors on `T` orthogonal to `Ω` is at least
`(E₁ + κ) ‖·‖²`. -/
structure IsGappedVacuum (b : Module.Basis X ℂ M) (H : Module.End ℂ M) (T : Set X) (x₀ : X)
    (κ : ℝ) (Ω : M) (E₁ : ℝ) : Prop where
  vacuum : b.repr Ω x₀ = 1
  mem : ∀ x, b.repr Ω x ≠ 0 → x ∈ T
  eigen : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) → basisInner b y (H Ω) = E₁ * basisInner b y Ω
  gap : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) → basisInner b Ω y = 0 →
    (E₁ + κ) * (basisInner b y y).re ≤ (basisInner b y (H y)).re

namespace IsGappedVacuum

variable {H : Module.End ℂ M} {T : Set X} {x₀ : X} {κ : ℝ} {Ω : M} {E₁ : ℝ}

theorem vacuum_mem (h : IsGappedVacuum b H T x₀ κ Ω E₁) : x₀ ∈ T :=
  h.mem x₀ (by rw [h.vacuum]; exact one_ne_zero)

theorem basisInner_self_ne_zero (h : IsGappedVacuum b H T x₀ κ Ω E₁) : basisInner b Ω Ω ≠ 0 :=
  fun h2 ↦ by
    rw [basisInner_self_eq_zero_iff] at h2
    have h3 := h.vacuum
    rw [h2] at h3
    simp at h3

theorem re_basisInner_self_pos (h : IsGappedVacuum b H T x₀ κ Ω E₁) :
    0 < (basisInner b Ω Ω).re := by
  refine lt_of_le_of_ne (re_basisInner_self_nonneg b Ω) fun h1 ↦ h.basisInner_self_ne_zero ?_
  rw [← ofReal_re_basisInner_self, ← h1, Complex.ofReal_zero]

/-- The energy of the vacuum. -/
theorem energy_eq (h : IsGappedVacuum b H T x₀ κ Ω E₁) :
    (basisInner b Ω (H Ω)).re = E₁ * (basisInner b Ω Ω).re := by
  rw [h.eigen Ω h.mem, Complex.re_ofReal_mul]

/-- The least energy on a larger set is at most the energy of the vacuum. -/
theorem le_of_lower_bound (h : IsGappedVacuum b H T x₀ κ Ω E₁) {T' : Set X} (hT : T ⊆ T') {E₀ : ℝ}
    (hE₀ : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T') →
      E₀ * (basisInner b y y).re ≤ (basisInner b y (H y)).re) : E₀ ≤ E₁ := by
  have h1 := hE₀ Ω fun x hx ↦ hT (h.mem x hx)
  rw [h.energy_eq] at h1
  exact le_of_mul_le_mul_right h1 h.re_basisInner_self_pos

/-- The part of a vector orthogonal to the vacuum. -/
theorem basisInner_sub (h : IsGappedVacuum b H T x₀ κ Ω E₁) (y : M) :
    basisInner b Ω (y - (basisInner b Ω y / basisInner b Ω Ω) • Ω) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h.basisInner_self_ne_zero, sub_self]

/-- The energy of the vacuum is the least energy on the set. -/
theorem mul_le (h : IsGappedVacuum b H T x₀ κ Ω E₁) (hH : IsAdjoint b H H) (hκ : 0 ≤ κ) {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → x ∈ T) :
    E₁ * (basisInner b y y).re ≤ (basisInner b y (H y)).re := by
  have hadd : ∀ u u' w, basisInner b (u + u') w = basisInner b u w + basisInner b u' w :=
    fun u u' w ↦ by rw [map_add, LinearMap.add_apply]
  have hsmul : ∀ (a : ℂ) u w, basisInner b (a • u) w = star a * basisInner b u w :=
    fun a u w ↦ by rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; rfl
  set c : ℂ := basisInner b Ω y / basisInner b Ω Ω with hc
  set y' := y - c • Ω with hy'
  have horth : basisInner b Ω y' = 0 := h.basisInner_sub y
  have horth' : basisInner b y' Ω = 0 := by rw [← star_basisInner, horth, star_zero]
  have hyT : ∀ x, b.repr y' x ≠ 0 → x ∈ T := mem_of_repr_sub_smul hy h.mem c
  have h1 : y = y' + c • Ω := by rw [hy']; abel
  have h2 := h.gap y' hyT horth
  have h3 : basisInner b y' (H Ω) = 0 := by rw [h.eigen y' hyT, horth', mul_zero]
  have h4 : basisInner b Ω (H y') = 0 := by rw [← hH, ← star_basisInner, h3, star_zero]
  have h5 : basisInner b y y = basisInner b y' y' + ((‖c‖ ^ 2 : ℝ) : ℂ) * basisInner b Ω Ω := by
    conv_lhs => rw [h1]
    rw [hadd, map_add, map_add, hsmul, hsmul, map_smul, map_smul, horth, horth',
      Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, smul_eq_mul, smul_eq_mul]
    ring
  have h6 : basisInner b y (H y) = basisInner b y' (H y') +
      ((‖c‖ ^ 2 * E₁ : ℝ) : ℂ) * basisInner b Ω Ω := by
    conv_lhs => rw [h1]
    rw [map_add H, map_smul H, hadd, map_add, map_add, hsmul, hsmul, map_smul, map_smul, h3, h4,
      h.eigen Ω h.mem, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
      ← Complex.star_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [h5, h6, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  nlinarith [mul_nonneg hκ (re_basisInner_self_nonneg b y')]

/-- **The eigenvalue of a gapped vacuum is the least energy** on the set. -/
theorem groundEnergyOn_eq (h : IsGappedVacuum b H T x₀ κ Ω E₁) (hH : IsAdjoint b H H)
    (hκ : 0 ≤ κ) {e₀ : ℝ}
    (hb : ∀ y, e₀ * (basisInner b y y).re ≤ (basisInner b y (H y)).re) :
    groundEnergyOn b H T = E₁ :=
  le_antisymm (h.le_of_lower_bound subset_rfl fun _ hy ↦
      groundEnergyOn_mul_le hb fun x hx ↦ by_contra fun h1 ↦ hx (hy x h1))
    (le_groundEnergyOn ⟨x₀, h.vacuum_mem⟩ fun _ hy ↦ h.mul_le hH hκ hy)

/-- **A gapped vacuum is fixed by the symmetries** that preserve the component on `x₀`: `U Ω = Ω`
for every operator `U` that commutes with `H`, does not mix the configurations in `T` with others,
and preserves the component on `x₀` of every vector. -/
theorem apply_eq (h : IsGappedVacuum b H T x₀ κ Ω E₁) (hκ : 0 < κ) {U : Module.End ℂ M}
    (hU : Commute U H) (hUT : ∀ x x', b.repr (U (b x')) x ≠ 0 → (x ∈ T ↔ x' ∈ T))
    (hU0 : ∀ y, b.repr (U y) x₀ = b.repr y x₀) : U Ω = Ω := by
  classical
  -- the image of `Ω` has the same energy
  have hUΩ : ∀ x, b.repr (U Ω) x ≠ 0 → x ∈ T := fun x hx ↦ by
    rw [repr_apply_eq_sum] at hx
    obtain ⟨x', hx', h1⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact (hUT x x' (right_ne_zero_of_mul h1)).2 (h.mem x' (Finsupp.mem_support_iff.1 hx'))
  have hΩx : ∀ x ∈ T, b.repr (H Ω) x = E₁ * b.repr Ω x := fun x hx ↦ by
    have h2 := h.eigen (b x) fun x' hx' ↦ by
      have h3 : x' = x := by
        by_contra h3
        rw [b.repr_self, Finsupp.single_eq_of_ne h3] at hx'
        exact hx' rfl
      exact h3 ▸ hx
    rwa [basisInner_basis_left, basisInner_basis_left] at h2
  have hUe : ∀ x ∈ T, b.repr (H (U Ω)) x = E₁ * b.repr (U Ω) x := fun x hx ↦ by
    have h1 : ∀ x ∈ T, b.repr (H Ω - (E₁ : ℂ) • Ω) x = 0 := fun x hx ↦ by
      rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hΩx x hx, smul_eq_mul, sub_self]
    have h2 := repr_apply_eq_zero (fun x x' h3 h4 ↦ (hUT x x' h3).1 h4) h1 hx
    have h3 : H (U Ω) = U (H Ω) := (LinearMap.congr_fun hU.eq Ω).symm
    rw [map_sub, map_smul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, ← h3,
      smul_eq_mul, sub_eq_zero] at h2
    exact h2
  -- the difference is an eigenvector without component on `x₀`
  set δ := U Ω - Ω with hδ
  have hδT : ∀ x, b.repr δ x ≠ 0 → x ∈ T := by
    have h1 := mem_of_repr_sub_smul hUΩ h.mem 1
    rwa [one_smul] at h1
  set c : ℂ := basisInner b Ω δ / basisInner b Ω Ω with hc
  set δ' := δ - c • Ω with hδ'
  have hδT' : ∀ x, b.repr δ' x ≠ 0 → x ∈ T := mem_of_repr_sub_smul hδT h.mem c
  have hδe : ∀ x ∈ T, b.repr (H δ') x = E₁ * b.repr δ' x := fun x hx ↦ by
    simp only [hδ', hδ, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      hUe x hx, hΩx x hx]
    ring
  have hδ0 : δ' = 0 := by
    have h1 : basisInner b δ' (H δ') = E₁ * basisInner b δ' δ' := by
      rw [basisInner_eq_sum b subset_rfl, basisInner_eq_sum b subset_rfl, mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [hδe x (hδT' x (Finsupp.mem_support_iff.1 hx))]
      ring
    have h2 := h.gap δ' hδT' (h.basisInner_sub δ)
    rw [h1, Complex.re_ofReal_mul] at h2
    have h3 : (basisInner b δ' δ').re = 0 := by
      nlinarith [re_basisInner_self_nonneg b δ']
    rw [← basisInner_self_eq_zero_iff b, ← ofReal_re_basisInner_self, h3, Complex.ofReal_zero]
  have h1 : b.repr δ x₀ = 0 := by rw [hδ, map_sub, Finsupp.sub_apply, hU0, sub_self]
  have h2 : δ = c • Ω := sub_eq_zero.1 hδ0
  have h3 : c = 0 := by
    have h4 := congrArg (fun y ↦ b.repr y x₀) h2
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, h.vacuum, h1, mul_one] at h4
    exact h4.symm
  rw [h3, zero_smul] at h2
  exact sub_eq_zero.1 h2

end IsGappedVacuum

/-! ### Symmetries of square-summable eigenvectors -/

/-- **A unique eigenvector is fixed by a symmetry that fixes a vector not orthogonal to it.** Let
`U` be a unitary operator on the vectors of finite support, with the inverse `U'`, that commutes
with `H` and does not mix the basis vectors of `S` with others. Let `ψ`, supported in `S`, be a
square-summable solution of `H ψ = E₀ ψ`, of which every solution supported in `S` is a multiple.
If `U Ω = Ω` for a vector `Ω` of finite support with `⟨ψ, Ω⟩ ≠ 0`, the extension of `U` fixes
`ψ`. -/
theorem extend_eq_of_commute {U U' H : Module.End ℂ M}
    (hU : IsAdjoint b U U') (h1 : U' * U = 1) (hcomm : Commute U' H) {S : Set X}
    (hS : ∀ x x', b.repr (U' (b x)) x' ≠ 0 → x' ∈ S → x ∈ S) {E₀ : ℝ} {ψ : ℓ²(X, ℂ)}
    (hψS : ∀ x ∉ S, ψ x = 0) (hψ : ∀ x, actL2 b H ψ x = E₀ * ψ x)
    (huniq : ∀ u : ℓ²(X, ℂ), (∀ x ∉ S, u x = 0) → (∀ x, actL2 b H u x = E₀ * u x) →
      u = ⟪ψ, u⟫_ℂ • ψ) {Ω : M} (hΩ : U Ω = Ω) (h0 : ⟪ψ, toL2 b Ω⟫_ℂ ≠ 0) :
    extend b U ψ = ψ := by
  have hB : IsBoundedBy b U 1 := isBoundedBy_one_of_sum (ι := Unit) (A := fun _ ↦ U)
    (A' := fun _ ↦ U') (fun _ ↦ hU) (by simpa using h1) ()
  have hB' := hB.adjoint zero_le_one hU
  have key : ∀ y, ⟪toL2 b y, extend b U ψ⟫_ℂ = ⟪toL2 b (U' y), ψ⟫_ℂ := fun y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_extend zero_le_one hB hU,
      extend_toL2 hB']
  have hH : ∀ y, ⟪toL2 b (H y), ψ⟫_ℂ = E₀ * ⟪toL2 b y, ψ⟫_ℂ := fun y ↦ by
    have h2 : (innerSL ℂ ψ).toLinearMap ∘ₗ toL2 b ∘ₗ H =
        (E₀ : ℂ) • ((innerSL ℂ ψ).toLinearMap ∘ₗ toL2 b) := b.ext fun x ↦ by
      change ⟪ψ, toL2 b (H (b x))⟫_ℂ = E₀ * ⟪ψ, toL2 b (b x)⟫_ℂ
      rw [← inner_conj_symm, show ⟪toL2 b (H (b x)), ψ⟫_ℂ = E₀ * ψ x from hψ x,
        ← inner_conj_symm ψ, inner_toL2_basis, map_mul, Complex.conj_ofReal]
    have h3 : ⟪ψ, toL2 b (H y)⟫_ℂ = E₀ * ⟪ψ, toL2 b y⟫_ℂ := LinearMap.congr_fun h2 y
    rw [← inner_conj_symm, h3, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have h2 := huniq (extend b U ψ) (fun x hx ↦ ?_) fun x ↦ ?_
  · set c := ⟪ψ, extend b U ψ⟫_ℂ with hc
    have h3 : c * ⟪toL2 b Ω, ψ⟫_ℂ = ⟪toL2 b Ω, ψ⟫_ℂ := by
      rw [← inner_smul_right, ← h2, key]
      congr 2
      conv_lhs => rw [← hΩ, ← Module.End.mul_apply, h1, Module.End.one_apply]
    have h4 : ⟪toL2 b Ω, ψ⟫_ℂ ≠ 0 := fun h4 ↦ h0 (by rw [← inner_conj_symm, h4, map_zero])
    rw [h2, mul_eq_right₀ h4 |>.1 h3, one_smul]
  · rw [← inner_toL2_basis b x, key, lp.inner_eq_tsum]
    refine (tsum_congr fun x' ↦ ?_).trans tsum_zero
    by_cases h3 : b.repr (U' (b x)) x' = 0
    · rw [toL2_apply, h3, inner_zero_left]
    · rw [hψS x' fun h4 ↦ hx (hS x x' h3 h4), inner_zero_right]
  · rw [actL2, key, ← inner_toL2_basis b x, key,
      show U' (H (b x)) = H (U' (b x)) from LinearMap.congr_fun hcomm.eq (b x), hH]

/-! ### Gapped ground states -/

/-- `ψ` is **the ground state of `H` on the configurations in `T`, with a gap at least `κ`**: a
normalized square-summable function on `T` with `H ψ = E₀ ψ`, `E₀` the least energy of the states of
finite support on `T`; the energy of the states of finite support on `T` orthogonal to `ψ` is at
least `(E₀ + κ) ‖·‖²`; and every square-summable solution of `H u = E₀ u` on `T` is a multiple of
`ψ`. -/
structure IsGappedGroundStateIn (b : Module.Basis X ℂ M) (H : Module.End ℂ M) (T : Set X) (κ : ℝ)
    (ψ : ℓ²(X, ℂ)) : Prop where
  norm_eq_one : ‖ψ‖ = 1
  eq_zero : ∀ x ∉ T, ψ x = 0
  eigen : ∀ x, actL2 b H ψ x = groundEnergyOn b H T * ψ x
  gap : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) → ⟪ψ, toL2 b y⟫_ℂ = 0 →
    (groundEnergyOn b H T + κ) * (basisInner b y y).re ≤ (basisInner b y (H y)).re
  unique : ∀ u : ℓ²(X, ℂ), (∀ x ∉ T, u x = 0) →
    (∀ x, actL2 b H u x = groundEnergyOn b H T * u x) → u = ⟪ψ, u⟫_ℂ • ψ

namespace IsGappedGroundStateIn

variable {H : Module.End ℂ M} {T : Set X} {κ : ℝ} {ψ : ℓ²(X, ℂ)}

/-- Every normalized solution of `H u = E₀ u` is a gapped ground state. -/
theorem of_eigen (h : IsGappedGroundStateIn b H T κ ψ) {u : ℓ²(X, ℂ)} (hu : ‖u‖ = 1)
    (huT : ∀ x ∉ T, u x = 0) (hue : ∀ x, actL2 b H u x = groundEnergyOn b H T * u x) :
    IsGappedGroundStateIn b H T κ u := by
  have h1 := h.unique u huT hue
  set c := ⟪ψ, u⟫_ℂ with hc
  have h2 : ‖c‖ = 1 := by
    have h3 := congrArg norm h1
    rwa [norm_smul, h.norm_eq_one, mul_one, hu, eq_comm] at h3
  have h3 : ψ = (starRingEnd ℂ) c • u := by
    rw [h1, smul_smul, Complex.conj_mul', h2]
    simp
  refine ⟨hu, huT, hue, fun y hy h0 ↦ h.gap y hy ?_, fun w hw hwe ↦ ?_⟩
  · rw [h3, inner_smul_left, h0, mul_zero]
  · conv_lhs => rw [h.unique w hw hwe, h3, inner_smul_left, smul_smul, mul_right_comm,
      Complex.conj_conj, Complex.mul_conj', h2]
    simp

/-- If one function is the ground state on two sets of configurations, the least energies agree. -/
theorem groundEnergyOn_eq (h : IsGappedGroundStateIn b H T κ ψ) {T' : Set X} {κ' : ℝ}
    (h' : IsGappedGroundStateIn b H T' κ' ψ) : groundEnergyOn b H T = groundEnergyOn b H T' := by
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra h1
    push Not at h1
    have h2 := h.norm_eq_one
    rw [show ψ = 0 from lp.ext (funext h1), norm_zero] at h2
    exact zero_ne_one h2
  exact Complex.ofReal_injective (mul_right_cancel₀ hx ((h.eigen x).symm.trans (h'.eigen x)))

/-- A smaller gap. -/
theorem mono (h : IsGappedGroundStateIn b H T κ ψ) {κ' : ℝ} (hκ : κ' ≤ κ) :
    IsGappedGroundStateIn b H T κ' ψ :=
  { h with
    gap := fun y hy h0 ↦ (mul_le_mul_of_nonneg_right (add_le_add_right hκ _)
      (re_basisInner_self_nonneg b y)).trans (h.gap y hy h0) }

end IsGappedGroundStateIn

/-! ### The ground state without truncation -/

section Exhaustion

variable {d : X → ℝ} {W : Module.End ℂ M} {c : ℝ} {T : Set X} {x₀ : X} {κ : ℝ}

/-- **The energies of pairs of states.** Let every finite subset of `T` be contained in a subset of
`T` with a gapped vacuum of `H`, and let `E₀` be a lower bound of the energy on `T`. Among the
combinations of any two states of finite support on `T` there is one, with coefficients not both
zero, of energy at least `(E₀ + κ) ‖·‖²`. -/
theorem exists_add_mul_le_of_exhaustion {H : Module.End ℂ M}
    (hex : ∀ P : Finset X, (P : Set X) ⊆ T →
      ∃ T' ⊆ T, (P : Set X) ⊆ T' ∧ ∃ Ω E₁, IsGappedVacuum b H T' x₀ κ Ω E₁) {E₀ : ℝ}
    (hE₀ : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) →
      E₀ * (basisInner b y y).re ≤ (basisInner b y (H y)).re) {y₁ y₂ : M}
    (hy₁ : ∀ x, b.repr y₁ x ≠ 0 → x ∈ T) (hy₂ : ∀ x, b.repr y₂ x ≠ 0 → x ∈ T) :
    ∃ a₁ a₂ : ℂ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
      (E₀ + κ) * (basisInner b (a₁ • y₁ + a₂ • y₂) (a₁ • y₁ + a₂ • y₂)).re ≤
        (basisInner b (a₁ • y₁ + a₂ • y₂) (H (a₁ • y₁ + a₂ • y₂))).re := by
  classical
  obtain ⟨T', hT'T, hP, Ω, E₁, h⟩ := hex ((b.repr y₁).support ∪ (b.repr y₂).support) fun x hx ↦ by
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx
    · exact hy₁ x (Finsupp.mem_support_iff.1 hx)
    · exact hy₂ x (Finsupp.mem_support_iff.1 hx)
  have hyT : ∀ a₁ a₂ : ℂ, ∀ x, b.repr (a₁ • y₁ + a₂ • y₂) x ≠ 0 → x ∈ T' := fun a₁ a₂ x hx ↦ by
    refine hP (mem_coe.2 ?_)
    by_contra h1
    rw [mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at h1
    refine hx ?_
    rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      h1.1, h1.2]
    simp
  have key : ∀ a₁ a₂ : ℂ, a₁ * basisInner b Ω y₁ + a₂ * basisInner b Ω y₂ = 0 →
      (E₀ + κ) * (basisInner b (a₁ • y₁ + a₂ • y₂) (a₁ • y₁ + a₂ • y₂)).re ≤
        (basisInner b (a₁ • y₁ + a₂ • y₂) (H (a₁ • y₁ + a₂ • y₂))).re := fun a₁ a₂ h1 ↦
    (mul_le_mul_of_nonneg_right (add_le_add_left (h.le_of_lower_bound hT'T hE₀) _)
      (re_basisInner_self_nonneg b _)).trans (h.gap _ (hyT a₁ a₂) (by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1]))
  by_cases h1 : basisInner b Ω y₁ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, key 1 0 (by rw [h1]; simp)⟩
  · exact ⟨basisInner b Ω y₂, -basisInner b Ω y₁, Or.inr (neg_ne_zero.2 h1), key _ _ (by ring)⟩

/-- The energy of a Hamiltonian `d + W` with `d → ∞` and `W` bounded is bounded below. -/
theorem exists_lower_bound [Nonempty X] (hB : IsBoundedBy b W c)
    (hdlim : Tendsto d cofinite atTop) :
    ∃ e₀ : ℝ, ∀ y, e₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + W) y)).re := by
  obtain ⟨x₀, hx₀⟩ := hdlim.exists_forall_le
  refine ⟨d x₀ - ‖extend b W‖, fun y ↦ ?_⟩
  rw [← energy_toL2 hB, ← norm_sq_toL2]
  exact sub_norm_mul_le_energy hx₀ _ (S := Set.univ)
    (mem_trialStates_iff.2 ⟨y, fun x hx ↦ absurd (Set.mem_univ x) hx, rfl⟩)

variable (hc0 : 0 ≤ c) (hB : IsBoundedBy b W c) (hadj : IsAdjoint b W W)
  (hdlim : Tendsto d cofinite atTop) (hκ : 0 < κ)
  (hex : ∀ P : Finset X, (P : Set X) ⊆ T →
    ∃ T' ⊆ T, (P : Set X) ⊆ T' ∧ ∃ Ω E₁, IsGappedVacuum b (diagOp b d + W) T' x₀ κ Ω E₁)

include hc0 hB hadj hdlim hκ hex

/-- **The gap without truncation.** Let `H = d + W` with a real `d` that tends to infinity and a
bounded symmetric `W` that does not mix the configurations in `T` with others. Let every finite
subset of `T` be contained in a subset of `T` with a gapped vacuum of `H`, all with the same
configuration `x₀` and the same gap `κ > 0`, and let `E₀` be the least energy of the states of
finite support on `T`. There is a normalized `ψ` on `T` with `H ψ = E₀ ψ`; the energy of the states
of finite support on `T` orthogonal to `ψ` is at least `(E₀ + κ) ‖·‖²`; and every square-summable
solution of `H u = E₀ u` on `T` is a multiple of `ψ`. -/
theorem exists_gapped_groundState_of_exhaustion
    (hWT : ∀ x x', b.repr (W (b x')) x ≠ 0 → x ∈ T → x' ∈ T) :
    ∃ ψ : ℓ²(X, ℂ), ‖ψ‖ = 1 ∧ (∀ x ∉ T, ψ x = 0) ∧
      (∀ x, actL2 b (diagOp b d + W) ψ x = groundEnergyOn b (diagOp b d + W) T * ψ x) ∧
      (∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) → ⟪ψ, toL2 b y⟫_ℂ = 0 →
        (groundEnergyOn b (diagOp b d + W) T + κ) * (basisInner b y y).re ≤
          (basisInner b y ((diagOp b d + W) y)).re) ∧
      ∀ u : ℓ²(X, ℂ), (∀ x ∉ T, u x = 0) →
        (∀ x, actL2 b (diagOp b d + W) u x = groundEnergyOn b (diagOp b d + W) T * u x) →
          u = ⟪ψ, u⟫_ℂ • ψ := by
  have hself := isSelfAdjoint_extend hc0 hB hadj
  have hact : ∀ (u : ℓ²(X, ℂ)) x, actL2 b (diagOp b d + W) u x = d x * u x + extend b W u x :=
    fun u x ↦ actL2_eq_of_isAdjoint hc0 hB hadj
      (fun x ↦ by rw [LinearMap.add_apply, diagOp_basis]) u x
  -- the bounded part does not mix the configurations
  have hTS : ∀ u : ℓ²(X, ℂ), (∀ x ∉ T, u x = 0) → ∀ x ∉ T, extend b W u x = 0 := fun u hu x hx ↦ by
    have h1 := actL2_eq_of_isAdjoint (d := 0) hc0 hB hadj (H := W) (fun x ↦ by simp) u x
    rw [Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add] at h1
    rw [← h1, actL2, lp.inner_eq_tsum]
    refine (tsum_congr fun x' ↦ ?_).trans tsum_zero
    by_cases h2 : b.repr (W (b x)) x' = 0
    · rw [toL2_apply, h2, inner_zero_left]
    · rw [hu x' fun h4 ↦ hx (hWT x' x h2 h4), inner_zero_right]
  have hE := groundEnergyOn_eq hB d T
  obtain ⟨T₀, hT₀, -, Ω₀, E₁, h₀⟩ := hex ∅ (by simp)
  have hx₀ : x₀ ∈ T := hT₀ h₀.vacuum_mem
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨e₀, he₀⟩ := exists_lower_bound hB hdlim
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_groundState_of_pairs hdlim hself (S := T) ⟨x₀, hx₀⟩
    hTS hκ fun u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := (mem_trialStates_iff (b := b)).1 hu₁
      obtain ⟨y₂, hy₂, rfl⟩ := (mem_trialStates_iff (b := b)).1 hu₂
      obtain ⟨a₁, a₂, ha, h6⟩ := exists_add_mul_le_of_exhaustion hex
        (E₀ := groundEnergyOn b (diagOp b d + W) T)
        (fun y hy ↦ groundEnergyOn_mul_le he₀ fun x hx ↦ by_contra fun h7 ↦ hx (hy x h7))
        (fun x hx ↦ by_contra fun h7 ↦ hx (hy₁ x h7)) (fun x hx ↦ by_contra fun h7 ↦ hx (hy₂ x h7))
      refine ⟨a₁, a₂, ha, ?_⟩
      rwa [← map_smul, ← map_smul, ← map_add, energy_toL2 hB, norm_sq_toL2, ← hE]
  rw [← hE] at h3 h4 h5
  refine ⟨ψ, h1, h2, fun x ↦ (hact ψ x).trans (h3 x), fun y hy h0 ↦ ?_, fun u hu hu' ↦ ?_⟩
  · rw [← energy_toL2 hB, ← norm_sq_toL2]
    exact h4 _ (mem_trialStates_iff.2 ⟨y, fun x hx ↦ by_contra fun h6 ↦ hx (hy x h6), rfl⟩) h0
  · exact h5 u hu fun x ↦ (hact u x).symm.trans (hu' x)

omit hc0 hB hdlim hex in
/-- **The ground state is fixed by the symmetries.** Let `ψ` be the ground state on `T`, as in
`LGT.exists_gapped_groundState_of_exhaustion`, and let `U` be a unitary operator on the vectors of
finite support that commutes with `H` and preserves the component on `x₀` of every vector. Let every
finite subset of `T` be contained in a subset of `T` with a gapped vacuum whose configurations `U`
does not mix with others. Then the extension of `U` fixes `ψ`. -/
theorem extend_eq_of_exhaustion (U : (Module.End ℂ M)ˣ)
    (hU : IsAdjoint b (U : Module.End ℂ M) (U⁻¹ : (Module.End ℂ M)ˣ))
    (hcomm : Commute (U : Module.End ℂ M) (diagOp b d + W))
    (hU0 : ∀ y, b.repr ((U : Module.End ℂ M) y) x₀ = b.repr y x₀)
    (hUT : ∀ x x', b.repr ((U : Module.End ℂ M) (b x')) x ≠ 0 → (x ∈ T ↔ x' ∈ T))
    (hex : ∀ P : Finset X, (P : Set X) ⊆ T → ∃ T' ⊆ T, (P : Set X) ⊆ T' ∧
      (∀ x x', b.repr ((U : Module.End ℂ M) (b x')) x ≠ 0 → (x ∈ T' ↔ x' ∈ T')) ∧
        ∃ Ω E₁, IsGappedVacuum b (diagOp b d + W) T' x₀ κ Ω E₁) {ψ : ℓ²(X, ℂ)}
    (hψT : ∀ x ∉ T, ψ x = 0)
    (hψ : ∀ x, actL2 b (diagOp b d + W) ψ x = groundEnergyOn b (diagOp b d + W) T * ψ x)
    (hgap : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) → ⟪ψ, toL2 b y⟫_ℂ = 0 →
      (groundEnergyOn b (diagOp b d + W) T + κ) * (basisInner b y y).re ≤
        (basisInner b y ((diagOp b d + W) y)).re)
    (huniq : ∀ u : ℓ²(X, ℂ), (∀ x ∉ T, u x = 0) →
      (∀ x, actL2 b (diagOp b d + W) u x = groundEnergyOn b (diagOp b d + W) T * u x) →
        u = ⟪ψ, u⟫_ℂ • ψ) :
    extend b (U : Module.End ℂ M) ψ = ψ := by
  classical
  obtain ⟨T₀, hT₀, -, -, Ω₀, E₂, h₀⟩ := hex ∅ (by simp)
  have hx₀ : x₀ ∈ T := hT₀ h₀.vacuum_mem
  have hH : IsAdjoint b (diagOp b d + W) (diagOp b d + W) := (isAdjoint_diagOp d).add hadj
  -- a state of finite support with an energy close to the least energy
  obtain ⟨_, ⟨y, ⟨hyT, hy1⟩, rfl⟩, hy2⟩ := exists_lt_of_csInf_lt
    (s := (fun y ↦ (basisInner b y ((diagOp b d + W) y)).re) ''
      {y | (∀ x ∉ T, b.repr y x = 0) ∧ basisInner b y y = 1})
    ⟨_, b x₀, ⟨fun x hx ↦ by
        rw [b.repr_self, Finsupp.single_eq_of_ne]
        exact fun h1 ↦ hx (h1 ▸ hx₀), by
        rw [basisInner_basis_left, b.repr_self, Finsupp.single_eq_same]⟩, rfl⟩
    (show _ < groundEnergyOn b (diagOp b d + W) T + κ from lt_add_of_pos_right _ hκ)
  obtain ⟨T', hT', hP, hUT', Ω, E₁, h⟩ := hex (b.repr y).support fun x hx ↦
    by_contra fun h1 ↦ Finsupp.mem_support_iff.1 (mem_coe.1 hx) (hyT x h1)
  have hE₁ : E₁ < groundEnergyOn b (diagOp b d + W) T + κ := by
    have h1 := h.mul_le hH hκ.le (y := y) fun x hx ↦ hP (mem_coe.2 (Finsupp.mem_support_iff.2 hx))
    rw [hy1, Complex.one_re, mul_one] at h1
    exact h1.trans_lt hy2
  have h0 : ⟪ψ, toL2 b Ω⟫_ℂ ≠ 0 := fun h0 ↦ by
    have h1 := hgap Ω (fun x hx ↦ hT' (h.mem x hx)) h0
    rw [h.energy_eq] at h1
    exact absurd (le_of_mul_le_mul_right h1 h.re_basisInner_self_pos) (not_le.2 hE₁)
  refine extend_eq_of_commute hU (Units.inv_mul U) hcomm.units_inv_left (fun x x' hx hx' ↦ ?_) hψT
    hψ huniq (h.apply_eq hκ hcomm hUT' hU0) h0
  refine (hUT x x' fun h1 ↦ hx ?_).2 hx'
  rw [← isAdjoint_iff_repr.1 hU x' x, h1, star_zero]

end Exhaustion

end LGT
