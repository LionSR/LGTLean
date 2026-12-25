/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateBox

/-!
# Uniqueness and conserved charges of a gapped ground state

Let `H = d + T` on `ℓ²(X)`, with an unbounded diagonal term `d` and a bounded operator `T`, and let
`Ω` be a normalized ground state with energy `E₀` and gap `Δ > 0`, where the gap is tested on
finitely supported functions only (`LGT.FluxTail.IsGappedGroundState`). The gap holds on the
maximal domain: if `u` and `(H - E₀) u` are square-summable and `v = u - ⟨Ω, u⟩ Ω`, then
`Δ ‖v‖² ≤ Re ⟨v, (H - E₀) u⟩` (`LGT.FluxTail.IsGappedGroundState.mul_norm_sq_le`). This has three
consequences.

* `E₀` is a lower bound of the energy (`LGT.FluxTail.IsGappedGroundState.mul_norm_sq_le_energy`),
  which need not be assumed.
* Every square-summable solution `u` of `H u = E₀ u` is a multiple of `Ω`
  (`LGT.FluxTail.IsGappedGroundState.eq_smul`).
* If a function `G` on the configurations is conserved by `H`, then `Ω` is supported on one level
  set of `G` (`LGT.FluxTail.IsGappedGroundState.eq_zero_of_notMem`,
  `LGT.FluxTail.HopData.IsGappedGroundState.exists_charge`). In a lattice gauge theory `G` is the
  violation of Gauss' law at the vertices, and the statement is that the ground state has a definite
  static charge at every vertex.

The function `u` need not lie in any prescribed domain. Let `r = (H - E₀) u`. For a finite set `S`
of configurations the function `y_S = 1_S (u - c_S Ω)`, with `c_S` such that `y_S ⟂ Ω`, is finitely
supported, and since `(H - E₀) (u - c_S Ω) = r`, the diagonal term drops out of the energy of `y_S`:
`Δ ‖y_S‖² ≤ Re ⟨y_S, r⟩ - Re ⟨y_S, T 1_{Sᶜ} (u - c_S Ω)⟩`. The last term tends to zero as `S` grows.

A gap in one sector only, with no condition on the energy of the others, is
`LGT.FluxTail.HopData.IsGappedGroundStateOn`; adding a constant to the diagonal term outside the
sector gives a Hamiltonian with a gap on the whole space and the same ground state.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.HopData.IsGappedGroundStateOn` — a gapped ground state among the functions supported
  in a set of configurations.
* `LGT.FluxTail.HopData.penalize` — the Hamiltonian with a constant added outside a set.

## Main results

* `LGT.FluxTail.IsGappedGroundState.mul_norm_sq_le` — the gap on the maximal domain.
* `LGT.FluxTail.IsGappedGroundState.mul_norm_sq_le_energy` — an eigenvector with a gap is a ground
  state.
* `LGT.FluxTail.IsGappedGroundState.eq_smul` — **a gapped ground state is unique**.
* `LGT.FluxTail.IsGappedGroundState.eq_zero_of_notMem` — a gapped ground state is supported in one
  sector of a conserved quantity.
* `LGT.FluxTail.HopData.IsGappedGroundState.exists_charge` — the same for weighted permutations.
* `LGT.FluxTail.HopData.IsGappedGroundState.of_sector` — conversely, a gap in one sector, and energy
  at least `E₀ + Δ` in the others, give a gap.
* `LGT.FluxTail.HopData.IsGappedGroundStateOn.penalize` — a gap in one sector is a gap on the whole
  space for a Hamiltonian that penalizes the other sectors.
* `LGT.FluxTail.HopData.isLowerBound_of_le_diag`,
  `LGT.FluxTail.HopData.IsGappedGroundStateOn.le_diag_add` — a lower bound of the energy, and an
  upper bound of the ground state energy of a sector.
-/

open scoped ENNReal ComplexConjugate lp InnerProductSpace
open Filter Topology

noncomputable section

namespace LGT

namespace FluxTail

variable {X K : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}

/-- The restrictions of a square-summable function to finite sets converge to it. -/
theorem tendsto_cut (u : ℓ²(X, ℂ)) :
    Tendsto (fun S : Finset X ↦ cut (S : Set X) u) atTop (𝓝 u) := by
  classical
  refine (lp.hasSum_single (p := 2) (by norm_num) u).congr fun S ↦ ?_
  refine lp.ext <| funext fun x ↦ ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem (Finset.mem_coe.2 hx), Finset.sum_eq_single_of_mem x hx fun y _ hy ↦
      lp.single_apply_ne _ _ _ hy.symm, lp.single_apply_self]
  · rw [cut_apply_of_notMem (fun h ↦ hx (Finset.mem_coe.1 h))]
    exact Finset.sum_eq_zero fun y hy ↦ lp.single_apply_ne _ _ _ fun h ↦ hx (h ▸ hy)

theorem finite_support_cut (S : Finset X) (u : ℓ²(X, ℂ)) :
    (Function.support (cut (S : Set X) u)).Finite :=
  S.finite_toSet.subset fun _ hx ↦ by_contra fun h ↦ hx (cut_apply_of_notMem h u)

/-- The gap tested on the restriction to a finite set of a solution of `H w = E₀ w + r`: the
diagonal term drops out. -/
private theorem IsGappedGroundState.mul_norm_sq_cut_le (h : IsGappedGroundState d T Ω E₀ Δ)
    {w r : ℓ²(X, ℂ)} (hw : ∀ x, d x * w x + T w x = E₀ * w x + r x) (S : Finset X)
    (horth : ⟪Ω, cut (S : Set X) w⟫_ℂ = 0) :
    Δ * ‖cut (S : Set X) w‖ ^ 2 ≤ (⟪cut (S : Set X) w, r⟫_ℂ).re -
      (⟪cut (S : Set X) w, T (w - cut (S : Set X) w)⟫_ℂ).re := by
  set y := cut (S : Set X) w with hy
  have h1 := h.gap y (finite_support_cut S w) horth
  -- the diagonal energy
  have h2 : ∑' x, d x * ‖y x‖ ^ 2 =
      E₀ * ‖y‖ ^ 2 + (⟪y, r⟫_ℂ).re - (⟪y, T w⟫_ℂ).re := by
    have h3 (x : X) : ((d x * ‖y x‖ ^ 2 : ℝ) : ℂ) = ⟪y x, (E₀ : ℂ) * y x + r x - T w x⟫_ℂ := by
      by_cases hx : x ∈ (S : Set X)
      · have h4 := hw x
        rw [hy, cut_apply_of_mem hx, RCLike.inner_apply,
          show (E₀ : ℂ) * w x + r x - T w x = d x * w x by linear_combination -h4, mul_assoc,
          Complex.mul_conj']
        push_cast
        ring
      · rw [hy, cut_apply_of_notMem hx]
        simp
    have h5 : ((∑' x, d x * ‖y x‖ ^ 2 : ℝ) : ℂ) = ⟪y, (E₀ : ℂ) • y + r - T w⟫_ℂ := by
      rw [Complex.ofReal_tsum, lp.inner_eq_tsum]
      exact tsum_congr h3
    have h6 := congrArg Complex.re h5
    rw [Complex.ofReal_re, inner_sub_right, inner_add_right, inner_smul_right, Complex.sub_re,
      Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K] at h6
    rw [h6]
    norm_num [← Complex.ofReal_pow]
  rw [h2] at h1
  rw [map_sub, inner_sub_right, Complex.sub_re]
  linarith

/-- **The gap on the maximal domain.** Let `Ω` be a normalized ground state of `H = d + T` with
energy `E₀` and gap `Δ`, the gap being tested on finitely supported functions. If `u` and
`r = (H - E₀) u` are square-summable, and `v = u - ⟨Ω, u⟩ Ω`, then `Δ ‖v‖² ≤ Re ⟨v, (H - E₀) u⟩`. -/
theorem IsGappedGroundState.mul_norm_sq_le (h : IsGappedGroundState d T Ω E₀ Δ)
    {u r : ℓ²(X, ℂ)} (hu : ∀ x, d x * u x + T u x = E₀ * u x + r x) :
    Δ * ‖u - ⟪Ω, u⟫_ℂ • Ω‖ ^ 2 ≤ (⟪u - ⟪Ω, u⟫_ℂ • Ω, r⟫_ℂ).re := by
  have hself : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  -- the coefficient that makes the restriction to `S` orthogonal to `Ω`
  set c : Finset X → ℂ := fun S ↦ ⟪Ω, cut (S : Set X) u⟫_ℂ / ⟪Ω, cut (S : Set X) Ω⟫_ℂ with hc
  have hden : Tendsto (fun S : Finset X ↦ ⟪Ω, cut (S : Set X) Ω⟫_ℂ) atTop (𝓝 1) := by
    rw [← hself]
    exact tendsto_const_nhds.inner (tendsto_cut Ω)
  have hclim : Tendsto c atTop (𝓝 ⟪Ω, u⟫_ℂ) := by
    have h1 := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (tendsto_cut u)
    have h2 := h1.div hden one_ne_zero
    rwa [div_one] at h2
  set w : Finset X → ℓ²(X, ℂ) := fun S ↦ u - c S • Ω with hwdef
  have hw (S : Finset X) (x : X) : d x * w S x + T (w S) x = E₀ * w S x + r x := by
    have h1 : w S x = u x - c S * Ω x := rfl
    have h2 : T (w S) x = T u x - c S * T Ω x := by
      rw [hwdef]
      simp only [map_sub, map_smul]
      rfl
    rw [h1, h2]
    linear_combination hu x - c S * h.eigen x
  set v : ℓ²(X, ℂ) := u - ⟪Ω, u⟫_ℂ • Ω with hv
  have hwlim : Tendsto w atTop (𝓝 v) := tendsto_const_nhds.sub (hclim.smul_const Ω)
  have hylim : Tendsto (fun S : Finset X ↦ cut (S : Set X) (w S)) atTop (𝓝 v) := by
    have h1 : (fun S : Finset X ↦ cut (S : Set X) (w S)) =
        fun S : Finset X ↦ cut (S : Set X) u - c S • cut (S : Set X) Ω := by
      funext S
      rw [hwdef, map_sub, map_smul]
    rw [h1]
    exact (tendsto_cut u).sub (hclim.smul (tendsto_cut Ω))
  have hev : ∀ᶠ S : Finset X in atTop, Δ * ‖cut (S : Set X) (w S)‖ ^ 2 ≤
      (⟪cut (S : Set X) (w S), r⟫_ℂ).re -
        (⟪cut (S : Set X) (w S), T (w S - cut (S : Set X) (w S))⟫_ℂ).re := by
    refine (hden.eventually_ne one_ne_zero).mono fun S hS ↦ ?_
    refine h.mul_norm_sq_cut_le (hw S) S ?_
    rw [hwdef, map_sub, map_smul, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hS,
      sub_self]
  have hlim : Δ * ‖v‖ ^ 2 ≤ (⟪v, r⟫_ℂ).re - (⟪v, T (v - v)⟫_ℂ).re :=
    le_of_tendsto_of_tendsto ((hylim.norm.pow 2).const_mul Δ)
      (((Complex.continuous_re.tendsto _).comp (hylim.inner tendsto_const_nhds)).sub
        ((Complex.continuous_re.tendsto _).comp
          (hylim.inner ((T.continuous.tendsto _).comp (hwlim.sub hylim))))) hev
  rwa [sub_self, map_zero, inner_zero_right, Complex.zero_re, sub_zero] at hlim

/-- **A gapped ground state is unique.** Let `Ω` be a normalized ground state of `H = d + T` with
energy `E₀` and gap `Δ > 0`, the gap being tested on finitely supported functions. Every
square-summable `u` with `H u = E₀ u` is a multiple of `Ω`. -/
theorem IsGappedGroundState.eq_smul (h : IsGappedGroundState d T Ω E₀ Δ) (hΔ : 0 < Δ)
    {u : ℓ²(X, ℂ)} (hu : ∀ x, d x * u x + T u x = E₀ * u x) : u = ⟪Ω, u⟫_ℂ • Ω := by
  have hlim := h.mul_norm_sq_le (u := u) (r := 0) fun x ↦ by
    rw [hu, lp.coeFn_zero, Pi.zero_apply, add_zero]
  rw [inner_zero_right, Complex.zero_re] at hlim
  refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ?_ (sq_nonneg _))))
  by_contra hcon
  exact absurd hlim (not_le.2 (mul_pos hΔ (not_le.1 hcon)))

/-- **An eigenvector with a gap is a ground state.** If `T` is self-adjoint, `H Ω = E₀ Ω`, and the
energy of the finitely supported functions orthogonal to `Ω` is at least `E₀ + Δ`, `Δ ≥ 0`, then
`E₀` is a lower bound of the energy of all finitely supported functions. -/
theorem IsGappedGroundState.mul_norm_sq_le_energy (h : IsGappedGroundState d T Ω E₀ Δ)
    (hT : IsSelfAdjoint T) (hΔ : 0 ≤ Δ) {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) :
    E₀ * ‖y‖ ^ 2 ≤ ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re := by
  -- `d y` is square-summable
  have hmem : Memℓp (fun x ↦ (d x : ℂ) * y x) 2 :=
    memℓp_two_iff.2 (summable_of_hasFiniteSupport (hy.subset fun x hx hx' ↦ hx (by simp [hx'])))
  set dy : ℓ²(X, ℂ) := ⟨_, hmem⟩ with hdy
  have hdyx (x : X) : dy x = d x * y x := rfl
  set r : ℓ²(X, ℂ) := dy + T y - (E₀ : ℂ) • y with hr
  have hrx (x : X) : r x = d x * y x + T y x - E₀ * y x := rfl
  have h1 := h.mul_norm_sq_le (u := y) (r := r) fun x ↦ by rw [hrx]; ring
  -- `r = (H - E₀) y` is orthogonal to `Ω`
  have h2 : ⟪Ω, r⟫_ℂ = 0 := by
    have h3 : ⟪Ω, dy⟫_ℂ = ⟪(E₀ : ℂ) • Ω - T Ω, y⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      have h4 : ((E₀ : ℂ) • Ω - T Ω) x = d x * Ω x := by
        change (E₀ : ℂ) * Ω x - T Ω x = _
        linear_combination -h.eigen x
      rw [RCLike.inner_apply, RCLike.inner_apply, hdyx, h4, map_mul, Complex.conj_ofReal]
      ring
    have h4 : ⟪Ω, T y⟫_ℂ = ⟪T Ω, y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
    rw [hr, inner_sub_right, inner_add_right, inner_smul_right, h3, h4, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal]
    ring
  have h3 : (⟪y - ⟪Ω, y⟫_ℂ • Ω, r⟫_ℂ).re =
      ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re - E₀ * ‖y‖ ^ 2 := by
    have h4 : ⟪y, dy⟫_ℂ = ((∑' x, d x * ‖y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      rw [RCLike.inner_apply, hdyx, mul_assoc, Complex.mul_conj']
      push_cast
      rfl
    rw [inner_sub_left, inner_smul_left, h2, mul_zero, sub_zero, hr, inner_sub_right,
      inner_add_right, inner_smul_right, h4, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_num [← Complex.ofReal_pow]
  rw [h3] at h1
  linarith [mul_nonneg hΔ (sq_nonneg ‖y - ⟪Ω, y⟫_ℂ • Ω‖)]

/-- The energy `E₀` of a gapped ground state is a lower bound of the energy. -/
theorem HopData.IsGappedGroundState.isLowerBound [Fintype K] {𝓗 : HopData X K}
    (h : 𝓗.IsGappedGroundState Ω E₀ Δ) (hΔ : 0 ≤ Δ) : 𝓗.IsLowerBound E₀ := fun y ↦ by
  have hy : (Function.support y).Finite := by
    simp [Finsupp.fun_support_eq]
  set Y : ℓ²(X, ℂ) := ⟨fun x ↦ y x, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    (hy.subset fun x hx hx' ↦ hx (by simp [hx'])))⟩ with hY
  have h1 := h.isGappedGroundState.mul_norm_sq_le_energy (isSelfAdjoint_hoppingPart 𝓗) hΔ (y := Y)
    hy
  rwa [← form_eq, ← tsum_norm_sq] at h1

/-- **A gapped ground state lies in one sector.** If `T` commutes with the projection onto the set
`A` of configurations, and the gapped ground state `Ω` does not vanish at some point of `A`, then
`Ω` vanishes outside `A`. -/
theorem IsGappedGroundState.eq_zero_of_notMem (h : IsGappedGroundState d T Ω E₀ Δ) (hΔ : 0 < Δ)
    {A : Set X} (hA : ∀ ψ, cut A (T ψ) = T (cut A ψ)) {x₀ : X} (hx₀ : x₀ ∈ A) (h0 : Ω x₀ ≠ 0)
    {x : X} (hx : x ∉ A) : Ω x = 0 := by
  have h1 := h.eq_smul hΔ (u := cut A Ω) fun y ↦ by
    rw [← hA]
    by_cases hy : y ∈ A
    · rw [cut_apply_of_mem hy, cut_apply_of_mem hy, h.eigen]
    · rw [cut_apply_of_notMem hy, cut_apply_of_notMem hy, mul_zero, mul_zero, add_zero]
  have h2 (y : X) : cut A Ω y = ⟪Ω, cut A Ω⟫_ℂ * Ω y := by
    conv_lhs => rw [h1]
    rfl
  have h3 : ⟪Ω, cut A Ω⟫_ℂ ≠ 0 := fun h3 ↦ by
    have := h2 x₀
    rw [cut_apply_of_mem hx₀, h3, zero_mul] at this
    exact h0 this
  have h4 := h2 x
  rw [cut_apply_of_notMem hx] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left h3

/-- **The charge of a gapped ground state.** If a function `G` on the configurations is invariant
under all the permutations `σ_k` of the hopping terms, a gapped ground state is supported on one
level set of `G`. -/
theorem HopData.IsGappedGroundState.exists_charge [Fintype K] {𝓗 : HopData X K}
    (h : 𝓗.IsGappedGroundState Ω E₀ Δ) (hΔ : 0 < Δ) {Y : Type*} (G : X → Y)
    (hG : ∀ k x, G (𝓗.perm k x) = G x) : ∃ s, ∀ x, G x ≠ s → Ω x = 0 := by
  classical
  have hΩ0 : Ω ≠ 0 := norm_pos_iff.1 (by rw [h.norm_eq_one]; exact one_pos)
  obtain ⟨x₀, hx₀⟩ : ∃ x, Ω x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hΩ0 (lp.ext <| funext hcon)
  refine ⟨G x₀, fun x hx ↦
    h.isGappedGroundState.eq_zero_of_notMem hΔ (A := {x | G x = G x₀}) (fun ψ ↦ ?_) rfl hx₀ hx⟩
  have hG' (k : K) (y : X) : G ((𝓗.perm k).symm y) = G y := by
    rw [← hG k, Equiv.apply_symm_apply]
  have hcut (y z : X) (hyz : G z = G y) : cut {x | G x = G x₀} ψ z =
      if G y = G x₀ then ψ z else 0 := by
    split_ifs with hy
    · exact cut_apply_of_mem (hyz.trans hy) ψ
    · exact cut_apply_of_notMem (fun h' ↦ hy (hyz.symm.trans h')) ψ
  refine lp.ext <| funext fun y ↦ ?_
  rw [hoppingPart_apply]
  simp only [hcut y _ (hG _ y), hcut y _ (hG' _ y)]
  by_cases hy : G y = G x₀
  · rw [cut_apply_of_mem hy, hoppingPart_apply]
    simp only [hy, ite_true]
  · rw [cut_apply_of_notMem hy]
    simp only [hy, ite_false, mul_zero, add_zero, Finset.sum_const_zero]

/-- **The energy is the sum of the energies of the sectors**: for a set of configurations that the
permutations of the hopping terms preserve, the energy of a finitely supported function is that of
its restriction to the set plus that of its restriction to the complement. -/
theorem HopData.form_filter_add [Fintype K] (𝓗 : HopData X K) (p : X → Prop) [DecidablePred p]
    (hp : ∀ k x, p (𝓗.perm k x) ↔ p x) (y : X →₀ ℂ) :
    𝓗.form y = 𝓗.form (y.filter p) + 𝓗.form (y.filter fun x ↦ ¬p x) := by
  have hs (z : X →₀ ℂ) (f : X → ℂ) : Summable fun x ↦ conj (z x) * f x :=
    summable_of_hasFiniteSupport (z.support.finite_toSet.subset fun x hx ↦ by
      by_contra h
      exact hx (by simp [Finsupp.notMem_support_iff.1 h]))
  have hd (z : X →₀ ℂ) : Summable fun x ↦ 𝓗.diag x * ‖z x‖ ^ 2 :=
    summable_of_hasFiniteSupport (z.support.finite_toSet.subset fun x hx ↦ by
      by_contra h
      exact hx (by simp [Finsupp.notMem_support_iff.1 h]))
  simp only [HopData.form]
  rw [add_add_add_comm, ← (hd _).tsum_add (hd _), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  · refine tsum_congr fun x ↦ ?_
    by_cases hx : p x <;> simp [hx]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.add_re, ← (hs _ _).tsum_add (hs _ _)]
    refine congrArg Complex.re (tsum_congr fun x ↦ ?_)
    by_cases hx : p x <;> simp [hp, hx]

/-- **The gap sector by sector.** Let `G` be conserved by the hopping terms, and let `Ω` be a
normalized solution of `H Ω = E₀ Ω` supported on the level set `G = s`. If the energy of the
finitely supported functions on this level set that are orthogonal to `Ω` is at least `E₀ + Δ`, and
so is the energy of all finitely supported functions on the other level sets, then `Ω` is a ground
state with gap `Δ`. -/
theorem HopData.IsGappedGroundState.of_sector [Fintype K] {𝓗 : HopData X K} {Y : Type*}
    {G : X → Y} (hG : ∀ k x, G (𝓗.perm k x) = G x) {s : Y} (hnorm : ‖Ω‖ = 1)
    (heigen : ∀ x, 𝓗.act Ω x = E₀ * Ω x) (hΩ : ∀ x, G x ≠ s → Ω x = 0)
    (hgap : ∀ y : X →₀ ℂ, (∀ x, G x ≠ s → y x = 0) → ∑ x ∈ y.support, conj (Ω x) * y x = 0 →
      (E₀ + Δ) * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y)
    (hother : ∀ y : X →₀ ℂ, (∀ x, G x = s → y x = 0) →
      (E₀ + Δ) * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y) : 𝓗.IsGappedGroundState Ω E₀ Δ where
  norm_eq_one := hnorm
  eigen := heigen
  gap y hy := by
    classical
    have hsum (z : X →₀ ℂ) : Summable fun x ↦ ‖z x‖ ^ 2 :=
      summable_of_hasFiniteSupport (z.support.finite_toSet.subset fun x hx ↦ by
        by_contra h
        exact hx (by simp [Finsupp.notMem_support_iff.1 h]))
    have h1 := hgap (y.filter fun x ↦ G x = s) (fun x hx ↦ Finsupp.filter_apply_neg _ _ hx) (by
      rw [← hy, Finsupp.support_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : G x = s
      · simp [hx]
      · rw [ite_eq_right hx, hΩ x hx]
        simp)
    have h2 := hother (y.filter fun x ↦ ¬G x = s) fun x hx ↦
      Finsupp.filter_apply_neg _ _ (not_not.2 hx)
    have h3 : ∑' x, ‖y x‖ ^ 2 = ∑' x, ‖(y.filter fun x ↦ G x = s) x‖ ^ 2 +
        ∑' x, ‖(y.filter fun x ↦ ¬G x = s) x‖ ^ 2 := by
      rw [← (hsum _).tsum_add (hsum _)]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : G x = s <;> simp [hx]
    rw [𝓗.form_filter_add (fun x ↦ G x = s) (fun k x ↦ by rw [hG]), h3, mul_add]
    exact add_le_add h1 h2

/-! ### A gap in one sector -/

section Sector

variable [Fintype K]

/-- `Ω` is **a normalized ground state with gap `Δ` among the functions supported in the set `A`**
of configurations: `‖Ω‖ = 1`, `H Ω = E₀ Ω`, `Ω` vanishes outside `A`, and
`⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every finitely supported `y` that vanishes outside `A` and is
orthogonal to `Ω`. In a gauge theory `A` is the set of configurations that satisfy Gauss' law, and
nothing is assumed of the energy of the states that violate it. -/
structure HopData.IsGappedGroundStateOn (𝓗 : HopData X K) (A : Set X) (Ω : ℓ²(X, ℂ)) (E₀ Δ : ℝ) :
    Prop where
  norm_eq_one : ‖Ω‖ = 1
  eigen : ∀ x, 𝓗.act Ω x = E₀ * Ω x
  eq_zero : ∀ x ∉ A, Ω x = 0
  gap : ∀ y : X →₀ ℂ, (∀ x ∉ A, y x = 0) → ∑ x ∈ y.support, conj (Ω x) * y x = 0 →
    (E₀ + Δ) * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y

/-- A gapped ground state on the whole space that is supported in `A` is one among the functions
supported in `A`. -/
theorem HopData.IsGappedGroundState.on {𝓗 : HopData X K} (h : 𝓗.IsGappedGroundState Ω E₀ Δ)
    {A : Set X} (hA : ∀ x ∉ A, Ω x = 0) : 𝓗.IsGappedGroundStateOn A Ω E₀ Δ :=
  ⟨h.norm_eq_one, h.eigen, hA, fun y _ ↦ h.gap y⟩

open Classical in
/-- The Hamiltonian with the energy `W` added to the configurations outside `A`. -/
def HopData.penalize (𝓗 : HopData X K) (A : Set X) (W : ℝ) : HopData X K where
  diag x := 𝓗.diag x + if x ∈ A then 0 else W
  perm := 𝓗.perm
  coeff := 𝓗.coeff
  bound := 𝓗.bound
  norm_coeff_le := 𝓗.norm_coeff_le

omit [Fintype K] in
theorem HopData.penalize_diag_of_mem (𝓗 : HopData X K) {A : Set X} (W : ℝ) {x : X} (hx : x ∈ A) :
    (𝓗.penalize A W).diag x = 𝓗.diag x := by
  simp [HopData.penalize, hx]

omit [Fintype K] in
theorem HopData.penalize_diag_of_notMem (𝓗 : HopData X K) {A : Set X} (W : ℝ) {x : X}
    (hx : x ∉ A) : (𝓗.penalize A W).diag x = 𝓗.diag x + W := by
  simp [HopData.penalize, hx]

theorem HopData.hoppingPart_penalize (𝓗 : HopData X K) (A : Set X) (W : ℝ) :
    hoppingPart (𝓗.penalize A W) = hoppingPart 𝓗 :=
  rfl

/-- **A gap in one sector is a gap on the whole space for a Hamiltonian that penalizes the other
sectors.** Let the hopping terms preserve the set `A`, let `Ω` be a ground state with gap `Δ` among
the functions supported in `A`, and let `E₁` be a lower bound of the energy on the whole space. If
`W ≥ E₀ + Δ - E₁`, then `Ω` is a ground state with gap `Δ` of the Hamiltonian with the energy `W`
added outside `A`. -/
theorem HopData.IsGappedGroundStateOn.penalize {𝓗 : HopData X K} {A : Set X}
    (h : 𝓗.IsGappedGroundStateOn A Ω E₀ Δ) (hA : ∀ k x, 𝓗.perm k x ∈ A ↔ x ∈ A) {E₁ W : ℝ}
    (hE : 𝓗.IsLowerBound E₁) (hW : E₀ + Δ ≤ E₁ + W) :
    (𝓗.penalize A W).IsGappedGroundState Ω E₀ Δ := by
  have hsum (y : X →₀ ℂ) (f : X → ℝ) : Summable fun x ↦ f x * ‖y x‖ ^ 2 :=
    summable_of_hasFiniteSupport (y.support.finite_toSet.subset fun x hx ↦ by
      by_contra h
      exact hx (by simp [Finsupp.notMem_support_iff.1 h]))
  refine HopData.IsGappedGroundState.of_sector (G := fun x ↦ x ∈ A) (s := True)
    (fun k x ↦ propext (hA k x)) h.norm_eq_one (fun x ↦ ?_)
    (fun x hx ↦ h.eq_zero x fun hx' ↦ hx (eq_true hx')) (fun y hy horth ↦ ?_) fun y hy ↦ ?_
  · rw [← h.eigen x]
    by_cases hx : x ∈ A
    · change (((𝓗.penalize A W).diag x : ℝ) : ℂ) * Ω x + _ = _
      rw [𝓗.penalize_diag_of_mem W hx]
      rfl
    · change (((𝓗.penalize A W).diag x : ℝ) : ℂ) * Ω x + _ = ((𝓗.diag x : ℝ) : ℂ) * Ω x + _
      rw [h.eq_zero x hx, mul_zero, mul_zero]
      rfl
  · have hy' (x) (hx : x ∉ A) : y x = 0 := hy x fun h' ↦ hx (of_eq_true h')
    refine (h.gap y hy' horth).trans_eq ?_
    refine congrArg (· + _) (tsum_congr fun x ↦ ?_)
    by_cases hx : x ∈ A
    · rw [𝓗.penalize_diag_of_mem W hx]
    · rw [hy' x hx]
      simp
  · have h1 : (𝓗.penalize A W).form y = 𝓗.form y + W * ∑' x, ‖y x‖ ^ 2 := by
      have h2 : ∑' x, (𝓗.penalize A W).diag x * ‖y x‖ ^ 2 =
          ∑' x, 𝓗.diag x * ‖y x‖ ^ 2 + W * ∑' x, ‖y x‖ ^ 2 := by
        rw [← tsum_mul_left, ← (hsum y _).tsum_add (hsum y fun _ ↦ W)]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · rw [hy x (eq_true hx)]
          simp
        · rw [𝓗.penalize_diag_of_notMem W hx, add_mul]
      rw [HopData.form, HopData.form, h2, add_right_comm]
      rfl
    have h3 : 0 ≤ ∑' x, ‖y x‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    rw [h1]
    nlinarith [hE y, mul_le_mul_of_nonneg_right hW h3]

/-- **A lower bound of the energy**: if the diagonal term is at least `d₀` and the hopping part has
norm at most `τ`, the energy is at least `d₀ - τ`. -/
theorem HopData.isLowerBound_of_le_diag (𝓗 : HopData X K) {d₀ τ : ℝ} (hd : ∀ x, d₀ ≤ 𝓗.diag x)
    (hτ : ‖hoppingPart 𝓗‖ ≤ τ) : 𝓗.IsLowerBound (d₀ - τ) := fun y ↦ by
  have hy : (Function.support y).Finite := by
    simp [Finsupp.fun_support_eq]
  set Y : ℓ²(X, ℂ) := ⟨fun x ↦ y x, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    (hy.subset fun x hx hx' ↦ hx (by simp [hx'])))⟩ with hY
  have h1 : d₀ * ∑' x, ‖y x‖ ^ 2 ≤ ∑' x, 𝓗.diag x * ‖y x‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hd x) (sq_nonneg _)) ?_ ?_
    · exact (summable_norm_sq Y).mul_left d₀
    · exact summable_of_hasFiniteSupport (hy.subset fun x hx hx' ↦ hx (by simp [hx']))
  have h2 : ‖(⟪Y, hoppingPart 𝓗 Y⟫_ℂ).re‖ ≤ τ * ‖Y‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖Y‖ * ‖hoppingPart 𝓗 Y‖ ≤ ‖Y‖ * (τ * ‖Y‖) :=
          mul_le_mul_of_nonneg_left ((hoppingPart 𝓗).le_of_opNorm_le hτ Y) (norm_nonneg _)
      _ = τ * ‖Y‖ ^ 2 := by ring
  have h3 : 𝓗.form y = ∑' x, 𝓗.diag x * ‖y x‖ ^ 2 + (⟪Y, hoppingPart 𝓗 Y⟫_ℂ).re := form_eq 𝓗 Y
  have h4 : ∑' x, ‖y x‖ ^ 2 = ‖Y‖ ^ 2 := tsum_norm_sq Y
  rw [h3]
  rw [h4] at h1 ⊢
  have h5 := (abs_le.1 h2).1
  linarith

/-- **An upper bound of the ground state energy of a sector**: if the hopping part has norm at most
`τ`, the ground state energy of the sector `A` is at most `d(x) + τ` for every configuration
`x ∈ A`. -/
theorem HopData.IsGappedGroundStateOn.le_diag_add {𝓗 : HopData X K} {A : Set X}
    (h : 𝓗.IsGappedGroundStateOn A Ω E₀ Δ) (hΔ : 0 ≤ Δ) (hA : ∀ k x, 𝓗.perm k x ∈ A ↔ x ∈ A)
    {E₁ τ : ℝ} (hE : 𝓗.IsLowerBound E₁) (hτ : ‖hoppingPart 𝓗‖ ≤ τ) {x : X} (hx : x ∈ A) :
    E₀ ≤ 𝓗.diag x + τ := by
  classical
  have h1 := (h.penalize hA hE (W := E₀ + Δ - E₁) (by linarith)).isLowerBound hΔ
    (Finsupp.single x 1)
  set Y : ℓ²(X, ℂ) := lp.single 2 x (1 : ℂ) with hY
  have hYx : ((Finsupp.single x 1 : X →₀ ℂ) : X → ℂ) = Y := by
    funext z
    rw [hY, lp.single_apply, Finsupp.single_apply]
    by_cases hz : z = x
    · subst hz
      simp
    · simp [hz, Ne.symm hz]
  have hYn : ‖Y‖ = 1 := by
    rw [hY, lp.norm_single (by norm_num), norm_one]
  have hsum (f : X → ℝ) : ∑' z, f z * ‖Y z‖ ^ 2 = f x := by
    rw [tsum_eq_single x fun z hz ↦ by simp [hY, lp.single_apply, hz]]
    simp [hY]
  rw [hYx, tsum_norm_sq, hYn, one_pow, mul_one, form_eq, hsum, hoppingPart_penalize,
    𝓗.penalize_diag_of_mem _ hx] at h1
  refine h1.trans (add_le_add_right ?_ _)
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hYn, one_mul]
  exact ((hoppingPart 𝓗).le_of_opNorm_le hτ Y).trans_eq (by rw [hYn, mul_one])

end Sector

end FluxTail

end LGT
