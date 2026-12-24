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
finitely supported functions only (`LGT.FluxTail.IsGappedGroundState`). Then every square-summable
solution `u` of `H u = E₀ u` is a multiple of `Ω`
(`LGT.FluxTail.IsGappedGroundState.eq_smul`). Consequently, if a function `G` on the configurations
is conserved by `H`, then `Ω` is supported on one level set of `G`
(`LGT.FluxTail.IsGappedGroundState.eq_zero_of_notMem`,
`LGT.FluxTail.HopData.IsGappedGroundState.exists_charge`). In a lattice gauge theory `G` is the
violation of Gauss' law at the vertices, and the statement is that the ground state has a definite
static charge at every vertex.

The solution `u` need not lie in any prescribed domain. For a finite set `S` of configurations the
function `y_S = 1_S (u - c_S Ω)`, with `c_S` such that `y_S ⟂ Ω`, is finitely supported, and since
`u - c_S Ω` solves the same equation, the diagonal term drops out of the energy of `y_S`:
`Δ ‖y_S‖² ≤ -Re ⟨y_S, T 1_{Sᶜ} (u - c_S Ω)⟩`. The right-hand side tends to zero as `S` grows.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.IsGappedGroundState.eq_smul` — **a gapped ground state is unique**.
* `LGT.FluxTail.IsGappedGroundState.eq_zero_of_notMem` — a gapped ground state is supported in one
  sector of a conserved quantity.
* `LGT.FluxTail.HopData.IsGappedGroundState.exists_charge` — the same for weighted permutations.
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

/-- The gap tested on the restriction to a finite set of a solution of `H w = E₀ w`: the diagonal
term drops out. -/
private theorem IsGappedGroundState.mul_norm_sq_cut_le (h : IsGappedGroundState d T Ω E₀ Δ)
    {w : ℓ²(X, ℂ)} (hw : ∀ x, d x * w x + T w x = E₀ * w x) (S : Finset X)
    (horth : ⟪Ω, cut (S : Set X) w⟫_ℂ = 0) :
    Δ * ‖cut (S : Set X) w‖ ^ 2 ≤
      -(⟪cut (S : Set X) w, T (w - cut (S : Set X) w)⟫_ℂ).re := by
  set y := cut (S : Set X) w with hy
  have h1 := h.gap y (finite_support_cut S w) horth
  -- the diagonal energy
  have h2 : ∑' x, d x * ‖y x‖ ^ 2 = E₀ * ‖y‖ ^ 2 - (⟪y, T w⟫_ℂ).re := by
    have h3 (x : X) : ((d x * ‖y x‖ ^ 2 : ℝ) : ℂ) = ⟪y x, (E₀ : ℂ) * y x - T w x⟫_ℂ := by
      by_cases hx : x ∈ (S : Set X)
      · have h4 := hw x
        rw [hy, cut_apply_of_mem hx, RCLike.inner_apply,
          show (E₀ : ℂ) * w x - T w x = d x * w x by linear_combination -h4, mul_assoc,
          Complex.mul_conj']
        push_cast
        ring
      · rw [hy, cut_apply_of_notMem hx]
        simp
    have h5 : ((∑' x, d x * ‖y x‖ ^ 2 : ℝ) : ℂ) = ⟪y, (E₀ : ℂ) • y - T w⟫_ℂ := by
      rw [Complex.ofReal_tsum, lp.inner_eq_tsum]
      exact tsum_congr h3
    have h6 := congrArg Complex.re h5
    rw [Complex.ofReal_re, inner_sub_right, inner_smul_right, Complex.sub_re,
      Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K] at h6
    rw [h6]
    norm_num [← Complex.ofReal_pow]
  rw [h2] at h1
  rw [map_sub, inner_sub_right, Complex.sub_re]
  linarith

/-- **A gapped ground state is unique.** Let `Ω` be a normalized ground state of `H = d + T` with
energy `E₀` and gap `Δ > 0`, the gap being tested on finitely supported functions. Every
square-summable `u` with `H u = E₀ u` is a multiple of `Ω`. -/
theorem IsGappedGroundState.eq_smul (h : IsGappedGroundState d T Ω E₀ Δ) (hΔ : 0 < Δ)
    {u : ℓ²(X, ℂ)} (hu : ∀ x, d x * u x + T u x = E₀ * u x) : u = ⟪Ω, u⟫_ℂ • Ω := by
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
  have hw (S : Finset X) (x : X) : d x * w S x + T (w S) x = E₀ * w S x := by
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
      -(⟪cut (S : Set X) (w S), T (w S - cut (S : Set X) (w S))⟫_ℂ).re := by
    refine (hden.eventually_ne one_ne_zero).mono fun S hS ↦ ?_
    refine h.mul_norm_sq_cut_le (hw S) S ?_
    rw [hwdef, map_sub, map_smul, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hS,
      sub_self]
  have hlim : Δ * ‖v‖ ^ 2 ≤ -(⟪v, T (v - v)⟫_ℂ).re :=
    le_of_tendsto_of_tendsto ((hylim.norm.pow 2).const_mul Δ)
      ((Complex.continuous_re.tendsto _).comp
        (hylim.inner ((T.continuous.tendsto _).comp (hwlim.sub hylim)))).neg hev
  rw [sub_self, map_zero, inner_zero_right, Complex.zero_re, neg_zero] at hlim
  have hv0 : ‖v‖ = 0 := by
    have h1 : ‖v‖ ^ 2 ≤ 0 := by
      by_contra hcon
      exact absurd hlim (not_le.2 (mul_pos hΔ (not_le.1 hcon)))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hv0)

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

end FluxTail

end LGT
