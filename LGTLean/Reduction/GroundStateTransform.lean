/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalTail
import LGTLean.Reduction.GroundStateSymmetry

/-!
# Ground states on an invariant subspace, and their transformation

`LGT.FluxTail.IsGappedGroundStateOn K d T Ω E₀ Δ`: the vector `Ω` of the subspace `K` is a
normalized ground state of `H = d + T` with a gap `Δ` **on the states in `K`**.

Let `W` be a unitary involution that commutes with the diagonal part `d`, and let
`T ψ = W T' W ψ` for the vectors `ψ` in `K` only. If `Ω` is a ground state of `d + T'` with a gap on
all states and `W Ω` lies in `K`, then `W Ω` is a ground state of `d + T` with the same gap on `K`
(`LGT.FluxTail.IsGappedGroundState.transform`), and the only one up to a phase
(`LGT.FluxTail.IsGappedGroundState.eq_smul_transform`).

For a gauge theory `K` is the space of the gauge-invariant vectors, `T` the interaction with
fermions and `T'` the one after their elimination.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {T T' W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
  {K : Submodule ℂ ℓ²(X, ℂ)}

/-- `Ω` is **a normalized ground state with the gap `Δ` on the subspace `K`** of `H = d + T`: it
lies in `K`, `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every finitely supported `y` in `K`
that is orthogonal to `Ω`. For `K` the whole space this is `LGT.FluxTail.IsGappedGroundState`. -/
structure IsGappedGroundStateOn (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ω : ℓ²(X, ℂ)) (E₀ Δ : ℝ) : Prop where
  /-- The vector lies in the subspace. -/
  mem : Ω ∈ K
  /-- The vector is normalized. -/
  norm_eq_one : ‖Ω‖ = 1
  /-- The eigenvalue equation. -/
  eigen : ∀ x, d x * Ω x + T Ω x = E₀ * Ω x
  /-- The gap on the subspace. -/
  gap : ∀ y ∈ K, (Function.support y).Finite → ⟪Ω, y⟫_ℂ = 0 →
    (E₀ + Δ) * ‖y‖ ^ 2 ≤ ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re

theorem isGappedGroundStateOn_top :
    IsGappedGroundStateOn ⊤ d T Ω E₀ Δ ↔ IsGappedGroundState d T Ω E₀ Δ :=
  ⟨fun h ↦ ⟨h.norm_eq_one, h.eigen, fun y ↦ h.gap y Submodule.mem_top⟩,
    fun h ↦ ⟨Submodule.mem_top, h.norm_eq_one, h.eigen, fun y _ ↦ h.gap y⟩⟩

/-- **A bounded diagonal operator may be counted as a part of the energy or of the interaction**,
and the energy matters on the functions of the subspace only. -/
theorem IsGappedGroundStateOn.of_diagonal {X : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} {d d' g : X → ℝ}
    {T Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hQ : ∀ ψ x, Q ψ x = (g x : ℂ) * ψ x)
    (hd : ∀ ψ ∈ K, ∀ x, ψ x ≠ 0 → d x = d' x + g x) :
    IsGappedGroundStateOn K d' (T + Q) Ω E₀ Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [_root_.add_apply, lp.coeFn_add, Pi.add_apply, hQ, ← h.eigen x]
    by_cases hx : Ω x = 0
    · simp [hx]
    · rw [hd Ω h.mem x hx]
      push_cast
      ring
  gap y hy hy' h0 := by
    refine (h.gap y hy hy' h0).trans (le_of_eq ?_)
    have h1 : (⟪y, Q y⟫_ℂ).re = ∑' x, g x * ‖y x‖ ^ 2 := by
      rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner y (Q y))]
      refine tsum_congr fun x ↦ ?_
      rw [hQ, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [_root_.add_apply, inner_add_right, Complex.add_re, h1, ← add_assoc,
      add_right_comm, ← (LocalCutoff.summable_diag hy' d').tsum_add
        (LocalCutoff.summable_diag hy' g)]
    congr 1
    refine tsum_congr fun x ↦ ?_
    by_cases hx : y x = 0
    · simp [hx]
    · rw [hd y hy x hx]
      ring

/-- An isometry that commutes with `d` preserves the energy of `d`. -/
theorem tsum_mul_norm_sq_map (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hWc : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ)) {y : ℓ²(X, ℂ)}
    (hy : (Function.support y).Finite) :
    ∑' x, d x * ‖W y x‖ ^ 2 = ∑' x, d x * ‖y x‖ ^ 2 := by
  let φ : ℓ²(X, ℂ) := ⟨fun x ↦ (d x : ℂ) * y x, memℓp_two_of_finite (hy.subset fun x hx h ↦
    hx (by simp only [h, mul_zero]))⟩
  have h1 := apply_diag_of_commute_cut hWc (ψ := y) (φ := φ) fun x ↦ rfl
  have key : ∀ ψ η : ℓ²(X, ℂ), (∀ x, η x = d x * ψ x) →
      ⟪ψ, η⟫_ℂ = ((∑' x, d x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun ψ η h ↦ by
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [h, RCLike.inner_apply]
    push_cast
    rw [← Complex.mul_conj']
    ring
  have h2 := hWi y φ
  rw [key (W y) (W φ) h1, key y φ fun x ↦ rfl] at h2
  exact_mod_cast h2

/-- **The transformation of a ground state on a subspace.** Let `W` be a unitary involution that
commutes with `d`, maps finitely supported functions to such and `K` to `K'`, and let
`T ψ = W T' W ψ` for `ψ` in `K`. If `Ω` is a ground state of `d + T'` with the gap `Δ` on `K'` and
`W Ω` lies in `K`, then `W Ω` is a ground state of `d + T` with the gap `Δ` on `K`. -/
theorem IsGappedGroundStateOn.transform {K' : Submodule ℂ ℓ²(X, ℂ)}
    (h : IsGappedGroundStateOn K' d T' Ω E₀ Δ)
    (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (hW2 : ∀ ψ, W (W ψ) = ψ)
    (hWc : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ))
    (hWs : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite → (Function.support (W y)).Finite)
    (hWK : ∀ y ∈ K, W y ∈ K') (hK : W Ω ∈ K) (hT : ∀ ψ ∈ K, T ψ = W (T' (W ψ))) :
    IsGappedGroundStateOn K d T (W Ω) E₀ Δ where
  mem := hK
  norm_eq_one := by
    have h1 := hWi Ω Ω
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖W Ω‖ ^ 2 = ‖Ω‖ ^ 2 := by exact_mod_cast h1
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2, h.norm_eq_one]
  eigen x := by
    have h1 := apply_diag_of_commute_cut hWc (ψ := Ω) (φ := (E₀ : ℂ) • Ω - T' Ω) (fun x ↦ by
      change (E₀ : ℂ) * Ω x - T' Ω x = _
      linear_combination -h.eigen x) x
    rw [map_sub, map_smul] at h1
    change (E₀ : ℂ) * W Ω x - W (T' Ω) x = _ at h1
    rw [hT _ hK, hW2]
    linear_combination -h1
  gap y hy hfin h0 := by
    have h1 := h.gap (W y) (hWK y hy) (hWs y hfin) (by rw [← hWi, hW2, h0])
    have h2 : ‖W y‖ ^ 2 = ‖y‖ ^ 2 := by
      have h3 := hWi y y
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
      exact_mod_cast h3
    rwa [tsum_mul_norm_sq_map hWi hWc hfin, h2, ← hWi (W y), hW2, ← hT y hy] at h1

/-- **The transformation of a ground state.** Let `W` be a unitary involution that commutes with `d`
and maps finitely supported functions to such, and let `T ψ = W T' W ψ` for `ψ` in `K`. If `Ω` is a
ground state of `d + T'` with the gap `Δ` on all states and `W Ω` lies in `K`, then `W Ω` is a
ground state of `d + T` with the gap `Δ` on `K`. -/
theorem IsGappedGroundState.transform (h : IsGappedGroundState d T' Ω E₀ Δ)
    (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (hW2 : ∀ ψ, W (W ψ) = ψ)
    (hWc : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ))
    (hWs : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite → (Function.support (W y)).Finite)
    (hK : W Ω ∈ K) (hT : ∀ ψ ∈ K, T ψ = W (T' (W ψ))) :
    IsGappedGroundStateOn K d T (W Ω) E₀ Δ :=
  (isGappedGroundStateOn_top.2 h).transform hWi hW2 hWc hWs (fun _ _ ↦ Submodule.mem_top) hK hT

/-- **The energy of a gapped ground state is the lowest eigenvalue**: if `H u = E u` with a
square-summable `u ≠ 0`, then `E₀ ≤ E`. -/
theorem IsGappedGroundState.le_of_eigen (h : IsGappedGroundState d T' Ω E₀ Δ) (hΔ : 0 < Δ)
    {u : ℓ²(X, ℂ)} (hu : u ≠ 0) {E : ℝ} (he : ∀ x, d x * u x + T' u x = E * u x) : E₀ ≤ E := by
  by_contra hlt
  push Not at hlt
  have h1 := h.mul_norm_sq_le (u := u) (r := ((E - E₀ : ℝ) : ℂ) • u) fun x ↦ by
    change _ = (E₀ : ℂ) * u x + ((E - E₀ : ℝ) : ℂ) * u x
    rw [he]
    push_cast
    ring
  set v := u - ⟪Ω, u⟫_ℂ • Ω with hv
  have h2 : ⟪v, Ω⟫_ℂ = 0 := by
    rw [hv, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, h.norm_eq_one,
      inner_conj_symm]
    simp
  have h3 : ⟪v, u⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : u = v + ⟪Ω, u⟫_ℂ • Ω := by rw [hv, sub_add_cancel]
    conv_lhs => rw [h4]
    rw [inner_add_right, inner_smul_right, h2, mul_zero, add_zero, inner_self_eq_norm_sq_to_K]
    norm_num
  rw [inner_smul_right, h3, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
  have h5 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
  have h6 : u = ⟪Ω, u⟫_ℂ • Ω :=
    sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5))
  have h7 : ⟪Ω, u⟫_ℂ ≠ 0 := fun h7 ↦ hu (by rw [h6, h7, zero_smul])
  have h8 : Ω ≠ 0 := fun h8 ↦ by simpa [h8] using h.norm_eq_one
  obtain ⟨x, hx⟩ : ∃ x, Ω x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h8 (lp.ext (funext hcon))
  have h9 := he x
  have h10 := h.eigen x
  rw [h6, map_smul] at h9
  change d x * (⟪Ω, u⟫_ℂ * Ω x) + ⟪Ω, u⟫_ℂ * T' Ω x = E * (⟪Ω, u⟫_ℂ * Ω x) at h9
  have h11 : ((E₀ : ℂ) - E) * (⟪Ω, u⟫_ℂ * Ω x) = 0 := by linear_combination h9 - ⟪Ω, u⟫_ℂ * h10
  rcases mul_eq_zero.1 h11 with h12 | h12
  · exact hlt.ne (by exact_mod_cast (sub_eq_zero.1 h12).symm)
  · exact mul_ne_zero h7 hx h12

/-- An eigenvector of `d + T` in `K` gives one of `d + T'`. -/
theorem eigen_transform (hW2 : ∀ ψ, W (W ψ) = ψ)
    (hWc : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ))
    (hT : ∀ ψ ∈ K, T ψ = W (T' (W ψ))) {Ψ : ℓ²(X, ℂ)} (hΨ : Ψ ∈ K) {E : ℝ}
    (hΨe : ∀ x, d x * Ψ x + T Ψ x = E * Ψ x) (x : X) :
    d x * W Ψ x + T' (W Ψ) x = E * W Ψ x := by
  have h2 := apply_diag_of_commute_cut hWc (ψ := Ψ) (φ := (E : ℂ) • Ψ - T Ψ) (fun x ↦ by
    change (E : ℂ) * Ψ x - T Ψ x = _
    linear_combination -hΨe x) x
  rw [map_sub, map_smul, hT _ hΨ, hW2] at h2
  change (E : ℂ) * W Ψ x - T' (W Ψ) x = _ at h2
  linear_combination -h2

/-- **The energy of the ground state is the lowest eigenvalue on the subspace.** -/
theorem IsGappedGroundState.le_of_eigen_transform (h : IsGappedGroundState d T' Ω E₀ Δ)
    (hΔ : 0 < Δ) (hW2 : ∀ ψ, W (W ψ) = ψ)
    (hWc : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ))
    (hT : ∀ ψ ∈ K, T ψ = W (T' (W ψ))) {Ψ : ℓ²(X, ℂ)} (hΨ : Ψ ∈ K) (hΨ0 : Ψ ≠ 0) {E : ℝ}
    (hΨe : ∀ x, d x * Ψ x + T Ψ x = E * Ψ x) : E₀ ≤ E :=
  h.le_of_eigen hΔ (fun h0 ↦ hΨ0 (by rw [← hW2 Ψ, h0, map_zero]))
    (eigen_transform hW2 hWc hT hΨ hΨe)

/-- **The ground state on the subspace is unique up to a factor**: every vector `Ψ` in `K` with
`H Ψ = E₀ Ψ` is a multiple of `W Ω`. -/
theorem IsGappedGroundState.eq_smul_transform (h : IsGappedGroundState d T' Ω E₀ Δ) (hΔ : 0 < Δ)
    (hW2 : ∀ ψ, W (W ψ) = ψ)
    (hWc : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ))
    (hT : ∀ ψ ∈ K, T ψ = W (T' (W ψ))) {Ψ : ℓ²(X, ℂ)} (hΨ : Ψ ∈ K)
    (hΨe : ∀ x, d x * Ψ x + T Ψ x = E₀ * Ψ x) : Ψ = ⟪Ω, W Ψ⟫_ℂ • W Ω := by
  have h1 := h.eq_smul hΔ (eigen_transform hW2 hWc hT hΨ hΨe)
  rw [← map_smul, ← h1, hW2]

end FluxTail

end LGT

end
