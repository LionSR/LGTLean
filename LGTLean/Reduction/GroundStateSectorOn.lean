/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateIsometry

/-!
# A ground state with a gap on a subspace lies in one sector

Let `Ω` be a ground state of `H = d + T` with a gap `Δ > 0` on a subspace `K`, and `S` a set of
configurations whose projection commutes with `T` and preserves `K`. **If `Ω` does not vanish on
`S`, it vanishes outside `S`** (`LGT.FluxTail.IsGappedGroundStateOn.eq_zero_of_notMem`). The two
parts of `Ω` are eigenvectors with the same energy, and a combination of them is orthogonal to `Ω`.
Since the gap is stated for finitely supported functions, `K` has to contain the restrictions of its
elements to the sets of an increasing sequence of finite sets that contains every configuration. For
`K` the space of all functions this is `LGT.FluxTail.IsGappedGroundState.eq_zero_of_notMem`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Filter
open scoped lp InnerProductSpace Topology

noncomputable section

namespace LGT

namespace FluxTail

/-- A gap on a subspace is a gap on a smaller one that contains the ground state. -/
theorem IsGappedGroundStateOn.inf_right {X : Type*} {K K' : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hΩ : Ω ∈ K') :
    IsGappedGroundStateOn (K ⊓ K') d T Ω E₀ Δ :=
  ⟨⟨h.mem, hΩ⟩, h.norm_eq_one, h.eigen, fun y hy ↦ h.gap y hy.1⟩

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
  {K : Submodule ℂ ℓ²(X, ℂ)}

theorem cut_cut (S S' : Set X) (ψ : ℓ²(X, ℂ)) : cut S (cut S' ψ) = cut (S ∩ S') ψ :=
  lp.ext (funext fun x ↦ by
    by_cases h : x ∈ S
    · rw [cut_apply_of_mem h]
      by_cases h' : x ∈ S'
      · rw [cut_apply_of_mem h', cut_apply_of_mem (Set.mem_inter h h')]
      · rw [cut_apply_of_notMem h', cut_apply_of_notMem (B := S ∩ S') fun h0 ↦ h' h0.2]
    · rw [cut_apply_of_notMem h, cut_apply_of_notMem (B := S ∩ S') fun h0 ↦ h h0.1])

theorem inner_self_cut (S : Set X) (ψ : ℓ²(X, ℂ)) :
    ⟪ψ, cut S ψ⟫_ℂ = ((‖cut S ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : cut S ψ = cut S (cut S ψ) := by rw [cut_cut, Set.inter_self]
  rw [h1, ← inner_cut_left, inner_self_eq_norm_sq_to_K, ← h1]
  push_cast
  rfl

/-- The gap tested on the restriction to a finite set of an eigenvector. -/
theorem IsGappedGroundStateOn.mul_norm_sq_cut_le (h : IsGappedGroundStateOn K d T Ω E₀ Δ)
    {v : ℓ²(X, ℂ)} (hv : ∀ x, d x * v x + T v x = E₀ * v x) (F : Finset X)
    (hK : cut (F : Set X) v ∈ K) (h0 : ⟪Ω, cut (F : Set X) v⟫_ℂ = 0) :
    Δ * ‖cut (F : Set X) v‖ ^ 2 ≤
      (⟪cut (F : Set X) v, T (cut (F : Set X) v - v)⟫_ℂ).re := by
  set y := cut (F : Set X) v with hy
  have hyF : cut (F : Set X) y = y := by rw [hy, cut_cut, Set.inter_self]
  have hys : (Function.support y).Finite := F.finite_toSet.subset fun x hx ↦
    by_contra fun h1 ↦ hx (cut_apply_of_notMem h1 v)
  have h1 := h.gap y hK hys h0
  have h2 : ⟪y, cut (F : Set X) ((E₀ : ℂ) • v - T v)⟫_ℂ =
      ((∑' x, d x * ‖y x‖ ^ 2 : ℝ) : ℂ) := by
    refine inner_eq_tsum_mul_norm_sq fun x ↦ ?_
    by_cases hx : x ∈ (F : Set X)
    · rw [cut_apply_of_mem hx, hy, cut_apply_of_mem hx]
      change (E₀ : ℂ) * v x - T v x = _
      linear_combination -hv x
    · rw [cut_apply_of_notMem hx, hy, cut_apply_of_notMem hx, mul_zero]
  have h3 : ⟪y, v⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← hyF]
    rw [inner_cut_left, ← hy, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [← inner_cut_left, hyF, inner_sub_right, inner_smul_right, h3] at h2
  have h4 := congrArg Complex.re h2
  rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h4
  rw [map_sub, inner_sub_right, Complex.sub_re]
  linarith

/-- **A ground state with a gap on a subspace lies in one sector.** -/
theorem IsGappedGroundStateOn.eq_zero_of_notMem (h : IsGappedGroundStateOn K d T Ω E₀ Δ)
    (hΔ : 0 < Δ) {S : Set X} (hST : ∀ ψ, cut S (T ψ) = T (cut S ψ))
    (hSK : ∀ ψ ∈ K, cut S ψ ∈ K) {F : ℕ → Finset X} (hF : Monotone F) (hFx : ∀ x, ∃ j, x ∈ F j)
    (hFK : ∀ j, ∀ ψ ∈ K, cut (F j : Set X) ψ ∈ K) {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : Ω x₀ ≠ 0) {x : X}
    (hx : x ∉ S) : Ω x = 0 := by
  -- the two parts of `Ω`
  set u := cut S Ω with hu
  set w := Ω - u with hw
  have hwc : w = cut Sᶜ Ω := lp.ext (funext fun x ↦ by
    change Ω x - u x = _
    by_cases h1 : x ∈ S
    · rw [hu, cut_apply_of_mem h1, cut_apply_of_notMem (B := Sᶜ) fun h2 ↦ h2 h1, sub_self]
    · rw [hu, cut_apply_of_notMem h1, cut_apply_of_mem (B := Sᶜ) h1, sub_zero])
  have huK : u ∈ K := hSK Ω h.mem
  have hwK : w ∈ K := K.sub_mem h.mem huK
  have hue : ∀ x, d x * u x + T u x = E₀ * u x := fun x ↦ by
    rw [hu, ← hST]
    by_cases h1 : x ∈ S
    · rw [cut_apply_of_mem h1, cut_apply_of_mem h1, h.eigen]
    · rw [cut_apply_of_notMem h1, cut_apply_of_notMem h1, mul_zero, mul_zero, add_zero]
  have hwe : ∀ x, d x * w x + T w x = E₀ * w x := fun x ↦ by
    rw [hw, map_sub]
    change (d x : ℂ) * (Ω x - u x) + (T Ω x - T u x) = E₀ * (Ω x - u x)
    linear_combination h.eigen x - hue x
  have hFtop : Tendsto F atTop atTop := tendsto_atTop_finset_of_monotone hF hFx
  have hlim : ∀ ψ : ℓ²(X, ℂ), Tendsto (fun j ↦ cut (F j : Set X) ψ) atTop (𝓝 ψ) := fun ψ ↦
    (tendsto_cut ψ).comp hFtop
  -- a combination of the restrictions that is orthogonal to `Ω`
  let α : ℕ → ℂ := fun j ↦ ((‖cut (F j : Set X) w‖ ^ 2 : ℝ) : ℂ)
  let β : ℕ → ℂ := fun j ↦ ((‖cut (F j : Set X) u‖ ^ 2 : ℝ) : ℂ)
  let v : ℕ → ℓ²(X, ℂ) := fun j ↦ α j • u - β j • w
  have hα : Tendsto α atTop (𝓝 ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hlim w).norm.pow 2)
  have hβ : Tendsto β atTop (𝓝 ((‖u‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hlim u).norm.pow 2)
  set v₀ : ℓ²(X, ℂ) := ((‖w‖ ^ 2 : ℝ) : ℂ) • u - ((‖u‖ ^ 2 : ℝ) : ℂ) • w with hv₀
  have hv : Tendsto v atTop (𝓝 v₀) := (hα.smul_const u).sub (hβ.smul_const w)
  have hy : Tendsto (fun j ↦ cut (F j : Set X) (v j)) atTop (𝓝 v₀) := by
    have h1 : ∀ j, cut (F j : Set X) (v j) =
        α j • cut (F j : Set X) u - β j • cut (F j : Set X) w := fun j ↦ by
      rw [map_sub, map_smul, map_smul]
    simp only [h1]
    exact (hα.smul (hlim u)).sub (hβ.smul (hlim w))
  have key : ∀ j, Δ * ‖cut (F j : Set X) (v j)‖ ^ 2 ≤
      (⟪cut (F j : Set X) (v j), T (cut (F j : Set X) (v j) - v j)⟫_ℂ).re := fun j ↦ by
    refine h.mul_norm_sq_cut_le (fun x ↦ ?_) (F j) (hFK j _ (K.sub_mem (K.smul_mem _ huK)
      (K.smul_mem _ hwK))) ?_
    · change (d x : ℂ) * (α j * u x - β j * w x) + T (α j • u - β j • w) x =
        E₀ * (α j * u x - β j * w x)
      rw [map_sub, map_smul, map_smul]
      change (d x : ℂ) * (α j * u x - β j * w x) + (α j * T u x - β j * T w x) = _
      linear_combination α j * hue x - β j * hwe x
    · have h1 : ∀ S' : Set X, ⟪Ω, cut (F j : Set X) (cut S' Ω)⟫_ℂ =
          ((‖cut (F j : Set X) (cut S' Ω)‖ ^ 2 : ℝ) : ℂ) := fun S' ↦ by
        rw [cut_cut, inner_self_cut]
      rw [map_sub, map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right,
        hu, h1, hwc, h1]
      simp only [α, β, hwc, hu]
      ring
  have h1 : Δ * ‖v₀‖ ^ 2 ≤ (⟪v₀, T (v₀ - v₀)⟫_ℂ).re :=
    le_of_tendsto_of_tendsto' ((hy.norm.pow 2).const_mul Δ)
      ((Complex.continuous_re.tendsto _).comp (hy.inner ((T.continuous.tendsto _).comp
        (hy.sub hv)))) key
  rw [sub_self, map_zero, inner_zero_right, Complex.zero_re] at h1
  have h2 : v₀ = 0 := by
    have h3 : ‖v₀‖ ^ 2 ≤ 0 := by
      by_contra h4
      exact absurd h1 (not_le.2 (mul_pos hΔ (not_le.1 h4)))
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  have hux : u x₀ = Ω x₀ := cut_apply_of_mem hx₀ Ω
  have hwx : w x₀ = 0 := by
    change Ω x₀ - u x₀ = 0
    rw [hux, sub_self]
  have h3 : ((‖w‖ ^ 2 : ℝ) : ℂ) * u x₀ - ((‖u‖ ^ 2 : ℝ) : ℂ) * w x₀ = 0 :=
    congrArg (fun ψ : ℓ²(X, ℂ) ↦ ψ x₀) h2
  rw [hwx, mul_zero, sub_zero, hux, mul_eq_zero, or_iff_left h0] at h3
  have h4 : w = 0 := by
    have h5 : ‖w‖ ^ 2 = 0 := by exact_mod_cast h3
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  have h5 : w x = Ω x := by
    rw [hwc]
    exact cut_apply_of_mem (B := Sᶜ) hx Ω
  rw [← h5, h4]
  rfl

end FluxTail

end LGT

end
