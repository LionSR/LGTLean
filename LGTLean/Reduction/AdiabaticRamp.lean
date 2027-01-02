/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.AdiabaticGroundState
import LGTLean.Reduction.Digital.CouplingRamp

/-!
# The adiabatic theorem for a ramp of one coupling

Let `d` be a real function of the configurations, bounded or not, and `S` a bounded self-adjoint
operator with `‖S‖ ≤ m`. Let `d + λ S` have a normalized ground state `Ω(λ)` with a gap `δ > 0` for
every `0 ≤ λ ≤ 1`. We follow the solution `ψ` of the Schrödinger equation for

  `H(t) = α(t) (d + λ(t) S)`, `0 ≤ t ≤ τ`, `α(t) > 0`, `0 ≤ λ(t) ≤ 1`.

* For general differentiable `α` and twice differentiable `λ` see
  `LGT.FluxTail.norm_sub_groundState_scaled_le`.
* **The coupling `S` is switched on linearly**, `α = 1`, `λ = t / τ`: the part of `ψ(t)` orthogonal
  to `Ω(t / τ)` grows at most by `(2 m / δ² + 7 m² / δ³) ‖ψ(0)‖ / τ`
  (`LGT.FluxTail.norm_sub_groundState_switch_le`).
* **The gauge coupling moves linearly from `g₀` to `g₁ ≤ g₀`.** In the Kogut–Susskind Hamiltonian
  the electric energy has the factor `g²` and the magnetic energy the factor `1 / g²`, that is
  `H = g² (d + (g₁ / g)⁴ S)`, with the sum `d + S` at the end of the ramp. The part of `ψ(t)`
  orthogonal to the ground state at the time `t` grows at most by
  `(8 (g₀ - g₁) m / (g₁³ δ²) + (g₀ - g₁)² (28 m / δ² + 112 m² / δ³) / g₁⁴) ‖ψ(0)‖ / τ`
  (`LGT.FluxTail.norm_sub_groundState_couplingRamp_le`).

Here `m` is a bound for the sum of all magnetic terms, which grows with the volume, and so does the
time `τ` that the bounds require for a given error. The gap `δ` is assumed. All links have the same
time-dependent factor `α(t)`.

The statements mention no gauge theory and are not taken from a source; the files move to QICLean
with `LGT.FluxTail`.
-/

open ManyBody Filter Topology Set
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ}

variable {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {m δ τ : ℝ} {Ω : ℝ → ℓ²(X, ℂ)} {E₀ : ℝ → ℝ}
  {x : ℓ²(X, ℂ)} {ψ : ℝ → ℓ²(X, ℂ)}

section Ramp

variable (hS : IsSelfAdjoint S) (hm : ‖S‖ ≤ m) (hδ : 0 < δ)
  (h : ∀ s ∈ Icc (0 : ℝ) 1, IsGappedGroundState d ((s : ℂ) • S) (Ω s) (E₀ s) δ)

include hS hm hδ h

/-- **The adiabatic theorem for a ramp of one coupling**, for `H(t) = α(t) (d + λ(t) S)`. -/
theorem norm_sub_groundState_scaled_le {α α' l l' l'' : ℝ → ℝ} (hαc : Continuous α) {A : ℝ}
    (hαA : ∀ t, |α t| ≤ A) (hlc : Continuous l) (hl : ∀ t, l t ∈ Icc (0 : ℝ) 1)
    (hα : ∀ t ∈ Icc 0 τ, HasDerivWithinAt α (α' t) (Icc 0 τ) t) (hα0 : ∀ t ∈ Icc 0 τ, 0 < α t)
    (hl' : ∀ t ∈ Icc 0 τ, HasDerivWithinAt l (l' t) (Icc 0 τ) t)
    (hl'' : ∀ t ∈ Icc 0 τ, HasDerivWithinAt l' (l'' t) (Icc 0 τ) t)
    {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκb : ∀ t ∈ Icc 0 τ, (|l'' t| * m / δ ^ 2 + 7 * (|l' t| * m) ^ 2 / δ ^ 3) / α t +
      |α' t| * (|l' t| * m) / (α t ^ 2 * δ ^ 2) ≤ κ t)
    (hψ : IsDrivenSolution (fun s k ↦ α s * d k) (fun s ↦ ((α s * l s : ℝ) : ℂ) • S) x ψ) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    ‖ψ t - ⟪Ω (l t), ψ t⟫_ℂ • Ω (l t)‖ ≤ ‖x - ⟪Ω (l 0), x⟫_ℂ • Ω (l 0)‖ +
      (|l' 0| * m / (α 0 * δ ^ 2) + |l' t| * m / (α t * δ ^ 2) +
        ∫ s in (0 : ℝ)..t, κ s) * ‖x‖ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hn : ∀ r : ℝ, ‖(r : ℂ) • S‖ ≤ |r| * m := fun r ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have hder : ∀ {f : ℝ → ℝ} {f' t : ℝ}, HasDerivWithinAt f f' (Icc 0 τ) t →
      HasDerivWithinAt (fun s ↦ (f s : ℂ) • S) ((f' : ℂ) • S) (Icc 0 τ) t := fun hf ↦
    hf.ofReal_comp.smul_const S
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM : ∀ s, ‖(l s : ℂ) • S‖ ≤ m := fun s ↦ by
    refine (hn _).trans (mul_le_of_le_one_left hm0 ?_)
    rw [abs_of_nonneg (hl s).1]
    exact (hl s).2
  have hψ' : IsDrivenSolution (fun s k ↦ α s * d k) (fun s ↦ (α s : ℂ) • ((l s : ℂ) • S)) x ψ := by
    simpa only [Complex.ofReal_mul, mul_smul] using hψ
  have hκ' : ∀ s ∈ Icc 0 τ, (‖(l'' s : ℂ) • S‖ / δ ^ 2 + 7 * ‖(l' s : ℂ) • S‖ ^ 2 / δ ^ 3) / α s +
      |α' s| * ‖(l' s : ℂ) • S‖ / (α s ^ 2 * δ ^ 2) ≤ κ s := fun s hs ↦ by
    refine le_trans ?_ (hκb s hs)
    have h1 := hn (l'' s)
    have h2 := hn (l' s)
    have h3 := hα0 s hs
    gcongr
  have hlS : Continuous fun s ↦ (l s : ℂ) • S :=
    (Complex.continuous_ofReal.comp hlc).smul continuous_const
  have hSs : ∀ s, IsSelfAdjoint ((l s : ℂ) • S) := fun s ↦ by
    rw [isSelfAdjoint_iff, star_smul, hS.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hd1 : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ (l s : ℂ) • S) ((l' s : ℂ) • S)
      (Icc 0 τ) s := fun s hs ↦ hder (hl' s hs)
  have hd2 : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ (l' s : ℂ) • S) ((l'' s : ℂ) • S)
      (Icc 0 τ) s := fun s hs ↦ hder (hl'' s hs)
  have key := norm_sub_groundState_le (S := fun s ↦ (l s : ℂ) • S)
    (S' := fun s ↦ (l' s : ℂ) • S) (S'' := fun s ↦ (l'' s : ℂ) • S) (Ω := fun s ↦ Ω (l s))
    (E₀ := fun s ↦ E₀ (l s)) (Δ := fun _ ↦ δ) (fun s _ ↦ h (l s) (hl s)) (fun _ _ ↦ hδ)
    continuousOn_const hSs hlS hM hαc hαA hd1 hd2 hα hα0 hκ hκ' hψ' ht
  refine key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_ ?_)
    le_rfl) (norm_nonneg _)))
  · exact div_le_div_of_nonneg_right (hn _) (mul_pos (hα0 0 h0) (pow_pos hδ 2)).le
  · exact div_le_div_of_nonneg_right (hn _) (mul_pos (hα0 t ht) (pow_pos hδ 2)).le

/-- **Switching on a coupling linearly**, `H(t) = d + (t / τ) S`: the part of the state orthogonal
to the ground state of `H(t)` grows at most by `(2 m / δ² + 7 m² / δ³) / τ`. -/
theorem norm_sub_groundState_switch_le (hτ : 0 < τ) (hψ : IsDrivenSolution (fun _ k ↦ d k)
      (fun s ↦ ((max 0 (min 1 (s / τ)) : ℝ) : ℂ) • S) x ψ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖ψ t - ⟪Ω (t / τ), ψ t⟫_ℂ • Ω (t / τ)‖ ≤ ‖x - ⟪Ω 0, x⟫_ℂ • Ω 0‖ +
      (2 * m / δ ^ 2 + 7 * m ^ 2 / δ ^ 3) / τ * ‖x‖ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  set l : ℝ → ℝ := fun s ↦ max 0 (min 1 (s / τ)) 
  have hl : ∀ s ∈ Icc 0 τ, l s = s / τ := fun s hs ↦ by
    change max 0 (min 1 (s / τ)) = _
    rw [min_eq_right ((div_le_one hτ).2 hs.2), max_eq_right (div_nonneg hs.1 hτ.le)]
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have key := norm_sub_groundState_scaled_le hS hm hδ h (α := fun _ ↦ 1) (α' := fun _ ↦ 0) (l := l)
    (l' := fun _ ↦ 1 / τ) (l'' := fun _ ↦ 0) (κ := fun _ ↦ 7 * (1 / τ * m) ^ 2 / δ ^ 3) (A := 1)
    continuous_const (by simp) (by fun_prop)
    (fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    (fun s _ ↦ hasDerivWithinAt_const _ _ _) (fun _ _ ↦ one_pos)
    (fun s hs ↦ (((hasDerivAt_id s).div_const τ).hasDerivWithinAt).congr_of_mem hl hs)
    (fun s _ ↦ hasDerivWithinAt_const _ _ _) continuous_const
    (fun s _ ↦ by simp [abs_of_pos hτ]) (x := x) (ψ := ψ) (by simpa using hψ) ht
  rw [hl t ht, hl 0 h0, zero_div, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    abs_of_pos (one_div_pos.2 hτ)] at key
  refine key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  have h1 : t * (7 * (1 / τ * m) ^ 2 / δ ^ 3) ≤ τ * (7 * (1 / τ * m) ^ 2 / δ ^ 3) :=
    mul_le_mul_of_nonneg_right ht.2 (by positivity)
  refine (add_le_add le_rfl h1).trans_eq ?_
  field_simp
  ring

/-- **A linear ramp of the gauge coupling** from `g₀` to `g₁ ≤ g₀`, `H = g² d + (g₁⁴ / g²) S` with
`g = g(t)`. -/
theorem norm_sub_groundState_couplingRamp_le {g₀ g₁ : ℝ} (hg₁ : 0 < g₁) (hg : g₁ ≤ g₀) (hτ : 0 < τ)
    (hψ : IsDrivenSolution (fun s k ↦ couplingRamp g₀ g₁ τ s ^ 2 * d k)
      (fun s ↦ ((g₁ ^ 4 / couplingRamp g₀ g₁ τ s ^ 2 : ℝ) : ℂ) • S) x ψ) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    ‖ψ t - ⟪Ω ((g₁ / couplingRamp g₀ g₁ τ t) ^ 4), ψ t⟫_ℂ •
        Ω ((g₁ / couplingRamp g₀ g₁ τ t) ^ 4)‖ ≤
      ‖x - ⟪Ω ((g₁ / g₀) ^ 4), x⟫_ℂ • Ω ((g₁ / g₀) ^ 4)‖ +
        (8 * (g₀ - g₁) * m / (g₁ ^ 3 * δ ^ 2) + (g₀ - g₁) ^ 2 *
          (28 * m / δ ^ 2 + 112 * m ^ 2 / δ ^ 3) / g₁ ^ 4) / τ * ‖x‖ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  set g := couplingRamp g₀ g₁ τ with hgdef
  have hgm : ∀ s, g₁ ≤ g s ∧ g s ≤ g₀ := fun s ↦ couplingRamp_mem hg s
  have hg0 : ∀ s, 0 < g s := fun s ↦ hg₁.trans_le (hgm s).1
  have hgc : Continuous g := by
    change Continuous fun s ↦ g₀ + (g₁ - g₀) * max 0 (min 1 (s / τ))
    fun_prop
  set σ : ℝ := (g₀ - g₁) / τ with hσ
  have hσ0 : 0 ≤ σ := div_nonneg (sub_nonneg.2 hg) hτ.le
  have hge : ∀ s ∈ Icc 0 τ, g s = g₀ + (g₁ - g₀) * (s / τ) := fun s hs ↦ by
    change g₀ + (g₁ - g₀) * max 0 (min 1 (s / τ)) = _
    rw [min_eq_right ((div_le_one hτ).2 hs.2), max_eq_right (div_nonneg hs.1 hτ.le)]
  have hgd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt g (-σ) (Icc 0 τ) s := fun s hs ↦ by
    have h1 := (((hasDerivAt_id s).div_const τ).const_mul (g₁ - g₀)).const_add g₀
    refine (h1.hasDerivWithinAt.congr_of_mem hge hs).congr_deriv ?_
    rw [hσ]
    ring
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have hg00 : g 0 = g₀ := by rw [hge 0 h0]; ring
  -- `1 / g^n ≤ 1 / g₁^n`
  have hinv : ∀ s (n : ℕ), g₁ ^ n ≤ g s ^ n := fun s n ↦ pow_le_pow_left₀ hg₁.le (hgm s).1 n
  have hr : ∀ s (n : ℕ), (g₁ / g s) ^ n ≤ 1 := fun s n ↦
    pow_le_one₀ (div_nonneg hg₁.le (hg0 s).le) ((div_le_one (hg0 s)).2 (hgm s).1)
  set l' : ℝ → ℝ := fun s ↦ 4 * σ * g₁ ^ 4 * (g s ^ 5)⁻¹ with hl'def
  set l'' : ℝ → ℝ := fun s ↦ 20 * σ ^ 2 * g₁ ^ 4 * (g s ^ 6)⁻¹ with hl''def
  have hl'0 : ∀ s, 0 ≤ l' s := fun s ↦ by have := hg0 s; positivity
  have hl''0 : ∀ s, 0 ≤ l'' s := fun s ↦ by have := hg0 s; positivity
  have b1 : ∀ s, l' s ≤ 4 * σ / g₁ := fun s ↦ by
    have h1 : l' s = 4 * σ / g₁ * (g₁ / g s) ^ 5 := by
      have := (hg0 s).ne'
      rw [hl'def]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (hr s 5)
  have b2 : ∀ s, l'' s ≤ 20 * σ ^ 2 / g₁ ^ 2 := fun s ↦ by
    have h1 : l'' s = 20 * σ ^ 2 / g₁ ^ 2 * (g₁ / g s) ^ 6 := by
      have := (hg0 s).ne'
      rw [hl''def]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (hr s 6)
  have hκ : ∀ s ∈ Icc 0 τ, (|l'' s| * m / δ ^ 2 + 7 * (|l' s| * m) ^ 2 / δ ^ 3) / g s ^ 2 +
      |-(2 * σ * g s)| * (|l' s| * m) / ((g s ^ 2) ^ 2 * δ ^ 2) ≤
        σ ^ 2 * (28 * m / δ ^ 2 + 112 * m ^ 2 / δ ^ 3) / g₁ ^ 4 := fun s _ ↦ by
    have h1 := b1 s
    have h2 := b2 s
    have h3 := hinv s 2
    have h4 := hinv s 3
    have h5 := hl'0 s
    have h6 := hl''0 s
    have h7 := hg0 s
    rw [abs_of_nonneg h5, abs_of_nonneg h6, abs_neg, abs_of_nonneg (by positivity)]
    have h8 : 2 * σ * g s * (l' s * m) / ((g s ^ 2) ^ 2 * δ ^ 2) =
        2 * σ * (l' s * m) / (g s ^ 3 * δ ^ 2) := by
      field_simp
    rw [h8]
    calc _ ≤ (20 * σ ^ 2 / g₁ ^ 2 * m / δ ^ 2 + 7 * (4 * σ / g₁ * m) ^ 2 / δ ^ 3) / g₁ ^ 2 +
          2 * σ * (4 * σ / g₁ * m) / (g₁ ^ 3 * δ ^ 2) := by gcongr
      _ = _ := by
          field_simp
          ring
  have key := norm_sub_groundState_scaled_le hS hm hδ h (α := fun s ↦ g s ^ 2)
    (α' := fun s ↦ -(2 * σ * g s)) (l := fun s ↦ (g₁ / g s) ^ 4) (l' := l') (l'' := l'')
    (κ := fun _ ↦ σ ^ 2 * (28 * m / δ ^ 2 + 112 * m ^ 2 / δ ^ 3) / g₁ ^ 4) (A := g₀ ^ 2)
    (hgc.pow 2) (fun s ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hg0 s).le (hgm s).2 2)
    ((continuous_const.div hgc fun s ↦ (hg0 s).ne').pow 4)
    (fun s ↦ ⟨pow_nonneg (div_nonneg hg₁.le (hg0 s).le) 4, hr s 4⟩)
    (fun s hs ↦ ((hgd s hs).pow 2).congr_deriv (by push_cast; ring))
    (fun s _ ↦ pow_pos (hg0 s) 2)
    (fun s hs ↦ (((hgd s hs).fun_pow 4).fun_inv (pow_pos (hg0 s) 4).ne' |>.const_mul
      (g₁ ^ 4)).congr_deriv (by
        have := (hg0 s).ne'
        rw [hl'def]; field_simp; ring) |>.congr_of_mem (fun s _ ↦ by
          rw [div_pow, div_eq_mul_inv]) hs)
    (fun s hs ↦ (((hgd s hs).fun_pow 5).fun_inv (pow_pos (hg0 s) 5).ne' |>.const_mul
      (4 * σ * g₁ ^ 4)).congr_deriv (by
        have := (hg0 s).ne'
        rw [hl''def]; field_simp; ring))
    continuous_const hκ (x := x) (ψ := ψ) (by
      convert hψ using 4 with s
      have := (hg0 s).ne'
      field_simp) ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_of_nonneg (hl'0 0),
    abs_of_nonneg (hl'0 t), hg00] at key
  refine key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  have h1 := b1 0
  have h2 := b1 t
  have h3 := hinv t 2
  have h4 : g₁ ^ 2 ≤ g₀ ^ 2 := pow_le_pow_left₀ hg₁.le hg 2
  have h5 := ht.2
  calc _ ≤ 4 * σ / g₁ * m / (g₁ ^ 2 * δ ^ 2) + 4 * σ / g₁ * m / (g₁ ^ 2 * δ ^ 2) +
        τ * (σ ^ 2 * (28 * m / δ ^ 2 + 112 * m ^ 2 / δ ^ 3) / g₁ ^ 4) := by gcongr
    _ = _ := by
        rw [hσ]
        field_simp
        ring

end Ramp

end FluxTail

end LGT

end
