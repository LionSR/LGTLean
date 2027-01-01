/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateSector
import LGTLean.Reduction.WeakCouplingGroundState

/-!
# The symmetries of a gapped ground state

Let `W` be a linear isometry of `ℓ²(X)` that commutes with `H = d + T`: with the bounded operator
`T`, and with the projections onto the level sets of the diagonal part `d`. A ground state `Ω` with
a gap is unique, so `W Ω` is a multiple of `Ω`. The factor is one if it is one for a ground state of
a second Hamiltonian `d + T'` with the same symmetry and the same gap `δ`, and `‖T - T'‖ < δ`
(`LGT.FluxTail.IsGappedGroundState.map_eq_of_norm_sub_lt`): the two ground states are not
orthogonal. In steps, this gives **the symmetry of the ground state at weak coupling of the
sites**: if `W` fixes the product state, it fixes the ground state
(`LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling_symm`). For a gauge theory the
isometries `W` are the gauge transformations, and the ground state satisfies the Gauss law.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω Ω' : ℓ²(X, ℂ)}
  {E E' δ : ℝ}

/-- One half of the comparison of two orthogonal ground states. -/
private theorem IsGappedGroundState.le_of_inner_eq_zero (h : IsGappedGroundState d T Ω E δ)
    (h' : IsGappedGroundState d T' Ω' E' δ) (h0 : ⟪Ω, Ω'⟫_ℂ = 0) :
    δ ≤ E' - E + ‖T - T'‖ := by
  have h1 := h.mul_norm_sq_le (u := Ω') (r := ((E' - E : ℝ) : ℂ) • Ω' + (T - T') Ω') fun x ↦ by
    change _ = (E : ℂ) * Ω' x + (((E' - E : ℝ) : ℂ) * Ω' x + (T Ω' x - T' Ω' x))
    push_cast
    linear_combination h'.eigen x
  rw [h0, zero_smul, sub_zero, h'.norm_eq_one, one_pow, mul_one, inner_add_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, h'.norm_eq_one, Complex.add_re] at h1
  have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) Ω' ((T - T') Ω'))
  have h3 := (T - T').le_opNorm Ω'
  rw [h'.norm_eq_one, one_mul] at h2
  rw [h'.norm_eq_one, mul_one] at h3
  have h4 : (((E' - E : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2).re = E' - E := by norm_num
  have h5 := h1.trans_eq (congrArg₂ (· + ·) h4 rfl)
  linarith

/-- **Two gapped ground states are not orthogonal** if the Hamiltonians differ by less than the
gap. -/
theorem IsGappedGroundState.inner_ne_zero (h : IsGappedGroundState d T Ω E δ)
    (h' : IsGappedGroundState d T' Ω' E' δ) (hT : ‖T - T'‖ < δ) : ⟪Ω, Ω'⟫_ℂ ≠ 0 := fun h0 ↦ by
  have h1 := h.le_of_inner_eq_zero h' h0
  have h2 := h'.le_of_inner_eq_zero h (inner_eq_zero_symm.1 h0)
  rw [norm_sub_rev] at h2
  linarith

/-- An operator that commutes with the projections onto the level sets of `d` commutes with `d`. -/
theorem apply_diag_of_commute_cut {W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hW : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ)) {ψ φ : ℓ²(X, ℂ)}
    (h : ∀ x, φ x = d x * ψ x) (x : X) : W φ x = d x * W ψ x := by
  have h1 : cut {y | d y = d x} φ = (d x : ℂ) • cut {y | d y = d x} ψ := by
    refine lp.ext (funext fun y ↦ ?_)
    change _ = (d x : ℂ) * cut {y | d y = d x} ψ y
    by_cases hy : y ∈ {y | d y = d x}
    · rw [cut_apply_of_mem hy, cut_apply_of_mem hy, h, show d y = d x from hy]
    · rw [cut_apply_of_notMem hy, cut_apply_of_notMem hy, mul_zero]
  have hx : x ∈ {y | d y = d x} := rfl
  rw [← cut_apply_of_mem hx (W φ), hW, h1, map_smul, ← cut_apply_of_mem hx (W ψ), hW]
  rfl

/-- **A symmetry acts on a gapped ground state as a number.** -/
theorem IsGappedGroundState.map_eq_smul (h : IsGappedGroundState d T Ω E δ) (hδ : 0 < δ)
    {W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hW : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ)) (hWT : Commute W T) :
    W Ω = ⟪Ω, W Ω⟫_ℂ • Ω := by
  refine h.eq_smul hδ fun x ↦ ?_
  have h1 := apply_diag_of_commute_cut hW (ψ := Ω) (φ := (E : ℂ) • Ω - T Ω) (fun x ↦ by
    change (E : ℂ) * Ω x - T Ω x = _
    linear_combination -h.eigen x) x
  have h2 : T (W Ω) = W (T Ω) := (DFunLike.congr_fun hWT.eq Ω).symm
  rw [map_sub, map_smul] at h1
  change (E : ℂ) * W Ω x - W (T Ω) x = _ at h1
  rw [h2]
  linear_combination -h1

/-- **The symmetry of a gapped ground state, from that of a Hamiltonian nearby**: if the isometry
`W` commutes with `d`, `T` and `T'`, both Hamiltonians have a ground state with the gap `δ`,
`‖T - T'‖ < δ`, and `W` fixes the ground state of `d + T`, then it fixes that of `d + T'`. -/
theorem IsGappedGroundState.map_eq_of_norm_sub_lt (h : IsGappedGroundState d T Ω E δ)
    (h' : IsGappedGroundState d T' Ω' E' δ) (hT : ‖T - T'‖ < δ) {W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hW : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ)) (hWT' : Commute W T')
    (hΩ : W Ω = Ω) : W Ω' = Ω' := by
  have h1 := h'.map_eq_smul ((norm_nonneg _).trans_lt hT) hW hWT'
  have h2 := hWi Ω Ω'
  rw [hΩ, h1, inner_smul_right] at h2
  have h3 := mul_right_cancel₀ (h.inner_ne_zero h' hT) (h2.trans (one_mul _).symm)
  rw [h1, h3, one_smul]

/-- **The ground state of a diagonal Hamiltonian**: if `d` vanishes at one point `o` and is at least
`δ` at the others, the state at `o` is a ground state with the gap `δ`. -/
theorem isGappedGroundState_ketL2 {o : X} (ho : d o = 0) (hd : ∀ x ≠ o, δ ≤ d x) :
    IsGappedGroundState d 0 (ketL2 o) 0 δ where
  norm_eq_one := by
    classical
    have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (ketL2 o)
    rw [inner_ketL2, ketL2_apply, ite_eq_left rfl] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h1.symm.trans (by simp))
  eigen x := by
    classical
    change (d x : ℂ) * ketL2 o x + 0 = _
    rw [ketL2_apply]
    split_ifs with hx
    · rw [hx, ho]
      simp
    · simp
  gap y hy hy0 := by
    rw [inner_ketL2] at hy0
    change _ ≤ _ + (⟪y, 0⟫_ℂ).re
    rw [inner_zero_right, Complex.zero_re, add_zero, zero_add, ← tsum_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) ((summable_norm_sq y).mul_left δ)
      (LocalCutoff.summable_diag hy d)
    by_cases hx : x = o
    · rw [hx, hy0]
      simp
    · exact mul_le_mul_of_nonneg_right (hd x hx) (sq_nonneg _)

/-- **The symmetry of a ground state, along a path of couplings**: let `d` vanish at `o` and be at
least `δ` at the other points, and let `d + t T` have a ground state with the gap `δ > 0` for
`0 ≤ t ≤ 1`. If the isometry `W` commutes with `d` and `T` and fixes the state at `o`, it fixes the
ground state of `d + T`. -/
theorem IsGappedGroundState.map_eq_of_path (hΩ : IsGappedGroundState d T Ω E δ) (hδ : 0 < δ) {o : X}
    (ho : d o = 0) (hd : ∀ x ≠ o, δ ≤ d x)
    (hpath : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ Ω E, IsGappedGroundState d ((t : ℂ) • T) Ω E δ)
    {W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hWd : ∀ (c : ℝ) ψ, cut {x | d x = c} (W ψ) = W (cut {x | d x = c} ψ)) (hWT : Commute W T)
    (hWo : W (ketL2 o) = ketL2 o) : W Ω = Ω := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖T‖ / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ hδ] at hN
  have key (i : ℕ) (hi : i ≤ N) : ∀ (Ω : ℓ²(X, ℂ)) (E₀ : ℝ),
      IsGappedGroundState d (((i / N : ℝ) : ℂ) • T) Ω E₀ δ → W Ω = Ω := by
    induction i with
    | zero =>
      intro Ω E₀ hΩ
      simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_smul] at hΩ
      exact (isGappedGroundState_ketL2 ho hd).map_eq_of_norm_sub_lt hΩ (by simpa using hδ) hWi hWd
        (Commute.zero_right W) hWo
    | succ i ih =>
      intro Ω E₀ hΩ
      obtain ⟨Ω', E', hΩ'⟩ := hpath (i / N) (by positivity)
        ((div_le_one hN0).2 (by exact_mod_cast (Nat.le_succ i).trans hi))
      refine hΩ'.map_eq_of_norm_sub_lt hΩ ?_ hWi hWd (hWT.smul_right _)
        (ih ((Nat.le_succ i).trans hi) Ω' E' hΩ')
      rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real]
      have h2 : (i / N : ℝ) - ((i + 1 : ℕ) : ℝ) / N = -(1 / N) := by push_cast; ring
      rw [h2, norm_neg, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hN0]
      exact hN
  refine key N le_rfl Ω E ?_
  rwa [div_self hN0.ne', Complex.ofReal_one, one_smul]

end FluxTail

namespace LocalCutoff

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {u : 𝔼 → κ → ℝ} {o : κ}
  {Δ v ρ : ℝ} {k d : ℕ}

/-- Terms with a common factor. -/
theorem IsLocalFor.smul [DecidableEq κ] {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {Q : Type*}
    [AddCommGroup Q] {q : (𝔼 → κ) → Q} (h : IsLocalFor σ q S T) (z : ℂ) :
    IsLocalFor σ q S fun p ↦ z • T p where
  join_eq := h.join_eq
  isCentral := h.isCentral
  eq_of_ne_zero p x y hxy := h.eq_of_ne_zero p x y fun h0 ↦ hxy (by
    change z * T p (ketL2 y) x = 0
    rw [h0, mul_zero])
  isLocal s p := (h.isLocal s p).smul z

/-- **The ground state at weak coupling has the symmetries of the product state**, for terms that
are local for an exchange factor: a ground state with the gap `δ` is fixed by every isometry `W`
that commutes with `Σ_p T_p` and with the projections onto the level sets of `Σ_e u_e`, and that
fixes the state `o` at all sites. -/
theorem IsLocalFor.map_eq [DecidableEq κ] {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {Q : Type*}
    [AddCommGroup Q] {q : (𝔼 → κ) → Q} (hσ : IsLocalFor σ q S T) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hsa : ∀ p, IsSelfAdjoint (T p)) (hT : ∀ p, ‖T p‖ ≤ ρ * v) {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}
    (hΩ : FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀
      (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d))
    {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hWd : ∀ (c : ℝ) ψ, FluxTail.cut {k : 𝔼 → κ | ∑ e, u e (k e) = c} (W ψ) =
      W (FluxTail.cut {k | ∑ e, u e (k e) = c} ψ))
    (hWT : Commute W (∑ p, T p)) (hWo : W (ketL2 fun _ ↦ o) = ketL2 (fun _ ↦ o)) : W Ω = Ω := by
  set δ := Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d with hδdef
  have hδ : 0 < δ := h.gapConstant_pos
  -- the ground states along the path
  have hpath (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ),
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) ((t : ℂ) • ∑ p, T p) Ω E₀ δ := by
    rw [Finset.smul_sum]
    have h2 : ∀ p, IsSelfAdjoint ((t : ℂ) • T p) := fun p ↦
      IsSelfAdjoint.smul (by rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]) (hsa p)
    have h3 : ∀ p, ‖(t : ℂ) • T p‖ ≤ ρ * v := fun p ↦ by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hT p)
    obtain ⟨Ω, E₀, -, hΩ, -⟩ := (hσ.smul (t : ℂ)).exists_isGappedGroundState hρ0 hρ h h2 h3
    exact ⟨Ω, E₀, hΩ⟩
  have h3 (e : 𝔼) (l : κ) : 0 ≤ u e l := by
    by_cases hl : l = o
    · rw [hl, h.energy_vacuum]
    · exact h.gap_pos.le.trans (h.le_energy e l hl)
  refine hΩ.map_eq_of_path hδ (Finset.sum_eq_zero fun e _ ↦ h.energy_vacuum e) (fun x hx ↦ ?_)
    hpath hWi hWd hWT hWo
  obtain ⟨e, he⟩ := Function.ne_iff.1 hx
  have h2 : δ ≤ Δ := by
    have := h.nonneg
    have : 0 ≤ 2 * Real.exp 1 * (√2 ^ k * v) * d := by positivity
    linarith
  exact (h2.trans (h.le_energy e _ he)).trans
    (Finset.single_le_sum (f := fun e ↦ u e (x e)) (fun e _ ↦ h3 e _) (Finset.mem_univ e))

/-- **The ground state at weak coupling has the symmetries of the product state.** Under the
hypotheses of `LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling` there is a ground state
with the gap `δ` that is fixed by every isometry `W` that commutes with `Σ_p T_p` and with the
projections onto the level sets of `Σ_e u_e`, and that fixes the state `o` at all sites. -/
theorem exists_isGappedGroundState_of_isWeakCoupling_symm (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hmem : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) (hsa : ∀ p, IsSelfAdjoint (T p))
    (hT : ∀ p, ‖T p‖ ≤ ρ * v) :
    ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ), FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p) Ω E₀ (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ∧
      ∀ W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, (∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) →
        (∀ (c : ℝ) ψ, FluxTail.cut {k : 𝔼 → κ | ∑ e, u e (k e) = c} (W ψ) =
          W (FluxTail.cut {k | ∑ e, u e (k e) = c} ψ)) →
        Commute W (∑ p, T p) → W (ketL2 fun _ ↦ o) = ketL2 (fun _ ↦ o) → W Ω = Ω := by
  classical
  obtain ⟨Ω, E₀, hΩ⟩ := exists_isGappedGroundState_of_isWeakCoupling hρ0 hρ h hmem hsa hT
  exact ⟨Ω, E₀, hΩ, fun W h1 h2 h3 h4 ↦
    (isLocalFor_trivial hmem).map_eq hρ0 hρ h hsa hT hΩ h1 h2 h3 h4⟩

end LocalCutoff

end LGT

end
