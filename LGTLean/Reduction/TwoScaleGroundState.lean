/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateSymmetry
import LGTLean.Reduction.ProductVacuum.RelativeGap

/-!
# The gap with light and heavy sites, with any number of states of a site

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)`, with a finite set `𝔼` of sites and any set `κ` of
states of a site. Let `u_e` vanish on one state `o` and be on the others at least `Δ' > 0` for the
sites in a set `heavy`, and at least `Δ`, `0 < Δ ≤ Δ'`, for the other sites, the light ones. Let the
`T_p` be self-adjoint operators on at most `k` sites, at most `d` of them at a site, of norm at most
`B_p`, **without a matrix element between two states of the sites in which no heavy site of `T_p` is
excited**. If for some `ω ∈ (0, 1]`

`2^{k/2} B_p (ω / Δ + ω^{-h_p} / Δ') ≤ η`, `e η d (3 k + 4) ≤ 1`,

with `h_p` the number of the heavy sites of `T_p`,

then `H` has a ground state with a gap of at least `(1 - 4 e η d) Δ` on all states
(`LGT.LocalCutoff.IsTwoScaleFor.exists_isGappedGroundState`), and the ground state has the
symmetries of the product state (`LGT.LocalCutoff.IsTwoScaleFor.map_eq`). **`B_p` may be much larger
than `Δ`**: with the best `ω` the condition is `B ≪ Δ (Δ'/Δ)^{1/(h+1)}`, up to a constant; for one
heavy site in every term, `B² ≪ Δ Δ'`, the scale of the second order of perturbation theory. The
terms may be local for an exchange factor, such as the hopping terms of fermions.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Matrix Topology LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]

/-- **Light and heavy sites**, with terms that always change the state of a heavy site: the
conditions of the module docstring. -/
structure IsTwoScaleFor (o : κ) (u : 𝔼 → κ → ℝ) (S : P → Finset 𝔼)
    (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (heavy : Finset 𝔼) (Δ Δ' : ℝ) (B : P → ℝ)
    (ω η : ℝ) (k d : ℕ) : Prop where
  /-- The product state has energy zero. -/
  energy_vacuum : ∀ e, u e o = 0
  /-- The energy of an excitation. -/
  le_energy : ∀ e a, a ≠ o → (if e ∈ heavy then Δ' else Δ) ≤ u e a
  /-- The light gap is positive. -/
  gap_pos : 0 < Δ
  /-- The heavy gap is not less than the light one. -/
  gap_le : Δ ≤ Δ'
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ p, (S p).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ p, IsSelfAdjoint (T p)
  /-- The norms of the terms. -/
  norm_le : ∀ p, ‖T p‖ ≤ B p
  /-- A term leads from the states without a heavy excitation to those with one. -/
  apply_eq_zero : ∀ p x y, (∀ e ∈ S p, e ∈ heavy → x e = o) → (∀ e ∈ S p, e ∈ heavy → y e = o) →
    T p (ketL2 y) x = 0
  /-- The weight of a heavy excitation. -/
  weight_pos : 0 < ω
  /-- The weight of a heavy excitation. -/
  weight_le : ω ≤ 1
  /-- The size of the terms. -/
  size_le : ∀ p, √2 ^ k * (B p * (ω / Δ + (ω ^ (S p ∩ heavy).card)⁻¹ / Δ')) ≤ η
  /-- The bound is not negative. -/
  size_nonneg : 0 ≤ η
  /-- The terms are weak. -/
  weak : Real.exp 1 * η * d * (3 * k + 4) ≤ 1

namespace IsTwoScaleFor

variable {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {u : 𝔼 → κ → ℝ} {o : κ}
  {heavy : Finset 𝔼} {Δ Δ' ω η : ℝ} {B : P → ℝ} {k d : ℕ}
  (h : IsTwoScaleFor o u S T heavy Δ Δ' B ω η k d)

include h

omit [Fintype 𝔼] in
/-- The loss of the gap is less than one. -/
theorem loss_lt_one : 4 * Real.exp 1 * η * d < 1 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h.one_le
  have h2 := h.weak
  have h3 : 0 ≤ Real.exp 1 * η * d := by have := h.size_nonneg; positivity
  nlinarith

omit [Fintype 𝔼] in
theorem gapConstant_pos : 0 < (1 - 4 * Real.exp 1 * η * d) * Δ :=
  mul_pos (sub_pos.2 h.loss_lt_one) h.gap_pos

omit [Fintype 𝔼] in
theorem energy_nonneg (e : 𝔼) (l : κ) : 0 ≤ u e l := by
  by_cases hl : l = o
  · rw [hl, h.energy_vacuum]
  · refine le_trans ?_ (h.le_energy e l hl)
    split_ifs
    exacts [(h.gap_pos.trans_le h.gap_le).le, h.gap_pos.le]

omit [Fintype 𝔼] in
/-- Terms with a common factor at most one. -/
theorem smul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsTwoScaleFor o u S (fun p ↦ (t : ℂ) • T p) heavy Δ Δ' B ω η k d :=
  { h with
    isSelfAdjoint := fun p ↦
      IsSelfAdjoint.smul (by rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal])
        (h.isSelfAdjoint p)
    norm_le := fun p ↦ by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (h.norm_le p)
    apply_eq_zero := fun p x y hx hy ↦ by
      change (t : ℂ) * T p (ketL2 y) x = 0
      rw [h.apply_eq_zero p x y hx hy, mul_zero] }

variable [DecidableEq κ] {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {Q : Type*} [AddCommGroup Q]
  {q : (𝔼 → κ) → Q}

/-- The matrices of the terms between finitely many states of the sites. -/
theorem isTwoScale (hσ : IsLocalFor σ q S T) (s : Finset κ) :
    IsTwoScale (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
      (fun e (a : (insert o s : Finset κ)) ↦ u e a) S
      (fun p ↦ compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (T p)) heavy Δ Δ' (fun _ ↦ 0) B B
      ω η k d where
  energy_vacuum := h.energy_vacuum
  le_energy e a ha := h.le_energy e a fun h' ↦ ha (Subtype.ext h')
  gap_pos := h.gap_pos
  gap_le := h.gap_le
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  isLocal := hσ.isLocal s
  weight_pos := h.weight_pos
  weight_le := h.weight_le
  low_low p := by
    refine le_of_eq (norm_eq_zero.2 ?_)
    ext x y
    rw [lowProj, Matrix.mul_diagonal, Matrix.diagonal_mul, compressMatrix_apply, Matrix.zero_apply]
    split_ifs with hx hy
    · rw [zero_mul, zero_mul]
    · rw [zero_mul, zero_mul]
    · rw [mul_zero]
    · rename_i hy
      push Not at hx hy
      have h1 := h.apply_eq_zero p (boxConfig (fun _ : 𝔼 ↦ insert o s) x)
        (boxConfig (fun _ : 𝔼 ↦ insert o s) y) (fun e he hh ↦ congrArg Subtype.val (hx e he hh))
        fun e he hh ↦ congrArg Subtype.val (hy e he hh)
      rw [h1, mul_zero, zero_mul]
  low_high p := by
    have h1 := norm_one_sub_lowProj_le (o := boxVacuum (𝔼 := 𝔼) o s) (heavy := heavy) (S p)
    have h2 := norm_lowProj_le (o := boxVacuum (𝔼 := 𝔼) o s) (heavy := heavy) (S p)
    have h3 := (norm_compressMatrix_le (boxConfig fun _ : 𝔼 ↦ insert o s) (T p)).trans (h.norm_le p)
    have h4 : 0 ≤ B p := (norm_nonneg _).trans (h.norm_le p)
    calc _ ≤ 1 * B p * 1 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) zero_le_one)) h2
          (norm_nonneg _) (by linarith))
      _ = B p := by ring
  high p := by
    have h1 := norm_one_sub_lowProj_le (o := boxVacuum (𝔼 := 𝔼) o s) (heavy := heavy) (S p)
    have h3 := (norm_compressMatrix_le (boxConfig fun _ : 𝔼 ↦ insert o s) (T p)).trans (h.norm_le p)
    exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h3 h1 (norm_nonneg _)
      ((norm_nonneg _).trans (h.norm_le p)))).trans_eq (mul_one (B p))
  size_le p := by
    refine le_trans (le_of_eq ?_) (h.size_le p)
    ring
  weak := h.weak

/-- **The gap with light and heavy sites**, for terms that are local for an exchange factor and with
any number of states of a site: under the conditions `LGT.LocalCutoff.IsTwoScaleFor` the Hamiltonian
`Σ_e u_e + Σ_p T_p` has a ground state with the gap `(1 - 4 e η d) Δ` on all states. The numbers of
sites, of terms and of states do not enter, and the norm of the terms may be much larger than the
light gap `Δ`. -/
theorem exists_isGappedGroundState (hσ : IsLocalFor σ q S T) :
    ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ), FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p) Ω E₀ ((1 - 4 * Real.exp 1 * η * d) * Δ) := by
  have key (s : Finset κ) : ∃ (χ : Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ) (E : ℝ),
      ‖WithLp.toLp 2 χ‖ = 1 ∧
      boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) *ᵥ χ =
        (E : ℂ) • χ ∧
      ∀ φ : Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ, E * ‖WithLp.toLp 2 φ‖ ^ 2 +
        ((1 - 4 * Real.exp 1 * η * d) * Δ) *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ (boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e))
          (∑ p, T p) *ᵥ φ)).re := by
    have hq : IsCentralCharge (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
        (fun p ↦ compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (T p))
        fun x ↦ q (boxConfig (fun _ : 𝔼 ↦ insert o s) x) := by
      have h1 := hσ.isCentralCharge (ρ := 1) s
      have h2 : boxTerm T 1 o s =
          fun p ↦ compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (T p) := funext fun p ↦ by
        rw [boxTerm, Complex.ofReal_one, inv_one, one_smul]
      rwa [h2] at h1
    obtain ⟨E₀, ψ, hD⟩ := (h.isTwoScale hσ s).exists_isDressedVacuum h.size_nonneg hq
    have hH : Matrix.diagonal
        (fun x ↦ (energy (fun e (a : (insert o s : Finset κ)) ↦ u e a) x : ℂ)) +
          ∑ p, compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (T p) =
        boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) := by
      rw [boxMatrix_eq_add_compressMatrix, compressMatrix_sum]
      rfl
    rw [hH] at hD
    obtain ⟨r, h1, h2, h3⟩ := hD.toIsDressedVacuum.exists_unit_groundVector
      (isHermitian_boxMatrix (isSelfAdjoint_sum _ fun p _ ↦ h.isSelfAdjoint p))
    exact ⟨_, _, h1, h2, h3⟩
  choose χ E h1 h2 h3 using key
  obtain ⟨Ω, E₀, hΩ, -⟩ :=
    exists_isGappedGroundState_of_boxes h.gapConstant_pos h.energy_nonneg o h1 h2 h3
  exact ⟨Ω, E₀, hΩ⟩

/-- **The ground state has the symmetries of the product state**: it is fixed by every isometry `W`
that commutes with `Σ_p T_p` and with the projections onto the level sets of `Σ_e u_e`, and that
fixes the state `o` at all sites. -/
theorem map_eq (hσ : IsLocalFor σ q S T) {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}
    (hΩ : FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀
      ((1 - 4 * Real.exp 1 * η * d) * Δ))
    {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hWi : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hWd : ∀ (c : ℝ) ψ, FluxTail.cut {k : 𝔼 → κ | ∑ e, u e (k e) = c} (W ψ) =
      W (FluxTail.cut {k | ∑ e, u e (k e) = c} ψ))
    (hWT : Commute W (∑ p, T p)) (hWo : W (ketL2 fun _ ↦ o) = ketL2 (fun _ ↦ o)) : W Ω = Ω := by
  refine hΩ.map_eq_of_path h.gapConstant_pos (Finset.sum_eq_zero fun e _ ↦ h.energy_vacuum e)
    (fun x hx ↦ ?_) (fun t h0 h1 ↦ ?_) hWi hWd hWT hWo
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hx
    have h1 : (1 - 4 * Real.exp 1 * η * d) * Δ ≤ Δ := by
      have := h.size_nonneg
      exact mul_le_of_le_one_left h.gap_pos.le (sub_le_self _ (by positivity))
    have h2 : Δ ≤ if e ∈ heavy then Δ' else Δ := by
      split_ifs
      exacts [h.gap_le, le_rfl]
    exact ((h1.trans h2).trans (h.le_energy e _ he)).trans (Finset.single_le_sum
      (f := fun e ↦ u e (x e)) (fun e _ ↦ h.energy_nonneg e _) (Finset.mem_univ e))
  · rw [Finset.smul_sum]
    exact (h.smul h0 h1).exists_isGappedGroundState (hσ.smul (t : ℂ))

end IsTwoScaleFor

end LocalCutoff

end LGT

end
