/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternTransport
import LGTLean.Reduction.TwistedGroundState

/-!
# The ground state of a transformed Hamiltonian on a subspace

The statements of `LGTLean/Reduction/PatternTransport.lean` for one ground state on a subspace `K`:

* `LGT.FluxTail.HasTrialState`, a trial state with a given bound of its mean energy, and its
  transport;
* two Hamiltonians that agree on `K` up to a constant have the same ground state
  (`LGT.FluxTail.IsGappedGroundStateOn.congr_on`);
* a unitary equivalence that preserves `K` transports the ground state
  (`LGT.FluxTail.IsGappedGroundStateOn.of_isEquivalent`), also with a bounded operator that commutes
  with it (`LGT.IsEquivalent.add_commute`), for example a chemical potential.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d d₂ : X → ℝ} {T V Q U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E E' Δ : ℝ}

/-- **A trial state** in `K` for the Hamiltonian `d + T` with a mean energy of at most `e`. -/
def HasTrialState (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (e : ℝ) :
    Prop :=
  ∃ ψ ∈ K, ‖ψ‖ = 1 ∧ ∃ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) ∧ (⟪ψ, φ + T ψ⟫_ℂ).re ≤ e

theorem HasTrialState.mono {e e' : ℝ} (h : HasTrialState K d T e) (he : e ≤ e') :
    HasTrialState K d T e' := by
  obtain ⟨ψ, hψ, h1, φ, hφ, h2⟩ := h
  exact ⟨ψ, hψ, h1, φ, hφ, h2.trans he⟩

/-- A trial state for a Hamiltonian that agrees on `K` up to the constant `E'`. -/
theorem HasTrialState.congr_on {e : ℝ} (h : HasTrialState K d₂ V e)
    (hQ : ∀ ψ ∈ K, ∀ x, (d x : ℂ) * ψ x + T ψ x = d₂ x * ψ x + V ψ x + E' * ψ x) :
    HasTrialState K d T (e + E') := by
  obtain ⟨ψ, hψ, h1, φ, hφ, h2⟩ := h
  refine ⟨ψ, hψ, h1, φ + V ψ + (E' : ℂ) • ψ - T ψ, fun x ↦ ?_, ?_⟩
  · change φ x + V ψ x + E' * ψ x - T ψ x = _
    rw [hφ]
    linear_combination -hQ ψ hψ x
  · rw [sub_add_cancel, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1,
      Complex.add_re]
    simpa using h2

/-- A trial state for a transformed Hamiltonian. -/
theorem HasTrialState.of_isEquivalent {e : ℝ} (h : HasTrialState K d Q e)
    (hU : IsEquivalent d U T Q) (hUK' : ∀ ψ ∈ K, star U ψ ∈ K) : HasTrialState K d T e := by
  obtain ⟨ψ, hψ, h1, φ, hφ, h2⟩ := h
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).2
  have hUin : ∀ ψ φ, ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ := fun ψ φ ↦
    ContinuousLinearMap.adjoint_inner_left U φ ψ
  obtain ⟨φ', hφ'⟩ := hU.exists_star ψ φ hφ
  refine ⟨star U ψ, hUK' ψ hψ, ?_, φ', hφ', ?_⟩
  · rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hU.mem_unitary), h1]
  · have h3 : U (φ' + T (star U ψ)) = φ + Q ψ := lp.ext (funext fun x ↦ by
      have h4 := hU.isConjugate (star U ψ) φ' hφ' x
      rw [hU1] at h4
      rw [map_add, h4, ← hφ]
      rfl)
    rwa [hUin, h3]

/-- **Two Hamiltonians that agree on `K`** up to the constant `E'`. -/
theorem IsGappedGroundStateOn.congr_on (h : IsGappedGroundStateOn K d₂ V Ω E Δ)
    (hQ : ∀ ψ ∈ K, ∀ x, (d x : ℂ) * ψ x + T ψ x = d₂ x * ψ x + V ψ x + E' * ψ x) :
    IsGappedGroundStateOn K d T Ω (E + E') Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [hQ Ω h.mem x, h.eigen x]
    push_cast
    ring
  gap y hy hfin h0 := by
    have h1 := h.gap y hy hfin h0
    obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    obtain ⟨η₂, hη₂⟩ := exists_diag_of_finite (d := d₂) hfin
    have h2 : η + T y = η₂ + V y + (E' : ℂ) • y := lp.ext (funext fun x ↦ by
      change η x + T y x = η₂ x + V y x + E' * y x
      rw [hη, hη₂, hQ y hy])
    have h3 := congrArg (fun z ↦ (⟪y, z⟫_ℂ).re) h2
    simp only [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul] at h3
    have h4 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [h4] at h3
    rw [tsum_diag_eq_inner hη₂] at h1
    rw [tsum_diag_eq_inner hη, h3]
    linarith

/-- **The ground state of a transformed Hamiltonian**, see
`LGT.FluxTail.IsGappedGroundSpaceOn.of_isEquivalent`. -/
theorem IsGappedGroundStateOn.of_isEquivalent (h : IsGappedGroundStateOn K d Q Ω E Δ)
    (hU : IsEquivalent d U T Q) (hUK : ∀ ψ ∈ K, U ψ ∈ K)
    (hUK' : ∀ ψ ∈ K, star U ψ ∈ K) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) :
    IsGappedGroundStateOn K d T (star U Ω) E Δ := by
  have h1 := (h.isGappedGroundSpaceOn).of_isEquivalent hU hUK hUK' hB hmono hex hBK
  exact ⟨h1.mem (), h1.orthonormal.1 (), h1.eigen (), fun y hy hfin h0 ↦
    h1.gap y hy hfin fun _ ↦ h0⟩

/-- **The ground state energy is a lower bound** on `K`, also for functions in the domain without
finite support. -/
theorem IsGappedGroundStateOn.mul_norm_sq_le_inner (h : IsGappedGroundStateOn K d T Ω E Δ)
    (hΔ : 0 ≤ Δ) (hT : IsSelfAdjoint T) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite)
    (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)
    {ψ φ : ℓ²(X, ℂ)} (hψ : ψ ∈ K) (hφ : ∀ x, φ x = d x * ψ x + T ψ x) :
    E * ‖ψ‖ ^ 2 ≤ (⟪ψ, φ⟫_ℂ).re := by
  set c := ⟪Ω, ψ⟫_ℂ with hc
  set v := ψ - c • Ω with hv
  have hΩ1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have hv0 : ⟪Ω, v⟫_ℂ = 0 := by rw [hv, inner_sub_right, inner_smul_right, hΩ1, mul_one, sub_self]
  have hv0' : ⟪v, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hv0, map_zero]
  have hvK : v ∈ K := K.sub_mem hψ (K.smul_mem c h.mem)
  set y := φ - (c * E) • Ω with hy
  have hyv : ∀ x, y x = d x * v x + T v x := fun x ↦ by
    have h1 := h.eigen x
    rw [hv, map_sub, map_smul]
    change φ x - c * E * Ω x = d x * (ψ x - c * Ω x) + (T ψ x - c * T Ω x)
    rw [hφ]
    linear_combination c * h1
  have h1 := h.isGappedGroundSpaceOn.gap_of_forall_eq hB hmono hex hBK hyv hvK fun _ ↦ hv0
  -- the cross term
  have h2 : ⟪Ω, y⟫_ℂ = 0 := by
    have h3 : ⟪Ω, y - T v⟫_ℂ = ⟪(E : ℂ) • Ω - T Ω, v⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      have h4 : (y - T v) x = d x * v x := by
        change y x - T v x = _
        rw [hyv, add_sub_cancel_right]
      have h5 : ((E : ℂ) • Ω - T Ω) x = d x * Ω x := by
        change (E : ℂ) * Ω x - T Ω x = _
        linear_combination -h.eigen x
      rw [h4, h5, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have h4 : ⟪T Ω, v⟫_ℂ = ⟪Ω, T v⟫_ℂ := isSymmetric_of_isSelfAdjoint hT Ω v
    rw [inner_sub_right, inner_sub_left, inner_smul_left, hv0, mul_zero, h4, zero_sub] at h3
    linear_combination h3
  have hψe : ψ = c • Ω + v := by rw [hv, add_sub_cancel]
  have hφe : φ = (c * E) • Ω + y := by rw [hy, add_sub_cancel]
  have h3 : ⟪ψ, φ⟫_ℂ = ((‖c‖ ^ 2 * E : ℝ) : ℂ) + ⟪v, y⟫_ℂ := by
    rw [hψe, hφe, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, hΩ1, inner_smul_left, h2, inner_smul_right, hv0', mul_zero, mul_zero,
      add_zero, zero_add, mul_one, ← mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have h4 : ‖ψ‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
    have h5 : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    have h6 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    have h7 : ⟪ψ, ψ⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) + ⟪v, v⟫_ℂ := by
      conv_lhs => rw [hψe]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, hΩ1,
        inner_smul_left, hv0, inner_smul_right, hv0', mul_zero, mul_zero, add_zero, zero_add,
        mul_one, Complex.conj_mul']
      push_cast
      rfl
    rw [← h5, h7, Complex.add_re, h6, Complex.ofReal_re]
  rw [h3, Complex.add_re, Complex.ofReal_re, h4]
  nlinarith [mul_nonneg hΔ (sq_nonneg ‖v‖)]

end FluxTail

/-- **A bounded operator that commutes with the transformation** may be added. -/
theorem IsEquivalent.add_commute {X : Type*} {d : X → ℝ} {U A A' R : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : IsEquivalent d U A A') (hR : Commute U R) : IsEquivalent d U (A + R) (A' + R) where
  mem_unitary := h.mem_unitary
  isConjugate ψ φ hφ x := by
    have h1 := h.isConjugate ψ φ hφ x
    have h2 : U (R ψ) = R (U ψ) := DFunLike.congr_fun hR.eq ψ
    change U φ x + U (A ψ + R ψ) x = d x * U ψ x + (A' (U ψ) x + R (U ψ) x)
    change U φ x + U (A ψ) x = d x * U ψ x + A' (U ψ) x at h1
    rw [map_add, h2]
    change U φ x + (U (A ψ) x + R (U ψ) x) = _
    linear_combination h1
  exists_star := h.exists_star

end LGT

end
