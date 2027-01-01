/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalPerturbation

/-!
# Terms that are small in the ground state change local mean values little

Let `H_F = d + Σ_{k ∈ F} h_k` on `ℓ²(X)` have the normalized ground states `ψ_F`, with gaps of at
least `m > 0` that do not depend on `F`, and let the terms be local with norm at most `J ≤ m/4`. By
the Lieb–Robinson bound a term `h_j` that is not reached from the region `Y` in fewer than `r` steps
changes the mean value of an operator `A` localized in `Y` by at most `8 ‖A‖ e^{-μ r}`
(`LGT.norm_vectorFunctional_insert_sub_le`). This does not use that `h_j` may be small in the ground
state. On the other hand the ground state itself changes little if `‖h_j ψ_F‖` is small, and

`|⟨A⟩_{F ∪ {j}} - ⟨A⟩_F| ≤ (4/m) ‖A‖ ‖h_j ψ_F‖`

for every bounded `A` (`LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_sub_le_of_apply`).
The geometric mean of the two bounds is small in both respects. If `‖h_j ψ_F‖ ≤ η` for all the terms
that are added, then

`|⟨A⟩_G - ⟨A⟩_F| ≤ ‖A‖ √(32 η/m) Σ_{j ∈ G \ F} e^{-μ r(j)/2}`

(`LGT.norm_vectorFunctional_sub_le_sqrt`). So a perturbation of the whole system by terms that are
small in the ground states, although not in the norm, changes the local mean values by an amount
that is small with `η` and does not grow with the volume, if the sum converges.

The statements and the constants are the library's own; the constants are not optimal. That the gap
exists for all the intermediate Hamiltonians is an assumption here. The statements mention no gauge
theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_sub_le_of_apply` — a perturbation that is
  small in the ground state.
* `LGT.norm_vectorFunctional_sub_le_of_norm_sub` — mean values in two vectors that are close.
* `LGT.norm_vectorFunctional_sub_le_sqrt` — **many local perturbations that are small in the ground
  states**.
-/

open Finset ManyBody
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open LocalNet

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {V V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ ψ' : ℓ²(X, ℂ)}
  {E E' m : ℝ}

/-- **A perturbation that is small in the ground state.** Let `ψ` and `ψ'` be ground states of
`d + V` and `d + V'` with gaps of at least `m > 0`, and `4 ‖V' - V‖ ≤ m`. Then
`|⟨ψ', A ψ'⟩ - ⟨ψ, A ψ⟩| ≤ (4/m) ‖A‖ ‖(V' - V) ψ‖` for every bounded operator `A`. -/
theorem IsGappedGroundState.norm_vectorFunctional_sub_le_of_apply
    (h : IsGappedGroundState d V ψ E m) (h' : IsGappedGroundState d V' ψ' E' m)
    (hV : IsSelfAdjoint V) (hm : 0 < m) (hW : 4 * ‖V' - V‖ ≤ m)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ ≤ 4 / m * ‖A‖ * ‖(V' - V) ψ‖ := by
  have hψ' : inner ℂ ψ' ψ' = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h'.norm_eq_one]; simp
  have h1 : E - E' ≤ ‖V' - V‖ := (h'.sub_le_norm_sub h hV hm.le).trans_eq (norm_sub_rev _ _)
  -- the component of `ψ` orthogonal to `ψ'`
  set α := inner ℂ ψ' ψ with hα
  set v := ψ - α • ψ' with hv
  have hψv : ψ = α • ψ' + v := (add_sub_cancel _ _).symm
  have h2 : inner ℂ ψ' v = (0 : ℂ) := by
    rw [hv, inner_sub_right, inner_smul_right, hψ', mul_one, sub_self]
  have h2' : inner ℂ v ψ' = (0 : ℂ) := by rw [← inner_conj_symm, h2, map_zero]
  have h3 : inner ℂ v ψ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hψv]
    rw [inner_add_right, inner_smul_right, h2', mul_zero, zero_add, inner_self_eq_norm_sq_to_K]
    simp
  have h4 : ‖α‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    have h5 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [h.norm_eq_one] at h5
    conv_lhs at h5 => rw [hψv]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, h2, h2', hψ', inner_self_eq_norm_sq_to_K, mul_zero,
      mul_zero, add_zero, zero_add, mul_one, Complex.conj_mul'] at h5
    have h6 := congrArg Complex.re h5
    simpa [← Complex.ofReal_pow] using h6
  have h5 : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg ‖α‖, norm_nonneg v]
  -- its norm
  have h6 : 3 * m * ‖v‖ ≤ 4 * ‖(V' - V) ψ‖ := by
    have h7 := h'.mul_norm_sq_le (u := ψ) (r := ((E - E' : ℝ) : ℂ) • ψ + (V' - V) ψ) fun x ↦ by
      change d x * ψ x + V' ψ x = E' * ψ x + (((E - E' : ℝ) : ℂ) * ψ x + (V' ψ x - V ψ x))
      push_cast
      linear_combination h.eigen x
    rw [← hα, ← hv, inner_add_right, inner_smul_right, h3, Complex.add_re, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h7
    have h8 : (inner ℂ v ((V' - V) ψ)).re ≤ ‖v‖ * ‖(V' - V) ψ‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h9 : (E - E') * ‖v‖ ^ 2 ≤ m / 4 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rcases (norm_nonneg v).eq_or_lt with h10 | h10
    · rw [← h10, mul_zero]
      positivity
    · refine le_of_mul_le_mul_left ?_ h10
      nlinarith
  -- the mean values
  have h7 : vectorFunctional ψ' A - vectorFunctional ψ A =
      ((‖v‖ ^ 2 : ℝ) : ℂ) * inner ℂ ψ' (A ψ') - conj α * inner ℂ ψ' (A v) - inner ℂ v (A ψ) := by
    have h8 : inner ℂ ψ (A ψ) = ((‖α‖ ^ 2 : ℝ) : ℂ) * inner ℂ ψ' (A ψ') +
        conj α * inner ℂ ψ' (A v) + inner ℂ v (A ψ) := by
      have h9 : A ψ = α • A ψ' + A v := by
        conv_lhs => rw [hψv]
        rw [map_add, map_smul]
      calc inner ℂ ψ (A ψ) = conj α * inner ℂ ψ' (A ψ) + inner ℂ v (A ψ) := by
            conv_lhs => rw [hψv]
            rw [inner_add_left, inner_smul_left, ← hψv]
        _ = _ := by
            rw [h9, inner_add_right (𝕜 := ℂ) ψ', inner_smul_right, mul_add, ← mul_assoc,
              Complex.conj_mul', ← Complex.ofReal_pow]
    have h9 : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      have h10 := congrArg ((↑) : ℝ → ℂ) h4
      push_cast at h10 ⊢
      linear_combination h10
    rw [vectorFunctional_apply, vectorFunctional_apply, h8, h9]
    ring
  have h8 : ∀ φ χ : ℓ²(X, ℂ), ‖(inner ℂ φ (A χ) : ℂ)‖ ≤ ‖φ‖ * (‖A‖ * ‖χ‖) := fun φ χ ↦
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm χ) (norm_nonneg φ))
  have h9 : ‖α‖ ≤ 1 := by nlinarith [sq_nonneg ‖v‖, norm_nonneg α]
  have h10 : ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ ≤ 3 * ‖v‖ * ‖A‖ := by
    rw [h7]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    have h11 := h8 ψ' ψ'
    have h12 := h8 ψ' v
    have h13 := h8 v ψ
    rw [h'.norm_eq_one, one_mul, mul_one] at h11
    rw [h'.norm_eq_one, one_mul] at h12
    rw [h.norm_eq_one, mul_one] at h13
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), RCLike.norm_conj]
    have h14 : ‖v‖ ^ 2 * ‖(inner ℂ ψ' (A ψ') : ℂ)‖ ≤ ‖v‖ * ‖A‖ :=
      mul_le_mul (by nlinarith [norm_nonneg v]) h11 (norm_nonneg _) (norm_nonneg _)
    have h15 : ‖α‖ * ‖(inner ℂ ψ' (A v) : ℂ)‖ ≤ 1 * (‖A‖ * ‖v‖) :=
      mul_le_mul h9 h12 (norm_nonneg _) zero_le_one
    linarith
  refine h10.trans ?_
  rw [show 4 / m * ‖A‖ * ‖(V' - V) ψ‖ = ‖A‖ * (4 * ‖(V' - V) ψ‖ / m) by ring, mul_comm]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).2 ?_) (norm_nonneg _)
  linarith

end FluxTail

/-- The mean values of a bounded operator in two unit vectors `ψ` and `φ` differ by at most
`2 ‖ψ - φ‖ ‖A‖`. -/
theorem norm_vectorFunctional_sub_le_of_norm_sub {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {ψ φ : 𝓗} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (A : 𝓗 →L[ℂ] 𝓗) :
    ‖vectorFunctional ψ A - vectorFunctional φ A‖ ≤ 2 * ‖ψ - φ‖ * ‖A‖ := by
  have h1 : vectorFunctional ψ A - vectorFunctional φ A =
      inner ℂ (ψ - φ) (A ψ) + inner ℂ φ (A (ψ - φ)) := by
    rw [vectorFunctional_apply, vectorFunctional_apply, inner_sub_left, map_sub, inner_sub_right]
    ring
  have h2 : ‖(inner ℂ (ψ - φ) (A ψ) : ℂ)‖ ≤ ‖ψ - φ‖ * ‖A‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((A.le_opNorm ψ).trans_eq (by rw [hψ, mul_one])) (norm_nonneg _))
  have h3 : ‖(inner ℂ φ (A (ψ - φ)) : ℂ)‖ ≤ ‖A‖ * ‖ψ - φ‖ :=
    (norm_inner_le_norm _ _).trans (by rw [hφ, one_mul]; exact A.le_opNorm _)
  rw [h1]
  exact (norm_add_le _ _).trans (by linarith)

section Net

open FluxTail

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {Y : Finset V} [DecidableEq K] [IsLocallyFinite S]

/-- **Many local perturbations that are small in the ground states.** Let `F ⊆ G` be finite sets of
terms, let every `H_{F'} = d + Σ_{k ∈ F'} h_k` with `F ⊆ F'` have a normalized ground state `ψ_{F'}`
with a gap of at least `m > 0`, and let `‖h_j ψ_{F'}‖ ≤ η` for `j ∉ F'`. Let the terms have norm at
most `J ≤ m/4`, at most `q` sites in every support and every site in at most `n` supports, and let
`h_j` not be reached from `Y` in fewer than `r(j)` steps. For every operator `A` localized in `Y`,
`|⟨A⟩_G - ⟨A⟩_F| ≤ ‖A‖ √(32 η/m) Σ_{j ∈ G \ F} e^{-μ r(j)/2}`, `μ = m²/(m² + 2 v²)`,
`v = 2 e q n J`. -/
theorem norm_vectorFunctional_sub_le_sqrt [Countable X] {F G : Finset K} (hFG : F ⊆ G)
    {ψ : Finset K → ℓ²(X, ℂ)}
    (hψ : ∀ F', F ⊆ F' → ∃ E, IsGappedGroundState d (Φ.hamiltonianOn F') (ψ F') E m) (hm : 0 < m)
    (hΦ : Φ.IsUniform n q J) (hJm : 4 * J ≤ m) (hn : 0 < n) (hq : 0 < q) (hd : IsOnSite 𝔄 d)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ F', F ⊆ F' → ∀ j ∉ F', ‖Φ.term j (ψ F')‖ ≤ η)
    (hA : A ∈ 𝔄.region Y) {r : K → ℕ} (hr : ∀ j, j ∉ ball S Y (r j)) :
    ‖vectorFunctional (ψ G) A - vectorFunctional (ψ F) A‖ ≤ ‖A‖ * √(32 * η / m) * ∑ j ∈ G \ F,
      Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)) / 2)) := by
  set μ := m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2) with hμ
  -- one term
  have step : ∀ F', F ⊆ F' → ∀ j ∉ F',
      ‖vectorFunctional (ψ (insert j F')) A - vectorFunctional (ψ F') A‖ ≤
        ‖A‖ * √(32 * η / m) * Real.exp (-(r j * μ / 2)) := fun F' hF' j hj ↦ by
    obtain ⟨E, h1⟩ := hψ F' hF'
    obtain ⟨E', h2⟩ := hψ (insert j F') (hF'.trans (subset_insert _ _))
    have h3 := norm_vectorFunctional_insert_sub_le hj h1 h2 hm hΦ hJm hn hq hd hA (hr j)
    have h4 : Φ.hamiltonianOn (insert j F') - Φ.hamiltonianOn F' = Φ.term j := by
      rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn, sum_insert hj,
        add_sub_cancel_right]
    have h5 := h1.norm_vectorFunctional_sub_le_of_apply h2
      (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term F') hm (by
        rw [h4]
        linarith [hΦ.norm_term_le j]) A
    rw [h4] at h5
    have h6 := h5.trans (mul_le_mul_of_nonneg_left (hη F' hF' j hj) (by positivity))
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc ‖vectorFunctional (ψ (insert j F')) A - vectorFunctional (ψ F') A‖ ^ 2
        ≤ 8 * ‖A‖ * Real.exp (-(r j * μ)) * (4 / m * ‖A‖ * η) := by
          rw [sq]
          exact mul_le_mul h3 h6 (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
          rw [show ((2 : ℕ) : ℝ) * -(r j * μ / 2) = -(r j * μ) by push_cast; ring]
          ring
  -- the terms one by one
  have key : ∀ D : Finset K, Disjoint F D →
      ‖vectorFunctional (ψ (F ∪ D)) A - vectorFunctional (ψ F) A‖ ≤
        ‖A‖ * √(32 * η / m) * ∑ j ∈ D, Real.exp (-(r j * μ / 2)) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | insert j D hj ih =>
      intro hFD
      rw [disjoint_insert_right] at hFD
      have h1 := step (F ∪ D) subset_union_left j (by simp [hFD.1, hj])
      rw [union_insert, sum_insert hj, mul_add]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (vectorFunctional (ψ (F ∪ D)) A) _).trans
        (add_le_add h1 (ih hFD.2))
  have h1 := key (G \ F) disjoint_sdiff
  rwa [union_sdiff_of_subset hFG] at h1

end Net

end LGT
