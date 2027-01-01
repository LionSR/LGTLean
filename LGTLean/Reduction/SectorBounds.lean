/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FiniteTerm
import LGTLean.Reduction.SymmetricStage
import LGTLean.Reduction.VacuumTransport

/-!
# Upper and lower bounds of the energies in a sector

Let `H = d + T`, and let `F` be a subspace, for example the states with a given number of particles.

* `LGT.FluxTail.HasEnergyBound`: a lower bound of the mean energies of the normalized states in
  `F`, the counterpart of `LGT.FluxTail.HasTrialState`, and its behaviour under a unitary
  transformation that preserves `F`.
* `LGT.PatternGap.exists_equivalent_of_splitting`: the transformation of an invariant family with a
  splitting, together with its action on the domain of `H`.
* `LGT.PatternGap.IsTransform.hasTrialState`, `LGT.PatternGap.IsTransform.hasEnergyBound`: **a
  transformation of `H = ∑_b h_b + ∑_X V_X` as in `LGT.PatternGap.IsTransform`, with the error `η`
  and the size `r`, gives both bounds in terms of the values of `H₀ = ∑_b h_b` alone**: if `x` is a
  configuration with `1_x ∈ F`, there is a state in `F` with an energy of at most
  `E + (1 + r) H₀(x) + η`, and if `H₀(x) ≥ m` for all configurations `x` that occur in `F`, all
  energies in `F` are at least `E + (1 - r) m - η`.

No configuration without energy is needed.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} {d d₂ : X → ℝ}
  {T V Q U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E' : ℝ}

/-- **A lower bound of the mean energies** of the normalized states of `K` in the domain of
`d + T`. -/
def HasEnergyBound (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (e : ℝ) :
    Prop :=
  ∀ ψ ∈ K, ‖ψ‖ = 1 → ∀ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) → e ≤ (⟪ψ, φ + T ψ⟫_ℂ).re

theorem HasEnergyBound.mono {e e' : ℝ} (h : HasEnergyBound K d T e) (he : e' ≤ e) :
    HasEnergyBound K d T e' := fun ψ hψ h1 φ hφ ↦ he.trans (h ψ hψ h1 φ hφ)

/-- The bound for a Hamiltonian that agrees on `K` up to the constant `E'`. -/
theorem HasEnergyBound.congr_on {e : ℝ} (h : HasEnergyBound K d₂ V e)
    (hQ : ∀ ψ ∈ K, ∀ x, (d x : ℂ) * ψ x + T ψ x = d₂ x * ψ x + V ψ x + E' * ψ x) :
    HasEnergyBound K d T (e + E') := fun ψ hψ h1 φ hφ ↦ by
  have h2 := h ψ hψ h1 (φ + T ψ - V ψ - (E' : ℂ) • ψ) fun x ↦ by
    change φ x + T ψ x - V ψ x - E' * ψ x = _
    rw [hφ, hQ ψ hψ]; ring
  have h3 : φ + T ψ = (φ + T ψ - V ψ - (E' : ℂ) • ψ) + V ψ + (E' : ℂ) • ψ := by abel
  rw [h3, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1, Complex.add_re]
  simpa using h2

/-- The bound before a transformation that preserves `K`. -/
theorem HasEnergyBound.of_isEquivalent {e : ℝ} (h : HasEnergyBound K d Q e)
    (hU : IsEquivalent d U T Q) (hUK : ∀ ψ ∈ K, U ψ ∈ K) : HasEnergyBound K d T e :=
  fun ψ hψ h1 φ hφ ↦ by
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun χ ↦ ⟪χ, φ⟫_ℂ) (hU2 ψ)
  have h2 := h (U ψ) (hUK ψ hψ)
    (by rw [@norm_eq_sqrt_re_inner ℂ, hUin, ← @norm_eq_sqrt_re_inner ℂ, h1])
    (U (φ + T ψ) - Q (U ψ)) fun x ↦ by
      have h3 := hU.isConjugate ψ φ hφ x
      rw [← map_add] at h3
      change U (φ + T ψ) x - Q (U ψ) x = _
      rw [h3, add_sub_cancel_right]
  rwa [sub_add_cancel, hUin] at h2

end FluxTail

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {κ₀ η r E : ℝ}
  {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)}

/-- **The lower bound in a sector** from the values of `∑_b h_b` on the configurations that occur
in it. -/
theorem IsTransform.hasEnergyBound (hT : IsTransform h I J 𝒞 V κ₀ η r U E) (hr : r ≤ 1)
    (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ))) (hF𝒞 : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) {m : ℝ}
    (hm : ∀ χ ∈ F, ∀ x, χ x ≠ 0 → m ≤ ∑ b, h b x) :
    HasEnergyBound F (fun x ↦ ∑ b, h b x) (∑ X, V X) (E + (1 - r) * m - η) :=
  fun ψ hψ h1 φ hφ ↦ by
  obtain ⟨h2, h3⟩ := hT.form ψ φ hφ
  have h4 : ‖U ψ‖ = 1 := by
    have hU2 : star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hT.mem_unitary).1 ψ
    have h5 : ⟪U ψ, U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun χ ↦ ⟪χ, ψ⟫_ℂ) hU2
    rw [@norm_eq_sqrt_re_inner ℂ, h5, ← @norm_eq_sqrt_re_inner ℂ, h1]
  have h5 : m ≤ ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 := by
    calc m = ∑' x, m * ‖U ψ x‖ ^ 2 := by rw [tsum_mul_left, tsum_norm_sq, h4]; ring
      _ ≤ _ := ((summable_norm_sq _).mul_left m).tsum_le_tsum (fun x ↦ by
        by_cases hx : U ψ x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_right (hm _ (hT.map_mem F hFc hF𝒞 ψ hψ) x hx)
            (sq_nonneg _)) h2
  rw [h1, one_pow, mul_one, mul_one] at h3
  have h6 := (abs_le.1 h3).1
  nlinarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hr)]

/-- **A trial state for every configuration.** -/
theorem IsTransform.hasTrialState (hT : IsTransform h I J 𝒞 V κ₀ η r U E)
    (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, star A ∈ 𝒞 X) (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ)))
    (hF𝒞 : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) {x₀ : 𝔼 → κ} (hx₀ : ketL2 x₀ ∈ F)
    {A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : IsEquivalent (fun x ↦ ∑ b, h b x) U A A') :
    HasTrialState F (fun x ↦ ∑ b, h b x) (∑ X, V X) (E + (1 + r) * ∑ b, h b x₀ + η) := by
  classical
  obtain ⟨φ, hφ⟩ := hU.exists_star (ketL2 x₀) (((∑ b, h b x₀ : ℝ) : ℂ) • ketL2 x₀) fun x ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hx : x = x₀
    · rw [hx]
    · rw [ite_eq_right hx, mul_zero, mul_zero]
  have hU1 : U (star U (ketL2 x₀)) = ketL2 x₀ :=
    DFunLike.congr_fun (Unitary.mem_iff.1 hT.mem_unitary).2 _
  have h1 : ‖star U (ketL2 x₀)‖ = 1 := by
    have h2 : ⟪star U (ketL2 x₀), star U (ketL2 x₀)⟫_ℂ =
        ⟪(ketL2 x₀ : ConfigL2 𝔼 κ), ketL2 x₀⟫_ℂ := by
      rw [show ⟪star U (ketL2 x₀), star U (ketL2 x₀)⟫_ℂ = ⟪ketL2 x₀, U (star U (ketL2 x₀))⟫_ℂ from
        ContinuousLinearMap.adjoint_inner_left U _ _, hU1]
    rw [@norm_eq_sqrt_re_inner ℂ, h2, ← @norm_eq_sqrt_re_inner ℂ, norm_ketL2_eq_one]
  refine ⟨_, star_apply_mem_of_forall h𝒞 hT.map_mem hFc hF𝒞 _ hx₀, h1, φ, hφ, ?_⟩
  obtain ⟨-, h3⟩ := hT.form _ φ hφ
  have h4 : ∑' x, (∑ b, h b x) * ‖U (star U (ketL2 x₀)) x‖ ^ 2 = ∑ b, h b x₀ := by
    rw [hU1, tsum_eq_single x₀ fun x hx ↦ by rw [ketL2_apply, ite_eq_right hx]; simp,
      ketL2_apply]
    simp
  rw [h4, h1, one_pow, mul_one, mul_one] at h3
  linarith [(abs_le.1 h3).2]

/-- **The transformation from a splitting, with the domains.** This is
`LGT.PatternGap.exists_transform_of_splitting` together with the statement that `U` transforms the
Hamiltonian on its domain, `LGT.PatternGap.IsEquivalent`. -/
theorem exists_equivalent_of_splitting {κ₀ : ℝ} (hκ : 0 < κ₀) {Cs : ℝ} (hCs : 1 ≤ Cs) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B} {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {V : OpFamily 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 0 → IsEnergySymmetry h I π σ W →
      HasSplitting h I J 𝒞 n₀ Cs κ₀ (fun T ↦ conjFamily π W T = T) →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) → conjFamily π W V = V →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        IsTransform h I J 𝒞 V κ₀ (3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) (C * a)
          U E  ∧
          ∃ A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
            IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) A' := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_of_rule hκ hCs
  refine ⟨min a₀ 1, C, lt_min ha₀ one_pos, hC,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC).trans hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 π σ W V v a hJ hn₀ hh hI h𝒞 hW hsp hV hVs hVi hw ha0 ha
  classical
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  obtain ⟨e, R, N, n, hVe, hRn, hNi, hNb, hNs, hNP, hNw⟩ := hsp hV hVs hVi hκ.le le_rfl hw
  have hstage : IsStage h I J 𝒞 (κ₀ - m / 4) (Cs * (16 / m * a)) a N
      (fun X ↦ creatorPart h I X (V X)) n v :=
    { bounded := hNb
      isSelfAdjoint := hNs
      mul_pattern := hNP
      weight := by
        have h1 := hNw.one_add_card_mul (δ := m / 4) hNb.nonneg (by positivity) (by linarith)
          (by positivity)
        refine fun e' ↦ (h1 e').trans ?_
        have h2 : 2 / (m / 4) * (Cs * a) = 8 * (Cs * a / m) := by field_simp; ring
        have h3 : Cs * (16 / m * a) = 16 * (Cs * a / m) := by ring
        have h4 : 0 ≤ Cs * a / m := by positivity
        rw [h2, h3]
        linarith
      creator_mem := fun X ↦ h𝒞.creatorPart_mem (hV.mem X)
      creator_mul := fun X ↦ creatorPart_mul_patternCut
      mul_creator := fun X ↦ patternCut_mul_creatorPart
      creator_nonneg := hV.nonneg
      creator_column := fun X ↦ hasColumn_creatorPart hJ.le (hV.column X)
      creator_weight := hw.mono hV.nonneg (by linarith) le_rfl }
  have hexp : Real.exp (-(κ₀ * n₀)) * a ≤ Real.exp (-(κ₀ / 2 * n₀)) := by
    calc Real.exp (-(κ₀ * n₀)) * a ≤ Real.exp (-(κ₀ * n₀)) * 1 :=
          mul_le_mul_of_nonneg_left (ha.trans (min_le_right _ _)) (Real.exp_pos _).le
      _ ≤ Real.exp (-(κ₀ / 2 * n₀)) := by
        rw [mul_one]
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith)
          (Nat.cast_nonneg _)))
  obtain ⟨U, E, hU, hF, hlow, hform, hQ, hN, _, _, _, hEq, -⟩ := H (V := V) hJ hn₀ hh hI
    (hsp.hasStepRule hW h𝒞 hJ hh hI hCs)
    (isSelfAdjoint_sum _ fun X _ ↦ hVs X) ha0 (ha.trans (min_le_left _ _))
    ⟨e, R, N, _, n, v, hVe, hRn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
      (Nat.cast_nonneg _)) hJ.le), hstage, hNi, hW.conj_creatorPart hVi⟩
  exact ⟨U, E, ⟨hU, hF, hlow, hform, hQ, hN⟩, _, hEq⟩

end PatternGap

end LGT

end
