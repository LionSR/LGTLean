/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GappedReferenceState
import LGTLean.Reduction.MetastableDynamics

/-!
# A gapped reference state is metastable

Let `Ω` be a reference vector with a gap `g` for the changes on small sets
(`LGT.IsGappedReference`), and let `H = d + ∑_k h_k` with self-adjoint local terms of norm at most
`J` on at most `q` sites each, at most `n` of them at a site.

`LGT.IsGappedReference.exists_metastable`: **if `J₁ = n e^q J` is at most `g / 2400`, there is a
unit vector `Φ`, close to `Ω` for local observables, in which the mean of a local observable changes
in the time `s` by at most `J₁ s e^{-min(m, g / J₁) / 4800}`, up to a factor that is polynomial in
`s`**. All sets with fewer than `m` sites are small. No constant depends on the number of the sites.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody ManyBody.Potential Finset LGT.FluxTail LGT.UniformTrotter LGT.PatternGap
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

section Terms

variable {V K A : Type*} [DecidableEq V] [Fintype V] [Fintype K] [NormedRing A] [NormedAlgebra ℂ A]
  {𝔄 : LocalNet ℂ V A} {S : K → Finset V}

/-- **The potential of an interaction**: the sum of the terms with the support `Z`. -/
def termPotential (Ψ : 𝔄.Interaction S) (Z : Finset V) : A := ∑ k with S k = Z, Ψ.term k

omit [Fintype V] in
theorem isLocal_termPotential (Ψ : 𝔄.Interaction S) : IsLocal 𝔄 (termPotential Ψ) := fun Z ↦
  sum_mem fun k hk ↦ by
    have h1 := Ψ.mem k
    rwa [(mem_filter.1 hk).2] at h1

theorem total_termPotential (Ψ : 𝔄.Interaction S) :
    ∑ Z, termPotential Ψ Z = ∑ k, Ψ.term k :=
  sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _

omit [Fintype V] in
/-- The strength of the potential at a site. -/
theorem normLE_termPotential (Ψ : 𝔄.Interaction S) {n q : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (hnorm : ∀ k, ‖Ψ.term k‖ ≤ J) (hq : ∀ k, (S k).card ≤ q)
    (hn : ∀ v, (univ.filter fun k ↦ v ∈ S k).card ≤ n) :
    NormLE 1 (termPotential Ψ) (n * Real.exp q * J) := fun x Λ ↦ by
  have h1 : ∀ Z ∈ Λ.powerset.filter (x ∈ ·), (1 : Finset V → ℝ) Z *
      (Real.exp (1 * #Z) * ‖termPotential Ψ Z‖) ≤ ∑ k with S k = Z, Real.exp q * J := fun Z _ ↦ by
    rw [Pi.one_apply, one_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ mul_le_mul (Real.exp_le_exp.2 ?_) (hnorm k) (norm_nonneg _)
      (Real.exp_pos _).le
    rw [← (mem_filter.1 hk).2]
    exact_mod_cast hq k
  refine (sum_le_sum h1).trans ?_
  have h2 : ∑ Z ∈ Λ.powerset.filter (x ∈ ·), ∑ k with S k = Z, Real.exp q * J ≤
      ∑ k with x ∈ S k, Real.exp q * J := by
    refine le_trans (le_of_eq (sum_congr rfl fun Z hZ ↦ sum_congr ?_ fun _ _ ↦ rfl))
      (sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := univ.filter fun k ↦ x ∈ S k) (g := S)
        (t := Λ.powerset.filter (x ∈ ·)) fun Z _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    ext k
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ (mem_filter.1 hZ).2, h⟩, fun h ↦ h.2⟩
  refine h2.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn x) (by positivity)

end Terms

variable {X V K : Type*} [DecidableEq V] [Finite V] [Fintype K] [DecidableEq K]
  {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {d : X → ℝ} {Sm : Finset V → Prop} {g : ℝ}
  {e : Finset V → X → ℝ} {E : Finset V → ℝ} {P : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E₀ : ℝ}
  {Ω : ℓ²(X, ℂ)} {S : K → Finset V}

/-- **A gapped reference state is metastable.** Let `H = d + ∑_k h_k` with a uniform interaction
`h` in the net, and let `J₁ = n e^q J ≤ g / 2400`. Let all sets with fewer than `m` sites be small,
and `ε = e^{-min(m, g / J₁) / 4800}`. There is a unit vector `Φ` such that

* `Φ` lies in every closed subspace that contains `Ω` and that the local algebras preserve;
* `|⟨Φ, B Φ⟩ - ⟨Ω, B Ω⟩| ≤ 16 (J₁ / g) |Y| ‖B‖` for every `B` in the algebra of `Y`;
* the mean of `B` in the evolved state changes up to the time `s` by at most
  `54 J₁ ε s b (w s + 2)^p (1 + 4 |Y| n shellSum p) ‖B‖`, if the balls of the interaction around `Y`
  have at most `b (R + 1)^p` sites; `w` is the speed `LGT.FluxTail.filterSpeed n q J`. -/
theorem IsGappedReference.exists_metastable (hR : IsGappedReference 𝔄 d Sm g e E P E₀ Ω)
    {Ψ : 𝔄.Interaction S} {n q : ℕ} {J : ℝ} (hU : Ψ.IsUniform n q J) (hn : 0 < n) (hJ : 0 < J)
    (hJg : 2400 * (n * Real.exp q * J) ≤ g) (hd : IsOnSite 𝔄 d)
    {Cn : Finset V → Prop} (hSC : ∀ k, Cn (S k))
    (hCn : ∀ Z₁ Z₂, Cn Z₁ → Cn Z₂ → ¬Disjoint Z₁ Z₂ → Cn (Z₁ ∪ Z₂)) {m : ℕ}
    (hm : ∀ Z : Finset V, #Z < m → Cn Z → Sm Z) :
    ∃ Φ : ℓ²(X, ℂ), ‖Φ‖ = 1 ∧ (∃ φ : ℓ²(X, ℂ), ∀ x, φ x = d x * Φ x) ∧
      (∀ W : Submodule ℂ ℓ²(X, ℂ), IsClosed (W : Set ℓ²(X, ℂ)) →
        (∀ Z, ∀ T ∈ 𝔄.region Z, ∀ ψ ∈ W, T ψ ∈ W) → Ω ∈ W → Φ ∈ W) ∧
      (∀ (Y : Finset V), ∀ B ∈ 𝔄.region Y,
        ‖⟪Φ, B Φ⟫_ℂ - ⟪Ω, B Ω⟫_ℂ‖ ≤ 16 * (n * Real.exp q * J / g) * #Y * ‖B‖) ∧
      ∀ (Y : Finset V), ∀ B ∈ 𝔄.region Y, ∀ (b : ℝ) (p : ℕ), 0 ≤ b →
        (∀ R : ℕ, ((Y ∪ (ball S Y R).biUnion S).card : ℝ) ≤ b * ((R : ℝ) + 1) ^ p) →
        ∀ s : ℝ, 0 ≤ s →
        ‖⟪Φ, localDynamics d hU.isSelfAdjoint_term univ s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
          54 * (n * Real.exp q * J) *
            Real.exp (-(1 / 4800 * min (m : ℝ) (g / (n * Real.exp q * J)))) *
            (b * (filterSpeed n q J * s + 2) ^ p * (1 + 4 * (#Y * n) * shellSum p)) * s * ‖B‖ := by
  classical
  have := Fintype.ofFinite V
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set J₁ : ℝ := n * Real.exp q * J with hJ₁
  have hJ₁0 : 0 < J₁ := by positivity
  have hHs : star (termPotential Ψ) = termPotential Ψ := funext fun Z ↦ by
    change star (∑ k with S k = Z, Ψ.term k) = _
    rw [star_sum]
    exact sum_congr rfl fun k _ ↦ hU.isSelfAdjoint_term k
  obtain ⟨U, D, E', hUu, hD, hW, hE, hcomm, hclose⟩ := hR.exists_state
    (isLocal_termPotential Ψ) hHs one_pos hJ₁0 (by rwa [one_mul])
    (normLE_termPotential Ψ hJ.le hU.norm_term_le hU.card_le fun v ↦ by
      have h1 := hU.ncard_le v
      rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h1) (Cn := Cn)
    (fun Z hZ ↦ sum_eq_zero fun k hk ↦ (hZ ((mem_filter.1 hk).2 ▸ hSC k)).elim) hCn hm
  have hUs : star U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := Unitary.star_mem hUu
  have hΦ : ‖star U Ω‖ = 1 := by
    have h1 : ⟪star U Ω, star U Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint]
      congr 1
      exact DFunLike.congr_fun (Unitary.mem_iff.1 hUu).2 Ω
    have h2 : ‖star U Ω‖ ^ 2 = 1 ^ 2 := by
      rw [← hR.norm_state, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2
  refine ⟨star U Ω, hΦ, ⟨(E' : ℂ) • star U Ω + D (star U Ω) -
    (∑ Z, termPotential Ψ Z) (star U Ω), fun x ↦ ?_⟩,
    fun W hWc hWT hΩ ↦ hW W hWc hWT Ω hΩ, fun Y B hB ↦ ?_, fun Y B hB b p hb hball s hs ↦ ?_⟩
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    exact sub_eq_of_eq_add (hE x).symm
  · have h1 : ⟪star U Ω, B (star U Ω)⟫_ℂ - ⟪Ω, B Ω⟫_ℂ = ⟪Ω, (U * B * star U - B) Ω⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← inner_sub_right]
      rfl
    rw [h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hR.norm_state, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hR.norm_state, mul_one]
    exact hclose Y B hB
  · have h1 := norm_inner_localDynamics_sub_le (𝒞 := fun Z ↦ (𝔄.region Z : Set _)) (W := 0)
      (E := E') hU hd
      (fun Y Z hYZ T hT B hB ↦ 𝔄.commute_of_disjoint (by
        rw [disjoint_iff_inter_eq_empty]
        exact not_nonempty_iff_eq_empty.1 hYZ) hT hB)
      (γ := 54 * J₁ * Real.exp (-(1 / 4800 * min (m : ℝ) (g / J₁)))) (by positivity)
      (fun Z B hB ↦ hcomm Z B hB) hD hB hb hball hΦ
      (fun x ↦ by rw [← total_termPotential, add_zero]; exact hE x) hs
    rw [norm_zero, mul_zero, add_zero] at h1
    exact h1

end LGT

end
