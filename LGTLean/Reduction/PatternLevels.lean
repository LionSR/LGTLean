/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyLevels
import LGTLean.Reduction.SinglePattern

/-!
# All energy levels above one pattern

Let `H = ∑_b h_b + ∑_X V_X` be as in `LGT.PatternGap.exists_gap_observable`, where the energies
`h_b` vanish together in one configuration `p` only and the local operators `V_X` have the size `a`
relative to the energy. Then **every** level of `H` above the ground state is that of `H₀ = ∑_b h_b`
up to a relative error `C a`,

`|E_k(H) - E_0(H) - e_k| ≤ C a e_k`, `k = 0, 1, 2, …`,

on every closed subspace that contains `1_p` and is preserved by the local operators
(`LGT.PatternGap.exists_levels`). The constant depends on the decay rate of the interaction only:
not on the number of sites, on `k`, on the energies, or on the number of the states of a site. The
gap, `k = 1`, is `LGT.PatternGap.exists_isGappedGroundStateOn_of_pattern`.

*Proof.* The unitary operator `U` of `LGT.PatternGap.exists_transform_two_sided` gives a bound of
the quadratic form of `U H U* - E - H₀` by `C a H₀ + η` with `η` exponentially small in the
number `n₀` of sites below which a local operator is a number on the patterns. With one pattern
`n₀` is arbitrary. `U` depends on `n₀`, but the levels do not (`LGT.FluxTail.abs_level_sub_le`).

For energies of single sites and bounded terms of finite range, the relative bound for the spectrum
as a set, uniformly in the volume, is Theorem 1 of D. A. Yarotsky, arXiv:math-ph/0411042v1; it is
not used here.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- **The weight of the terms with sets of at most `k` sites**, at most `d` of which contain a given
site. -/
theorem hasWeight_termFamily {𝔼 ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype ι]
    {s : ι → Finset 𝔼} {k d : ℕ} (hk : ∀ i, (s i).card ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun i ↦ e ∈ s i).card ≤ d) {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    HasWeight c (fun X ↦ ∑ i with s i = X, v) (d * Real.exp (c * k) * v) := fun e ↦ by
  calc ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ i with s i = X, v
      = ∑ X, ∑ i with s i = X, if e ∈ s i then Real.exp (c * (s i).card) * v else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        split_ifs with hX
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.1 hi).2, ite_eq_left hX]
        · refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
          rw [(Finset.mem_filter.1 hi).2, ite_eq_right hX]
    _ = ∑ i with e ∈ s i, Real.exp (c * (s i).card) * v := by
        rw [Finset.sum_fiberwise Finset.univ s, Finset.sum_filter]
    _ ≤ ∑ i with e ∈ s i, Real.exp (c * k) * v := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hk i) hc)) hv
    _ ≤ d * (Real.exp (c * k) * v) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd e) (by positivity)
    _ = _ := by ring

/-- **All energy levels above one pattern.** The hypotheses on `h`, `𝒞`, `V` are those of
`LGT.PatternGap.exists_gap_observable`, for all sizes `n₀`. Let the energies vanish in the
configuration `p`, and let `F` be a closed subspace that contains `1_p` and is preserved by the
local operators. Then the levels of `H = ∑_b h_b + ∑_X V_X` on `F` satisfy
`|E_k - E_0 - e_k| ≤ C a e_k`, `e_k` the levels of `∑_b h_b` on `F`, for every `k` such that `F` has
`k + 1` independent vectors in the domain. -/
theorem exists_levels {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      (∀ n₀, IsPatternSpace h I 𝒞 n₀) → IsBoundedFamily h I J 𝒞 V v →
      (∀ X, IsSelfAdjoint (V X)) → HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)}, (∀ b, h b p = 0) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → ketL2 p ∈ F → (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      ∀ k : ℕ, (levelBounds F (fun x ↦ ∑ b, h b x) 0 k).Nonempty →
        |level F (fun x ↦ ∑ b, h b x) (∑ X, V X) k - level F (fun x ↦ ∑ b, h b x) (∑ X, V X) 0 -
          level F (fun x ↦ ∑ b, h b x) 0 k| ≤ C * a * level F (fun x ↦ ∑ b, h b x) 0 k := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_two_sided hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J 𝒞 V v a hJ hh hI h𝒞 hV hVs hw ha0 ha p F hp hFc hpF hF𝒞 k hk
  have hs : C * a < 1 := ((mul_le_mul_of_nonneg_left ha hC).trans hCa).trans_lt (by norm_num)
  have hpos : ∀ x, 0 ≤ ∑ b, h b x := fun x ↦ Finset.sum_nonneg fun b _ ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have hne : (ketL2 p : ConfigL2 𝔼 κ) ≠ 0 := fun h0 ↦ by
    have h2 := LocalCutoff.norm_ketL2_eq_one p
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  refine abs_level_sub_le hpos (mul_nonneg hC ha0) hs (fun η hη ↦ ?_) hpF hne (fun x ↦ ?_) hk
  · obtain ⟨n₀, hn₀, hηn⟩ : ∃ n₀ : ℕ, 0 < n₀ ∧
        3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ≤ η := by
      have h1 : Tendsto (fun n₀ : ℕ ↦ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)))
          atTop (𝓝 (3 * J * Fintype.card 𝔼 * 0)) := by
        refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
        exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
      rw [mul_zero] at h1
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually_le_const hη)
      exact ⟨n₁ + 1, Nat.succ_pos _, hn₁ _ (Nat.le_succ _)⟩
    obtain ⟨U, E, hU, hUF, -, hform, -, -, A', hA⟩ :=
      H hJ hn₀ hh hI (h𝒞 n₀) hV hVs hw ha0 ha
    refine ⟨U, E, hU, hUF F hFc hF𝒞, star_apply_mem_of_forall (h𝒞 n₀).star_mem hUF hFc hF𝒞,
      hA.exists_star, fun ψ φ hφ ↦ ⟨U φ + U ((∑ X, V X) ψ) - A' (U ψ), fun x ↦ ?_⟩,
      fun ψ φ hφ ↦ (hform ψ φ hφ).2.trans ?_⟩
    · have h1 := hA.isConjugate ψ φ hφ x
      rw [lp.coeFn_sub, Pi.sub_apply, h1]
      ring
    · gcongr
  · by_cases hx : x = p
    · rw [hx, Finset.sum_eq_zero fun b _ ↦ hp b, Complex.ofReal_zero, zero_mul]
    · rw [ketL2_apply, ite_eq_right hx, mul_zero]

end PatternGap

end LGT

end
