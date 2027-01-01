/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FilteredOrderParameter
import LGTLean.Reduction.NormLocal

/-!
# The evolution of local observables in a state that is almost an eigenvector locally

Let `H = d + ∑_k h_k` with an on-site function `d` of any size and bounded local terms `h_k`, and
let `H Φ = E Φ + (D + W) Φ`, where `D` is a self-adjoint sum of small quasi-local operators over the
whole volume and `W` has a small norm. The vector `D Φ` need not be small: its norm grows with the
volume. Nevertheless the mean of a local observable changes slowly.

* `LGT.norm_inner_heisenberg_sub_le`: the change of `⟨A⟩` up to the time `t` is at most `t` times a
  bound of `‖[D, A(s)]‖ + 2 ‖W‖ ‖A‖`, `0 ≤ s ≤ t`, where `A(s)` is the evolved observable;
* `LGT.PatternGap.norm_commutator_localDynamics_le`: if `‖[D, B]‖ ≤ γ |Z| ‖B‖` for all operators `B`
  localized in a set `Z` of sites, and if the balls of the lattice grow like the power `p` of the
  radius, then `‖[D, A(s)]‖` is at most `γ ‖A‖` times a polynomial of degree `p` in `|s|`;
* `LGT.PatternGap.norm_inner_localDynamics_sub_le`: **the mean of a local observable changes by at
  most a constant times `(γ t (1 + w t)^p + η t) ‖A‖`, uniformly in the volume.**

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody LGT.FluxTail LGT.UniformTrotter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

section Duhamel

variable {X : Type*} {d : X → ℝ} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hV : IsSelfAdjoint V)

/-- **The mean of an observable in an approximate eigenvector.** -/
theorem norm_inner_heisenberg_sub_le {Φ : ℓ²(X, ℂ)} (hΦ : ‖Φ‖ = 1) {E : ℝ}
    {D W A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hD : IsSelfAdjoint D)
    (hE : ∀ x, d x * Φ x + V Φ x = E * Φ x + (D + W) Φ x) {t c : ℝ} (ht : 0 ≤ t)
    (hc : ∀ s ∈ Set.Icc 0 t, ‖D * heisenberg d hV s A - heisenberg d hV s A * D‖ ≤ c) :
    ‖⟪Φ, heisenberg d hV t A Φ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤ (c + 2 * ‖W‖ * ‖A‖) * t := by
  set ξ : ℓ²(X, ℂ) := (E : ℂ) • Φ + (D + W) Φ with hξ
  have hψ := fun s ↦ hasDerivAt_propagator hV (ψ := Φ) (h := ξ) (fun x ↦ (hE x).symm) s
  let f : ℝ → ℂ := fun s ↦ ⟪Φ, heisenberg d hV s A Φ⟫_ℂ
  let f' : ℝ → ℂ := fun s ↦ Complex.I * (⟪ξ, heisenberg d hV s A Φ⟫_ℂ -
    ⟪Φ, heisenberg d hV s A ξ⟫_ℂ)
  have hf : ∀ s, HasDerivAt f (f' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun s ↦ A (propagator d hV s Φ)) (A (-Complex.I • propagator d hV s ξ))
        s := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hψ s)
    have h2 := (hψ s).inner ℂ h1
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    · change _ = Complex.I * (⟪ξ, heisenberg d hV s A Φ⟫_ℂ - ⟪Φ, heisenberg d hV s A ξ⟫_ℂ)
      rw [inner_heisenberg, inner_heisenberg, map_smul, inner_smul_right, inner_smul_left]
      simp only [map_neg, Complex.conj_I]
      ring
    · exact inner_heisenberg d hV s A Φ Φ
  have hf' : ∀ s ∈ Set.Ico 0 t, ‖f' s‖ ≤ c + 2 * ‖W‖ * ‖A‖ := fun s hs ↦ by
    set B := heisenberg d hV s A with hB
    have hBn : ‖B‖ = ‖A‖ := norm_heisenberg d hV s A
    have hDin : ⟪D Φ, B Φ⟫_ℂ = ⟪Φ, D (B Φ)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hD.star_eq]
    have h1 : ⟪ξ, B Φ⟫_ℂ - ⟪Φ, B ξ⟫_ℂ =
        ⟪Φ, (D * B - B * D) Φ⟫_ℂ + (⟪W Φ, B Φ⟫_ℂ - ⟪Φ, B (W Φ)⟫_ℂ) := by
      change _ = ⟪Φ, D (B Φ) - B (D Φ)⟫_ℂ + _
      rw [hξ]
      change ⟪(E : ℂ) • Φ + (D Φ + W Φ), B Φ⟫_ℂ - ⟪Φ, B ((E : ℂ) • Φ + (D Φ + W Φ))⟫_ℂ = _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_add,
        map_smul, Complex.conj_ofReal, inner_sub_right, hDin]
      ring
    have hb : ∀ T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), ‖T Φ‖ ≤ ‖T‖ := fun T ↦ by
      simpa [hΦ] using T.le_opNorm Φ
    have h2 : ‖⟪Φ, (D * B - B * D) Φ⟫_ℂ‖ ≤ c := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hΦ, one_mul]
      exact (hb _).trans (hc s ⟨hs.1, hs.2.le⟩)
    have h3 : ‖⟪W Φ, B Φ⟫_ℂ‖ ≤ ‖W‖ * ‖A‖ := (norm_inner_le_norm _ _).trans
      (mul_le_mul (hb W) ((hb B).trans hBn.le) (norm_nonneg _) (norm_nonneg _))
    have h4 : ‖⟪Φ, B (W Φ)⟫_ℂ‖ ≤ ‖W‖ * ‖A‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hΦ, one_mul]
      refine (B.le_opNorm _).trans ?_
      rw [hBn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb W) (norm_nonneg _)
    change ‖Complex.I * (⟪ξ, B Φ⟫_ℂ - ⟪Φ, B ξ⟫_ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_I, one_mul, h1]
    refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_sub_le _ _).trans
      (add_le_add h3 h4))).trans (le_of_eq (by ring)))
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ ↦ (hf s).hasDerivWithinAt) hf' t ⟨ht, le_rfl⟩
  have h2 : f 0 = ⟪Φ, A Φ⟫_ℂ := by
    change ⟪Φ, heisenberg d hV 0 A Φ⟫_ℂ = _
    rw [heisenberg_zero]
  rwa [h2, sub_zero] at h1

end Duhamel

namespace PatternGap

/-- The sum `∑_k (k + 2)^p e^{-k}`. -/
def shellSum (p : ℕ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ p * Real.exp (-k)

theorem summable_shell (p : ℕ) : Summable fun k : ℕ ↦ ((k : ℝ) + 2) ^ p * Real.exp (-k) := by
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul p one_pos
  have h2 := ((summable_nat_add_iff 2).2 h1).mul_left (Real.exp 2)
  refine h2.congr fun k ↦ ?_
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem shellSum_nonneg (p : ℕ) : 0 ≤ shellSum p := tsum_nonneg fun _ ↦ by positivity

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} [Fintype K] [DecidableEq K]
  [DecidableEq V] {S : K → Finset V} {Ψ : 𝔄.Interaction S} {d : X → ℝ} {Y : Finset V}
  {𝒞 : Finset V → Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {A D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The commutator with an evolved observable.** The operator `D` satisfies `‖[D, B]‖ ≤ γ |Z| ‖B‖`
for the operators `B` that commute with all operators of the sets that do not meet `Z`. -/
theorem norm_commutator_localDynamics_le {n q : ℕ} {J : ℝ} (hU : Ψ.IsUniform n q J)
    (hd : IsOnSite 𝔄 d)
    (h𝒞 : ∀ X Z, ¬(X ∩ Z).Nonempty → ∀ T ∈ 𝒞 X, ∀ B ∈ 𝔄.region Z, Commute T B) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hD : ∀ Z B, (∀ X, ¬(X ∩ Z).Nonempty → ∀ T ∈ 𝒞 X, Commute T B) →
      ‖D * B - B * D‖ ≤ γ * Z.card * ‖B‖) (hA : A ∈ 𝔄.region Y) {b : ℝ} (hb : 0 ≤ b) {p : ℕ}
    (hball : ∀ R : ℕ, ((Y ∪ (ball S Y R).biUnion S).card : ℝ) ≤ b * ((R : ℝ) + 1) ^ p) (s : ℝ) :
    ‖D * localDynamics d hU.isSelfAdjoint_term Finset.univ s A -
        localDynamics d hU.isSelfAdjoint_term Finset.univ s A * D‖ ≤
      γ * ‖A‖ * (b * (filterSpeed n q J * |s| + 2) ^ p *
        (1 + 4 * (Y.card * n) * shellSum p)) := by
  set w := filterSpeed n q J with hw
  have hw0 : 0 < w := filterSpeed_pos hU.bound_nonneg n q
  set R₀ : ℕ := ⌈w * |s|⌉₊ with hR₀
  have hR₀1 : w * |s| ≤ R₀ := Nat.le_ceil _
  have hR₀2 : (R₀ : ℝ) + 1 ≤ w * |s| + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ w * |s| by positivity)
    linarith
  set g : ℝ := Y.card * n with hg
  have hg0 : 0 ≤ g := by positivity
  let Af := localDynamics d hU.isSelfAdjoint_term Finset.univ s A
  let Ar : ℕ → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := fun k ↦
    localDynamics d hU.isSelfAdjoint_term (ball S Y (R₀ + k)) s A
  let Z : ℕ → Finset V := fun k ↦ Y ∪ (ball S Y (R₀ + k)).biUnion S
  have hloc : ∀ k X, ¬(X ∩ Z k).Nonempty → ∀ T ∈ 𝒞 X, Commute T (Ar k) := fun k X hX T hT ↦ by
    have hsub : ∀ Z' ⊆ Z k, ¬(X ∩ Z').Nonempty := fun Z' hZ' h0 ↦
      hX (h0.mono (Finset.inter_subset_inter_left hZ'))
    exact commute_localDynamics hU.isSelfAdjoint_term hd
      (fun j hj B hB ↦ h𝒞 X (S j) (hsub _ ((Finset.subset_biUnion_of_mem S hj).trans
        Finset.subset_union_right)) T hT B hB)
      (fun B hB ↦ h𝒞 X Y (hsub _ Finset.subset_union_left) T hT B hB) hA s
  have hZ : ∀ k, Z k ⊆ Z (k + 1) := fun k ↦ Finset.union_subset_union_right
    (Finset.biUnion_subset_biUnion_of_subset_left S fun j hj ↦ by
      obtain ⟨r, hr, hj⟩ := mem_ball.1 hj
      exact mem_ball.2 ⟨r, by omega, hj⟩)
  -- the distance to the full evolution
  have hdist : ∀ k, ‖Af - Ar k‖ ≤ ‖A‖ * (2 * g * Real.exp (-k)) := fun k ↦ by
    refine (norm_localDynamics_sub_ball_le_min hU hd hA (Finset.subset_univ _) s).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    push_cast
    linarith
  -- the shells
  have hstep : ∀ k, ‖D * (Ar (k + 1) - Ar k) - (Ar (k + 1) - Ar k) * D‖ ≤
      γ * ‖A‖ * (b * ((R₀ : ℝ) + 1) ^ p) * (4 * g) * (((k : ℝ) + 2) ^ p * Real.exp (-k)) := by
    intro k
    have h1 : ‖Ar (k + 1) - Ar k‖ ≤ ‖A‖ * (4 * g * Real.exp (-k)) := by
      have h2 : Ar (k + 1) - Ar k = (Af - Ar k) - (Af - Ar (k + 1)) := by abel
      have h3 : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-k) :=
        Real.exp_le_exp.2 (by push_cast; linarith)
      rw [h2]
      refine (norm_sub_le _ _).trans ((add_le_add (hdist k) ((hdist (k + 1)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
          (norm_nonneg _)))).trans (le_of_eq (by ring)))
    have h4 := hD (Z (k + 1)) (Ar (k + 1) - Ar k) fun X hX T hT ↦
      (hloc (k + 1) X hX T hT).sub_right (hloc k X (fun h0 ↦ hX (h0.mono
        (Finset.inter_subset_inter_left (hZ k)))) T hT)
    have h5 : ((Z (k + 1)).card : ℝ) ≤ b * (((R₀ : ℝ) + 1) ^ p * ((k : ℝ) + 2) ^ p) := by
      refine (hball (R₀ + (k + 1))).trans (mul_le_mul_of_nonneg_left ?_ hb)
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg R₀ : (0 : ℝ) ≤ R₀) (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
        (Nat.cast_nonneg R₀ : (0 : ℝ) ≤ R₀)]
    refine h4.trans ?_
    calc γ * (Z (k + 1)).card * ‖Ar (k + 1) - Ar k‖
        ≤ γ * (b * (((R₀ : ℝ) + 1) ^ p * ((k : ℝ) + 2) ^ p)) *
            (‖A‖ * (4 * g * Real.exp (-k))) := by gcongr
      _ = _ := by ring
  have hfirst : ‖D * Ar 0 - Ar 0 * D‖ ≤ γ * ‖A‖ * (b * ((R₀ : ℝ) + 1) ^ p) := by
    refine (hD (Z 0) _ (hloc 0)).trans ?_
    have h1 : ‖Ar 0‖ = ‖A‖ := norm_localDynamics _ _ _ _
    rw [h1]
    calc γ * (Z 0).card * ‖A‖ ≤ γ * (b * ((R₀ : ℝ) + 1) ^ p) * ‖A‖ := by
          have := hball (R₀ + 0)
          rw [Nat.add_zero] at this
          gcongr
          exact this
      _ = _ := by ring
  set c₁ := γ * ‖A‖ * (b * ((R₀ : ℝ) + 1) ^ p) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  -- finitely many shells
  have hM : ∀ M : ℕ, ‖D * Ar M - Ar M * D‖ ≤ c₁ * (1 + 4 * g * shellSum p) := fun M ↦ by
    have h1 : Ar M = Ar 0 + ∑ k ∈ Finset.range M, (Ar (k + 1) - Ar k) := by
      rw [Finset.sum_range_sub]; abel
    have h2 : D * Ar M - Ar M * D = (D * Ar 0 - Ar 0 * D) +
        ∑ k ∈ Finset.range M, (D * (Ar (k + 1) - Ar k) - (Ar (k + 1) - Ar k) * D) := by
      have h3 : ∑ k ∈ Finset.range M, (D * (Ar (k + 1) - Ar k) - (Ar (k + 1) - Ar k) * D) =
          D * (∑ k ∈ Finset.range M, (Ar (k + 1) - Ar k)) -
            (∑ k ∈ Finset.range M, (Ar (k + 1) - Ar k)) * D := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [h1, h3]
      noncomm_ring
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add hfirst ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ hstep k))).trans ?_)
    rw [← Finset.mul_sum]
    have h3 := (summable_shell p).sum_le_tsum (Finset.range M) fun k _ ↦ by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c₁ * (4 * g))
    refine (add_le_add le_rfl h4).trans (le_of_eq ?_)
    rw [shellSum]; ring
  have hlim : Tendsto (fun M : ℕ ↦ 2 * ‖D‖ * (‖A‖ * (2 * g * Real.exp (-M))) +
      c₁ * (1 + 4 * g * shellSum p)) atTop
      (𝓝 (2 * ‖D‖ * (‖A‖ * (2 * g * 0)) + c₁ * (1 + 4 * g * shellSum p))) := by
    have h1 : Tendsto (fun M : ℕ ↦ Real.exp (-(M : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact (((h1.const_mul _).const_mul _).const_mul _).add_const _
  have hall : ‖D * Af - Af * D‖ ≤ c₁ * (1 + 4 * g * shellSum p) := by
    have h1 := ge_of_tendsto' hlim fun M ↦ (show ‖D * Af - Af * D‖ ≤ _ from by
      have h2 : D * Af - Af * D = (D * (Af - Ar M) - (Af - Ar M) * D) +
          (D * Ar M - Ar M * D) := by noncomm_ring
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hM M))
      calc _ ≤ ‖D‖ * ‖Af - Ar M‖ + ‖Af - Ar M‖ * ‖D‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = 2 * ‖D‖ * ‖Af - Ar M‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdist M) (by positivity))
    simpa using h1
  refine hall.trans ?_
  have h1 : c₁ ≤ γ * ‖A‖ * (b * (w * |s| + 2) ^ p) := by
    rw [hc₁]; gcongr
  have h2 : 0 ≤ 1 + 4 * g * shellSum p := by
    have := shellSum_nonneg p
    positivity
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (le_of_eq (by ring))

/-- **A local observable changes slowly in a state that is almost an eigenvector locally.** Let
`H = d + ∑_k h_k` and `H Φ = E Φ + (D + W) Φ` for a unit vector `Φ`, with a self-adjoint `D` as in
`LGT.PatternGap.norm_commutator_localDynamics_le`. Then the mean of an observable `A` on `Y` changes
up to the time `t` by at most
`(γ b (w t + 2)^p (1 + 4 |Y| n shellSum p) + 2 ‖W‖) t ‖A‖`, where `w` is the speed `filterSpeed`. No
term of the bound refers to the number of the sites or to the size of `d`. -/
theorem norm_inner_localDynamics_sub_le {n q : ℕ} {J : ℝ} (hU : Ψ.IsUniform n q J)
    (hd : IsOnSite 𝔄 d)
    (h𝒞 : ∀ X Z, ¬(X ∩ Z).Nonempty → ∀ T ∈ 𝒞 X, ∀ B ∈ 𝔄.region Z, Commute T B) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hD : ∀ Z B, (∀ X, ¬(X ∩ Z).Nonempty → ∀ T ∈ 𝒞 X, Commute T B) →
      ‖D * B - B * D‖ ≤ γ * Z.card * ‖B‖) (hDs : IsSelfAdjoint D) (hA : A ∈ 𝔄.region Y) {b : ℝ}
    (hb : 0 ≤ b) {p : ℕ}
    (hball : ∀ R : ℕ, ((Y ∪ (ball S Y R).biUnion S).card : ℝ) ≤ b * ((R : ℝ) + 1) ^ p)
    {Φ : ℓ²(X, ℂ)} (hΦ : ‖Φ‖ = 1) {E : ℝ} {W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hE : ∀ x, d x * Φ x + (∑ k, Ψ.term k) Φ x = E * Φ x + (D + W) Φ x) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪Φ, localDynamics d hU.isSelfAdjoint_term Finset.univ t A Φ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤
      (γ * (b * (filterSpeed n q J * t + 2) ^ p * (1 + 4 * (Y.card * n) * shellSum p)) +
        2 * ‖W‖) * t * ‖A‖ := by
  have hw0 := filterSpeed_pos hU.bound_nonneg n q
  have h0 := shellSum_nonneg p
  have h1 := norm_inner_heisenberg_sub_le (d := d) (t := t) (A := A) (W := W)
    (c := γ * ‖A‖ * (b * (filterSpeed n q J * t + 2) ^ p *
      (1 + 4 * (Y.card * n) * shellSum p)))
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hU.isSelfAdjoint_term Finset.univ) hΦ hDs hE
    ht fun s hs ↦ (norm_commutator_localDynamics_le hU hd h𝒞 hγ hD hA hb hball s).trans (by
      rw [abs_of_nonneg hs.1]
      have := hs.1
      have := hs.2
      gcongr)
  exact h1.trans (le_of_eq (by ring))

end PatternGap

end LGT

end
