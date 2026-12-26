/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStage

/-!
# A gap above several patterns

Let `H₀ = ∑_b h_b` be a sum of energies `h_b ≥ 0` of the configurations of finitely many sites, each
with values in `{0} ∪ [J, ∞)`, bounded or not. Its ground states are the functions on the
**patterns**, the configurations in which every `h_b` is zero; there may be several patterns. Let
`V = ∑_X V_X` be a sum of bounded local operators that are small relative to the energy of the
initial configuration, and that neither distinguish nor connect the patterns unless they act on at
least `n₀` sites (`LGT.PatternGap.IsPatternSpace`). Then the ground states of `H₀` and the gap above
them persist (`LGT.PatternGap.exists_gap`): there are a unitary operator `U` and a number `E` such
that

* `H₀ + V` is `E` on the functions that `U` maps to the functions on the patterns, up to an error
  that is exponentially small in `n₀`;
* on the orthogonal complement, `H₀ + V ≥ E + (1 - C a) Δ₀` up to the same error, where `Δ₀` is the
  gap of `H₀`.

The constants depend on the decay rate `κ₀` of the interaction only: neither on the number of sites,
nor on `J`, nor on the number of the states of a site.

*Proof.* The terms that create energy from the patterns are removed by unitary operators, in
finitely many steps `LGT.PatternGap.IsStage.exists_next`, whose errors decay faster than the losses
of the exponential weight grow. What remains vanishes on the patterns, and its quadratic form is
bounded by a small multiple of `H₀`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### Composition -/

theorem norm_le_one_of_mem_unitary {X : Type*} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) : ‖U‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := U)
  rw [(Unitary.mem_iff.1 hU).1] at h1
  have h2 : ‖(1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

section Composition

variable {X : Type*} {d : X → ℝ} {U U' A A' A'' C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- A further bounded operator is conjugated. -/
theorem IsEquivalent.add (h : IsEquivalent d U A A') (C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    IsEquivalent d U (C + A) (U * C * star U + A') where
  mem_unitary := h.mem_unitary
  exists_star := h.exists_star
  isConjugate ψ φ hφ x := by
    have h1 := h.isConjugate ψ φ hφ x
    have h2 : (U * C * star U) (U ψ) = U (C ψ) := by
      have h3 : U * C * star U * U = U * C := by
        rw [mul_assoc, (Unitary.mem_iff.1 h.mem_unitary).1, mul_one]
      exact DFunLike.congr_fun h3 ψ
    change U φ x + U (A ψ) x = _ at h1
    change U φ x + U (C ψ + A ψ) x = _ + ((U * C * star U) (U ψ) x + A' (U ψ) x)
    rw [h2, map_add]
    change U φ x + (U (C ψ) x + U (A ψ) x) = _
    linear_combination h1

theorem IsEquivalent.trans (h : IsEquivalent d U A A') (h' : IsEquivalent d U' A' A'') :
    IsEquivalent d (U' * U) A A'' where
  mem_unitary := mul_mem h'.mem_unitary h.mem_unitary
  exists_star ψ φ hφ := by
    obtain ⟨φ', hφ'⟩ := h'.exists_star ψ φ hφ
    obtain ⟨φ'', hφ''⟩ := h.exists_star _ _ hφ'
    exact ⟨φ'', fun x ↦ by rw [hφ'' x, star_mul]; rfl⟩
  isConjugate ψ φ hφ x := by
    have h1 : ∀ x, (U φ + U (A ψ) - A' (U ψ)) x = d x * (U ψ) x := fun x ↦ by
      have h2 := h.isConjugate ψ φ hφ x
      rw [lp.coeFn_sub, Pi.sub_apply, h2]
      ring
    have h3 := h'.isConjugate _ _ h1 x
    rw [← map_add, sub_add_cancel, map_add] at h3
    exact h3

theorem IsEquivalent.refl : IsEquivalent d (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) A A where
  mem_unitary := one_mem _
  exists_star ψ φ hφ := ⟨φ, by simpa using hφ⟩
  isConjugate ψ φ hφ x := by
    change φ x + A ψ x = d x * ψ x + A ψ x
    rw [hφ x]

/-- The transformation in the other direction. -/
theorem IsEquivalent.star_apply (h : IsEquivalent d U A A') {χ ξ : ℓ²(X, ℂ)}
    (hξ : ∀ x, ξ x = d x * χ x) (x : X) :
    d x * (star U χ) x + (A (star U χ)) x = (star U (ξ + A' χ)) x := by
  obtain ⟨φ, hφ⟩ := h.exists_star χ ξ hξ
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 h.mem_unitary).2
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 h.mem_unitary).1
  have h1 : U φ + U (A (star U χ)) = ξ + A' χ := lp.ext (funext fun y ↦ by
    have h2 := h.isConjugate _ _ hφ y
    rw [hU1] at h2
    rw [h2, lp.coeFn_add, Pi.add_apply, hξ y])
  rw [← h1, ← map_add, hU2, lp.coeFn_add, Pi.add_apply, hφ x]

/-- The transform of a self-adjoint operator is self-adjoint. -/
theorem IsEquivalent.isSelfAdjoint {𝔼 κ : Type*} {d : (𝔼 → κ) → ℝ}
    {U A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (h : IsEquivalent d U A A')
    (hA : IsSelfAdjoint A) : IsSelfAdjoint A' := by
  classical
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 h.mem_unitary).2
  have hin : ∀ ψ φ, ⟪star U ψ, star U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hU1]
  have hket : ∀ y x : 𝔼 → κ, ((d y : ℂ) • ketL2 y : ConfigL2 𝔼 κ) x = d x * ketL2 y x := by
    intro y x
    change (d y : ℂ) * ketL2 y x = _
    by_cases hxy : x = y
    · rw [hxy]
    · rw [ketL2_apply, ite_eq_right hxy, mul_zero, mul_zero]
  choose φ hφ using fun y ↦ h.exists_star _ _ (hket y)
  have h1 : ∀ y, φ y + A (star U (ketL2 y)) = star U ((d y : ℂ) • ketL2 y + A' (ketL2 y)) :=
    fun y ↦ lp.ext (funext fun x ↦ by
      rw [← h.star_apply (hket y) x, lp.coeFn_add, Pi.add_apply, hφ])
  have h2 : ∀ x y, ⟪star U (ketL2 x), φ y⟫_ℂ + ⟪star U (ketL2 x), A (star U (ketL2 y))⟫_ℂ =
      (d y : ℂ) * ketL2 y x + A' (ketL2 y) x := fun x y ↦ by
    rw [← inner_add_right, h1, hin, inner_ketL2]
    rfl
  have h3 : ∀ x y, ⟪star U (ketL2 x), φ y⟫_ℂ =
      (starRingEnd ℂ) ⟪star U (ketL2 y), φ x⟫_ℂ := fun x y ↦ by
    rw [inner_conj_symm, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun z ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, hφ, hφ, map_mul, Complex.conj_ofReal]
    ring
  have h4 : ∀ x y, ⟪star U (ketL2 x), A (star U (ketL2 y))⟫_ℂ =
      (starRingEnd ℂ) ⟪star U (ketL2 y), A (star U (ketL2 x))⟫_ℂ := fun x y ↦ by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]
  have h5 : ∀ x y, (d y : ℂ) * ketL2 y x = (starRingEnd ℂ) ((d x : ℂ) * ketL2 x y) := fun x y ↦ by
    rw [map_mul, Complex.conj_ofReal, ketL2_apply, ketL2_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]; simp
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [star_ketL2_apply]
  have h6 := congrArg (starRingEnd ℂ) (h2 y x)
  rw [map_add, map_add, ← h3, ← h4, ← h5, h2 x y] at h6
  exact (add_left_cancel h6).symm

end Composition

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u : ℝ}

/-! ### The recursion -/

/-- The sizes of the quasi-local transformations. -/
private theorem quasiLocal_size {u δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu : u ≤ δ ^ 2 / 153600) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1048 * u / δ ^ 2 * (1 - p) + 262 * (u * p ^ 5) / (δ * p) * (1 + 1048 * u / δ ^ 2 * (1 - p)) ≤
      1048 * u / δ ^ 2 * (1 - p / 2) := by
  have hu1 : 0 ≤ u / δ ^ 2 := by positivity
  have hu2 : u / δ ^ 2 ≤ 1 / 153600 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : 1048 * u / δ ^ 2 * (1 - p) ≤ 1 := by
    have h2 : 1048 * u / δ ^ 2 = 1048 * (u / δ ^ 2) := by ring
    have h3 : 1048 * (u / δ ^ 2) ≤ 1 := by linarith
    rw [h2]
    exact mul_le_one₀ h3 (by linarith) (by linarith)
  have h2 : 262 * (u * p ^ 5) / (δ * p) ≤ 262 * (u / δ ^ 2) * p := by
    have h3 : 262 * (u * p ^ 5) / (δ * p) = 262 * (u / δ ^ 2) * (δ * p ^ 4) := by field_simp
    have h4 : p ^ 4 ≤ p := by
      calc p ^ 4 = p ^ 3 * p := by ring
        _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
        _ = p := one_mul p
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ * p ^ 4 ≤ 1 * p := mul_le_mul hδ1 h4 (by positivity) zero_le_one
      _ = p := one_mul p
  have h3 : 0 ≤ 262 * (u * p ^ 5) / (δ * p) := by positivity
  calc _ ≤ 1048 * u / δ ^ 2 * (1 - p) + 262 * (u / δ ^ 2) * p * 2 :=
        add_le_add le_rfl (mul_le_mul h2 (by linarith)
          (add_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))) (by positivity))
    _ = _ := by ring

/-- The size of the remainder of a step. -/
private theorem remainder_size {u δ p c' J : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu : u ≤ δ ^ 2 / 153600) (hp0 : 0 < p) (hp1 : p ≤ 1) (hJ : 0 ≤ J) (n₀ N : ℕ) :
    J * (N * (Real.exp (-((c' + 6 * δ * (p / 2)) * n₀)) *
      (4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2))) ≤ J * (N * Real.exp (-(c' * n₀))) * (p / 2) := by
  have hu2 : u / δ ^ 2 ≤ 1 / 153600 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hu1 : 0 ≤ u / δ ^ 2 := by positivity
  have hθ : 4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2 = 4800 * (u / δ ^ 2) * u * p ^ 8 := by
    field_simp
  have hθ1 : 4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2 ≤ u * p ^ 5 / 32 := by
    rw [hθ]
    have h1 : p ^ 8 ≤ p ^ 5 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
    calc 4800 * (u / δ ^ 2) * u * p ^ 8 ≤ 4800 * (1 / 153600) * u * p ^ 5 := by gcongr
      _ = _ := by ring
  have h1 : Real.exp (-((c' + 6 * δ * (p / 2)) * n₀)) ≤ Real.exp (-(c' * n₀)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
    nlinarith
  have h2 : 4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2 ≤ p / 2 := by
    refine hθ1.trans ?_
    have h3 : p ^ 5 ≤ p := by
      calc p ^ 5 = p ^ 4 * p := by ring
        _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
        _ = p := one_mul p
    have h4 : u ≤ 1 := hu.trans (by nlinarith)
    nlinarith [mul_le_mul h4 h3 (by positivity) zero_le_one]
  calc J * (N * (Real.exp (-((c' + 6 * δ * (p / 2)) * n₀)) *
        (4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2)))
      ≤ J * (N * (Real.exp (-(c' * n₀)) * (p / 2))) := by gcongr
    _ = _ := by ring

/-- The creators are small in every step. -/
private theorem small_step {Cs u δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ Cs * u)
    (hu : Cs * u ≤ δ ^ 2 / 153600) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Cs * (u * p ^ 5) ≤ δ * p / 300 := by
  have h1 : p ^ 5 ≤ p := by
    calc p ^ 5 = p ^ 4 * p := by ring
      _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
      _ = p := one_mul p
  have h2 : Cs * u ≤ δ / 300 := hu.trans (by nlinarith)
  calc Cs * (u * p ^ 5) = Cs * u * p ^ 5 := by ring
    _ ≤ Cs * u * p := mul_le_mul_of_nonneg_left h1 hu0
    _ ≤ δ / 300 * p := mul_le_mul_of_nonneg_right h2 hp0.le
    _ = _ := by ring

/-- **A rule for the steps** of the recursion, for the stages with a property `𝒯`, such as the
invariance under a symmetry: a stage with creators of the size `u`, `C_s u ≤ δ / 300`, goes to a
stage as in `LGT.PatternGap.IsStage.exists_next`, again with the property. -/
def HasStepRule (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ) (Cs c₀ : ℝ)
    (𝒯 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) →
      (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop) : Prop :=
  ∀ {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u δ : ℝ},
    IsStage h I J 𝒞 c A u V K v k → 𝒯 V K → 0 < δ → δ ≤ 1 → 3 * δ ≤ c → c ≤ c₀ → 0 ≤ A →
    A ≤ 1 / 4 → 0 ≤ u → Cs * u ≤ δ / 300 →
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      𝒯 V' K' ∧
      IsStage h I J 𝒞 (c - 3 * δ) (A + 100 * u / δ ^ 2) (4800 * u ^ 2 / δ ^ 2) V' K' v' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-((c - 3 * δ) * n₀)) * (4800 * u ^ 2 / δ ^ 2))) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 3 * δ) (262 * u / δ) U ∧ IsNearlyLocal 𝒞 (8 * u) U ∧
      ∃ y : Finset 𝔼 → ℝ, IsBoundedFamily h I J 𝒞 (fun X ↦ V' X - V X) y ∧
        HasWeight (c - 3 * δ) y (56 * (A * (u / δ)) + 2 * Cs * (4800 * u ^ 2 / δ ^ 2))

/-- The rule without a symmetry. -/
theorem IsPatternSpace.hasStepRule (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty) (hn₀ : 0 < n₀) (c₀ : ℝ) :
    HasStepRule h I J 𝒞 n₀ 1 c₀ fun _ _ ↦ True := fun hs _ hδ hδ1 hc _ hA0 hA hu0 hu ↦ by
  obtain ⟨U, R, E, V', K', v', k', H⟩ :=
    hs.exists_next h𝒞 hJ hh hI hn₀ hδ hδ1 hc hA0 hA hu0 (by linarith)
  exact ⟨U, R, E, V', K', v', k', trivial, by simpa only [mul_one] using H⟩

/-- The difference of two families over an intermediate one. -/
theorem IsBoundedFamily.sub_add_sub [Fintype 𝔼]
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {V V' V'' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {y y' : Finset 𝔼 → ℝ}
    (hy : IsBoundedFamily h I J 𝒞 (fun X ↦ V' X - V X) y)
    (hy' : IsBoundedFamily h I J 𝒞 (fun X ↦ V'' X - V' X) y') :
    IsBoundedFamily h I J 𝒞 (fun X ↦ V'' X - V X) fun X ↦ y X + y' X := by
  have h1 : (fun X ↦ V'' X - V X) = fun X ↦ (V' X - V X) + (V'' X - V' X) :=
    funext fun X ↦ by abel
  rw [h1]
  exact ⟨fun X ↦ Submodule.add_mem _ (hy.mem X) (hy'.mem X),
    fun X ↦ add_nonneg (hy.nonneg X) (hy'.nonneg X),
    fun X ↦ (HasColumn.add (hy.column X) (hy'.column X) fun _ ↦ zero_le_one).mono
      fun l ↦ le_of_eq (by ring)⟩

/-- The sum of the differences of the steps. -/
private theorem difference_size {A u δ p Cs : ℝ} (hδ : 0 < δ) (hA0 : 0 ≤ A) (hu0 : 0 ≤ u)
    (hCs : 0 ≤ Cs) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (112 * ((A + 200 * u / δ ^ 2) * (u / δ)) + 19200 * Cs * (u ^ 2 / δ ^ 2)) * (1 - p) +
      (56 * ((A + 200 * u / δ ^ 2 * (1 - p)) * (u * p ^ 5 / (δ * p))) +
        2 * Cs * (4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2)) ≤
      (112 * ((A + 200 * u / δ ^ 2) * (u / δ)) + 19200 * Cs * (u ^ 2 / δ ^ 2)) * (1 - p / 2) := by
  have h1 : u * p ^ 5 / (δ * p) = u / δ * p ^ 4 := by field_simp
  have h2 : 4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2 = 4800 * (u ^ 2 / δ ^ 2) * p ^ 8 := by field_simp
  have h3 : p ^ 4 ≤ p := pow_le_of_le_one hp0.le hp1 (by norm_num)
  have h4 : p ^ 8 ≤ p := pow_le_of_le_one hp0.le hp1 (by norm_num)
  have h5 : (A + 200 * u / δ ^ 2 * (1 - p)) * (u / δ * p ^ 4) ≤
      (A + 200 * u / δ ^ 2) * (u / δ * p) := by
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      (by positivity)
    have : 0 ≤ 200 * u / δ ^ 2 * p := by positivity
    linarith
  have h6 : 2 * Cs * (4800 * (u ^ 2 / δ ^ 2) * p ^ 8) ≤ 9600 * Cs * (u ^ 2 / δ ^ 2) * p := by
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 9600 * Cs * (u ^ 2 / δ ^ 2))
    linarith
  rw [h1, h2]
  linarith

private theorem difference_weight [Fintype 𝔼] {A u δ p Cs c' : ℝ} (hδ : 0 < δ) (hA0 : 0 ≤ A)
    (hu0 : 0 ≤ u) (hCs : 0 ≤ Cs) (hp0 : 0 < p) (hp1 : p ≤ 1) {y y₁ : Finset 𝔼 → ℝ}
    (hy : ∀ X, 0 ≤ y X)
    (hyw : HasWeight (c' + 6 * δ * p) y
      ((112 * ((A + 200 * u / δ ^ 2) * (u / δ)) + 19200 * Cs * (u ^ 2 / δ ^ 2)) * (1 - p)))
    (hyw₁ : HasWeight (c' + 6 * δ * (p / 2)) y₁
      (56 * ((A + 200 * u / δ ^ 2 * (1 - p)) * (u * p ^ 5 / (δ * p))) +
        2 * Cs * (4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2))) :
    HasWeight (c' + 6 * δ * (p / 2)) (fun X ↦ y X + y₁ X)
      ((112 * ((A + 200 * u / δ ^ 2) * (u / δ)) + 19200 * Cs * (u ^ 2 / δ ^ 2)) * (1 - p / 2)) := by
  have h1 : c' + 6 * δ * (p / 2) ≤ c' + 6 * δ * p := by
    have : 0 < δ * p := mul_pos hδ hp0
    linarith
  exact fun e ↦ (((hyw.mono hy h1 le_rfl).add hyw₁) e).trans
    (difference_size hδ hA0 hu0 hCs hp0 hp1)

/-- **Finitely many steps.** The last statement bounds the difference of the last terms and the first
ones. -/
theorem IsStage.exists_iterate (hs : IsStage h I J 𝒞 c A u V K v k)
    {Cs c₀ : ℝ} {𝒯 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) →
      (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop}
    (hrule : HasStepRule h I J 𝒞 n₀ Cs c₀ 𝒯) (h𝒯 : 𝒯 V K) (hCs : 1 ≤ Cs) (hJ : 0 < J)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {c' : ℝ} (hc' : 0 ≤ c') (hc : c' + 6 * δ ≤ c)
    (hc₀ : c' + 6 * δ ≤ c₀) (hA0 : 0 ≤ A) (hu0 : 0 ≤ u)
    (hA : A + 200 * u / δ ^ 2 ≤ 1 / 4) (hCu : Cs * u ≤ δ ^ 2 / 153600)
    (n : ℕ) :
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      𝒯 V' K' ∧
      IsStage h I J 𝒞 (c' + 6 * δ * (1 / 2) ^ n)
        (A + 200 * u / δ ^ 2 * (1 - (1 / 2) ^ n)) (u * (1 / 32) ^ n) V' K' v' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * Real.exp (-(c' * n₀))) * (1 - (1 / 2) ^ n) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 (c' + 6 * δ) (c' + 6 * δ * (1 / 2) ^ n)
        (1048 * u / δ ^ 2 * (1 - (1 / 2) ^ n)) U ∧
      IsNearlyLocal 𝒞 (16 * u * (1 - (1 / 2) ^ n)) U ∧
      ∃ y : Finset 𝔼 → ℝ, IsBoundedFamily h I J 𝒞 (fun X ↦ V' X - V X) y ∧
        HasWeight (c' + 6 * δ * (1 / 2) ^ n) y
          ((112 * ((A + 200 * u / δ ^ 2) * (u / δ)) + 19200 * Cs * (u ^ 2 / δ ^ 2)) *
            (1 - (1 / 2) ^ n)) := by
  have hu : u ≤ δ ^ 2 / 153600 := (le_mul_of_one_le_left hu0 hCs).trans hCu
  have hmonoStage : ∀ {c₁ c₂ A₁ A₂ u₁ u₂ : ℝ} {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {v k : Finset 𝔼 → ℝ}, IsStage h I J 𝒞 c₁ A₁ u₁ V K v k → c₂ ≤ c₁ → A₁ ≤ A₂ → u₁ ≤ u₂ →
        IsStage h I J 𝒞 c₂ A₂ u₂ V K v k := fun hs hc hA hu ↦
    { hs with
      weight := hs.weight.mono (fun X ↦ mul_nonneg (by positivity) (hs.bounded.nonneg X)) hc hA
      creator_weight := hs.creator_weight.mono hs.creator_nonneg hc hu }
  induction n with
  | zero =>
    refine ⟨1, 0, 0, V, K, v, k, h𝒯, hmonoStage hs (by simpa using hc) (by simp) (by simp), by simp,
      ?_, fun F _ _ ψ hψ ↦ hψ, isQuasiLocal_one hJ (by simp), fun X₀ A _ ↦ by simp,
      fun _ ↦ 0, ?_, fun e ↦ by simp⟩
    · simpa using IsEquivalent.refl
    · simp only [sub_self]
      exact ⟨fun X ↦ Submodule.zero_mem _, fun _ ↦ le_rfl, fun X ↦ HasColumn.zero fun l ↦ by simp⟩
  | succ n ih =>
    obtain ⟨U, R, E, V', K', v', k', h𝒯', hs', hR, hU, hF, hQ, hN, y, hy, hyw⟩ := ih
    set p : ℝ := (1 / 2) ^ n with hp
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h32 : (1 / 32 : ℝ) ^ n = p ^ 5 := by rw [hp, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hδp : 0 < δ * p := mul_pos hδ hp0
    have hu1 : 0 ≤ u / δ ^ 2 := by positivity
    have hu2 : u / δ ^ 2 ≤ 1 / 153600 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hue : u = u / δ ^ 2 * δ ^ 2 := by field_simp
    rw [h32] at hs'
    have hA' : A + 200 * u / δ ^ 2 * (1 - p) ≤ 1 / 4 := by
      refine le_trans ?_ hA
      have : 0 ≤ 200 * u / δ ^ 2 := by positivity
      nlinarith
    have hsmall' := small_step hδ hδ1 (mul_nonneg (by linarith) hu0) hCu hp0 hp1
    obtain ⟨U₁, R₁, E₁, V₁, K₁, v₁, k₁, h𝒯₁, hs₁, hR₁, hU₁, hF₁, hQ₁, hN₁, y₁, hy₁, hyw₁⟩ :=
      hrule hs' h𝒯' hδp (by nlinarith) (by nlinarith) (by nlinarith) (by
        have : 0 ≤ 200 * u / δ ^ 2 := by positivity
        have : 0 ≤ 1 - p := by linarith
        positivity) hA' (by positivity) hsmall'
    -- the new sizes
    have hθ : 4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2 = 4800 * (u / δ ^ 2) * u * p ^ 8 := by
      field_simp
    have hθ1 : 4800 * (u * p ^ 5) ^ 2 / (δ * p) ^ 2 ≤ u * p ^ 5 / 32 := by
      rw [hθ]
      have h1 : p ^ 8 ≤ p ^ 5 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
      calc 4800 * (u / δ ^ 2) * u * p ^ 8 ≤ 4800 * (1 / 153600) * u * p ^ 5 := by gcongr
        _ = _ := by ring
    have hp2 : (1 / 2 : ℝ) ^ (n + 1) = p / 2 := by rw [pow_succ]; ring
    have h322 : (1 / 32 : ℝ) ^ (n + 1) = p ^ 5 / 32 := by rw [pow_succ, h32]; ring
    have hc3 : c' + 6 * δ * p - 3 * (δ * p) = c' + 6 * δ * (p / 2) := by ring
    have hstage := hmonoStage hs₁ (c₂ := c' + 6 * δ * (1 / 2) ^ (n + 1))
      (A₂ := A + 200 * u / δ ^ 2 * (1 - (1 / 2) ^ (n + 1))) (u₂ := u * (1 / 32) ^ (n + 1))
      (by rw [hp2, hc3]) (by
        rw [hp2]
        have h1 : 100 * (u * p ^ 5) / (δ * p) ^ 2 = 100 * (u / δ ^ 2) * p ^ 3 := by field_simp
        have h2 : p ^ 3 ≤ p := by
          calc p ^ 3 = p ^ 2 * p := by ring
            _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
            _ = p := one_mul p
        have h3 : 200 * u / δ ^ 2 = 200 * (u / δ ^ 2) := by ring
        rw [h1, h3]
        nlinarith [mul_le_mul_of_nonneg_left h2 hu1]) (by
        rw [h322]
        exact hθ1.trans (le_of_eq (by ring)))
    -- the remainder
    set P : ℝ := J * (Fintype.card 𝔼 * Real.exp (-(c' * n₀))) with hP
    have hP0 : 0 ≤ P := by positivity
    have hR₁' : ‖R₁‖ ≤ P * (p / 2) := by
      refine hR₁.trans ?_
      rw [hc3]
      exact remainder_size hδ hδ1 hu0 hu hp0 hp1 hJ.le n₀ _
    have hU₁n : ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, ‖U₁ * T * star U₁‖ ≤ ‖T‖ := fun T ↦ by
      have h1 := norm_le_one_of_mem_unitary hU₁.mem_unitary
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      calc ‖U₁ * T‖ * ‖U₁‖ ≤ ‖U₁ * T‖ := mul_le_of_le_one_right (norm_nonneg _) h1
        _ ≤ ‖U₁‖ * ‖T‖ := norm_mul_le _ _
        _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    refine ⟨U₁ * U, U₁ * R * star U₁ + R₁, E + E₁, V₁, K₁, v₁, k₁, h𝒯₁, hstage, ?_, ?_, ?_, ?_, ?_,
      fun X ↦ y X + y₁ X, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ((add_le_add ((hU₁n R).trans hR) hR₁').trans (le_of_eq ?_))
      rw [hp2]; ring
    · have h1 := hU.trans (hU₁.add ((E : ℂ) • 1 + R))
      have h2 : U₁ * ((E : ℂ) • 1 + R) * star U₁ = (E : ℂ) • 1 + U₁ * R * star U₁ := by
        rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
          (Unitary.mem_iff.1 hU₁.mem_unitary).2]
      rw [h2] at h1
      have h3 : (((E + E₁ : ℝ) : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) +
          (U₁ * R * star U₁ + R₁) + (∑ X, V₁ X + ∑ X, (K₁ X + star (K₁ X))) =
          (E : ℂ) • 1 + U₁ * R * star U₁ +
            ((E₁ : ℂ) • 1 + R₁ + (∑ X, V₁ X + ∑ X, (K₁ X + star (K₁ X)))) := by
        push_cast
        rw [add_smul]
        abel
      rw [h3]
      exact h1
    · exact fun F hFc hF' ψ hψ ↦ hF₁ F hFc hF' _ (hF F hFc hF' ψ hψ)
    · have h0 : 0 ≤ 1048 * u / δ ^ 2 * (1 - p) := mul_nonneg (by positivity) (by linarith)
      refine (hQ₁.mul hQ (by nlinarith) (by nlinarith) h0).mono (by rw [hp2, hc3]) ?_
      rw [hp2]
      exact quasiLocal_size hδ hδ1 hu0 hu hp0 hp1
    · refine (hN₁.mul hN (norm_le_one_of_mem_unitary hU.mem_unitary)
        (norm_le_one_of_mem_unitary hU₁.mem_unitary)).mono ?_
      rw [hp2]
      have h1 : p ^ 5 ≤ p := by
        calc p ^ 5 = p ^ 4 * p := by ring
          _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
          _ = p := one_mul p
      linarith [mul_le_mul_of_nonneg_left h1 hu0]
    · exact hy.sub_add_sub hy₁
    · rw [hc3] at hyw₁
      rw [hp2]
      exact difference_weight hδ hA0 hu0 (zero_le_one.trans hCs) hp0 hp1 hy.nonneg hyw hyw₁

/-! ### The theorem -/

omit [Fintype 𝔼] in
/-- The energy inside `X` of a configuration. -/
theorem labelEnergy_energyLabel (hpos : ∀ b x, 0 ≤ h b x) (X : Finset 𝔼) (x : 𝔼 → κ) :
    labelEnergy (energyLabel h I X x) = ∑ b, if I b ⊆ X then h b x else 0 :=
  Finset.sum_congr rfl fun b _ ↦ by
    rw [energyLabel]
    split_ifs
    exacts [abs_of_nonneg (hpos b x), abs_zero]

/-- The energy inside `X` of a wave function is summable if the energy is. -/
theorem summable_labelEnergy (hpos : ∀ b x, 0 ≤ h b x) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) (X : Finset 𝔼) :
    Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
    (fun x ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hχ
  rw [labelEnergy_energyLabel hpos]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs
  exacts [le_rfl, hpos b x]

/-- **The energies inside the sets with the weight `v`** are at most `A` times the energy. -/
theorem sum_mul_labelEnergy_le (hpos : ∀ b x, 0 ≤ h b x) (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c)
    (hv0 : ∀ X, 0 ≤ v X) (hv : HasWeight c v A) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) :
    ∑ X, v X * ∑' x, labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 ≤
      A * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
  have hsum : ∀ b, Summable fun x ↦ h b x * ‖χ x‖ ^ 2 := fun b ↦
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ ↦ hpos b x)
        (Finset.mem_univ b)) (sq_nonneg _)) hχ
  have hE : ∀ X, HasSum (fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2)
      (∑ b, if I b ⊆ X then ∑' x, h b x * ‖χ x‖ ^ 2 else 0) := fun X ↦ by
    have h1 : HasSum (fun x ↦ ∑ b, if I b ⊆ X then h b x * ‖χ x‖ ^ 2 else 0)
        (∑ b, if I b ⊆ X then ∑' x, h b x * ‖χ x‖ ^ 2 else 0) := hasSum_sum fun b _ ↦ by
      split_ifs
      exacts [(hsum b).hasSum, hasSum_zero]
    refine h1.congr_fun fun x ↦ ?_
    rw [labelEnergy_energyLabel hpos, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  have hb0 : ∀ b, 0 ≤ ∑' x, h b x * ‖χ x‖ ^ 2 := fun b ↦
    tsum_nonneg fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _)
  calc _ = ∑ X, v X * ∑ b, (if I b ⊆ X then ∑' x, h b x * ‖χ x‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun X _ ↦ by rw [(hE X).tsum_eq]
    _ = ∑ b, (∑ X, if I b ⊆ X then v X else 0) * ∑' x, h b x * ‖χ x‖ ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun X _ ↦ by split_ifs <;> simp
    _ ≤ ∑ b, A * ∑' x, h b x * ‖χ x‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (hb0 b)
        obtain ⟨e, he⟩ := hI b
        refine le_trans ?_ (hv e)
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun X _ ↦ ?_
        have h1 : v X ≤ Real.exp (c * X.card) * v X :=
          le_mul_of_one_le_left (hv0 X) (Real.one_le_exp (by positivity))
        by_cases hb : I b ⊆ X
        · rw [ite_eq_left hb, ite_eq_left (hb he)]; exact h1
        · rw [ite_eq_right hb]
          split_ifs
          exacts [(hv0 X).trans h1, le_rfl]
    _ = A * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun b _ ↦ hsum b]
        simp only [Finset.sum_mul]

/-- **The quadratic form of a family of operators that vanish on the patterns.** -/
theorem IsBoundedFamily.abs_inner_sum_le (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) (hVP : ∀ X, V X * patternCut h I X = 0)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c)
    (hv : HasWeight c v A) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) :
    |(⟪χ, (∑ X, V X) χ⟫_ℂ).re| ≤ A * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  rw [_root_.sum_apply, inner_sum, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun X _ ↦ ?_).trans
    (sum_mul_labelEnergy_le hpos hI hc hV.nonneg hv hχ))
  exact PatternGap.abs_inner_le hh (hVs X) (hV.column X) (hV.nonneg X) (hVP X)
    (summable_labelEnergy hpos hχ X)

/-- **The quadratic form of the operators that vanish on the patterns.** -/
theorem IsStage.abs_inner_le (hs : IsStage h I J 𝒞 c A u V K v k)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c)
    {χ : ConfigL2 𝔼 κ} (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) :
    |(⟪χ, (∑ X, V X) χ⟫_ℂ).re| ≤ A * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 :=
  hs.bounded.abs_inner_sum_le hs.isSelfAdjoint hs.mul_pattern hh hJ hI hc
    (hs.weight.of_le fun X ↦ by
      nlinarith [mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hs.bounded.nonneg X)]) hχ

/-- **A local observable in a state with a small transformed energy.** Let `U` be unitary and
quasi-local, and let `A ∈ 𝒞_{X₀}` be self-adjoint, vanish on the patterns of `X₀ ≠ ∅` and have the
bound `α` relative to the energy. Then
`|⟨ψ, A ψ⟩| ≤ α (D + r e^{c |X₀|} (D + J ‖ψ‖²))` with `D = ⟨U ψ, H₀ U ψ⟩`. -/
theorem IsQuasiLocal.abs_inner_le {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c c' r : ℝ}
    (hQ : IsQuasiLocal h I J 𝒞 c c' r U) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hU : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hc' : 0 ≤ c') (hr : 0 ≤ r)
    {X₀ : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {α : ℝ} (hX₀ : X₀.Nonempty)
    (hA : A ∈ 𝒞 X₀) (hAs : IsSelfAdjoint A) (hα : 0 ≤ α) (hAα : HasEnergyColumn h I J X₀ A α)
    (hAP : A * patternCut h I X₀ = 0) {ψ : ConfigL2 𝔼 κ}
    (hD : Summable fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) :
    |(⟪ψ, A ψ⟫_ℂ).re| ≤ α * (∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 + r * Real.exp (c * X₀.card) *
      (∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 + J * ‖ψ‖ ^ 2)) := by
  classical
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (hU2 φ)
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hUin]
  set χ := U ψ with hχ
  set D := ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 with hDdef
  have hD0 : 0 ≤ D := tsum_nonneg fun x ↦
    mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _)
  obtain ⟨e₀, he₀⟩ := hX₀
  -- the transformed observable
  set ε := Real.exp (c * X₀.card) with hε
  obtain ⟨W', w', hW', hWs', hWX', hWw', hUW⟩ := hQ.single X₀ hα hA hAs hAα
  have h1 : ⟪ψ, A ψ⟫_ℂ = ⟪χ, A χ⟫_ℂ + ∑ X, ⟪χ, W' X χ⟫_ℂ := by
    have h2 : U (A ψ) = (U * A * star U) χ := by
      change _ = U (A (star U (U ψ)))
      rw [hU2]
    rw [← hUin, h2, hUW, _root_.add_apply, inner_add_right, _root_.sum_apply, inner_sum]
  -- the energy inside a set
  have hEle : ∀ X x, labelEnergy (energyLabel h I X x) ≤ ∑ b, h b x := fun X x ↦ by
    rw [labelEnergy_energyLabel hpos]
    exact Finset.sum_le_sum fun b _ ↦ by split_ifs; exacts [le_rfl, hpos b x]
  have hEsum : ∀ X, Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 := fun X ↦
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_right (hEle X x) (sq_nonneg _)) hD
  have hED : ∀ X, ∑' x, labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 ≤ D := fun X ↦
    (hEsum X).tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hEle X x) (sq_nonneg _)) hD
  have h3 : |(⟪χ, A χ⟫_ℂ).re| ≤ α * D :=
    (PatternGap.abs_inner_le hh hAs hAα hα hAP (hEsum X₀)).trans
      (mul_le_mul_of_nonneg_left (hED X₀) hα)
  have hχn : ‖χ‖ = ‖ψ‖ := hUnorm ψ
  have h4 : ∀ X, |(⟪χ, W' X χ⟫_ℂ).re| ≤ w' X * (D + J * ‖ψ‖ ^ 2) := fun X ↦ by
    refine (abs_inner_le_energy_add hJ (hWs' X) (hW'.nonneg X) (hW'.column X) (hEsum X)).trans ?_
    rw [hχn]
    exact mul_le_mul_of_nonneg_left (add_le_add (hED X) le_rfl) (hW'.nonneg X)
  have h5 : ∑ X, |(⟪χ, W' X χ⟫_ℂ).re| ≤ r * (ε * α) * (D + J * ‖ψ‖ ^ 2) := by
    have h6 : ∀ X, |(⟪χ, W' X χ⟫_ℂ).re| ≤ (if e₀ ∈ X then
        Real.exp (c' * X.card) * w' X else 0) *
          (D + J * ‖ψ‖ ^ 2) := fun X ↦ by
      split_ifs with hX
      · exact (h4 X).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hW'.nonneg X)
          (Real.one_le_exp (by positivity))) (by positivity))
      · rw [hWX' X fun h0 ↦ hX (h0 he₀)]
        simp
    refine (Finset.sum_le_sum fun X _ ↦ h6 X).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_filter]
    exact mul_le_mul_of_nonneg_right (hWw' e₀) (by positivity)
  rw [h1, Complex.add_re, Complex.re_sum]
  refine ((abs_add_le _ _).trans (add_le_add h3
    ((Finset.abs_sum_le_sum_abs _ _).trans h5))).trans (le_of_eq ?_)
  ring

/-- The norm of the sum of the creators. -/
theorem IsStage.norm_creators_le (hs : IsStage h I J 𝒞 c A u V K v k) (hJ : 0 ≤ J)
    (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c) :
    ‖∑ X, (K X + star (K X))‖ ≤ 2 * J * (Fintype.card 𝔼 * u) := by
  have h0 : K ∅ = 0 := by
    have h1 : patternCut h I ∅ = 1 := by
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
      rw [patternCut, labelCut_apply, ite_eq_left]
      · rfl
      · funext b
        exact ite_eq_right fun hb ↦ Finset.not_nonempty_empty ((hI b).mono hb)
    have h2 := hs.mul_creator ∅
    rwa [h1, one_mul] at h2
  have h1 : ∀ X, ‖K X + star (K X)‖ ≤ ∑ e' ∈ X, 2 * J *
      (Real.exp (c * X.card) * k X) := fun X ↦ by
    have hterm0 : ∀ e' ∈ X, 0 ≤ 2 * J *
        (Real.exp (c * X.card) * k X) := fun _ _ ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hs.creator_nonneg X))
    rcases X.eq_empty_or_nonempty with rfl | ⟨e', he'⟩
    · rw [h0, star_zero, add_zero, norm_zero, Finset.sum_empty]
    · refine le_trans ?_ (Finset.single_le_sum hterm0 he')
      have h2 := (hs.creator_column X).norm_le (l := 0) (hs.creator_mul X)
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      have h3 : k X ≤ Real.exp (c * X.card) * k X :=
        le_mul_of_one_le_left (hs.creator_nonneg X) (Real.one_le_exp (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left h3 hJ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_)
  have h3 : ∑ X, ∑ e' ∈ X, 2 * J *
      (Real.exp (c * X.card) * k X) =
      2 * J * ∑ e', ∑ X with e' ∈ X,
        Real.exp (c * X.card) * k X := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e' ↦ Finset.univ.filter fun X ↦ e' ∈ X)
      fun X e' ↦ by simp]
  rw [h3]
  have h4 : ∑ e', ∑ X with e' ∈ X, Real.exp (c * X.card) * k X ≤
      Fintype.card 𝔼 * u := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun e' _ ↦ hs.creator_weight e').trans (le_of_eq ?_)
    rw [Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The norm of the sum of the remainders on at least `n₀` sites. -/
theorem norm_sum_remainder_le {R : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {κ₀ : ℝ}
    (hκ : 0 ≤ κ₀) (hJ : 0 ≤ J) (hn₀ : 0 < n₀) (hv : ∀ X, 0 ≤ v X)
    (hR0 : ∀ X, X.card < n₀ → R X = 0) (hRn : ∀ X, ‖R X‖ ≤ v X * J) (hw : HasWeight κ₀ v 1) :
    ‖∑ X, R X‖ ≤ J * (Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) := by
  refine (norm_sum_large_le hκ hJ hn₀ hv hR0 hRn hw).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hJ)
  rw [mul_one]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith)
    (Nat.cast_nonneg _)))

/-- The sizes in the final statement. -/
private theorem transform_size {m δ a : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (ha0 : 0 ≤ a) {n : ℕ} :
    1048 * a / δ ^ 2 * (1 - (1 / 2) ^ n) ≤ (16 / m + 1048 / δ ^ 2) * a ∧
      16 * a * (1 - (1 / 2) ^ n) ≤ (16 / m + 1048 / δ ^ 2) * a := by
  have h1 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have h2 : 0 ≤ 1048 * a / δ ^ 2 := by positivity
  have h3 : 16 * a ≤ 16 / m * a :=
    mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hm0]; linarith) ha0
  have h4 : (16 / m + 1048 / δ ^ 2) * a = 16 / m * a + 1048 * a / δ ^ 2 := by ring
  rw [h4]
  constructor
  · linarith [mul_nonneg h2 h1]
  · linarith [mul_nonneg (by linarith : 0 ≤ 16 * a) h1]

/-- The functions that the transformation maps to the patterns, if the transformed terms vanish on
the patterns and the rest is small. -/
private theorem low_of_isEquivalent [Fintype 𝔼] {V V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {U W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {E₀ η : ℝ}
    (hU₁ : IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E₀ : ℂ) • 1 + W + ∑ X, V' X))
    (hWn : ‖W‖ ≤ η) (hVP : ∀ X, V' X * patternCut h I X = 0) {ψ : ConfigL2 𝔼 κ}
    (hψ : ∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) : ∃ φ : ConfigL2 𝔼 κ, ‖φ‖ ≤ η * ‖ψ‖ ∧
      ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E₀ * ψ x + φ x := by
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁.mem_unitary).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (hU2 φ)
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hUin]
  have hV0 : (∑ X, V' X) (U ψ) = 0 := by
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun X _ ↦ ?_
    have h1 : patternCut h I X (U ψ) = U ψ := lp.ext (funext fun x ↦ by
      rw [patternCut, labelCut_apply]
      split_ifs with hx
      · rfl
      · obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
        refine (hψ x ⟨b, fun h0 ↦ hb ?_⟩).symm
        rw [energyLabel, h0, ite_self]; rfl)
    rw [← h1]
    exact DFunLike.congr_fun (hVP X) (U ψ)
  have h1 := hU₁.star_apply (χ := U ψ) (ξ := 0) fun x ↦ by
    by_cases hx : ∃ b, h b x ≠ 0
    · rw [hψ x hx, mul_zero]; rfl
    · push Not at hx
      simp [hx]
  refine ⟨star U (W (U ψ)), ?_, fun x ↦ ?_⟩
  · have h2 : ‖star U‖ ≤ 1 := by
      rw [norm_star]; exact norm_le_one_of_mem_unitary hU₁.mem_unitary
    calc ‖star U (W (U ψ))‖ ≤ ‖star U‖ * ‖W (U ψ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖W (U ψ)‖ := mul_le_of_le_one_left (norm_nonneg _) h2
      _ ≤ ‖W‖ * ‖U ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * ‖ψ‖ := by
          rw [hUnorm]; exact mul_le_mul_of_nonneg_right hWn (norm_nonneg _)
  · have h2 := h1 x
    rw [hU2, zero_add] at h2
    rw [h2]
    have h3 : ((E₀ : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + W + ∑ X, V' X) (U ψ) =
        (E₀ : ℂ) • U ψ + W (U ψ) := by
      change (E₀ : ℂ) • U ψ + W (U ψ) + (∑ X, V' X) (U ψ) = _
      rw [hV0, add_zero]
    rw [h3, map_add, map_smul, hU2]
    rfl

/-- The energy of the transformed state, if the transformed terms are small relative to it. -/
theorem form_of_isEquivalent [Fintype 𝔼] {V V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {U W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {E₀ η r : ℝ}
    (hU₁ : IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E₀ : ℂ) • 1 + W + ∑ X, V' X))
    (hWn : ‖W‖ ≤ η) (hpos : ∀ b x, 0 ≤ h b x)
    (hV'b : ∀ χ : ConfigL2 𝔼 κ, Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
      |(⟪χ, (∑ X, V' X) χ⟫_ℂ).re| ≤ r * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2)
    {ψ φ : ConfigL2 𝔼 κ} (hφ : ∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) :
    Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
      |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E₀ * ‖ψ‖ ^ 2 - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2| ≤
        r * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 + η * ‖ψ‖ ^ 2 := by
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁.mem_unitary).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (hU2 φ)
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hUin]
  set χ := U ψ with hχ
  set ξ := U φ + U ((∑ X, V X) ψ) - ((E₀ : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + W +
    ∑ X, V' X) χ with hξ
  have hξd : ∀ x, ξ x = (∑ b, h b x : ℝ) * χ x := fun x ↦ by
    have h1 := hU₁.isConjugate ψ φ hφ x
    rw [hξ, lp.coeFn_sub, Pi.sub_apply, h1]
    ring
  have hχsum : HasSum (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) (⟪χ, ξ⟫_ℂ).re := by
    have h1 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) χ ξ)
    refine h1.congr_fun fun x ↦ ?_
    rw [hξd x, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 := hV'b χ hχsum.summable
  have hn2 : ‖χ‖ = ‖ψ‖ := hUnorm ψ
  set D := ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := tsum_nonneg fun x ↦
    mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _)
  have h3 : (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re = D + E₀ * ‖χ‖ ^ 2 + (⟪χ, W χ⟫_ℂ).re +
      (⟪χ, (∑ X, V' X) χ⟫_ℂ).re := by
    have h4 : U (φ + (∑ X, V X) ψ) =
        ξ + ((E₀ : ℂ) • χ + W χ + (∑ X, V' X) χ) := by
      rw [map_add, hξ]
      change _ = _ - ((E₀ : ℂ) • χ + W χ + (∑ X, V' X) χ) + _
      rw [sub_add_cancel]
    rw [← hUin, h4, inner_add_right, inner_add_right, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.add_re, Complex.add_re,
      ← hχsum.tsum_eq]
    have h5 : ((E₀ : ℂ) * ((‖χ‖ : ℝ) : ℂ) ^ 2).re = E₀ * ‖χ‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    change _ + (((E₀ : ℂ) * ((‖χ‖ : ℝ) : ℂ) ^ 2).re + _ + _) = _
    rw [h5]
    ring
  have h6 : |(⟪χ, W χ⟫_ℂ).re| ≤ η * ‖χ‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖χ‖ * ‖W χ‖ ≤ ‖χ‖ * (η * ‖χ‖) := mul_le_mul_of_nonneg_left
          ((W.le_opNorm χ).trans (mul_le_mul_of_nonneg_right hWn (norm_nonneg _)))
            (norm_nonneg _)
      _ = _ := by ring
  have h7 : |(⟪χ, (∑ X, V' X) χ⟫_ℂ).re| ≤ r * D :=
    h2
  obtain ⟨h9, h9'⟩ := abs_le.1 h6
  obtain ⟨h10, h10'⟩ := abs_le.1 h7
  refine ⟨hχsum.summable, ?_⟩
  rw [h3, ← hn2, abs_le]
  constructor <;> linarith

/-- The rest is self-adjoint. -/
theorem isSelfAdjoint_rest [Fintype 𝔼]
    {V V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {U W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {E₀ : ℝ}
    (hU₁ : IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E₀ : ℂ) • 1 + W + ∑ X, V' X))
    (hVs : IsSelfAdjoint (∑ X, V X)) (hVs' : ∀ X, IsSelfAdjoint (V' X)) : IsSelfAdjoint W := by
  have h1 := hU₁.isSelfAdjoint hVs
  have h2 : W = (E₀ : ℂ) • 1 + W + ∑ X, V' X - (E₀ : ℂ) • 1 - ∑ X, V' X := by abel
  rw [h2]
  exact (h1.sub ((show IsSelfAdjoint (E₀ : ℂ) from Complex.conj_ofReal E₀).smul (.one _))).sub
    (isSelfAdjoint_sum _ fun X _ ↦ hVs' X)

/-- The weight of the terms of the last stage, at a smaller rate. -/
theorem IsStage.hasWeight_half [Fintype 𝔼]
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c t A u r : ℝ}
    (hs : IsStage h I J 𝒞 (c + t) A u V K v k) (ht : 0 ≤ t) (hA : A ≤ r) : HasWeight c v r := by
  have h1 : HasWeight (c + t) v r := fun e' ↦
    (hs.weight.of_le (fun X ↦ by
      nlinarith [mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card)
        (hs.bounded.nonneg X)]) e').trans hA
  exact h1.mono hs.bounded.nonneg (le_add_of_nonneg_right ht) le_rfl

/-- **The transformation from a rule for the steps.** The interaction is, up to a constant and a
small operator, a stage with creators of the size `a`, and there is a rule for the steps with the
constant `C_s`. The conclusions are those of `LGT.PatternGap.exists_transform_family`; `a₀` and
`C` depend on `κ₀` and `C_s` only. -/
theorem exists_transform_of_rule {κ₀ : ℝ} (hκ : 0 < κ₀) {Cs : ℝ} (hCs : 1 ≤ Cs) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {𝒯 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) →
        (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      HasStepRule h I J 𝒞 n₀ Cs κ₀ 𝒯 → IsSelfAdjoint (∑ X, V X) → 0 ≤ a → a ≤ a₀ →
      (∃ (e : ℝ) (R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
        (N K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ν k : Finset 𝔼 → ℝ),
        ∑ X, V X = (e : ℂ) • 1 + R + (∑ X, N X + ∑ X, (K X + star (K X))) ∧
        ‖R‖ ≤ J * (Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) ∧
        IsStage h I J 𝒞 (κ₀ - min κ₀ 1 / 4) (Cs * (16 / min κ₀ 1 * a)) a N K ν k ∧ 𝒯 N K) →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
          Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
          |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2| ≤
            C * a * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 +
              3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ^ 2) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C * a) U ∧ IsNearlyLocal 𝒞 (C * a) U ∧
        ∃ (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' : Finset 𝔼 → ℝ),
          IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E : ℂ) • 1 + W + ∑ X, V' X) ∧
          ‖W‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ∧ IsSelfAdjoint W ∧
          IsBoundedFamily h I J 𝒞 V' v' ∧ (∀ X, IsSelfAdjoint (V' X)) ∧
          (∀ X, V' X * patternCut h I X = 0) ∧ HasWeight (κ₀ / 2) v' (C * a) := by
  -- the constants
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmκ : m ≤ κ₀ := min_le_left _ _
  set δ : ℝ := m / 24 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set C : ℝ := Cs * (16 / m) + 1048 / δ ^ 2 with hC
  have hCs0 : 0 < Cs := by linarith
  have hC0 : 0 < C := by positivity
  have hC1 : 16 / m + 1048 / δ ^ 2 ≤ C :=
    add_le_add (le_mul_of_one_le_left (by positivity) hCs) le_rfl
  refine ⟨min (1 / (4 * C)) (δ ^ 2 / (153600 * Cs)), C, lt_min (by positivity) (by positivity),
    hC0.le, ?_, ?_⟩
  · calc C * min (1 / (4 * C)) (δ ^ 2 / (153600 * Cs)) ≤ C * (1 / (4 * C)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hC0.le
      _ = 1 / 4 := by field_simp
  rintro 𝔼 κ B _ _ _ h I J n₀ 𝒞 𝒯 V a hJ hn₀ hh hI hrule hVs ha0 ha
    ⟨e₁, R₁, N, K, ν, k, hVsum, hR₀, hstage, h𝒯⟩
  classical
  have ha1 : C * a ≤ 1 / 4 := by
    calc C * a ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (ha.trans (min_le_left _ _)) hC0.le
      _ = 1 / 4 := by field_simp
  have ha2' : Cs * a ≤ δ ^ 2 / 153600 := by
    calc Cs * a ≤ Cs * (δ ^ 2 / (153600 * Cs)) :=
          mul_le_mul_of_nonneg_left (ha.trans (min_le_right _ _)) hCs0.le
      _ = _ := by field_simp
  have ha2 : a ≤ δ ^ 2 / 153600 := (le_mul_of_one_le_left ha0 hCs).trans ha2'
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  set c : ℝ := κ₀ - m / 4 with hc
  have hc34 : κ₀ / 2 + 6 * δ ≤ c := by rw [hc, hδ]; linarith
  set P : ℝ := J * (Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) with hP
  have hP0 : 0 ≤ P := by positivity
  have hη : 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) = 3 * P := by rw [hP]; ring
  -- the number of steps
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 32 : ℝ) ^ n ≤ Real.exp (-(κ₀ / 2 * n₀)) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-(κ₀ / 2 * n₀)))
      (by norm_num : (1 / 32 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  obtain ⟨U, R', E, V', K', v', k', -, hs', hR', hU, hF, hQ, hN, -⟩ :=
    hstage.exists_iterate hrule h𝒯 hCs hJ hδ0 hδ1 (c' := κ₀ / 2) (by positivity) hc34
      (by rw [hδ]; linarith) (by positivity) ha0 (by
      refine le_trans (le_of_le_of_eq ?_ (show Cs * (16 / m * a) + 1048 * a / δ ^ 2 = C * a by
        rw [hC]; ring)) ha1
      gcongr
      norm_num) ha2' n
  have ha3 : a ≤ 1 := ha2.trans (by nlinarith)
  -- the size of the final `V'`
  have hA' : Cs * (16 / m * a) + 200 * a / δ ^ 2 * (1 - (1 / 2) ^ n) ≤ C * a := by
    have h1 : C * a = Cs * (16 / m * a) + 200 * a / δ ^ 2 * 1 + 848 * (a / δ ^ 2) := by
      rw [hC]; ring
    have h4 : 0 ≤ a / δ ^ 2 := by positivity
    rw [h1]
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    have h3 : 0 ≤ 200 * a / δ ^ 2 := by positivity
    nlinarith
  -- the remaining creators
  have hKn : ‖∑ X, (K' X + star (K' X))‖ ≤ P := by
    have h5 : 2 * a ≤ 1 := by nlinarith
    calc _ ≤ 2 * J * (Fintype.card 𝔼 * (a * (1 / 32) ^ n)) :=
          hs'.norm_creators_le hJ.le hI (by positivity)
      _ = J * (Fintype.card 𝔼 * (2 * a * (1 / 32) ^ n)) := by ring
      _ ≤ J * (Fintype.card 𝔼 * (1 * Real.exp (-(κ₀ / 2 * n₀)))) := by gcongr
      _ = P := by rw [one_mul]
  -- the transformation of the whole interaction
  have hU₁ := hU.add (((e₁ : ℝ) : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + R₁)
  rw [← hVsum] at hU₁
  -- the error operator
  set W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
    U * (R₁) * star U + R' + ∑ X, (K' X + star (K' X)) with hWdef
  have hUn := norm_le_one_of_mem_unitary hU.mem_unitary
  have hWn : ‖W‖ ≤ 3 * P := by
    have h1 : ‖U * (R₁) * star U‖ ≤ P := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      calc ‖U * R₁‖ * ‖U‖ ≤ ‖U * R₁‖ := mul_le_of_le_one_right (norm_nonneg _) hUn
        _ ≤ ‖U‖ * ‖R₁‖ := norm_mul_le _ _
        _ ≤ ‖R₁‖ := mul_le_of_le_one_left (norm_nonneg _) hUn
        _ ≤ P := hR₀
    have h2 : ‖R'‖ ≤ P := hR'.trans (by
      have h3 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      rw [← hP]; nlinarith)
    refine (norm_add₃_le).trans ?_
    linarith
  set E₀ : ℝ := e₁ + E with hE₀
  have hAA : U * (((e₁ : ℝ) : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + R₁) *
      star U + ((E : ℂ) • 1 + R' + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) =
        (E₀ : ℂ) • 1 + W + ∑ X, V' X := by
    rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      (Unitary.mem_iff.1 hU.mem_unitary).2, hE₀, hWdef]
    push_cast
    rw [add_smul]
    abel
  rw [hAA] at hU₁
  have hWs := isSelfAdjoint_rest hU₁ hVs hs'.isSelfAdjoint
  have hvw := hs'.hasWeight_half (by positivity) hA'
  refine ⟨U, E₀, hU.mem_unitary, hF, fun ψ hψ ↦ by
      rw [hη]; exact low_of_isEquivalent hU₁ hWn hs'.mul_pattern hψ, fun ψ φ hφ ↦ by
      rw [hη]
      exact form_of_isEquivalent hU₁ hWn hpos (fun χ hχ ↦
        (hs'.abs_inner_le hh hJ hI (by positivity) hχ).trans (mul_le_mul_of_nonneg_right hA'
          (tsum_nonneg fun x ↦ mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x)
            (sq_nonneg _)))) hφ,
    (hQ.mono_left (by linarith [hc34, hm0])).mono (by
      have h1 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      nlinarith) ?_, hN.mono ?_, W, V', v', hU₁, by rw [hη]; exact hWn, hWs,
      hs'.bounded, hs'.isSelfAdjoint, hs'.mul_pattern, hvw⟩
  · exact (transform_size hm0 hm1 ha0 (n := n)).1.trans (mul_le_mul_of_nonneg_right hC1 ha0)
  · exact (transform_size hm0 hm1 ha0 (n := n)).2.trans (mul_le_mul_of_nonneg_right hC1 ha0)

/-- **The transformation, with the transformed interaction.** The setting is that of
`LGT.PatternGap.exists_gap`. There are a unitary operator `U` and a number `E` with the properties
in `LGT.PatternGap.exists_transform_two_sided`, and `U H U* = E + ∑_b h_b + ∑_X V'_X + W`, where `W`
is self-adjoint with `‖W‖ ≤ η`, and the `V'_X ∈ 𝒞_X` are self-adjoint, vanish on the patterns of
`X`, and have bounds `v'_X` relative to the energy with `∑_{X ∋ e} e^{κ₀ |X| / 2} v'_X ≤ C a`. If
the spaces `𝒞_X` are zero for the sets `X` outside a class, the sums are over the sets in the class.
-/
theorem exists_transform_family {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
          Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
          |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2| ≤
            C * a * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 +
              3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ^ 2) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C * a) U ∧ IsNearlyLocal 𝒞 (C * a) U ∧
        ∃ (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' : Finset 𝔼 → ℝ),
          IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E : ℂ) • 1 + W + ∑ X, V' X) ∧
          ‖W‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ∧ IsSelfAdjoint W ∧
          IsBoundedFamily h I J 𝒞 V' v' ∧ (∀ X, IsSelfAdjoint (V' X)) ∧
          (∀ X, V' X * patternCut h I X = 0) ∧ HasWeight (κ₀ / 2) v' (C * a) := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_of_rule hκ (Cs := 1) le_rfl
  refine ⟨min a₀ 1, C, lt_min ha₀ one_pos, hC,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC).trans hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  classical
  refine H (𝒯 := fun _ _ ↦ True) hJ hn₀ hh hI (h𝒞.hasStepRule hJ hh hI hn₀ κ₀)
    (isSelfAdjoint_sum _ fun X _ ↦ hVs X) ha0
    (ha.trans (min_le_left _ _)) ?_
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  -- the parts of the interaction
  choose e R N hTe hR0 hRn hNm hNs hNP hNc using fun X ↦
    h𝒞.exists_parts hJ (hV.mem X) (hVs X) (hV.nonneg X) (hV.column X)
  set c : ℝ := κ₀ - m / 4 with hc
  have hstage : IsStage h I J 𝒞 c (1 * (16 / m * a)) a N (fun X ↦ creatorPart h I X (V X))
      (fun X ↦ 2 * v X) v :=
    { bounded := ⟨hNm, fun X ↦ mul_nonneg zero_le_two (hV.nonneg X), hNc⟩
      isSelfAdjoint := hNs
      mul_pattern := hNP
      weight := by
        have h1 := (hw.const_mul (r := 2) (by norm_num)).one_add_card_mul (δ := m / 4)
          (fun X ↦ mul_nonneg zero_le_two (hV.nonneg X)) (by positivity) (by linarith)
          (by positivity)
        refine fun e' ↦ (h1 e').trans (le_of_eq ?_)
        field_simp; ring
      creator_mem := fun X ↦ h𝒞.creatorPart_mem (hV.mem X)
      creator_mul := fun X ↦ creatorPart_mul_patternCut
      mul_creator := fun X ↦ patternCut_mul_creatorPart
      creator_nonneg := hV.nonneg
      creator_column := fun X ↦ hasColumn_creatorPart hJ.le (hV.column X)
      creator_weight := hw.mono hV.nonneg (by rw [hc]; linarith) le_rfl }
  refine ⟨∑ X, e X, ∑ X, R X, N, _, _, v, ?_, ?_, hstage, trivial⟩
  · rw [Finset.sum_congr rfl fun X _ ↦ hTe X]
    simp only [Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_smul]
    abel
  · exact norm_sum_remainder_le hκ.le hJ.le hn₀ hV.nonneg hR0 hRn
      fun e' ↦ (hw e').trans (ha.trans (min_le_right _ _))

/-- **The transformation, with bounds on both sides.** The setting is that of
`LGT.PatternGap.exists_gap`. There are a unitary operator `U` and a number `E` such that `U`
preserves the closed spaces that all `𝒞_X` preserve and the domain of `H₀`, `H` is `E` up to `η` on
the functions that `U` maps to the functions on the patterns, `U` is quasi-local and nearly local,
and `|⟨ψ, H ψ⟩ - E ‖ψ‖² - ⟨U ψ, H₀ U ψ⟩| ≤ C a ⟨U ψ, H₀ U ψ⟩ + η ‖ψ‖²` in the domain of `H`. -/
theorem exists_transform_two_sided {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
          Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
          |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2| ≤
            C * a * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 +
              3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ^ 2) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C * a) U ∧ IsNearlyLocal 𝒞 (C * a) U ∧
        ∃ A', IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) A' := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_family hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  obtain ⟨U, E, hU, hF, hlow, hform, hQ, hN, _, _, _, hUeq, -⟩ :=
    H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  exact ⟨U, E, hU, hF, hlow, hform, hQ, hN, _, hUeq⟩

/-- **The transformation.** The setting is that of `LGT.PatternGap.exists_gap`. There are a unitary
operator `U` and a number `E` such that `U` preserves the closed spaces that all `𝒞_X` preserve, `H`
is `E` up to `η` on the functions that `U` maps to the functions on the patterns, `U` is
quasi-local and nearly local, and
`(1 - C a) ⟨U ψ, H₀ U ψ⟩ ≤ ⟨ψ, H ψ⟩ - E ‖ψ‖² + η ‖ψ‖²` in the domain of `H`. -/
theorem exists_transform {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
          Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
          (1 - C * a) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 ≤
            (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 +
              3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ^ 2) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C * a) U ∧ IsNearlyLocal 𝒞 (C * a) U := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_two_sided hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  obtain ⟨U, E, hU, hF, hlow, hform, hQ, hN, -⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  refine ⟨U, E, hU, hF, hlow, fun ψ φ hφ ↦ ⟨(hform ψ φ hφ).1, ?_⟩, hQ, hN⟩
  have h1 := (abs_le.1 (hform ψ φ hφ).2).1
  linarith

/-- **The properties of the transformation** `U` of `LGT.PatternGap.exists_transform_two_sided`,
with the energy `E`, the error `η` and the size `r`. -/
structure IsTransform [Fintype 𝔼] (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (κ₀ η r : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ) : Prop where
  mem_unitary : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
  /-- `U` preserves the closed spaces that all `𝒞_X` preserve. -/
  map_mem : ∀ F : Submodule ℂ (ConfigL2 𝔼 κ), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
    (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F
  /-- The operator is `E` up to `η` on the functions that `U` maps to the patterns. -/
  low : ∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ, ‖φ‖ ≤ η * ‖ψ‖ ∧
    ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x
  /-- The form of the operator. -/
  form : ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
    Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
    |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2| ≤
      r * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 + η * ‖ψ‖ ^ 2
  isQuasiLocal : IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) r U
  isNearlyLocal : IsNearlyLocal 𝒞 r U

/-- **The ground states, the gap and the local observables from the transformation**: the lower
bound of the operator, the gap above the functions on the patterns, and the bounds of the local
observables that vanish on the patterns. -/
theorem IsTransform.gap_observable [Fintype 𝔼]
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {κ₀ η r E : ℝ}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : IsTransform h I J 𝒞 V κ₀ η r U E) (hκ : 0 < κ₀)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hCa0 : 0 ≤ r) (ha1 : r ≤ 1 / 4) :
    (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
      (E - η) * ‖ψ‖ ^ 2 ≤ (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re) ∧
    (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)) (Δ₀ : ℝ), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ x, (∀ b, h b x = 0) → χ x = 0) →
        Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
          Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      ∀ ψ ∈ F, (∀ x, (∀ b, h b x = 0) → U ψ x = 0) → ∀ φ : ConfigL2 𝔼 κ,
        (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
        (E + (1 - r) * Δ₀ - η) * ‖ψ‖ ^ 2 ≤ (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re) ∧
    ∀ (X₀ : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (α : ℝ), X₀.Nonempty → A ∈ 𝒞 X₀ →
      IsSelfAdjoint A → 0 ≤ α → HasEnergyColumn h I J X₀ A α → A * patternCut h I X₀ = 0 →
      ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
        |(⟪ψ, A ψ⟫_ℂ).re| ≤ α * Real.exp (κ₀ * X₀.card) * (r * J * ‖ψ‖ ^ 2 +
          3 * ((⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 + η * ‖ψ‖ ^ 2)) := by
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hT.mem_unitary).1
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    have h1 : ⟪U ψ, U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact congrArg _ (hU2 ψ)
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]
  have hform : ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
      Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
      (1 - r) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 ≤
        (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 + η * ‖ψ‖ ^ 2 := fun ψ φ hφ ↦ by
    obtain ⟨h1, h2⟩ := hT.form ψ φ hφ
    exact ⟨h1, by linarith [(abs_le.1 h2).1]⟩
  refine ⟨fun ψ φ hφ ↦ ?_, fun F Δ₀ hFc hF' hΔ₀ hgap ψ hψF hψ φ hφ ↦ ?_,
    fun X₀ A α hX₀ hA hAs hα hAα hAP ψ φ hφ ↦ ?_⟩
  · -- the lower bound
    have h1 : 0 ≤ (1 - r) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 :=
      mul_nonneg (by linarith) (tsum_nonneg fun x ↦
        mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _))
    linarith [(hform ψ φ hφ).2]
  · -- the gap
    obtain ⟨h1, h2⟩ := hform ψ φ hφ
    have h3 := hgap (U ψ) (hT.map_mem F hFc hF' ψ hψF) hψ h1
    rw [hUnorm] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - r)
    linarith
  · -- the local observables
    obtain ⟨hD, hDle⟩ := hform ψ φ hφ
    set χ := U ψ with hχ
    set D := ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 with hDdef
    set Y := (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 + η * ‖ψ‖ ^ 2 with hY
    have hD0 : 0 ≤ D := tsum_nonneg fun x ↦
      mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _)
    have hDY : D ≤ 4 / 3 * Y := by nlinarith
    set ε := Real.exp (κ₀ * X₀.card) with hε
    have hε1 : 1 ≤ ε := Real.one_le_exp (by positivity)
    have h6 := hT.isQuasiLocal.abs_inner_le hJ hh hT.mem_unitary (by positivity) hCa0 hX₀ hA
      hAs hα hAα hAP hD
    have hY0 : 0 ≤ Y := by linarith
    have hJψ : 0 ≤ J * ‖ψ‖ ^ 2 := by positivity
    have h7 : D ≤ ε * D := le_mul_of_one_le_left hD0 hε1
    have h8 : r * ε * D ≤ 1 / 4 * (ε * D) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ha1 (by positivity)
    have h9 : ε * D ≤ ε * (4 / 3 * Y) := mul_le_mul_of_nonneg_left hDY (by positivity)
    have h10 : 0 ≤ ε * Y := by positivity
    refine h6.trans ?_
    rw [mul_assoc α]
    refine mul_le_mul_of_nonneg_left ?_ hα
    linarith

/-- **The ground states, the gap and the local observables.** For every `κ₀ > 0` there
are `a₀ > 0` and `C ≥ 0` with `C a₀ ≤ 1` and the following property. Let `h_b ≥ 0` be finitely many
energies of the configurations of finitely many sites, with values in `{0} ∪ [J, ∞)`, where `h_b`
depends on a nonempty set `I_b` of sites, and let `𝒞_X` be spaces of local operators as in
`LGT.PatternGap.IsPatternSpace`: operators on fewer than `n₀` sites are constant on the patterns.
Let `V_X ∈ 𝒞_X` be self-adjoint with the bounds `v_X` relative to the energy
(`LGT.PatternGap.HasEnergyColumn`), and `∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ a ≤ a₀` for every site `e`. Let
`H = ∑_b h_b + ∑_X V_X` and `η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`. Then there are a unitary operator `U` and
a number `E` such that

* `U` preserves the closed spaces that all `𝒞_X` preserve;
* `⟨ψ, H ψ⟩ ≥ (E - η) ‖ψ‖²` in the domain of `H`;
* if `U ψ` vanishes outside the patterns, then `‖H ψ - E ψ‖ ≤ η ‖ψ‖`;
* if `U ψ` vanishes on the patterns and `ψ` is in the domain of `H`, then
  `⟨ψ, H ψ⟩ ≥ (E + (1 - C a) Δ₀ - η) ‖ψ‖²`, for every lower bound `Δ₀ ≥ 0` of `∑_b h_b` on the
  functions that vanish on the patterns. If `ψ` is in a closed space `F` that all `𝒞_X` preserve,
  a lower bound `Δ₀` on the functions in `F` is enough;
* if `A ∈ 𝒞_{X₀}` is self-adjoint, vanishes on the patterns of `X₀ ≠ ∅` and has the bound `α`
  relative to the energy, then for all `ψ` in the domain of `H`
  `|⟨ψ, A ψ⟩| ≤ α e^{κ₀ |X₀|} (C a J ‖ψ‖² + 3 (⟨ψ, H ψ⟩ - E ‖ψ‖² + η ‖ψ‖²))`;
* `U` is nearly local: `‖U A - A U‖ ≤ C a |X₀| ‖A‖` for every bounded `A` that commutes with the
  operators of the sets that do not meet `X₀` (`LGT.PatternGap.IsNearlyLocal`). -/
theorem exists_gap_observable {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
          (E - 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) * ‖ψ‖ ^ 2 ≤
            (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)) (Δ₀ : ℝ), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → 0 ≤ Δ₀ →
          (∀ χ ∈ F, (∀ x, (∀ b, h b x = 0) → χ x = 0) →
            Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
              Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
          ∀ ψ ∈ F, (∀ x, (∀ b, h b x = 0) → U ψ x = 0) → ∀ φ : ConfigL2 𝔼 κ,
            (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
            (E + (1 - C * a) * Δ₀ - 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) *
              ‖ψ‖ ^ 2 ≤ (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re) ∧
        (∀ (X₀ : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (α : ℝ), X₀.Nonempty → A ∈ 𝒞 X₀ →
          IsSelfAdjoint A → 0 ≤ α → HasEnergyColumn h I J X₀ A α → A * patternCut h I X₀ = 0 →
          ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
            |(⟪ψ, A ψ⟫_ℂ).re| ≤ α * Real.exp (κ₀ * X₀.card) * (C * a * J * ‖ψ‖ ^ 2 +
              3 * ((⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 +
                3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ^ 2))) ∧
        IsNearlyLocal 𝒞 (C * a) U := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_two_sided hκ
  refine ⟨a₀, C, ha₀, hC, hCa.trans (by norm_num), ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  obtain ⟨U, E, hU, hF, hlow, hform, hQ, hN, -⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  have hT : IsTransform h I J 𝒞 V κ₀ _ (C * a) U E := ⟨hU, hF, hlow, hform, hQ, hN⟩
  obtain ⟨h1, h2, h3⟩ := hT.gap_observable hκ hJ hh (mul_nonneg hC ha0)
    ((mul_le_mul_of_nonneg_left ha hC).trans hCa)
  exact ⟨U, E, hU, hF, h1, hlow, h2, h3, hN⟩

/-- **The ground states and the gap above several patterns are stable.** For every `κ₀ > 0` there
are `a₀ > 0` and `C ≥ 0` with `C a₀ ≤ 1` and the following property. Let `h_b ≥ 0` be finitely many
energies of the configurations of finitely many sites, with values in `{0} ∪ [J, ∞)`, where `h_b`
depends on a nonempty set `I_b` of sites, and let `𝒞_X` be spaces of local operators as in
`LGT.PatternGap.IsPatternSpace`: operators on fewer than `n₀` sites are constant on the patterns.
Let `V_X ∈ 𝒞_X` be self-adjoint with the bounds `v_X` relative to the energy
(`LGT.PatternGap.HasEnergyColumn`), and `∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ a ≤ a₀` for every site `e`. Let
`H = ∑_b h_b + ∑_X V_X` and `η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`. Then there are a unitary operator `U` and
a number `E` such that

* if `U ψ` vanishes outside the patterns, then `‖H ψ - E ψ‖ ≤ η ‖ψ‖`;
* if `U ψ` vanishes on the patterns and `ψ` is in the domain of `H`, then
  `⟨ψ, H ψ⟩ ≥ (E + (1 - C a) Δ₀ - η) ‖ψ‖²`, for every lower bound `Δ₀ ≥ 0` of `∑_b h_b` on the
  functions that vanish on the patterns. If `ψ` is in a closed space `F` that all `𝒞_X` preserve,
  a lower bound `Δ₀` on the functions in `F` is enough. -/
theorem exists_gap {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        ∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)) (Δ₀ : ℝ), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → 0 ≤ Δ₀ →
          (∀ χ ∈ F, (∀ x, (∀ b, h b x = 0) → χ x = 0) →
            Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
              Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
          ∀ ψ ∈ F, (∀ x, (∀ b, h b x = 0) → U ψ x = 0) → ∀ φ : ConfigL2 𝔼 κ,
            (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
            (E + (1 - C * a) * Δ₀ - 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) *
              ‖ψ‖ ^ 2 ≤ (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re := by
  obtain ⟨a₀, C, h1, h2, h3, h4⟩ := exists_gap_observable hκ
  refine ⟨a₀, C, h1, h2, h3, fun hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha ↦ ?_⟩
  obtain ⟨U, E, k1, -, -, k2, k3, -⟩ := h4 hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  exact ⟨U, E, k1, k2, k3⟩

end PatternGap

end LGT

end
