/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SecondOrderStep

/-!
# The second order of perturbation theory from the local terms

Let `H = H₀ + B`, `B = ∑_X V_X`, be above one pattern `p`. The step of the block-diagonalization
gives the terms `N₀ = ∑_X N(V_X)` and `N₁` (`LGT.PatternGap.secondPart`). For states `φ`, `ψ` with
the same energy `H₀ = ε`

* `⟨φ, N₀ ψ⟩ = ⟨φ, B ψ⟩ - ⟨p, B p⟩ ⟨φ, ψ⟩` (`LGT.PatternGap.inner_sum_normalPart`);
* `⟨φ, N₁ ψ⟩ - ⟨N₀ φ, R N₀ ψ⟩ = - ⟨B φ, R B ψ⟩ + ⟨B p, R₀ B p⟩ ⟨φ, ψ⟩`
  (`LGT.PatternGap.inner_secondPart_sub`),

where `R` is the function `(H₀ - ε)⁻¹`, zero for `H₀ = ε`, and `R₀` the one for `ε = 0`. So the
local terms give the formula of Rayleigh and Schrödinger for the energy above that of the ground
state.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ε : ℝ}

omit [Fintype 𝔼] in
/-- **A creator on `X` raises the energy** by the energy in `X` of the new configuration. -/
theorem energy_of_creator (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) {X : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : IsAdmissible h I X A)
    (hAP : A * patternCut h I X = A) (hPA : patternCut h I X * A = 0) {x y : 𝔼 → κ}
    (hxy : A (ketL2 y) x ≠ 0) :
    ∑ b, h b x - ∑ b, h b y = labelEnergy (energyLabel h I X x) ∧
      0 < labelEnergy (energyLabel h I X x) := by
  classical
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have h1 : energyLabel h I X y = 0 := by
    by_contra h2
    refine hxy ?_
    rw [← hAP]
    change A (patternCut h I X (ketL2 y)) x = 0
    rw [patternCut_ketL2, ite_eq_right h2, map_zero]
    rfl
  have h2 : energyLabel h I X x ≠ 0 := fun h2 ↦ hxy (by
    have h3 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T (ketL2 y) x) hPA
    change labelCut (energyLabel h I X) 0 (A (ketL2 y)) x = 0 at h3
    rwa [labelCut_apply, ite_eq_left h2] at h3)
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_sub_distrib, labelEnergy]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : I b ⊆ X
    · have h3 := congrFun h1 b
      simp only [energyLabel, hb, ite_true, Pi.zero_apply] at h3 ⊢
      rw [h3, sub_zero, abs_of_nonneg (hpos b x)]
    · simp only [energyLabel, hb, ite_false, abs_zero]
      rw [hA b hb x y hxy, sub_self]
  · rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h3 | h3
    · exact absurd h3 h2
    · exact hJ.trans_le h3

omit [Fintype 𝔼] in
/-- A family of creators and its adjoints do not connect states of the same energy. -/
theorem creator_apply_eq_zero (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) {X : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : IsAdmissible h I X A)
    (hAP : A * patternCut h I X = A) (hPA : patternCut h I X * A = 0) {x y : 𝔼 → κ}
    (hxy : ∑ b, h b x = ∑ b, h b y) : (A + star A) (ketL2 y) x = 0 := by
  have h1 : ∀ {x y : 𝔼 → κ}, ∑ b, h b x = ∑ b, h b y → A (ketL2 y) x = 0 := fun {x y} hxy ↦ by
    by_contra h2
    have h3 := energy_of_creator hh hJ hA hAP hPA h2
    linarith
  change A (ketL2 y) x + star A (ketL2 y) x = 0
  rw [h1 hxy, star_ketL2_apply, h1 hxy.symm, star_zero, add_zero]

omit [Fintype 𝔼] in
/-- **The generator is the inverse of the energy difference times the creators.** -/
theorem generator_ketL2_apply (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) {X : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : IsAdmissible h I X A)
    (hAP : A * patternCut h I X = A) (hPA : patternCut h I X * A = 0) (x y : 𝔼 → κ) :
    (invEnergy h I X J hJ hh * A - star (invEnergy h I X J hJ hh * A)) (ketL2 y) x =
      ((∑ b, h b x - ∑ b, h b y)⁻¹ : ℝ) * (A + star A) (ketL2 y) x := by
  have h1 : ∀ x y : 𝔼 → κ, (invEnergy h I X J hJ hh * A) (ketL2 y) x =
      ((∑ b, h b x - ∑ b, h b y)⁻¹ : ℝ) * A (ketL2 y) x := fun x y ↦ by
    change ((labelEnergy (energyLabel h I X x))⁻¹ : ℝ) * A (ketL2 y) x = _
    by_cases h2 : A (ketL2 y) x = 0
    · rw [h2, mul_zero, mul_zero]
    · rw [(energy_of_creator hh hJ hA hAP hPA h2).1]
  change (invEnergy h I X J hJ hh * A) (ketL2 y) x -
    star (invEnergy h I X J hJ hh * A) (ketL2 y) x = _ * (A (ketL2 y) x + star A (ketL2 y) x)
  rw [star_ketL2_apply, star_ketL2_apply, h1, h1, star_mul', Complex.star_def, Complex.conj_ofReal, mul_add,
    ← neg_sub (∑ b, h b x) (∑ b, h b y), inv_neg]
  push_cast
  ring

/-- An operator that is known on the basis vectors, on the states of one energy. -/
theorem apply_eq_of_ketL2 {X : Type*} {d : X → ℝ} {A G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {f : ℝ → ℝ} (hA : ∀ x y, A (ketL2 y) x = (f (d x - d y) : ℂ) * G (ketL2 y) x)
    {ψ : ℓ²(X, ℂ)} (hψ : ∀ x, ψ x ≠ 0 → d x = ε) (x : X) :
    A ψ x = (f (d x - ε) : ℂ) * G ψ x := by
  have h1 := hasSum_apply_ketL2 A ψ x
  have h2 := (hasSum_apply_ketL2 G ψ x).mul_left (f (d x - ε) : ℂ)
  refine h1.unique (h2.congr_fun fun y ↦ ?_)
  by_cases hy : ψ y = 0
  · simp [hy]
  · rw [hA, hψ y hy]
    ring

/-! ### The sums of the terms -/

section Sums

omit [Fintype B] in
/-- The sum of the normal parts. -/
theorem sum_normalPart (p : 𝔼 → κ) : ∑ X, normalPart h I p X (V X) =
    ∑ X, V X - ⟪(ketL2 p : ConfigL2 𝔼 κ), (∑ X, V X) (ketL2 p)⟫_ℂ • 1 -
      ∑ X, (creatorPart h I X (V X) + star (creatorPart h I X (V X))) := by
  simp only [normalPart, Finset.sum_sub_distrib]
  rw [_root_.sum_apply, inner_sum, Finset.sum_smul]

variable (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)

omit [Fintype B] [DecidableEq 𝔼] in
/-- States of the same energy have no matrix elements of an operator that connects different energies
only. -/
theorem inner_eq_zero_of_apply {X : Type*} {d : X → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : ∀ x y, d x = d y → A (ketL2 y) x = 0) {φ ψ : ℓ²(X, ℂ)} (hφ : ∀ x, φ x ≠ 0 → d x = ε)
    (hψ : ∀ x, ψ x ≠ 0 → d x = ε) : ⟪φ, A ψ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : φ x = 0
  · rw [hx, inner_zero_left]
  · have h1 : A ψ x = 0 := (hasSum_apply_ketL2 A ψ x).unique ((hasSum_zero).congr_fun fun y ↦ by
      by_cases hy : ψ y = 0
      · simp [hy]
      · rw [hA x y ((hφ x hx).trans (hψ y hy).symm), mul_zero])
    rw [h1, inner_zero_right]

omit [Fintype B] in
theorem sum_normalPart_apply (p : 𝔼 → κ) (ψ : ConfigL2 𝔼 κ) :
    (∑ X, normalPart h I p X (V X)) ψ =
      (∑ X, V X) ψ - ⟪(ketL2 p : ConfigL2 𝔼 κ), (∑ X, V X) (ketL2 p)⟫_ℂ • ψ -
        (∑ X, (creatorPart h I X (V X) + star (creatorPart h I X (V X)))) ψ := by
  rw [sum_normalPart]
  rfl

/-- The algebra of the second order: `B = N + e + C`, and the generator `S` is `R C` on `φ` and
`ψ`. -/
theorem inner_second_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S N C T R : E →L[ℂ] E} {e : ℂ} {φ ψ : E} (hS : star S = -S)
    (hN : IsSelfAdjoint N) (hC : IsSelfAdjoint C) (hR : IsSelfAdjoint R)
    (hTφ : T φ = N φ + e • φ + C φ) (hTψ : T ψ = N ψ + e • ψ + C ψ) (hSφ : S φ = R (C φ))
    (hSψ : S ψ = R (C ψ)) (hRφ : R φ = 0) (hRψ : R ψ = 0) :
    ⟪φ, (S * N - N * S) ψ⟫_ℂ + ⟪φ, ((2⁻¹ : ℂ) • (S * C - C * S)) ψ⟫_ℂ - ⟪N φ, R (N ψ)⟫_ℂ =
      -⟪T φ, R (T ψ)⟫_ℂ := by
  have hadj : ∀ {A : E →L[ℂ] E}, IsSelfAdjoint A → ∀ x y, ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ :=
    fun {A} hA x y ↦ by
      conv_lhs => rw [← hA.star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
  have hSadj : ∀ x y, ⟪x, S y⟫_ℂ = -⟪S x, y⟫_ℂ := fun x y ↦ by
    have h1 : ⟪S x, y⟫_ℂ = ⟪x, star S y⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, hS]
    change _ = -⟪x, -(S y)⟫_ℂ
    rw [inner_neg_right, neg_neg]
  have h1 : ⟪φ, (S * N - N * S) ψ⟫_ℂ = -⟪C φ, R (N ψ)⟫_ℂ - ⟪N φ, R (C ψ)⟫_ℂ := by
    change ⟪φ, S (N ψ) - N (S ψ)⟫_ℂ = _
    rw [inner_sub_right, hSadj, hadj hN φ, hSφ, hSψ, ← hadj hR (C φ)]
  have h2 : ⟪φ, ((2⁻¹ : ℂ) • (S * C - C * S)) ψ⟫_ℂ = -⟪C φ, R (C ψ)⟫_ℂ := by
    change ⟪φ, (2⁻¹ : ℂ) • (S (C ψ) - C (S ψ))⟫_ℂ = _
    rw [inner_smul_right, inner_sub_right, hSadj, hadj hC φ, hSφ, hSψ, ← hadj hR (C φ)]
    ring
  have h3 : ∀ x, ⟪φ, R x⟫_ℂ = 0 := fun x ↦ by rw [hadj hR, hRφ, inner_zero_left]
  rw [h1, h2, hTφ, hTψ, map_add, map_add, map_smul, hRψ, smul_zero, add_zero]
  simp only [inner_add_left, inner_add_right, inner_smul_left, h3, mul_zero, add_zero]
  ring

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] in
/-- A real function of the configurations is self-adjoint. -/
theorem isSelfAdjoint_of_apply {X : Type*} {G : X → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : ∀ ψ x, A ψ x = (G x : ℂ) * ψ x) : IsSelfAdjoint A := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [star_ketL2_apply, hA, hA, star_mul', Complex.star_def, Complex.conj_ofReal, ketL2_apply,
    ketL2_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] in
theorem resolvent_eq_zero {X : Type*} {d : X → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : ∀ ψ x, A ψ x = ((d x - ε)⁻¹ : ℝ) * ψ x) {ψ : ℓ²(X, ℂ)}
    (hψ : ∀ x, ψ x ≠ 0 → d x = ε) : A ψ = 0 := lp.ext (funext fun x ↦ by
  rw [hA]
  by_cases hx : ψ x = 0
  · rw [hx, mul_zero]; rfl
  · rw [hψ x hx, sub_self, inv_zero, Complex.ofReal_zero, zero_mul]; rfl)

include h𝒞 hJ hh

/-- The sum of creators and their adjoints between states of the same energy. -/
theorem inner_sum_creators (hK : ∀ X, K X ∈ 𝒞 X) (hKP : ∀ X, K X * patternCut h I X = K X)
    (hPK : ∀ X, patternCut h I X * K X = 0) {φ ψ : ConfigL2 𝔼 κ}
    (hφ : ∀ x, φ x ≠ 0 → ∑ b, h b x = ε) (hψ : ∀ x, ψ x ≠ 0 → ∑ b, h b x = ε) :
    ⟪φ, (∑ X, (K X + star (K X))) ψ⟫_ℂ = 0 := by
  rw [_root_.sum_apply, inner_sum]
  exact Finset.sum_eq_zero fun X _ ↦ inner_eq_zero_of_apply (d := fun x ↦ ∑ b, h b x)
    (fun x y hxy ↦ creator_apply_eq_zero hh hJ (h𝒞.admissible X _ (hK X)) (hKP X) (hPK X) hxy)
      hφ hψ

/-- **The generator on the states of one energy.** -/
theorem generator_apply (hK : ∀ X, K X ∈ 𝒞 X) (hKP : ∀ X, K X * patternCut h I X = K X)
    (hPK : ∀ X, patternCut h I X * K X = 0) {ψ : ConfigL2 𝔼 κ}
    (hψ : ∀ x, ψ x ≠ 0 → ∑ b, h b x = ε) (x : 𝔼 → κ) :
    (∑ X, stepGenerator (fun Z ↦ invEnergy h I Z J hJ hh * K Z) X) ψ x =
      ((∑ b, h b x - ε)⁻¹ : ℝ) * (∑ X, (K X + star (K X))) ψ x := by
  rw [_root_.sum_apply, _root_.sum_apply, lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply,
    Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ ↦ apply_eq_of_ketL2 (d := fun x ↦ ∑ b, h b x)
    (f := fun t ↦ t⁻¹) (fun x y ↦ generator_ketL2_apply hh hJ (h𝒞.admissible X _ (hK X)) (hKP X)
      (hPK X) x y) hψ x

/-- **The sum of the normal parts** between states of the same energy: the operator without its
value in the pattern. -/
theorem inner_sum_normalPart (hV : ∀ X, V X ∈ 𝒞 X) (p : 𝔼 → κ) {φ ψ : ConfigL2 𝔼 κ}
    (hφ : ∀ x, φ x ≠ 0 → ∑ b, h b x = ε) (hψ : ∀ x, ψ x ≠ 0 → ∑ b, h b x = ε) :
    ⟪φ, (∑ X, normalPart h I p X (V X)) ψ⟫_ℂ =
      ⟪φ, (∑ X, V X) ψ⟫_ℂ - ⟪(ketL2 p : ConfigL2 𝔼 κ), (∑ X, V X) (ketL2 p)⟫_ℂ * ⟪φ, ψ⟫_ℂ := by
  have h1 := inner_sum_creators h𝒞 hJ hh (K := fun X ↦ creatorPart h I X (V X))
    (fun X ↦ h𝒞.creatorPart_mem (hV X)) (fun X ↦ creatorPart_mul_patternCut)
      (fun X ↦ patternCut_mul_creatorPart) hφ hψ
  rw [sum_normalPart_apply, inner_sub_right, inner_sub_right, inner_smul_right, h1, sub_zero]

/-- **The second order of perturbation theory from the local terms.** Here `N₀ = ∑_X N(V_X)` is the
sum of the normal parts, `N₁` the sum of the terms of `LGT.PatternGap.secondPart`, `B = ∑_X V_X`,
and `φ`, `ψ` are states of the energy `ε`. -/
theorem inner_secondPart_sub (hn₀ : Fintype.card 𝔼 < n₀) {p : 𝔼 → κ} (hp : ∀ b, h b p = 0)
    {v : Finset 𝔼 → ℝ} (hI : ∀ b, (I b).Nonempty) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) {R R₀ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hR : ∀ ψ x, R ψ x = ((∑ b, h b x - ε)⁻¹ : ℝ) * ψ x)
    (hR₀ : ∀ ψ x, R₀ ψ x = ((∑ b, h b x)⁻¹ : ℝ) * ψ x) {φ ψ : ConfigL2 𝔼 κ}
    (hφ : ∀ x, φ x ≠ 0 → ∑ b, h b x = ε) (hψ : ∀ x, ψ x ≠ 0 → ∑ b, h b x = ε) :
    ⟪φ, (∑ X, secondPart h I hJ hh p (fun X ↦ normalPart h I p X (V X))
        (fun X ↦ creatorPart h I X (V X)) X) ψ⟫_ℂ -
      ⟪(∑ X, normalPart h I p X (V X)) φ, R ((∑ X, normalPart h I p X (V X)) ψ)⟫_ℂ =
      -⟪(∑ X, V X) φ, R ((∑ X, V X) ψ)⟫_ℂ +
        ⟪(∑ X, V X) (ketL2 p), R₀ ((∑ X, V X) (ketL2 p))⟫_ℂ * ⟪φ, ψ⟫_ℂ := by
  classical
  obtain ⟨hNb, hNs, hNP⟩ := h𝒞.normalPart_family hJ hp hn₀ hV hVs
  set N := fun X ↦ normalPart h I p X (V X) with hNdef
  set K := fun X ↦ creatorPart h I X (V X) with hKdef
  have hKm : ∀ X, K X ∈ 𝒞 X := fun X ↦ h𝒞.creatorPart_mem (hV.mem X)
  have hKP : ∀ X, K X * patternCut h I X = K X := fun X ↦ creatorPart_mul_patternCut
  have hPK : ∀ X, patternCut h I X * K X = 0 := fun X ↦ patternCut_mul_creatorPart
  have hKs : ∀ X, IsSelfAdjoint (K X + star (K X)) := fun X ↦ IsSelfAdjoint.add_star_self _
  set O₀ := fun Z ↦ invEnergy h I Z J hJ hh * K Z with hO₀def
  -- the creators, without a weight
  set r : ℝ := (∑ e : 𝔼, ∑ X with e ∈ X, Real.exp (0 * X.card) * (v X * J)) / (2 * J) with hr
  have hO₀ : HasCreators h I J 𝒞 0 O₀ r := hasCreators_invEnergy h𝒞 hJ hh hKm hKP
    (l := fun X ↦ v X * J) (fun X ↦ hasColumn_creatorPart hJ.le (hV.column X)) fun e ↦ by
      have h1 : 2 * (J * r) = ∑ e : 𝔼, ∑ X with e ∈ X, Real.exp (0 * X.card) * (v X * J) := by
        rw [hr]; field_simp
      rw [h1]
      exact Finset.single_le_sum
        (f := fun e : 𝔼 ↦ ∑ X with e ∈ X, Real.exp (0 * X.card) * (v X * J))
        (fun e _ ↦ Finset.sum_nonneg fun X _ ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (hV.nonneg X) hJ.le)) (Finset.mem_univ e)
  obtain ⟨hSm, hSs, o, ho0, hSo, -⟩ := hO₀.raise hJ hh h𝒞
  obtain ⟨hOm, hPO, t, hOc, -⟩ := hO₀
  -- the terms that create energy in the first commutator
  have hNa : ∀ X, IsAdmissible h I X (N X) := fun X ↦ h𝒞.admissible X _ (hNb.mem X)
  have hPN : ∀ X, patternCut h I X * N X = 0 := fun X ↦ by
    have h1 := congrArg star (hNP X)
    rwa [star_mul, star_patternCut, (hNs X).star_eq, star_zero] at h1
  have hLm := linearTerm_mem hJ hh hI hNa hNb.column hNb.nonneg hNP hOc (𝒞 := 𝒞)
    (fun X Y hXY T hT ↦ by
      refine h𝒞.mul_cut ?_
      rw [Finset.union_comm]
      exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hNb.mem Y) _ hT) hOm
  have hL := inner_sum_creators h𝒞 hJ hh hLm (linearTerm_mul_patternCut N O₀)
    (patternCut_mul_linearTerm hPN O₀) hφ hψ
  -- the second commutator
  have hKb : IsBoundedFamily h I J 𝒞 (fun Z ↦ K Z + star (K Z)) fun Z ↦ 2 * v Z :=
    ⟨fun Z ↦ Submodule.add_mem _ (hKm Z) (h𝒞.star_mem Z _ (hKm Z)),
      fun Z ↦ mul_nonneg zero_le_two (hV.nonneg Z), fun Z ↦ by
        have h1 := hasColumn_star (hKP Z) (mul_nonneg (hV.nonneg Z) hJ.le) (g := 1) zero_le_one
          (hasColumn_creatorPart hJ.le (hV.column Z))
        refine (HasColumn.add (hasColumn_creatorPart hJ.le (hV.column Z)) h1
          fun _ ↦ zero_le_one).mono fun l ↦ ?_
        rw [Pi.one_apply, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hV.nonneg Z)]⟩
  have hcm := (hKb.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo).mem
  set St := ∑ X, stepGenerator O₀ X with hSt
  set Nt := ∑ X, N X with hNt
  set Ct := ∑ X, (K X + star (K X)) with hCt
  have hG : ∑ X, (2⁻¹ : ℂ) • commFamily (stepGenerator O₀) (fun Z ↦ K Z + star (K Z)) X =
      (2⁻¹ : ℂ) • (St * Ct - Ct * St) := by
    rw [← Finset.smul_sum, sum_commFamily h𝒞.toIsLocalSpace hSm hKb.mem]
    rfl
  have hfirst : ∑ X, stepFirst h I N O₀ X = (St * Nt - Nt * St) +
      ∑ X, (linearTerm h I N O₀ X + star (linearTerm h I N O₀ X)) := by
    simp only [stepFirst, Finset.sum_add_distrib]
    rw [sum_commFamily h𝒞.toIsLocalSpace hSm hNb.mem]
    rfl
  have hStar : star St = -St := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ hSs X
  have hNt' : IsSelfAdjoint Nt := isSelfAdjoint_sum _ fun X _ ↦ hNs X
  have hCt' : IsSelfAdjoint Ct := isSelfAdjoint_sum _ fun X _ ↦ hKs X
  -- the second order for two states of the same energy
  have key : ∀ {ε : ℝ} {R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {φ ψ : ConfigL2 𝔼 κ},
      (∀ ψ x, R ψ x = ((∑ b, h b x - ε)⁻¹ : ℝ) * ψ x) → (∀ x, φ x ≠ 0 → ∑ b, h b x = ε) →
      (∀ x, ψ x ≠ 0 → ∑ b, h b x = ε) →
      ⟪φ, (St * Nt - Nt * St) ψ⟫_ℂ + ⟪φ, ((2⁻¹ : ℂ) • (St * Ct - Ct * St)) ψ⟫_ℂ -
        ⟪Nt φ, R (Nt ψ)⟫_ℂ = -⟪(∑ X, V X) φ, R ((∑ X, V X) ψ)⟫_ℂ := by
    intro ε R φ ψ hR hφ hψ
    have hT : ∀ χ, (∑ X, V X) χ = Nt χ +
        ⟪(ketL2 p : ConfigL2 𝔼 κ), (∑ X, V X) (ketL2 p)⟫_ℂ • χ + Ct χ := fun χ ↦ by
      rw [hNt, hNdef, sum_normalPart_apply]
      abel
    have hS : ∀ χ : ConfigL2 𝔼 κ, (∀ x, χ x ≠ 0 → ∑ b, h b x = ε) → St χ = R (Ct χ) :=
      fun χ hχ ↦ lp.ext (funext fun x ↦ by
        rw [hR, hSt, hO₀def, generator_apply h𝒞 hJ hh hKm hKP hPK hχ])
    exact inner_second_order hStar hNt' hCt' (isSelfAdjoint_of_apply hR) (hT φ) (hT ψ) (hS φ hφ)
      (hS ψ hψ) (resolvent_eq_zero (d := fun x ↦ ∑ b, h b x) hR hφ)
      (resolvent_eq_zero (d := fun x ↦ ∑ b, h b x) hR hψ)
  -- the value in the pattern
  have hpx : ∀ x, (ketL2 p : ConfigL2 𝔼 κ) x ≠ 0 → ∑ b, h b x = 0 := fun x hx ↦ by
    rw [ketL2_apply] at hx
    split_ifs at hx with h1
    · rw [h1]
      exact Finset.sum_eq_zero fun b _ ↦ hp b
    · exact absurd rfl hx
  have hNp : Nt (ketL2 p) = 0 := by
    rw [hNt, _root_.sum_apply]
    refine Finset.sum_eq_zero fun X _ ↦ ?_
    have h1 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 p)) (hNP X)
    change N X (patternCut h I X (ketL2 p)) = 0 at h1
    rwa [patternCut_ketL2_of_pattern hp] at h1
  have h0 := key (ε := 0) (R := R₀) (fun ψ x ↦ by rw [hR₀, sub_zero]) hpx hpx
  have h00 : ⟪(ketL2 p : ConfigL2 𝔼 κ), (St * Nt - Nt * St) (ketL2 p)⟫_ℂ = 0 := by
    change ⟪(ketL2 p : ConfigL2 𝔼 κ), St (Nt (ketL2 p)) - Nt (St (ketL2 p))⟫_ℂ = 0
    have h1 : ⟪(ketL2 p : ConfigL2 𝔼 κ), Nt (St (ketL2 p))⟫_ℂ = 0 := by
      rw [← hNt'.star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, hNp, inner_zero_left]
    rw [hNp, map_zero, inner_sub_right, h1, inner_zero_right, sub_zero]
  rw [h00, hNp, inner_zero_left, zero_add, sub_zero] at h0
  -- the sum
  have h1 := key hR hφ hψ
  have h2 := inner_sum_normalPart h𝒞 hJ hh
    (V := fun X ↦ (2⁻¹ : ℂ) • commFamily (stepGenerator O₀) (fun Z ↦ K Z + star (K Z)) X)
    (fun X ↦ Submodule.smul_mem _ _ (hcm X)) p hφ hψ
  rw [hG, h0] at h2
  have h3 : (∑ X, secondPart h I hJ hh p N K X) ψ = (∑ X, stepFirst h I N O₀ X) ψ +
      (∑ X, normalPart h I p X ((2⁻¹ : ℂ) • commFamily (stepGenerator O₀)
        (fun Z ↦ K Z + star (K Z)) X)) ψ := by
    simp only [secondPart, Finset.sum_add_distrib]
    rfl
  have h4 : ⟪φ, (∑ X, stepFirst h I N O₀ X) ψ⟫_ℂ = ⟪φ, (St * Nt - Nt * St) ψ⟫_ℂ := by
    rw [hfirst, ContinuousLinearMap.add_apply, inner_add_right, hL, add_zero]
  rw [h3, inner_add_right, h4, h2]
  linear_combination h1

end Sums

end PatternGap

end LGT

end
