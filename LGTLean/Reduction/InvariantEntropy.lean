/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropyLower
import LGTLean.Reduction.BoxEntropy

/-!
# The entropy of the invariant operators of a set of sites

The configurations of the sites `𝔼` are functions `𝔼 → κ`, and the states are the vectors of
`ℓ²(𝔼 → κ)`. Let `𝒰` be a set of unitary operators, for example the gauge transformations. The
operators on the sites of `B` that commute with `𝒰` form an algebra `𝒜_B`
(`ManyBody.invariantAlgebra`). In general it is not a tensor factor of the algebra of all operators
that commute with `𝒰`, since it can have a centre.

**Theorem** (`ManyBody.algebraEntropy_invariantAlgebra_le`). *Let every operator of `𝒰` be a product
of a unitary operator on `B` and a unitary operator that commutes with the operators on `B`, and let
the unit vector `Ω` be an eigenvector of every operator of `𝒰`. Then*

`S(𝒜_B, Ω) ≤ S_B(Ω)`,

*where `S(𝒜, Ω)` is the infimum `ManyBody.algebraEntropy` over the families of minimal projections
of `𝒜`, and `S_B` is the entropy `LGT.BoxEntropy.configEntropy` of the set `B` of sites.* So every
bound for `S_B(Ω)`, for example an area law, is a bound for `S(𝒜_B, Ω)`.

**The infimum is the usual entropy** for the algebra of all operators on `B`: then `S(𝒜, Ω)` is
`S_B(Ω)` (`ManyBody.algebraEntropy_region_eq`). The same holds for `𝒜_B` if it contains the
projections onto the states of the sites of `B`
(`ManyBody.algebraEntropy_invariantAlgebra_eq`), as for the gauge group `U(1)` in the flux basis.

**With several sectors**, `𝒜 = ⨁_k 1 ⊗ B(K_k)`, the number `S(𝒜, Ω)` is the entropy of the state on
`𝒜`, the Shannon entropy of the sectors `k` included; see `LGTLean/Reduction/InvariantSectors.lean`.

*Proof.* Let `ρ` be the density operator of `Ω` on `ℓ²(B → κ)`, and let `U = U₁ U₂` be an operator
of `𝒰`, with `U₁` on `B`. For an operator `O` on `B`,

`‖O Ω‖ = ‖O U₁ U₂ Ω‖ = ‖U₂ O U₁ Ω‖ = ‖O U₁ Ω‖`.

**This is the one place where it is used that the factor `U₂` outside `B` is an isometry**: it is
traced out. With `O = |x⟩⟨x| ⊗ 1` it follows that `ρ` commutes with `U₁`. So `ρ ⊗ 1` is in `𝒜_B`,
and the general bound `ManyBody.algebraEntropy_le_entanglementEntropy` applies.

The statements mention no gauge theory and belong in QICLean.

## Main definitions

* `ManyBody.productUnitaries B` — the monoid of the products of a unitary operator on `B` and a
  unitary operator that commutes with the operators on `B`.
* `ManyBody.invariantAlgebra B 𝒰` — the operators on `B` that commute with `𝒰`.
* `ManyBody.regionFactors B 𝒰` — the factors on `B` of the operators of `𝒰`.
-/

open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*}

/-! ### Products of unitary operators -/

/-- **The products of a unitary operator on the sites of `B` and a unitary operator that commutes
with all operators on the sites of `B`.** -/
def productUnitaries (B : Finset 𝔼) : Submonoid (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) where
  carrier := {U | ∃ U₁ ∈ (configNet 𝔼 κ).region B, U₁ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
    ∃ U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      (∀ O ∈ (configNet 𝔼 κ).region B, Commute U₂ O) ∧ U = U₁ * U₂}
  one_mem' := ⟨1, one_mem _, one_mem _, 1, one_mem _, fun O _ ↦ Commute.one_left O,
    (mul_one 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨U₁, hU₁, hU₁', U₂, hU₂, hU₂', rfl⟩ ⟨W₁, hW₁, hW₁', W₂, hW₂, hW₂', rfl⟩
    refine ⟨U₁ * W₁, mul_mem hU₁ hW₁, mul_mem hU₁' hW₁', U₂ * W₂, mul_mem hU₂ hW₂,
      fun O hO ↦ (hU₂' O hO).mul_left (hW₂' O hO), ?_⟩
    rw [mul_assoc, ← mul_assoc U₂, (hU₂' W₁ hW₁).eq, mul_assoc, mul_assoc]

/-- A unitary operator on sites of `B` is such a product. -/
theorem mem_productUnitaries_of_subset {B S : Finset 𝔼} (hS : S ⊆ B)
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : U ∈ (configNet 𝔼 κ).region S)
    (hU' : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) : U ∈ productUnitaries B :=
  ⟨U, (configNet 𝔼 κ).mono hS hU, hU', 1, one_mem _, fun O _ ↦ Commute.one_left O,
    (mul_one U).symm⟩

/-- A unitary operator on sites outside `B` is such a product. -/
theorem mem_productUnitaries_of_disjoint {B S : Finset 𝔼} (hS : Disjoint S B)
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : U ∈ (configNet 𝔼 κ).region S)
    (hU' : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) : U ∈ productUnitaries B :=
  ⟨1, one_mem _, one_mem _, U, hU', fun _ hO ↦ (configNet 𝔼 κ).commute_of_disjoint hS hU hO,
    (one_mul U).symm⟩

/-- A unitary operator on one site is such a product. -/
theorem mem_productUnitaries_of_singleton (B : Finset 𝔼) {e : 𝔼}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : U ∈ (configNet 𝔼 κ).region {e})
    (hU' : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) : U ∈ productUnitaries B := by
  by_cases h : e ∈ B
  · exact mem_productUnitaries_of_subset (Finset.singleton_subset_iff.2 h) hU hU'
  · exact mem_productUnitaries_of_disjoint (Finset.disjoint_singleton_left.2 h) hU hU'

/-! ### The entropy of the invariant operators -/

/-- **The operators on the sites of `B` that commute with the operators of `𝒰`.** -/
def invariantAlgebra (B : Finset 𝔼) (𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) :
    Subalgebra ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  (configNet 𝔼 κ).region B ⊓ Subalgebra.centralizer ℂ 𝒰

theorem nonempty_of_norm_eq_one {X : Type*} {Ω : ℓ²(X, ℂ)} (hΩ : ‖Ω‖ = 1) :
    Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : Ω = 0 := lp.ext (funext fun x ↦ h.elim x)
  rw [h1, norm_zero] at hΩ
  exact zero_ne_one hΩ

variable [DecidableEq 𝔼]

/-- **The density operator commutes with the factor on `B` of a symmetry.** The factor `U₂` outside
`B` is an isometry and drops out of the norm. -/
theorem commute_densityOperator_of_norm {X Y Z : Type*} (e : Z ≃ Y × X) {Ω : ℓ²(Z, ℂ)}
    {θ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hθ : θ ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
    (h : ∀ T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ),
      ‖ampliation e T Ω‖ = ‖ampliation e T (ampliation e θ Ω)‖) :
    Commute θ (LGT.densityOperator fun y ↦ sliceL2 e y Ω) := by
  set ρ := LGT.densityOperator fun y ↦ sliceL2 e y Ω
  have hψ := (hasSum_norm_sliceL2_sq e Ω).summable
  have h1 : ∀ x, (⟪x, ρ x⟫_ℂ).re = (⟪star θ x, ρ (star θ x)⟫_ℂ).re := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    have hx' : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
    have h2 : ∀ x', HasSum (fun y ↦ ‖InnerProductSpace.rankOne ℂ x x' (sliceL2 e y Ω)‖ ^ 2)
        ((⟪x', ρ x'⟫_ℂ).re * ‖x‖ ^ 2) := fun x' ↦ by
      refine ((LGT.hasSum_sq_norm_inner hψ x').mul_right (‖x‖ ^ 2)).congr_fun fun y ↦ ?_
      rw [InnerProductSpace.rankOne_apply, norm_smul, mul_pow]
    have h3 := (hasSum_sq_norm_ampliation e (InnerProductSpace.rankOne ℂ x x) Ω).unique (h2 x)
    have h4 : InnerProductSpace.rankOne ℂ x x * θ = InnerProductSpace.rankOne ℂ x (star θ x) := by
      ext1 z
      change ⟪x, θ z⟫_ℂ • x = ⟪star θ x, z⟫_ℂ • x
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have h5 := (hasSum_sq_norm_ampliation e (InnerProductSpace.rankOne ℂ x (star θ x)) Ω).unique
      (h2 (star θ x))
    rw [← h4, map_mul, mul_apply_eq_comp, ← h, h3] at h5
    exact mul_right_cancel₀ hx' h5
  have hsym := (LGT.isPositive_densityOperator hψ).isSymmetric
  have h2 : ρ = θ * ρ * star θ := by
    refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun x ↦ ?_)
    change ⟪ρ x, x⟫_ℂ = ⟪θ (ρ (star θ x)), x⟫_ℂ
    have h3 : ⟪θ (ρ (star θ x)), x⟫_ℂ = ⟪ρ (star θ x), star θ x⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h4 : ∀ x, ⟪ρ x, x⟫_ℂ = ((⟪x, ρ x⟫_ℂ).re : ℂ) := fun x ↦ by
      have h5 : ⟪ρ x, x⟫_ℂ = ⟪x, ρ x⟫_ℂ := hsym x x
      rw [h5]
      refine (Complex.conj_eq_iff_re.1 ?_).symm
      rw [inner_conj_symm, h5]
    rw [h3, h4, h4, h1]
  have h3 : star θ * θ = 1 := Unitary.star_mul_self_of_mem hθ
  change θ * ρ = ρ * θ
  conv_rhs => rw [h2]
  rw [mul_assoc, h3, mul_one]

/-- **The factors on `B` of the operators of `𝒰`**: the unitary operators `θ` on `ℓ²(B → κ)` for
which `(θ ⊗ 1) U₂` or `(θ⁻¹ ⊗ 1) U₂` is in `𝒰` for a unitary operator `U₂` that commutes with the
operators on `B`. The factor of an operator of `𝒰` is determined up to a phase, and all choices are
in the set. -/
def regionFactors (B : Finset 𝔼) (𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) :
    Set (ℓ²({e // e ∈ B} → κ, ℂ) →L[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)) :=
  {θ | θ ∈ unitary _ ∧ ∃ U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
    (∀ O ∈ (configNet 𝔼 κ).region B, Commute U₂ O) ∧
      (ampliation (configSplit κ B) θ * U₂ ∈ 𝒰 ∨ ampliation (configSplit κ B) (star θ) * U₂ ∈ 𝒰)}

theorem star_mem_regionFactors {B : Finset 𝔼} {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} :
    ∀ θ ∈ regionFactors B 𝒰, star θ ∈ regionFactors B 𝒰 := by
  rintro θ ⟨hθ, U₂, hU₂, hU₂', h⟩
  exact ⟨Unitary.star_mem hθ, U₂, hU₂, hU₂', by rw [star_star]; exact h.symm⟩

/-- **The density operator of a common eigenvector of `𝒰` commutes with the factors on `B`.** -/
theorem commute_densityOperator_of_mem_regionFactors {B : Finset 𝔼}
    {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {Ω : ConfigL2 𝔼 κ} (hΩ : ‖Ω‖ = 1)
    (hfix : ∀ U ∈ 𝒰, ∃ c : ℂ, U Ω = c • Ω) :
    ∀ θ ∈ regionFactors B 𝒰,
      Commute θ (LGT.densityOperator fun y ↦ sliceL2 (configSplit κ B) y Ω) := by
  set e := configSplit κ B
  have hρ₀ : ∀ θ ∈ unitary (ℓ²({e // e ∈ B} → κ, ℂ) →L[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)),
      ∀ U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      (∀ O ∈ (configNet 𝔼 κ).region B, Commute U₂ O) → ampliation e θ * U₂ ∈ 𝒰 →
        Commute θ (LGT.densityOperator fun y ↦ sliceL2 e y Ω) := by
    intro θ hθ U₂ hU₂ hU₂' hU
    have hiso : ∀ (V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), V ∈ unitary _ → ∀ f, ‖V f‖ = ‖f‖ :=
      fun V hV f ↦ ContinuousLinearMap.norm_map_of_mem_unitary hV f
    obtain ⟨c, hc⟩ := hfix _ hU
    have hθ' : ampliation e θ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
      Unitary.map_mem (ampliation e) hθ
    have hc1 : ‖c‖ = 1 := by
      have h1 := hiso _ (mul_mem hθ' hU₂) Ω
      rw [hc, norm_smul, hΩ, mul_one] at h1
      exact h1
    refine commute_densityOperator_of_norm e hθ fun T ↦ ?_
    calc ‖ampliation e T Ω‖ = ‖ampliation e T (c • Ω)‖ := by
          rw [map_smul, norm_smul, hc1, one_mul]
      _ = ‖(ampliation e T * (ampliation e θ * U₂)) Ω‖ := by rw [← hc]; rfl
      _ = ‖(U₂ * (ampliation e T * ampliation e θ)) Ω‖ := by
          rw [← mul_assoc, ← map_mul, (hU₂' _ (ampliation_mem_region B _)).eq]
      _ = ‖ampliation e T (ampliation e θ Ω)‖ := hiso _ hU₂ _
  rintro θ ⟨hθ, U₂, hU₂, hU₂', h | h⟩
  · exact hρ₀ θ hθ U₂ hU₂ hU₂' h
  · have h1 := hρ₀ _ (Unitary.star_mem hθ) U₂ hU₂ hU₂' h
    have h2 : IsSelfAdjoint (LGT.densityOperator fun y ↦ sliceL2 e y Ω) :=
      (LGT.isPositive_densityOperator (hasSum_norm_sliceL2_sq e Ω).summable).isSelfAdjoint
    have h3 := h1.star_star
    rwa [star_star, h2.star_eq] at h3

/-- **The invariant operators on `B` are the operators `T ⊗ 1` for which `T` commutes with the
factors on `B` of the operators of `𝒰`.** -/
theorem ampliation_mem_invariantAlgebra_iff [Nonempty (𝔼 → κ)] {B : Finset 𝔼}
    {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (h𝒰 : ∀ U ∈ 𝒰, U ∈ productUnitaries B)
    (T : ℓ²({e // e ∈ B} → κ, ℂ) →L[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)) :
    ampliation (configSplit κ B) T ∈ invariantAlgebra B 𝒰 ↔
      ∀ θ ∈ regionFactors B 𝒰, Commute θ T := by
  have hY : Nonempty ({e // e ∉ B} → κ) := ‹Nonempty (𝔼 → κ)›.map fun x e ↦ x e
  set e := configSplit κ B
  refine ⟨fun ⟨ha, ha'⟩ ↦ ?_, fun hT ↦
    ⟨ampliation_mem_region B T, Subalgebra.mem_centralizer_iff ℂ |>.2 fun U hU ↦ ?_⟩⟩
  · have key : ∀ θ, ∀ U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
        (∀ O ∈ (configNet 𝔼 κ).region B, Commute U₂ O) → ampliation e θ * U₂ ∈ 𝒰 →
          Commute θ T := by
      intro θ U₂ hU₂ hU₂' hU
      have h1 := (Subalgebra.mem_centralizer_iff ℂ).1 ha' _ hU
      rw [mul_assoc, (hU₂' _ ha).eq, ← mul_assoc, ← mul_assoc] at h1
      have h2 := congrArg (· * star U₂) h1
      simp only [mul_assoc, Unitary.mul_star_self_of_mem hU₂, mul_one] at h2
      rw [← map_mul, ← map_mul] at h2
      exact ampliation_injective e h2
    rintro θ ⟨hθ, U₂, hU₂, hU₂', h | h⟩
    · exact key θ U₂ hU₂ hU₂' h
    · have h1 : star θ * T = T * star θ := key _ U₂ hU₂ hU₂' h
      have h2 := congrArg (fun S ↦ θ * S * θ) h1
      simp only [← mul_assoc, Unitary.mul_star_self_of_mem hθ, one_mul] at h2
      rw [mul_assoc (θ * T), Unitary.star_mul_self_of_mem hθ, mul_one] at h2
      exact h2.symm
  · obtain ⟨U₁, hU₁, hU₁', U₂, hU₂, hU₂', rfl⟩ := h𝒰 U hU
    obtain ⟨θ, rfl⟩ := exists_ampliation_eq hU₁
    have hθ : θ ∈ unitary (ℓ²({e // e ∈ B} → κ, ℂ) →L[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)) := by
      rw [Unitary.mem_iff] at hU₁' ⊢
      rw [← map_star, ← map_mul, ← map_mul] at hU₁'
      exact ⟨ampliation_injective e (hU₁'.1.trans (map_one _).symm),
        ampliation_injective e (hU₁'.2.trans (map_one _).symm)⟩
    have h1 : Commute θ T := hT θ ⟨hθ, U₂, hU₂, hU₂', .inl hU⟩
    exact ((h1.map (ampliation e)).mul_left (hU₂' _ (ampliation_mem_region B T))).eq

/-- **The entropy of the invariant operators of a set of sites is at most the entropy of the set of
sites.** Let every operator of `𝒰` be a product of a unitary operator on `B` and one that commutes
with the operators on `B`, and let the unit vector `Ω` be an eigenvector of all of them. Then
`S(𝒜_B, Ω) ≤ S_B(Ω)` for the algebra `𝒜_B` of the operators on `B` that commute with `𝒰`. -/
theorem algebraEntropy_invariantAlgebra_le {B : Finset 𝔼}
    {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (h𝒰 : ∀ U ∈ 𝒰, U ∈ productUnitaries B)
    {Ω : ConfigL2 𝔼 κ} (hΩ : ‖Ω‖ = 1) (hfix : ∀ U ∈ 𝒰, ∃ c : ℂ, U Ω = c • Ω) :
    algebraEntropy (invariantAlgebra B 𝒰) Ω ≤ LGT.BoxEntropy.configEntropy Ω B := by
  have hne : Nonempty (𝔼 → κ) := nonempty_of_norm_eq_one hΩ
  refine algebraEntropy_le_entanglementEntropy (configSplit κ B) hΩ star_mem_regionFactors
    (commute_densityOperator_of_mem_regionFactors hΩ hfix)
    (fun T ↦ (ampliation_mem_invariantAlgebra_iff h𝒰 T).2) fun a ha ↦ ?_
  obtain ⟨T, rfl⟩ := exists_ampliation_eq ha.1
  exact ⟨T, (ampliation_mem_invariantAlgebra_iff h𝒰 T).1 ha, rfl⟩

/-- **The entropy on the algebra of all operators on the sites of `B` is the entropy of `B`.** -/
theorem algebraEntropy_region_eq (B : Finset 𝔼) {Ω : ConfigL2 𝔼 κ} (hΩ : ‖Ω‖ = 1) :
    algebraEntropy ((configNet 𝔼 κ).region B) Ω = LGT.BoxEntropy.configEntropy Ω B := by
  have hne : Nonempty (𝔼 → κ) := nonempty_of_norm_eq_one hΩ
  exact algebraEntropy_eq_entanglementEntropy (configSplit κ B) hΩ (ampliation_mem_region B)
    fun _ ha ↦ exists_ampliation_eq ha

/-- **Equality if the algebra contains the projections onto the states of the sites of `B`.** Under
the hypotheses of `ManyBody.algebraEntropy_invariantAlgebra_le` let the operators of `𝒰` commute
with the projections `|a⟩⟨a| ⊗ 1` onto the configurations `a` of `B`. Then `S(𝒜_B, Ω) = S_B(Ω)`. -/
theorem algebraEntropy_invariantAlgebra_eq {B : Finset 𝔼}
    {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (h𝒰 : ∀ U ∈ 𝒰, U ∈ productUnitaries B)
    {Ω : ConfigL2 𝔼 κ} (hΩ : ‖Ω‖ = 1) (hfix : ∀ U ∈ 𝒰, ∃ c : ℂ, U Ω = c • Ω)
    (hdiag : ∀ U ∈ 𝒰, ∀ a, Commute U
      (ampliation (configSplit κ B) (InnerProductSpace.rankOne ℂ (ketL2 a) (ketL2 a)))) :
    algebraEntropy (invariantAlgebra B 𝒰) Ω = LGT.BoxEntropy.configEntropy Ω B := by
  have hne : Nonempty (𝔼 → κ) := nonempty_of_norm_eq_one hΩ
  exact (algebraEntropy_invariantAlgebra_le h𝒰 hΩ hfix).antisymm
    (entanglementEntropy_le_algebraEntropy (configSplit κ B) hΩ
      (fun a ↦ ⟨ampliation_mem_region B _,
        Subalgebra.mem_centralizer_iff ℂ |>.2 fun U hU ↦ (hdiag U hU a).eq⟩)
      fun _ ha ↦ exists_ampliation_eq ha.1)

end ManyBody

end
