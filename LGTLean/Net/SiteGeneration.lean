/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropy
import LGTLean.Net.SiteContraction

/-!
# The operators on a set of sites and the matrix units of single sites

Let `M` be the space of the states of a site with the basis `b`. The matrix unit
`|a⟩⟨a'| = ManyBody.ketbraEnd b a a'` acts at a site `x` of a finite set of sites, on the
square-summable functions of the configurations.

* `ManyBody.mem_region_of_commute_ketbraEnd`: a bounded operator that commutes with the matrix units
  of the sites outside `B` is an operator on the sites of `B`.
* `ManyBody.centralizer_region`: **the commutant of the operators on `B` is the algebra of the
  operators on the complement of `B`**.
* `ManyBody.localCommutant b T`: the algebraic operators that are bounded and commute with `T`, a
  subalgebra.
* `ManyBody.algebraEntropy_conj`: the entropy of a vector on an algebra does not change under a
  unitary involution that is applied to both.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace ManyBody

/-! ### Matrix units -/

section Unit

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The matrix unit `|a⟩⟨a'|` of a basis. -/
def ketbraEnd (b : Module.Basis κ ℂ M) (a a' : κ) : Module.End ℂ M :=
  (b.coord a').smulRight (b a)

open Classical in
theorem ketbraEnd_apply_basis (b : Module.Basis κ ℂ M) (a a' j : κ) :
    ketbraEnd b a a' (b j) = if j = a' then b a else 0 := by
  rw [ketbraEnd, LinearMap.smulRight_apply, Module.Basis.coord_apply, b.repr_self,
    Finsupp.single_apply]
  split_ifs <;> simp

theorem isAdjoint_ketbraEnd (b : Module.Basis κ ℂ M) (a a' : κ) :
    IsAdjoint b (ketbraEnd b a a') (ketbraEnd b a' a) := by
  classical
  refine isAdjoint_iff.2 fun k l ↦ ?_
  rw [ketbraEnd_apply_basis, ketbraEnd_apply_basis]
  by_cases h : k = a' <;> by_cases h' : l = a <;>
    simp [h, h']

/-- A matrix unit is a contraction with a defect, the projection onto the other states. -/
theorem hasDefect_ketbraEnd (b : Module.Basis κ ℂ M) (a a' : κ) :
    HasDefect b (ketbraEnd b a a') (ketbraEnd b a' a) := by
  classical
  have h1 : ketbraEnd b a' a * ketbraEnd b a a' = ketbraEnd b a' a' := b.ext fun j ↦ by
    rw [mul_apply_eq_comp, ketbraEnd_apply_basis, ketbraEnd_apply_basis]
    split_ifs with h
    · rw [ketbraEnd_apply_basis, ite_eq_left rfl]
    · rw [map_zero]
  have h2 : ketbraEnd b a' a' * ketbraEnd b a' a' = ketbraEnd b a' a' := b.ext fun j ↦ by
    rw [mul_apply_eq_comp, ketbraEnd_apply_basis]
    split_ifs with h
    · rw [ketbraEnd_apply_basis, ite_eq_left rfl]
    · rw [map_zero]
  have h3 : IsAdjoint b (1 + (-1 : ℂ) • ketbraEnd b a' a') (1 + (-1 : ℂ) • ketbraEnd b a' a') := by
    have h4 := (IsAdjoint.one (b := b)).add ((isAdjoint_ketbraEnd b a' a').smul (-1))
    rwa [show star (-1 : ℂ) = -1 by simp] at h4
  refine ⟨isAdjoint_ketbraEnd b a a', 1, fun _ ↦ 1 + (-1 : ℂ) • ketbraEnd b a' a',
    fun _ ↦ 1 + (-1 : ℂ) • ketbraEnd b a' a', fun _ ↦ h3, ?_⟩
  have h4 : (1 + (-1 : ℂ) • ketbraEnd b a' a') * (1 + (-1 : ℂ) • ketbraEnd b a' a') =
      1 + (-1 : ℂ) • ketbraEnd b a' a' := by
    have h5 : ∀ P : Module.End ℂ M, (1 + -P) * (1 + -P) = 1 + -P + (P * P - P) := fun P ↦ by
      noncomm_ring
    rw [neg_one_smul, h5, h2, sub_self, add_zero]
  rw [Fintype.sum_unique, h1, h4, neg_one_smul]
  abel

end Unit

/-! ### The commutant of the operators on a set of sites -/

section Region

variable {𝔼 κ M : Type*} [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
  {b : Module.Basis κ ℂ M}

variable (b) in
/-- The matrix unit `|a⟩⟨a'|` at the site `x`, on the square-summable functions. -/
def siteUnit (x : 𝔼) (a a' : κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  extendL2 (configBasisL2 𝔼 κ) (siteAction b x (ketbraEnd b a a'))

theorem isL2Bounded_siteUnit (x : 𝔼) (a a' : κ) :
    IsL2Bounded (configBasisL2 𝔼 κ) (siteAction b x (ketbraEnd b a a')) 1 :=
  ((hasDefect_ketbraEnd b a a').map (b' := configBasisL2 𝔼 κ) (siteAction b x)
    (isFactorAction_siteAction b x).isAdjoint).isL2Bounded

open Classical in
theorem siteUnit_ketL2 (x : 𝔼) (a a' : κ) (y : 𝔼 → κ) :
    siteUnit b x a a' (ketL2 y) = if y x = a' then ketL2 (Function.update y x a) else 0 := by
  rw [siteUnit, ← toL2_configBasisL2, extendL2_toL2 (isL2Bounded_siteUnit x a a'),
    siteAction_basis, ketbraEnd_apply_basis]
  split_ifs
  · rw [placeSite_basis, toL2_configBasisL2]
  · rw [map_zero, map_zero]

open Classical in
theorem siteUnit_apply (x : 𝔼) (a a' : κ) (f : ConfigL2 𝔼 κ) (k : 𝔼 → κ) :
    siteUnit b x a a' f k = if k x = a then f (Function.update k x a') else 0 := by
  have h1 := adjoint_extendL2 zero_le_one (isL2Bounded_siteUnit (b := b) x a a')
    ((isFactorAction_siteAction b x).isAdjoint (isAdjoint_ketbraEnd b a a'))
  rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left, siteUnit, h1]
  change ⟪siteUnit b x a' a (ketL2 k), f⟫_ℂ = _
  rw [siteUnit_ketL2]
  split_ifs
  · exact inner_ketL2 _ _
  · exact inner_zero_left _

/-- **An operator that commutes with the matrix units of the sites outside `B`** is an operator on
the sites of `B`. -/
theorem mem_region_of_commute_siteUnit [Fintype 𝔼] {B : Finset 𝔼}
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ x ∉ B, ∀ a a', Commute T (siteUnit b x a a')) : T ∈ (configNet 𝔼 κ).region B := by
  classical
  -- a change of one site outside `B`
  have hstep : ∀ x ∉ B, ∀ (a : κ) (k y : 𝔼 → κ), k x = y x →
      T (ketL2 (Function.update y x a)) (Function.update k x a) = T (ketL2 y) k := by
    intro x hx a k y hky
    have h1 := DFunLike.congr_fun (h x hx a (y x)).eq (ketL2 y)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, siteUnit_ketL2, ite_eq_left rfl] at h1
    rw [h1, siteUnit_apply, Function.update_self, ite_eq_left rfl, Function.update_idem, ← hky,
      Function.update_eq_self]
  refine mem_configNet_region_iff.2 ⟨fun k y ⟨x, hx, hne⟩ ↦ ?_, fun k y k' y' h1 h2 h3 h4 ↦ ?_⟩
  · have h1 := DFunLike.congr_fun (h x hx (y x) (y x)).eq (ketL2 y)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, siteUnit_ketL2, ite_eq_left rfl,
      Function.update_eq_self] at h1
    rw [h1, siteUnit_apply, ite_eq_right hne]
  · -- change the sites outside `B` one after the other
    have key : ∀ F : Finset 𝔼, Disjoint F B →
        T (ketL2 (F.piecewise y' y)) (F.piecewise k' k) = T (ketL2 y) k := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; rw [Finset.piecewise_empty, Finset.piecewise_empty]
      | insert x F hxF ih =>
        intro hF
        have hx : x ∉ B := Finset.disjoint_left.1 hF (Finset.mem_insert_self x F)
        rw [Finset.piecewise_insert, Finset.piecewise_insert, ← h4 x hx,
          hstep x hx, ih (Finset.disjoint_of_subset_left (Finset.subset_insert x F) hF)]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hxF, Finset.piecewise_eq_of_notMem _ _ _ hxF,
          h3 x hx]
    have h5 : ∀ {u u' : 𝔼 → κ}, (∀ e ∈ B, u e = u' e) → Bᶜ.piecewise u' u = u' := fun hu ↦
      funext fun e ↦ by
        by_cases he : e ∈ B
        · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using he), hu e he]
        · rw [Finset.piecewise_eq_of_mem _ _ _ (by simpa using he)]
    have h6 := key Bᶜ disjoint_compl_left
    rwa [h5 h1, h5 h2, eq_comm] at h6

theorem siteUnit_mem_region (x : 𝔼) (a a' : κ) :
    siteUnit b x a a' ∈ (configNet 𝔼 κ).region {x} :=
  extendL2_siteAction_mem x (isL2Bounded_siteUnit x a a')

/-- **The commutant of the operators on `B`** is the algebra of the operators on the other
sites. -/
theorem centralizer_region [Fintype 𝔼] (B : Finset 𝔼) :
    Subalgebra.centralizer ℂ ((configNet 𝔼 κ).region B : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) =
      (configNet 𝔼 κ).region Bᶜ := by
  refine le_antisymm (fun T hT ↦ ?_) fun T hT ↦ ?_
  · refine mem_region_of_commute_siteUnit (b := Finsupp.basisSingleOne) fun x hx a a' ↦ ?_
    exact ((Subalgebra.mem_centralizer_iff ℂ).1 hT _ ((configNet 𝔼 κ).mono
      (Finset.singleton_subset_iff.2 (by simpa using hx)) (siteUnit_mem_region x a a'))).symm
  · exact (Subalgebra.mem_centralizer_iff ℂ).2 fun O hO ↦
      (configNet 𝔼 κ).commute_of_disjoint disjoint_compl_right hO hT

end Region

/-! ### The algebraic operators that commute with a bounded one -/

section Commutant

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-- **The algebraic operators that extend to bounded ones and commute with `T`.** -/
def localCommutant (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Subalgebra ℂ (Module.End ℂ M) where
  carrier := {A | (∃ C, 0 ≤ C ∧ IsL2Bounded b A C) ∧ Commute T (extendL2 b A)}
  mul_mem' := by
    rintro A B ⟨⟨C, hC, hA⟩, h⟩ ⟨⟨C', hC', hB⟩, h'⟩
    exact ⟨⟨C * C', by positivity, hA.mul hC hB⟩, by
      rw [extendL2_mul hC hA hB]; exact h.mul_right h'⟩
  add_mem' := by
    rintro A B ⟨⟨C, hC, hA⟩, h⟩ ⟨⟨C', hC', hB⟩, h'⟩
    exact ⟨⟨C + C', by positivity, hA.add hB⟩, by
      rw [extendL2_add hA hB]; exact h.add_right h'⟩
  algebraMap_mem' z := by
    have h1 : extendL2 b (1 : Module.End ℂ M) = 1 := extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨⟨‖z‖ * 1, by positivity, IsL2Bounded.one.smul z⟩, by
      rw [extendL2_smul IsL2Bounded.one, h1]; exact (Commute.one_right T).smul_right z⟩

variable {b}

theorem mem_localCommutant {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A : Module.End ℂ M} :
    A ∈ localCommutant b T ↔ (∃ C, 0 ≤ C ∧ IsL2Bounded b A C) ∧ Commute T (extendL2 b A) :=
  Iff.rfl

end Commutant

/-! ### The entropy under a unitary involution -/

section Conj

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {R : 𝓗 →L[ℂ] 𝓗}

private theorem algebraEntropy_conj_le (hR : IsSelfAdjoint R) (hR2 : R * R = 1)
    {𝒜 ℬ : Subalgebra ℂ (𝓗 →L[ℂ] 𝓗)} (h : ∀ O, O ∈ ℬ ↔ R * O * R ∈ 𝒜) (Ω : 𝓗) :
    algebraEntropy ℬ Ω ≤ algebraEntropy 𝒜 (R Ω) := by
  have hcc : ∀ O, R * (R * O * R) * R = O := fun O ↦ by
    calc R * (R * O * R) * R = R * R * O * (R * R) := by simp only [mul_assoc]
      _ = O := by rw [hR2, one_mul, mul_one]
  have hmul : ∀ O O', R * O * R * (R * O' * R) = R * (O * O') * R := fun O O' ↦ by
    calc R * O * R * (R * O' * R) = R * O * (R * R) * O' * R := by simp only [mul_assoc]
      _ = _ := by rw [hR2, mul_one]; simp only [mul_assoc]
  have hnorm : ∀ v, ‖R v‖ = ‖v‖ := fun v ↦ by
    have h1 : ⟪R v, R v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hR.adjoint_eq, ← mul_apply_eq_comp, hR2]
      rfl
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)
  refine le_iInf₂ fun F hF ↦ ?_
  have hw : ∀ e : F, ‖(R * (e : 𝓗 →L[ℂ] 𝓗) * R) Ω‖ = ‖(e : 𝓗 →L[ℂ] 𝓗) (R Ω)‖ := fun e ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hnorm]
  refine (algebraEntropy_le_tsum (e := fun e : F ↦ R * (e : 𝓗 →L[ℂ] 𝓗) * R) (fun e ↦ ?_)
    (fun e e' hne ↦ ?_) ?_).trans_eq (tsum_congr fun e ↦ by rw [hw])
  · have he := hF.isMinimalProjection e e.property
    refine ⟨(h _).2 (by rw [hcc]; exact he.mem), ⟨?_, ?_⟩, fun h0 ↦ he.ne_zero ?_, fun a ha ↦ ?_⟩
    · rw [IsIdempotentElem, hmul, he.isStarProjection.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, star_mul, star_mul, hR.star_eq, he.isStarProjection.isSelfAdjoint.star_eq,
        mul_assoc]
    · rw [← hcc e.val, h0, mul_zero, zero_mul]
    · obtain ⟨y, hy⟩ := he.exists_smul_eq _ ((h a).1 ha)
      refine ⟨y, ?_⟩
      have h1 : R * e.val * R * a * (R * e.val * R) = R * (e.val * (R * a * R) * e.val) * R := by
        simp only [mul_assoc]
      rw [h1, hy, mul_smul_comm, smul_mul_assoc]
  · rw [hmul, hF.mul_eq_zero e.property e'.property fun h' ↦ hne (Subtype.ext h'), mul_zero,
      zero_mul]
  · simp only [hw]
    rw [← hnorm Ω]
    exact hF.hasSum

/-- **The entropy under a unitary involution** `R`: if `ℬ = R 𝒜 R`, the entropy of `Ω` on `ℬ` is
that of `R Ω` on `𝒜`. -/
theorem algebraEntropy_conj (hR : IsSelfAdjoint R) (hR2 : R * R = 1)
    {𝒜 ℬ : Subalgebra ℂ (𝓗 →L[ℂ] 𝓗)} (h : ∀ O, O ∈ ℬ ↔ R * O * R ∈ 𝒜) (Ω : 𝓗) :
    algebraEntropy ℬ Ω = algebraEntropy 𝒜 (R Ω) := by
  refine (algebraEntropy_conj_le hR hR2 h Ω).antisymm ?_
  have h1 := algebraEntropy_conj_le (𝒜 := ℬ) (ℬ := 𝒜) hR hR2 (fun O ↦ ?_) (R Ω)
  · rwa [← mul_apply_eq_comp, hR2] at h1
  · rw [h]
    have h2 : R * (R * O * R) * R = O := by
      calc R * (R * O * R) * R = R * R * O * (R * R) := by simp only [mul_assoc]
        _ = O := by rw [hR2, one_mul, mul_one]
    rw [h2]

end Conj

end ManyBody

end
