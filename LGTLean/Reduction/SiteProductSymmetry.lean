/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Isometry
import LGTLean.Net.SiteAction
import LGTLean.Reduction.PlanarSymmetry

/-!
# Local symmetries of a planar Hamiltonian from products of unitary operators

The states of a site are the elements of a basis `B` of a vector space `M`, which need not be
finite-dimensional, and the configurations form the basis `ManyBody.configBasisL2` of the finitely
supported functions. An operator `X` on these functions is the product of the operators `A_s` on
the sites if its matrix elements are the products of those of the `A_s`
(`LGT.LocalCutoff.IsSiteProduct`). Products of such operators are the products of the factors
(`LGT.LocalCutoff.IsSiteProduct.mul`), and if the adjoint of every `A_s` is its inverse, `X` extends
to a unitary operator of `ℓ²`.

**Main result.** Let a set of such products of unitary operators be given for every member `w` of a
finite set, closed under the adjoint, which preserve the heights and the energies of the sites and
commute with the terms of a planar Hamiltonian (`LGT.LocalCutoff.IsUnitaryProductFamily`). Their
matrices form a local symmetry in the sense of `LGT.LocalCutoff.IsPlanarSymmetry`
(`LGT.LocalCutoff.IsUnitaryProductFamily.isPlanarSymmetry`), and a function is invariant if and only
if it is fixed by all these operators
(`LGT.LocalCutoff.IsUnitaryProductFamily.mem_invariantSubspace_iff`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Matrix ManyBody LGT.FluxTail
open scoped lp InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT

namespace LocalCutoff

section Repr

variable {X N : Type*} [AddCommGroup N] [Module ℂ N] (c : Module.Basis X ℂ N)

/-- The matrix of a product of two operators, with a sum over a finite set that contains the
support of the second one. -/
theorem repr_apply_apply_eq_sum (T T' : Module.End ℂ N) (x y : X) {s : Finset X}
    (hs : ∀ z, c.repr (T' (c y)) z ≠ 0 → z ∈ s) :
    c.repr (T (T' (c y))) x = ∑ z ∈ s, c.repr (T (c z)) x * c.repr (T' (c y)) z := by
  have h1 : T' (c y) = ∑ z ∈ s, c.repr (T' (c y)) z • c z := by
    conv_lhs => rw [← c.linearCombination_repr (T' (c y))]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ (fun z hz ↦ hs z (Finsupp.mem_support_iff.1 hz)) _ ?_
    exact fun z _ ↦ zero_smul ℂ _
  conv_lhs => rw [h1]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- The matrix of an operator in the basis `c`, with rows and columns in any set. -/
def basisMatrix (T : Module.End ℂ N) : Matrix X X ℂ := of fun x y ↦ c.repr (T (c y)) x

end Repr

variable {𝔼 κ M P W : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
  (B : Module.Basis κ ℂ M)

/-- **`X` is the product of the operators `A_s` on the sites.** -/
def IsSiteProduct (X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) (A : 𝔼 → Module.End ℂ M) : Prop :=
  ∀ x y : 𝔼 → κ, (configBasisL2 𝔼 κ).repr (X (configBasisL2 𝔼 κ y)) x =
    ∏ s, B.repr (A s (B (y s))) (x s)

namespace IsSiteProduct

variable {B} {X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {A A' : 𝔼 → Module.End ℂ M}

omit [DecidableEq 𝔼] in
theorem mul (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A') :
    IsSiteProduct B (X * X') (A * A') := fun x y ↦ by
  classical
  have h1 := repr_apply_apply_eq_sum (configBasisL2 𝔼 κ) X X' x y
    (s := Fintype.piFinset fun s ↦ (B.repr (A' s (B (y s)))).support) fun z hz ↦ by
      rw [h' z y, Finset.prod_ne_zero_iff] at hz
      exact Fintype.mem_piFinset.2 fun s ↦ Finsupp.mem_support_iff.2 (hz s (Finset.mem_univ s))
  refine h1.trans ?_
  have h2 (s : 𝔼) : B.repr ((A * A') s (B (y s))) (x s) =
      ∑ z ∈ (B.repr (A' s (B (y s)))).support,
        B.repr (A s (B z)) (x s) * B.repr (A' s (B (y s))) z :=
    repr_apply_apply_eq_sum B (A s) (A' s) (x s) (y s) fun z hz ↦ Finsupp.mem_support_iff.2 hz
  rw [Finset.prod_congr rfl fun s _ ↦ h2 s, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [h x z, h' z y, Finset.prod_mul_distrib]

omit [DecidableEq 𝔼] in
theorem one : IsSiteProduct (𝔼 := 𝔼) B 1 1 := fun x y ↦ by
  classical
  simp only [Pi.one_apply, one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : y = x
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm

/-- An operator on one site is a product. -/
theorem siteAction (s : 𝔼) (K : Module.End ℂ M) :
    IsSiteProduct B (siteAction B s K) (Pi.mulSingle s K) := fun x y ↦ by
  classical
  rw [(isFactorAction_siteAction B s).repr_apply]
  split_ifs with h
  · rw [Finset.prod_eq_single s (fun t _ ht ↦ ?_) (by simp), Pi.mulSingle_eq_same]
    rw [Pi.mulSingle_eq_of_ne ht, one_apply_eq_self, B.repr_self, h, Function.update_of_ne ht,
      Finsupp.single_eq_same]
  · obtain ⟨t, ht⟩ : ∃ t, t ≠ s ∧ x t ≠ y t := by
      by_contra hcon
      push Not at hcon
      refine h (funext fun t ↦ ?_)
      by_cases hts : t = s
      · rw [hts, Function.update_self]
      · rw [Function.update_of_ne hts, hcon t hts]
    refine (Finset.prod_eq_zero (Finset.mem_univ t) ?_).symm
    rw [Pi.mulSingle_eq_of_ne ht.1, one_apply_eq_self, B.repr_self, Finsupp.single_eq_of_ne ht.2]

/-- A product of operators on different sites is a product over the sites. -/
theorem noncommProd {ι : Type*} (j : ι → 𝔼) (hj : Function.Injective j)
    (K : ι → Module.End ℂ M) (X : ι → Module.End ℂ ((𝔼 → κ) →₀ ℂ))
    (hX : ∀ i, X i = ManyBody.siteAction B (j i) (K i)) (S : Finset ι) (hc) :
    ∀ A : 𝔼 → Module.End ℂ M, (∀ i ∈ S, A (j i) = K i) → (∀ s, (∀ i ∈ S, j i ≠ s) → A s = 1) →
      IsSiteProduct B (S.noncommProd X hc) A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro A _ hA
    rw [Finset.noncommProd_empty, show A = 1 from funext fun s ↦ hA s (by simp)]
    exact .one
  | insert i S hi ih =>
    intro A hA hA1
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    have h1 : A = Pi.mulSingle (j i) (K i) * Function.update A (j i) 1 := by
      funext s
      by_cases hs : s = j i
      · subst hs
        simp [hA i (Finset.mem_insert_self _ _)]
      · simp [hs]
    rw [h1, hX]
    refine (IsSiteProduct.siteAction _ _).mul (ih _ _ (fun i' hi' ↦ ?_) fun s hs ↦ ?_)
    · rw [Function.update_of_ne fun h0 ↦ hi (by rwa [← hj h0]),
        hA i' (Finset.mem_insert_of_mem hi')]
    · by_cases hs' : s = j i
      · rw [hs', Function.update_self]
      · rw [Function.update_of_ne hs']
        refine hA1 s fun i' hi' ↦ ?_
        rcases Finset.mem_insert.1 hi' with rfl | hi'
        exacts [fun h0 ↦ hs' h0.symm, hs i' hi']

omit [DecidableEq 𝔼] in
theorem unique (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A) : X = X' :=
  (configBasisL2 𝔼 κ).ext fun y ↦ (configBasisL2 𝔼 κ).repr.injective <|
    Finsupp.ext fun x ↦ (h x y).trans (h' x y).symm

omit [DecidableEq 𝔼] in
/-- Products of commuting operators on the sites commute. -/
theorem commute (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A')
    (hc : ∀ s, Commute (A s) (A' s)) : Commute X X' :=
  (h.mul h').unique (by rw [show A * A' = A' * A from funext fun s ↦ (hc s).eq]; exact h'.mul h)

omit [DecidableEq 𝔼] in
theorem isAdjoint (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A')
    (hA : ∀ s, IsAdjoint B (A s) (A' s)) : IsAdjoint (configBasisL2 𝔼 κ) X X' :=
  isAdjoint_iff.2 fun y x ↦ by
    rw [h x y, h' y x, star_prod]
    exact Finset.prod_congr rfl fun s _ ↦ isAdjoint_iff.1 (hA s) _ _

omit [DecidableEq 𝔼] in
/-- A product of unitary operators is an isometry. -/
theorem isL2Bounded (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A')
    (hA : ∀ s, IsAdjoint B (A s) (A' s)) (hA1 : ∀ s, A' s * A s = 1) :
    IsL2Bounded (configBasisL2 𝔼 κ) X 1 :=
  isL2Bounded_of_mem_isometrySubmonoid ((h.isAdjoint h' hA).mem_isometrySubmonoid
    ((h'.mul h).unique (by rw [show A' * A = 1 from funext hA1]; exact .one)))

/-- **The action on `ℓ²`** of a product of unitary operators that preserve the heights: a finite
sum over the configurations in a box that contains the heights of `x`. -/
theorem extendL2_apply (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A')
    (hA : ∀ s, IsAdjoint B (A s) (A' s)) (hA1 : ∀ s, A' s * A s = 1) (hA2 : ∀ s, A s * A' s = 1)
    (x : 𝔼 → κ) {t : 𝔼 → Finset κ} (ht : ∀ s l, B.repr (A s (B l)) (x s) ≠ 0 → l ∈ t s)
    (ψ : ConfigL2 𝔼 κ) :
    extendL2 (configBasisL2 𝔼 κ) X ψ x =
      ∑ y ∈ Fintype.piFinset t, (∏ s, B.repr (A s (B (y s))) (x s)) * ψ y := by
  classical
  have hb := h.isL2Bounded h' hA hA1
  have hb' := h'.isL2Bounded h (fun s ↦ (hA s).symm) hA2
  have h1 : ContinuousLinearMap.adjoint (extendL2 (configBasisL2 𝔼 κ) X) =
      extendL2 (configBasisL2 𝔼 κ) X' := (h.isAdjoint h' hA).star_extendL2 hb hb'
  rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left, h1, lp.inner_eq_tsum,
    tsum_eq_sum (s := Fintype.piFinset t) fun y hy ↦ ?_]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← toL2_configBasisL2, extendL2_toL2 hb', toL2_apply, h' y x, RCLike.inner_apply, map_prod,
      mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun s _ ↦ isAdjoint_iff.1 (hA s).symm _ _
  · rw [← toL2_configBasisL2, extendL2_toL2 hb', toL2_apply, h' y x]
    rw [Fintype.mem_piFinset, not_forall] at hy
    obtain ⟨s, hs⟩ := hy
    have h2 : B.repr (A' s (B (x s))) (y s) = 0 := by
      rw [← isAdjoint_iff.1 (hA s), star_eq_zero]
      exact not_not.1 fun h0 ↦ hs (ht s _ h0)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) h2, inner_zero_left]

end IsSiteProduct

/-- **Families of products of unitary operators that commute with a planar Hamiltonian**: for every
`w` a set of pairs of an operator `X` and of the operators `A_s` on the sites of which `X` is the
product. -/
structure IsUnitaryProductFamily (D : PlanarBounds) {Λ : Finset (ℤ × ℤ)} (pos : 𝔼 → ↥Λ)
    (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : κ → ℕ) (u : 𝔼 → κ → ℝ) [Fintype W]
    (𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))) (Sg : W → Finset 𝔼) :
    Prop where
  /-- `X` is the product of the `A_s`. -/
  product : ∀ w, ∀ a ∈ 𝒜 w, IsSiteProduct B a.1 a.2
  /-- The adjoint belongs to the family and is the inverse. -/
  adjoint : ∀ w, ∀ a ∈ 𝒜 w, ∃ a' ∈ 𝒜 w, ∀ s,
    IsAdjoint B (a.2 s) (a'.2 s) ∧ a'.2 s * a.2 s = 1 ∧ a.2 s * a'.2 s = 1
  /-- The heights and the energies are preserved. -/
  eq_of_ne_zero : ∀ w, ∀ a ∈ 𝒜 w, ∀ s l l', B.repr (a.2 s (B l')) l ≠ 0 →
    f l = f l' ∧ u s l = u s l'
  /-- A member acts on its sites only. -/
  eq_one : ∀ w, ∀ a ∈ 𝒜 w, ∀ s ∉ Sg w, a.2 s = 1
  /-- Different members commute; the factors at a site need not commute. -/
  commute : ∀ w w', w ≠ w' → ∀ a ∈ 𝒜 w, ∀ a' ∈ 𝒜 w', Commute a.1 a'.1
  /-- The members commute with the terms. -/
  commute_term : ∀ w, ∀ a ∈ 𝒜 w, ∀ p, Commute (extendL2 (configBasisL2 𝔼 κ) a.1) (T p)
  /-- Every member has a site. -/
  nonempty : ∀ w, (Sg w).Nonempty
  /-- The diameter of a member. -/
  edist_le : ∀ w, ∀ e ∈ Sg w, ∀ e' ∈ Sg w, (planeDomainGraph Λ).edist (pos e) (pos e') ≤ D.R
  /-- The number of members at a site. -/
  card_le : ∀ e, (Finset.univ.filter fun w ↦ e ∈ Sg w).card ≤ D.n

/-- The matrices of the factors of the products. -/
def factorMatrices (𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))) (w : W) :
    Set (𝔼 → Matrix κ κ ℂ) :=
  (fun a s ↦ basisMatrix B (a.2 s)) '' 𝒜 w

theorem restrictMatrix_basisMatrix_mul {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis κ ℂ M) {s : Finset κ} {A A' : Module.End ℂ M}
    (hs : ∀ j ∈ s, ∀ l, B.repr (A' (B j)) l ≠ 0 → l ∈ s) :
    restrictMatrix (basisMatrix B A) s * restrictMatrix (basisMatrix B A') s =
      restrictMatrix (basisMatrix B (A * A')) s := by
  ext i j
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ (repr_apply_apply_eq_sum B A A' i j (hs j j.property)).symm
  exact Finset.sum_coe_sort s fun z ↦ B.repr (A (B z)) i * B.repr (A' (B j)) z

theorem basisMatrix_one {κ M : Type*} [DecidableEq κ] [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis κ ℂ M) : basisMatrix B 1 = 1 := by
  ext i j
  change B.repr (B j) i = _
  rw [B.repr_self, Finsupp.single_apply, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

namespace IsUnitaryProductFamily

variable {B} [Fintype P] [Fintype W] [DecidableEq κ] {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)}
  {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
  {u : 𝔼 → κ → ℝ} {o : κ}
  {𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))} {Sg : W → Finset 𝔼}
  (h𝒜 : IsUnitaryProductFamily B D pos T f u 𝒜 Sg) (h : IsPlanarHamiltonian D pos T S f u o)

include h𝒜 h

omit [DecidableEq κ] in
theorem extendL2_apply [Nonempty 𝔼] {w : W}
    {a : Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M)} (ha : a ∈ 𝒜 w) {x : 𝔼 → κ}
    {m : 𝔼 → ℕ} (hm : ∀ s, f (x s) ≤ m s) (ψ : ConfigL2 𝔼 κ) :
    extendL2 (configBasisL2 𝔼 κ) a.1 ψ x =
      ∑ y ∈ Fintype.piFinset fun s ↦ states f (m s), (∏ s, basisMatrix B (a.2 s) (x s) (y s)) *
        ψ y := by
  classical
  obtain ⟨a', ha', h1⟩ := h𝒜.adjoint w a ha
  exact (h𝒜.product w a ha).extendL2_apply (h𝒜.product w a' ha') (fun s ↦ (h1 s).1)
    (fun s ↦ (h1 s).2.1) (fun s ↦ (h1 s).2.2) x
    (fun s l hl ↦ h.mem_states.2 ((h𝒜.eq_of_ne_zero w a ha s _ _ hl).1.symm.trans_le (hm s))) ψ

omit [DecidableEq κ] in
/-- **A function is invariant if and only if it is fixed by the operators of the family.** -/
theorem mem_invariantSubspace_iff [Nonempty 𝔼] {ψ : ConfigL2 𝔼 κ} :
    ψ ∈ invariantSubspace f (factorMatrices B 𝒜) ↔
      ∀ w, ∀ a ∈ 𝒜 w, extendL2 (configBasisL2 𝔼 κ) a.1 ψ = ψ := by
  constructor
  · intro hψ w a ha
    refine lp.ext (funext fun x ↦ ?_)
    rw [h𝒜.extendL2_apply h ha (fun s ↦ le_rfl) ψ]
    exact hψ w _ ⟨a, ha, rfl⟩ x
  · rintro hψ w _ ⟨a, ha, rfl⟩ x
    rw [← h𝒜.extendL2_apply h ha (fun s ↦ le_rfl) ψ, hψ w a ha]

omit [Fintype P] [DecidableEq κ] h in
/-- The compression of a member of the family to a box of heights. -/
theorem compressMatrix_extendL2 {w : W}
    {a : Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M)} (ha : a ∈ 𝒜 w) (M : 𝔼 → ℕ) :
    compressMatrix (boxConfig fun s ↦ states f (M s)) (extendL2 (configBasisL2 𝔼 κ) a.1) =
      piKronecker fun s ↦ restrictMatrix (basisMatrix B (a.2 s)) (states f (M s)) := by
  obtain ⟨a', ha', h1⟩ := h𝒜.adjoint w a ha
  have hb := (h𝒜.product w a ha).isL2Bounded (h𝒜.product w a' ha') (fun s ↦ (h1 s).1)
    (fun s ↦ (h1 s).2.1)
  ext x y
  rw [compressMatrix_apply, ← toL2_configBasisL2, extendL2_toL2 hb, toL2_apply,
    h𝒜.product w a ha, piKronecker_apply]
  rfl

/-- **The matrices of a family of products of unitary operators are a local symmetry.** -/
theorem isPlanarSymmetry : IsPlanarSymmetry D pos T f u (factorMatrices B 𝒜) Sg where
  eq_of_ne_zero := by
    rintro w _ ⟨a, ha, rfl⟩ s l l' hl
    exact h𝒜.eq_of_ne_zero w a ha s l l' hl
  unitary := by
    rintro w _ ⟨a, ha, rfl⟩ s M
    have : Nonempty 𝔼 := ⟨s⟩
    obtain ⟨a', ha', h1⟩ := h𝒜.adjoint w a ha
    have h2 : (restrictMatrix (basisMatrix B (a.2 s)) (states f M))ᴴ =
        restrictMatrix (basisMatrix B (a'.2 s)) (states f M) := by
      ext i j
      exact isAdjoint_iff.1 (h1 s).1 _ _
    rw [h2, restrictMatrix_basisMatrix_mul B fun j hj l hl ↦ h.mem_states.2
      ((h𝒜.eq_of_ne_zero w a ha s _ _ hl).1.trans_le (h.mem_states.1 hj)), (h1 s).2.1,
      basisMatrix_one]
    exact submatrix_one _ Subtype.val_injective
  star_mem := by
    rintro w _ ⟨a, ha, rfl⟩
    obtain ⟨a', ha', h1⟩ := h𝒜.adjoint w a ha
    refine ⟨a', ha', funext fun s ↦ ?_⟩
    ext i j
    exact (isAdjoint_iff.1 (h1 s).1 _ _).symm
  eq_one := by
    rintro w _ ⟨a, ha, rfl⟩ s hs
    exact (congrArg _ (h𝒜.eq_one w a ha s hs)).trans (basisMatrix_one B)
  commute := by
    rintro w w' hw _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ M
    have h2 : ∀ {w a}, a ∈ 𝒜 w → ∀ s, ∀ j ∈ states f (M s), ∀ l, B.repr (a.2 s (B j)) l ≠ 0 →
        l ∈ states f (M s) := fun ha s j hj l hl ↦ by
      have : Nonempty 𝔼 := ⟨s⟩
      exact h.mem_states.2 ((h𝒜.eq_of_ne_zero _ _ ha s _ _ hl).1.trans_le (h.mem_states.1 hj))
    change _ * _ = _ * _
    rw [piKronecker_mul, piKronecker_mul]
    simp only [restrictMatrix_basisMatrix_mul B (h2 ha' _),
      restrictMatrix_basisMatrix_mul B (h2 ha _)]
    ext x y
    have h3 := (h𝒜.product w a ha).mul (h𝒜.product w' a' ha') (fun s ↦ x s) fun s ↦ y s
    have h4 := (h𝒜.product w' a' ha').mul (h𝒜.product w a ha) (fun s ↦ x s) fun s ↦ y s
    rw [(h𝒜.commute w w' hw a ha a' ha').eq] at h3
    exact h3.symm.trans h4
  commute_term := by
    rintro w _ ⟨a, ha, rfl⟩ p M
    have : Nonempty 𝔼 := ⟨(h𝒜.nonempty w).choose⟩
    rw [← h𝒜.compressMatrix_extendL2 ha M]
    set e := boxConfig fun s ↦ states f (M s) with he
    set V := extendL2 (configBasisL2 𝔼 κ) a.1 with hV
    obtain ⟨a', ha', h1⟩ := h𝒜.adjoint w a ha
    have hrow (ψ : ConfigL2 𝔼 κ) (x) : V ψ (e x) = ∑ y, V (ketL2 (e y)) (e x) * ψ (e y) := by
      refine (h𝒜.extendL2_apply h ha (x := e x) (m := M)
        (fun s ↦ h.mem_states.1 (x s).property) ψ).trans (Eq.symm ?_)
      refine Finset.sum_bij (fun y _ ↦ e y)
        (fun y _ ↦ Fintype.mem_piFinset.2 fun s ↦ (y s).property)
        (fun y _ y' _ hy ↦ e.injective hy)
        (fun y hy ↦ ⟨fun s ↦ ⟨y s, Fintype.mem_piFinset.1 hy s⟩, Finset.mem_univ _, rfl⟩)
        fun y _ ↦ ?_
      have h3 := congrFun (congrFun (h𝒜.compressMatrix_extendL2 ha M) x) y
      rw [compressMatrix_apply] at h3
      rw [h3]
      rfl
    have hcol (y) : V (ketL2 (e y)) = ∑ z, V (ketL2 (e y)) (e z) • ketL2 (e z) := by
      refine lp.ext (funext fun k ↦ ?_)
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hk : k ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hk
        rw [Finset.sum_eq_single x (fun z _ hz ↦ by
          rw [ite_eq_right fun h0 ↦ hz (e.injective h0).symm, mul_zero]) (by simp)]
        simp
      · rw [Finset.sum_eq_zero fun z _ ↦ by
          rw [ite_eq_right fun h0 ↦ hk ⟨z, h0.symm⟩, mul_zero]]
        have hb := (h𝒜.product w a ha).isL2Bounded (h𝒜.product w a' ha') (fun s ↦ (h1 s).1)
          (fun s ↦ (h1 s).2.1)
        rw [hV, ← toL2_configBasisL2, extendL2_toL2 hb, toL2_apply, h𝒜.product w a ha]
        rw [he, h.range_boxConfig_states] at hk
        obtain ⟨s, hs⟩ : ∃ s, ¬f (k s) ≤ M s := by
          by_contra hcon
          push Not at hcon
          exact hk hcon
        refine Finset.prod_eq_zero (Finset.mem_univ s) (not_not.1 fun h0 ↦ hs ?_)
        exact (h𝒜.eq_of_ne_zero w a ha s _ _ h0).1.trans_le (h.mem_states.1 (y s).property)
    have h2 : V * T p = T p * V := (h𝒜.commute_term w a ha p).eq
    change _ * _ = _ * _
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [compressMatrix_apply]
    rw [← hrow (T p (ketL2 (e y))) x]
    change (V * T p) (ketL2 (e y)) (e x) = _
    rw [h2, mul_apply_eq_comp, hcol y, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm, ← hcol y]
  nonempty := h𝒜.nonempty
  edist_le := h𝒜.edist_le
  card_le := h𝒜.card_le

end IsUnitaryProductFamily

end LocalCutoff

end LGT

end
