/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi

/-!
# Commuting conditional expectations, one for each site

Let `𝒜` be an algebra of operators of a system of sites `J`. Averaging over one site `i` is a
linear map `ε_i` of `𝒜`, the normalized partial trace over that site. This file takes the
properties of these maps as the data (`ManyBody.SiteExpectations`): every `ε_i` is an idempotent
that fixes `1`, is linear over the operators it fixes, and commutes with every `ε_j`. An operator is
*supported* on a set `S` of sites if the averages over all other sites fix it
(`ManyBody.SiteExpectations.supported`), and `ε_S` is the composition of the averages over all
sites outside `S` (`ManyBody.SiteExpectations.expectation`).

The point of the definition is that it does not ask operators of different sites to commute, so
that it applies to fermions (`LGTLean/Realization/FermionExpectation.lean`), and that classical
labels can be added as further sites (`ManyBody.SiteExpectations.withLabels`).

The main statement, on which transfer operators rest, is that an operator `X` may be replaced by
its average as long as the sites averaged over are not seen by the other factor:
`ε_S(X Z) = ε_S(ε_U(X) Z)` for `X` supported on `R` and `Z` on `M` with `R ∩ M ⊆ U` and
`R ∩ S ⊆ U` (`ManyBody.SiteExpectations.expectation_expectation_mul`).

This file mentions no gauge theory; it belongs in QICLean, where `ε_S` for the matrices of a finite
system is the region expectation.

## Main definitions

* `ManyBody.SiteExpectations`, `ManyBody.SiteExpectations.supported`,
  `ManyBody.SiteExpectations.expectation`.
* `ManyBody.SiteExpectations.withLabels` — the operators depending on classical labels;
  `ManyBody.SiteExpectations.sumLabels` — a functional summed over the labels.
-/

noncomputable section

namespace ManyBody

/-- **Commuting conditional expectations, one for each site** of a system with algebra of
operators `𝒜`: `single i` averages over the site `i`. -/
structure SiteExpectations (𝕜 J 𝒜 : Type*) [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜] where
  /-- The average over one site. -/
  single : J → Module.End 𝕜 𝒜
  /-- The average of the identity is the identity. -/
  single_one : ∀ i, single i 1 = 1
  /-- The average over a site is idempotent. -/
  single_single : ∀ i X, single i (single i X) = single i X
  /-- The averages over different sites commute. -/
  commute_single : ∀ i j, Commute (single i) (single j)
  /-- An operator that does not see the site `i` can be taken out on the left. -/
  single_mul_left : ∀ i Z X, single i Z = Z → single i (Z * X) = Z * single i X
  /-- An operator that does not see the site `i` can be taken out on the right. -/
  single_mul_right : ∀ i Z X, single i Z = Z → single i (X * Z) = single i X * Z

namespace SiteExpectations

section Semiring

variable {𝕜 J 𝒜 : Type*} [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]
  (ε : SiteExpectations 𝕜 J 𝒜)

/-- **The operators supported on a set `S` of sites**: those fixed by the average over every other
site. -/
def supported (S : Set J) : Subalgebra 𝕜 𝒜 where
  carrier := {X | ∀ i ∉ S, ε.single i X = X}
  mul_mem' hX hY i hi := by rw [ε.single_mul_left i _ _ (hX i hi), hY i hi]
  add_mem' hX hY i hi := by rw [map_add, hX i hi, hY i hi]
  algebraMap_mem' z i _ := by rw [Algebra.algebraMap_eq_smul_one, map_smul, ε.single_one]

variable {ε}

theorem mem_supported_iff {S : Set J} {X : 𝒜} :
    X ∈ ε.supported S ↔ ∀ i ∉ S, ε.single i X = X :=
  Iff.rfl

theorem supported_mono {S T : Set J} (h : S ⊆ T) : ε.supported S ≤ ε.supported T :=
  fun _ hX i hi ↦ hX i fun h' ↦ hi (h h')

variable (ε)

/-- Averaging over a site does not enlarge the support. -/
theorem single_mem_supported {S : Set J} {X : 𝒜} (hX : X ∈ ε.supported S) (i : J) :
    ε.single i X ∈ ε.supported S := fun j hj ↦ by
  rw [← mul_apply_eq_comp, (ε.commute_single j i).eq, mul_apply_eq_comp, hX j hj]

variable [Fintype J]

open Classical in
/-- **The average over all sites outside `S`**, a conditional expectation onto the operators
supported on `S`. -/
def expectation (S : Set J) : Module.End 𝕜 𝒜 :=
  (Finset.univ.filter (· ∉ S)).noncommProd ε.single fun i _ j _ _ ↦ ε.commute_single i j

variable {ε}

/-- A property of operators that is kept by the averages over the sites outside `S` holds for
`ε_S(X)`. -/
theorem expectation_induction {S : Set J} {P : 𝒜 → Prop} {X : 𝒜} (h0 : P X)
    (h : ∀ i ∉ S, ∀ Y, P Y → P (ε.single i Y)) : P (ε.expectation S X) := by
  classical
  have key : ∀ (t : Finset J) (hc : (t : Set J).Pairwise fun i j ↦
      Commute (ε.single i) (ε.single j)), (∀ i ∈ t, i ∉ S) → P (t.noncommProd ε.single hc X) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ ↦ by simpa using h0
    | insert a t ha ih =>
      intro hc hS
      rw [Finset.noncommProd_insert_of_notMem t a _ hc ha, mul_apply_eq_comp]
      exact h a (hS a (Finset.mem_insert_self a t)) _
        (ih _ fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
  exact key _ _ fun i hi ↦ by simpa using hi

/-- The average over the sites outside `S` absorbs the average over one of them. -/
theorem expectation_single {S : Set J} {i : J} (hi : i ∉ S) (X : 𝒜) :
    ε.expectation S (ε.single i X) = ε.expectation S X := by
  classical
  have hm : i ∈ Finset.univ.filter (· ∉ S) := by simpa using hi
  have h := LinearMap.congr_fun (Finset.noncommProd_erase_mul _ hm ε.single
    fun i _ j _ _ ↦ ε.commute_single i j)
  refine (h _).symm.trans (Eq.trans ?_ (h X))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ε.single_single]

theorem single_expectation {S : Set J} {i : J} (hi : i ∉ S) (X : 𝒜) :
    ε.single i (ε.expectation S X) = ε.expectation S X := by
  classical
  have hm : i ∈ Finset.univ.filter (· ∉ S) := by simpa using hi
  have h := LinearMap.congr_fun (Finset.mul_noncommProd_erase _ hm ε.single
    fun i _ j _ _ ↦ ε.commute_single i j) X
  refine (congrArg (ε.single i) h.symm).trans (Eq.trans ?_ h)
  rw [mul_apply_eq_comp, ε.single_single]

/-- The average over the sites outside `S` is supported on `S`. -/
theorem expectation_mem_supported (S : Set J) (X : 𝒜) :
    ε.expectation S X ∈ ε.supported S :=
  fun _ hi ↦ single_expectation hi X

/-- The average over the sites outside `S` fixes the operators supported on `S`. -/
theorem expectation_of_mem {S : Set J} {X : 𝒜} (hX : X ∈ ε.supported S) :
    ε.expectation S X = X :=
  expectation_induction (P := (· = X)) rfl fun i hi Y hY ↦ by rw [hY, hX i hi]

/-- An operator supported on `S` can be taken out of the average on the left. -/
theorem expectation_mul_left {S : Set J} {X : 𝒜} (hX : X ∈ ε.supported S) (Y : 𝒜) :
    ε.expectation S (X * Y) = X * ε.expectation S Y := by
  classical
  have key : ∀ (t : Finset J) (hc : (t : Set J).Pairwise fun i j ↦
      Commute (ε.single i) (ε.single j)), (∀ i ∈ t, i ∉ S) →
        t.noncommProd ε.single hc (X * Y) = X * t.noncommProd ε.single hc Y := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ ↦ by simp
    | insert a t ha ih =>
      intro hc hS
      rw [Finset.noncommProd_insert_of_notMem t a _ hc ha, mul_apply_eq_comp, mul_apply_eq_comp,
        ih _ fun i hi ↦ hS i (Finset.mem_insert_of_mem hi),
        ε.single_mul_left a _ _ (hX a (hS a (Finset.mem_insert_self a t)))]
  exact key _ _ fun i hi ↦ by simpa using hi

/-- Averages do not enlarge the support. -/
theorem expectation_mem_supported_of_mem {R : Set J} {X : 𝒜} (hX : X ∈ ε.supported R)
    (S : Set J) : ε.expectation S X ∈ ε.supported R :=
  expectation_induction (P := (· ∈ ε.supported R)) hX fun i _ _ hY ↦
    ε.single_mem_supported hY i

/-- **An operator may be averaged over the sites that the other factor does not see**:
`ε_S(ε_U(X) Z) = ε_S(X Z)` for `X` supported on `R` and `Z` on `M` with `R ∩ M ⊆ U` and
`R ∩ S ⊆ U`. -/
theorem expectation_expectation_mul {R M S U : Set J} {X Z : 𝒜} (hX : X ∈ ε.supported R)
    (hZ : Z ∈ ε.supported M) (hM : R ∩ M ⊆ U) (hS : R ∩ S ⊆ U) :
    ε.expectation S (ε.expectation U X * Z) = ε.expectation S (X * Z) := by
  refine (expectation_induction (P := fun Y ↦ Y ∈ ε.supported R ∧
    ε.expectation S (Y * Z) = ε.expectation S (X * Z)) ⟨hX, rfl⟩ fun i hi Y hY ↦
      ⟨ε.single_mem_supported hY.1 i, ?_⟩).2
  by_cases hR : i ∈ R
  · rw [← ε.single_mul_right i Z Y (hZ i fun h ↦ hi (hM ⟨hR, h⟩)),
      expectation_single fun h ↦ hi (hS ⟨hR, h⟩), hY.2]
  · rw [hY.1 i hR, hY.2]

/-- **The averages compose along inclusions**: `ε_S ε_U = ε_S` for `S ⊆ U`. -/
theorem expectation_expectation {S U : Set J} (h : S ⊆ U) (X : 𝒜) :
    ε.expectation S (ε.expectation U X) = ε.expectation S X :=
  expectation_induction (P := fun Y ↦ ε.expectation S Y = ε.expectation S X) rfl
    fun i hi Y hY ↦ by rw [expectation_single fun h' ↦ hi (h h'), hY]

/-- A linear functional that is invariant under the average over every site is invariant under
`ε_S`. -/
theorem apply_expectation {M : Type*} [AddCommMonoid M] [Module 𝕜 M] {τ : 𝒜 →ₗ[𝕜] M}
    (hτ : ∀ i X, τ (ε.single i X) = τ X) (S : Set J) (X : 𝒜) :
    τ (ε.expectation S X) = τ X :=
  expectation_induction (P := fun Y ↦ τ Y = τ X) rfl fun i _ Y hY ↦ (hτ i Y).trans hY

end Semiring

/-! ### Classical labels -/

section Labels

variable {𝕜 J P 𝒜 : Type*} {m : P → Type*} [Field 𝕜] [CharZero 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]
  [DecidableEq P] [∀ p, Fintype (m p)]

/-- The average of a function of the labels over the label `p`. -/
def labelAverage (p : P) : Module.End 𝕜 ((∀ p, m p) → 𝒜) where
  toFun F c := (Fintype.card (m p) : 𝕜)⁻¹ • ∑ a, F (Function.update c p a)
  map_add' F F' := by
    funext c
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' z F := by
    funext c
    simp [Finset.smul_sum, smul_comm z]

omit [CharZero 𝕜] in
theorem labelAverage_apply (p : P) (F : (∀ p, m p) → 𝒜) (c : ∀ p, m p) :
    labelAverage (𝕜 := 𝕜) p F c =
      (Fintype.card (m p) : 𝕜)⁻¹ • ∑ a, F (Function.update c p a) :=
  rfl

variable [∀ p, Nonempty (m p)]

/-- A function of the labels is fixed by the average over the label `p` exactly if it does not
depend on that label. -/
theorem labelAverage_eq_self_iff {p : P} {F : (∀ p, m p) → 𝒜} :
    labelAverage (𝕜 := 𝕜) p F = F ↔ ∀ c a, F (Function.update c p a) = F c := by
  constructor
  · intro h c a
    rw [← h]
    simp only [labelAverage_apply, Function.update_idem]
  · intro h
    funext c
    have h0 : (Fintype.card (m p) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [labelAverage_apply, h, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ h0, one_smul]

variable (m) in
/-- **Classical labels as further sites**: for operators `F(c)` depending on labels `c p ∈ m p`,
the averages of `ε` for fixed labels and the averages over each label. A function is supported on a
set of sites and labels if its values are supported on those sites and it depends on those labels
only. -/
def withLabels (ε : SiteExpectations 𝕜 J 𝒜) :
    SiteExpectations 𝕜 (J ⊕ P) ((∀ p, m p) → 𝒜) where
  single := Sum.elim (fun i ↦ LinearMap.compLeft (ε.single i) (∀ p, m p)) labelAverage
  single_one i := by
    rcases i with i | p
    · funext c
      exact ε.single_one i
    · exact labelAverage_eq_self_iff.mpr fun _ _ ↦ rfl
  single_single i F := by
    rcases i with i | p
    · funext c
      exact ε.single_single i _
    · refine labelAverage_eq_self_iff.mpr fun c a ↦ ?_
      simp only [Sum.elim_inr, labelAverage_apply, Function.update_idem]
  commute_single i j := by
    rcases i with i | p <;> rcases j with j | q
    · refine LinearMap.ext fun F ↦ funext fun c ↦ ?_
      exact LinearMap.congr_fun (ε.commute_single i j).eq (F c)
    · refine LinearMap.ext fun F ↦ funext fun c ↦ ?_
      simp [labelAverage_apply, LinearMap.compLeft_apply, map_sum]
    · refine LinearMap.ext fun F ↦ funext fun c ↦ ?_
      simp [labelAverage_apply, LinearMap.compLeft_apply, map_sum]
    · refine LinearMap.ext fun F ↦ funext fun c ↦ ?_
      by_cases hpq : p = q
      · subst hpq
        rfl
      · simp only [Sum.elim_inr, mul_apply_eq_comp, labelAverage_apply, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [smul_comm, Function.update_comm hpq]
  single_mul_left i Z F h := by
    rcases i with i | p
    · funext c
      exact ε.single_mul_left i _ _ (congrFun h c)
    · have h' := labelAverage_eq_self_iff.mp h
      funext c
      simp only [Sum.elim_inr, labelAverage_apply, Pi.mul_apply, h', ← Finset.mul_sum,
        mul_smul_comm]
  single_mul_right i Z F h := by
    rcases i with i | p
    · funext c
      exact ε.single_mul_right i _ _ (congrFun h c)
    · have h' := labelAverage_eq_self_iff.mp h
      funext c
      simp only [Sum.elim_inr, labelAverage_apply, Pi.mul_apply, h', ← Finset.sum_mul,
        smul_mul_assoc]

/-- A function of the labels is supported on a set of sites and labels if its values are supported
on those sites and it depends on those labels only. -/
theorem mem_supported_withLabels {ε : SiteExpectations 𝕜 J 𝒜} {S : Set (J ⊕ P)}
    {F : (∀ p, m p) → 𝒜} (h1 : ∀ c, F c ∈ ε.supported (Sum.inl ⁻¹' S))
    (h2 : ∀ c c', (∀ p, Sum.inr p ∈ S → c p = c' p) → F c = F c') :
    F ∈ (ε.withLabels m).supported S := by
  rintro (i | p) hi
  · funext c
    exact h1 c i hi
  · refine labelAverage_eq_self_iff.mpr fun c a ↦ h2 _ _ fun q hq ↦ ?_
    have hne : q ≠ p := fun h ↦ hi (h ▸ hq)
    rw [Function.update_of_ne hne]

omit [CharZero 𝕜] [∀ p, Nonempty (m p)] in
variable (m) in
/-- **A functional summed over the labels**: `F ↦ Σ_c τ(F(c))`. -/
def sumLabels [Fintype P] {M : Type*} [AddCommMonoid M] [Module 𝕜 M] (τ : 𝒜 →ₗ[𝕜] M) :
    ((∀ p, m p) → 𝒜) →ₗ[𝕜] M :=
  ∑ c, τ ∘ₗ LinearMap.proj c

omit [CharZero 𝕜] [∀ p, Nonempty (m p)] in
theorem sumLabels_apply [Fintype P] {M : Type*} [AddCommMonoid M] [Module 𝕜 M] (τ : 𝒜 →ₗ[𝕜] M)
    (F : (∀ p, m p) → 𝒜) : sumLabels m τ F = ∑ c, τ (F c) := by
  simp [sumLabels]

/-- **The sum over the labels of an invariant functional is invariant.** -/
theorem sumLabels_single [Fintype P] {ε : SiteExpectations 𝕜 J 𝒜} {M : Type*}
    [AddCommMonoid M] [Module 𝕜 M] {τ : 𝒜 →ₗ[𝕜] M} (hτ : ∀ i X, τ (ε.single i X) = τ X)
    (i : J ⊕ P) (F : (∀ p, m p) → 𝒜) :
    sumLabels m τ ((ε.withLabels m).single i F) = sumLabels m τ F := by
  rw [sumLabels_apply, sumLabels_apply]
  rcases i with i | p
  · exact Finset.sum_congr rfl fun c _ ↦ hτ i (F c)
  · have h0 : (Fintype.card (m p) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ c : ∀ p, m p, ∑ a, τ (F (Function.update c p a)) =
        (Fintype.card (m p) : 𝕜) • ∑ c, τ (F c) := by
      let e : (∀ p, m p) × m p ≃ (∀ p, m p) × m p :=
        { toFun := fun z ↦ (Function.update z.1 p z.2, z.1 p)
          invFun := fun z ↦ (Function.update z.1 p z.2, z.1 p)
          left_inv := fun z ↦ by simp
          right_inv := fun z ↦ by simp }
      rw [← Fintype.sum_prod_type' fun c a ↦ τ (F (Function.update c p a))]
      refine (Equiv.sum_comp e fun z ↦ τ (F z.1)).trans ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ]
      rw [← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
    change ∑ c, τ ((Fintype.card (m p) : 𝕜)⁻¹ • ∑ a, F (Function.update c p a)) = _
    simp only [map_smul, map_sum]
    rw [← Finset.smul_sum, hsum, smul_smul, inv_mul_cancel₀ h0, one_smul]

end Labels

end SiteExpectations

end ManyBody

end
