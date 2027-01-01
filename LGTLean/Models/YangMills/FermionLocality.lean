/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VacuumEnergy
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Reduction.ProductVacuum.FermionicCut
import LGTLean.Reduction.WeakCouplingGroundState

/-!
# The hopping terms of fermions are local for their exchange factor

Consider a lattice gauge theory with fermions on the sites `E ⊕ V`, the links and the vertices
(`LGT.YangMills.MatterSites.siteSystem`), with the Jordan–Wigner strings `τ` in an order of the
vertices. Let `τ_v` be diagonal in the basis `bm` with the eigenvalues `t_v`, and let `μ₀` be the
lowest state of a vertex. The **parity** of a state `μ` of the vertex `v` is even if `t_v(μ) =
t_v(μ₀)`; the states of the links are even (`LGT.YangMills.MatterSites.vertexParity`). For the
exchange factor of fermions with these parities and the order of the vertices
(`LGT.YangMills.MatterSites.exchange`):

* the Wilson loops and the hopping terms `ψ†_x W ψ_y`, **strings included**, are local on their
  links and end vertices (`LGT.YangMills.MatterSites.wilsonLoop_mem_localAlgebra`,
  `LGT.YangMills.MatterSites.fermionHopping_mem_localAlgebra`);
* they preserve the total parity of the excitations;
* so the bounded operators `z X + z̄ X'` of these terms are local for the exchange factor in the
  sense of the limit without a cutoff (`LGT.YangMills.MatterSites.isLocalFor_extendL2`).

There is no condition on the gauge group: this covers `SU(3)`, where no central element acts as the
parity of the fermions. The corresponding statements for a tensor product of the spaces of the
links and vertices are in `LGTLean/Reduction/ProductVacuum/DynamicalMatter.lean`.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### Bounded operators from the algebra of local operators -/

section Extend

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] {o : κ}

omit [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] in
theorem extendL2_ketL2_apply {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) A C) (x y : 𝔼 → κ) :
    extendL2 (configBasisL2 𝔼 κ) A (ketL2 y) x =
      (configBasisL2 𝔼 κ).repr (A (configBasisL2 𝔼 κ y)) x := by
  rw [← toL2_configBasisL2, extendL2_toL2 hA, toL2_apply]

/-- **Bounded operators in the algebra of an exchange factor** `σ` that preserve a charge are local
for `σ`. -/
theorem IsLocalFor.of_mem_localAlgebra {P : Type*} {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {Q : Type*}
    [AddCommGroup Q] {q : (𝔼 → κ) → Q} {S : P → Finset 𝔼}
    {A : P → Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    (hq : ∀ x y : 𝔼 → κ, Apart (fun _ ↦ o) x y → q (join (fun _ ↦ o) x y) = q x + q y)
    (hσ : ∀ x, q x = 0 → σ.IsCentral x) (hA : ∀ p, ∃ C, IsL2Bounded (configBasisL2 𝔼 κ) (A p) C)
    (hAq : ∀ p x y, (configBasisL2 𝔼 κ).repr (A p (configBasisL2 𝔼 κ y)) x ≠ 0 → q x = q y)
    (hAS : ∀ p, A p ∈ localAlgebra (configBasisL2 𝔼 κ) σ (S p)) :
    IsLocalFor σ q S fun p ↦ extendL2 (configBasisL2 𝔼 κ) (A p) where
  join_eq := hq
  isCentral := hσ
  eq_of_ne_zero p x y hxy := by
    obtain ⟨C, hC⟩ := hA p
    rw [extendL2_ketL2_apply hC] at hxy
    exact hAq p x y hxy
  isLocal s p := by
    obtain ⟨C, hC⟩ := hA p
    have h1 := isLocal_siteMatrix (s := fun _ : 𝔼 ↦ insert o s) (incl_boxVacuum o s) (hAS p)
    have h2 : compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s)
        (extendL2 (configBasisL2 𝔼 κ) (A p)) =
          siteMatrix (configBasisL2 𝔼 κ) (fun _ : 𝔼 ↦ insert o s) (A p) := by
      ext x y
      exact extendL2_ketL2_apply hC _ _
    rw [h2]
    exact h1

end Extend

end LocalCutoff

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The exchange factor -/

section Exchange

variable {V E κ m : Type*}

/-- The order of the vertices, as a relation on the links and vertices. -/
def vertexRel [LT V] : E ⊕ V → E ⊕ V → Prop
  | .inr v, .inr w => v < w
  | _, _ => False

instance [LT V] [DecidableLT V] : DecidableRel (vertexRel (V := V) (E := E))
  | .inr v, .inr w => inferInstanceAs (Decidable (v < w))
  | .inr _, .inl _ => isFalse id
  | .inl _, _ => isFalse id

open Classical in
/-- **The parities relative to the lowest state** `μ₀` of a vertex: a state of the vertex `v` is
even if the string has the same eigenvalue on it as on `μ₀`. The states of the links are even. -/
def vertexParity (t : V → m → ℂ) (μ₀ : m) : E ⊕ V → κ × m → ZMod 2
  | .inr v, a => if t v a.2 = t v μ₀ then 0 else 1
  | .inl _, _ => 0

theorem vertexParity_vacuum (t : V → m → ℂ) (o : κ) (μ₀ : m) :
    ∀ s : E ⊕ V, vertexParity t μ₀ s (o, μ₀) = 0
  | .inr _ => ite_eq_left rfl
  | .inl _ => rfl

theorem isOddOrder_vertexParity [LinearOrder V] (t : V → m → ℂ) (μ₀ : m) :
    IsOddOrder (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀) vertexRel
  | .inr v, .inr w, _, _, hne, _, _ => by
    have h : v ≠ w := fun h ↦ hne (congrArg _ h)
    change v < w ↔ ¬ w < v
    exact ⟨fun h1 ↦ h1.le.not_gt, fun h1 ↦ lt_of_le_of_ne (not_lt.1 h1) h⟩
  | .inr _, .inl _, _, _, _, _, h => absurd h zero_ne_one
  | .inl _, _, _, _, _, h, _ => absurd h zero_ne_one

variable [Fintype V] [Fintype E] [LinearOrder V] [DecidableEq κ] [DecidableEq m]

/-- **The exchange factor of the fermions** on the links and vertices. -/
def exchange (t : V → m → ℂ) (o : κ) (μ₀ : m) :
    ExchangeFactor (X := fun _ : E ⊕ V ↦ κ × m) fun _ ↦ (o, μ₀) :=
  .fermionic (vertexParity t μ₀) vertexRel (vertexParity_vacuum t o μ₀)

/-- A neutral configuration is central. -/
theorem isCentral_exchange (t : V → m → ℂ) (o : κ) (μ₀ : m) {x : E ⊕ V → κ × m}
    (hx : parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀) x = 0) :
    (exchange t o μ₀).IsCentral x :=
  isCentral_fermionic (vertexParity_vacuum t o μ₀) (isOddOrder_vertexParity t μ₀) hx

end Exchange

/-! ### The operators of the sites -/

section SiteOperators

theorem isSiteOperator_siteAction {𝔼 κ M : Type*} [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis κ ℂ M) (x : 𝔼) (A : Module.End ℂ M) :
    IsSiteOperator (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ) x (fun _ ↦ 1)
      (fun a ↦ B.repr (A (B a))) (siteAction B x A) := fun y ↦ by
  rw [one_smul, siteAction_basis]
  have h : placeSite B x y = Finsupp.linearCombination ℂ
      (fun a ↦ configBasisL2 𝔼 κ (Function.update y x a)) ∘ₗ B.repr.toLinearMap :=
    B.ext fun a ↦ by
      rw [placeSite_basis, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, B.repr_self,
        Finsupp.linearCombination_single, one_smul]
  exact LinearMap.congr_fun h _

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [DecidableEq κ] [DecidableEq m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {t : V → m → ℂ} {o : κ}
  {μ₀ : m} {S : Finset (E ⊕ V)}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-- The operators of a link are local. -/
theorem linkAlg_mem_localAlgebra {e : E} (he : .inl e ∈ S) (A : Module.End ℂ (Space D)) :
    linkAlg V b bm e A ∈ localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange t o μ₀) S := by
  have h1 : linkAlg V b bm e A = siteAction (b.tensorProduct bm) (.inl e) (A.rTensor Mm) := rfl
  have h2 := isSiteOperator_siteAction (b.tensorProduct bm) (Sum.inl e : E ⊕ V) (A.rTensor Mm)
  rw [h1]
  exact IsSiteOperator.mem_localAlgebra (vertexParity_vacuum t o μ₀) (isOddOrder_vertexParity t μ₀)
    (fun _ _ _ ↦ rfl) h2 he

/-- The entries of a Wilson line are local on its links. -/
theorem wilsonLine_mem_localAlgebra : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, .inl e ∈ S) → ∀ i j : n, (𝐒).wilsonLine p i j ∈
      localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange t o μ₀) S
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    by_cases h : i = j
    · rw [ite_eq_left h]
      exact one_mem _
    · rw [ite_eq_right h]
      exact zero_mem _
  | _, _, .forward e p, h, i, j => by
    rw [wilsonLine_forward]
    rw [Lattice.Path.links, Finset.forall_mem_insert] at h
    exact Subalgebra.matrix_mul_apply_mem (A := Module.End ℂ _)
      (fun i j ↦ linkAlg_mem_localAlgebra h.1 (linkU D i j)) (wilsonLine_mem_localAlgebra p h.2) i j
  | _, _, .backward e p, h, i, j => by
    rw [wilsonLine_backward]
    rw [Lattice.Path.links, Finset.forall_mem_insert] at h
    exact Subalgebra.matrix_mul_apply_mem (A := Module.End ℂ _)
      (fun i j ↦ linkAlg_mem_localAlgebra h.1 (linkUrev D i j))
        (wilsonLine_mem_localAlgebra p h.2) i j

/-- **A Wilson loop is local** on its links. -/
theorem wilsonLoop_mem_localAlgebra {x : V} (p : Λ.Path x x) (h : ∀ e ∈ p.links, .inl e ∈ S) :
    (𝐒).wilsonLoop p ∈ localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange t o μ₀) S :=
  sum_mem fun i _ ↦ wilsonLine_mem_localAlgebra p h i i

section String

variable (ht : ∀ v μ, τ v (bm μ) = t v μ • bm μ) (hτ : ∀ v, τ v * τ v = 1)

include ht

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
/-- The string of a vertex is diagonal. -/
theorem matterAlg_string_basis (v : V) (k : E ⊕ V → κ × m) :
    matterAlg E b bm v (τ v) (𝐁 k) = t v (k (.inr v)).2 • 𝐁 k := by
  have h1 : ∀ a : κ × m, (τ v).lTensor (Space D) (b.tensorProduct bm a) =
      t v a.2 • b.tensorProduct bm a := fun a ↦ by
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, ht, TensorProduct.tmul_smul]
  have h2 : matterAlg E b bm v (τ v) =
      siteAction (b.tensorProduct bm) (.inr v) ((τ v).lTensor (Space D)) := rfl
  rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]

include hτ

omit [DecidableEq κ] [DecidableEq m] [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem stringValue_eq (v : V) (a : κ × m) :
    t v a.2 = t v μ₀ * paritySign (vertexParity (E := E) t μ₀ (.inr v) a) := by
  have h1 := string_value_mul_self ht hτ v a.2
  have h2 := string_value_mul_self ht hτ v μ₀
  by_cases h : t v a.2 = t v μ₀
  · simp [vertexParity, h]
  · have h3 : (t v a.2 - t v μ₀) * (t v a.2 + t v μ₀) = 0 := by linear_combination h1 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h)
    have h5 : vertexParity (E := E) t μ₀ (.inr v) a = 1 := ite_eq_right h
    rw [h5, paritySign_one]
    linear_combination h4

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
/-- The string of a set of vertices is diagonal: a constant times the sign of the parity. -/
theorem jwStringOn_configBasis (s : Finset V) (k : E ⊕ V → κ × m) :
    (𝐒).jwStringOn τ s (𝐁 k) = ((∏ l ∈ s, t l μ₀) *
      paritySign (∑ l ∈ s, vertexParity (E := E) t μ₀ (.inr l) (k (.inr l)))) • 𝐁 k := by
  induction s using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert v s hv ih =>
    have h0 : (𝐒).matterEmb v (τ v) (𝐁 k) = t v (k (.inr v)).2 • 𝐁 k :=
      matterAlg_string_basis ht v k
    rw [Finset.insert_eq, (𝐒).jwStringOn_union _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, ← Finset.insert_eq,
      Finset.prod_insert hv, Finset.sum_insert hv, h0, smul_smul, paritySign_add,
      stringValue_eq (E := E) (μ₀ := μ₀) ht hτ v (k (.inr v))]
    congr 1
    ring

omit [DecidableEq κ] [DecidableEq m] [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- An operator of a vertex that anticommutes with the string shifts the parity by one. -/
theorem vertexParity_eq_add_one {v : V} {A : Module.End ℂ Mm} (hA : τ v * A = -(A * τ v))
    {a a' : κ × m}
    (h : (b.tensorProduct bm).repr (A.lTensor (Space D) (b.tensorProduct bm a)) a' ≠ 0) :
    vertexParity (E := E) t μ₀ (.inr v) a' = vertexParity (E := E) t μ₀ (.inr v) a + 1 := by
  have h0 : bm.repr (A (bm a.2)) a'.2 ≠ 0 := fun h0 ↦ h (by
    rw [Module.Basis.tensorProduct_apply', LinearMap.lTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, h0]
    simp)
  have h1 : t v a'.2 = -t v a.2 := by
    refine eq_of_eigenvector_of_repr_ne_zero (ht v) (x := A (bm a.2)) ?_ h0
    have h2 := LinearMap.congr_fun hA (bm a.2)
    rw [mul_apply_eq_comp, LinearMap.neg_apply, mul_apply_eq_comp, ht, map_smul] at h2
    rw [h2, neg_smul]
  have h2 := stringValue_eq (E := E) (μ₀ := μ₀) ht hτ v a
  have h3 := stringValue_eq (E := E) (μ₀ := μ₀) ht hτ v a'
  have h4 : t v μ₀ ≠ 0 := fun h0 ↦ by
    have := string_value_mul_self ht hτ v μ₀
    simp [h0] at this
  rw [h1, h2, ← mul_neg] at h3
  exact eq_add_one_of_neg_sign (mul_left_cancel₀ h4 h3)

/-- **An odd operator of a vertex with its string is odd and local.** -/
theorem isOddLocal_jwString_mul {v : V} (hv : .inr v ∈ S) {A : Module.End ℂ Mm}
    (hA : τ v * A = -(A * τ v)) :
    IsOddLocal (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (vertexParity t μ₀) (exchange t o μ₀) S
      ((𝐒).jwString τ v * (𝐒).matterEmb v A) := by
  refine IsSiteOperator.isOddLocal (vertexParity_vacuum t o μ₀) (isOddOrder_vertexParity t μ₀)
    (e := .inr v) (c := fun a ↦ (∏ l with l < v, t l μ₀) •
      (b.tensorProduct bm).repr (A.lTensor (Space D) (b.tensorProduct bm a)))
    (fun a a' h ↦ vertexParity_eq_add_one (E := E) (b := b) (a := a) (a' := a') ht hτ hA
      fun h0 ↦ h ?_) (fun k ↦ ?_) hv
  · exact (congrArg (_ • ·) h0).trans (smul_zero _)
  · have h1 : (∑ l, if vertexRel l (.inr v) then vertexParity t μ₀ l (k l) else 0) =
        ∑ l with l < v, vertexParity (E := E) t μ₀ (.inr l) (k (.inr l)) := by
      rw [Fintype.sum_sum_type, Finset.sum_filter]
      exact (add_eq_right.2 (Finset.sum_eq_zero fun e _ ↦ ite_eq_right id)).trans
        (Finset.sum_congr rfl fun l _ ↦ rfl)
    have h2 : (𝐒).matterEmb v A (𝐁 k) = Finsupp.linearCombination ℂ
        (fun a ↦ 𝐁 (Function.update k (.inr v) a)) ((b.tensorProduct bm).repr
          (A.lTensor (Space D) (b.tensorProduct bm (k (.inr v))))) :=
      (isSiteOperator_siteAction (b.tensorProduct bm) (Sum.inr v) (A.lTensor (Space D)) k).trans
        (one_smul _ _)
    rw [((𝐒).commute_jwString_matterEmb τ le_rfl A).eq, mul_apply_eq_comp, jwString,
      jwStringOn_configBasis (μ₀ := μ₀) ht hτ, map_smul, h2]
    refine Eq.trans ?_ (congrArg₂ (· • ·) (congrArg paritySign h1.symm)
      (((Finsupp.linearCombination ℂ _).map_smul _ _).symm))
    rw [smul_smul, mul_comm]

/-- **A hopping term is local** on the links of its path and its two end vertices. -/
theorem fermionHopping_mem_localAlgebra (hJ : ∀ v, (matter v).IsJWString (τ v)) {x y : V}
    (p : Λ.Path x y) (hx : .inr x ∈ S) (hy : .inr y ∈ S) (h : ∀ e ∈ p.links, .inl e ∈ S) :
    (𝐒).fermionHopping τ p ∈
      localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange t o μ₀) S := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc]
  exact sum_mem fun a _ ↦ sum_mem fun b _ ↦
    (isOddLocal_jwString_mul ht hτ hx ((hJ x).anticomm_ψdag a)).mul_mul_mem
      (wilsonLine_mem_localAlgebra p h a b)
      (isOddLocal_jwString_mul ht hτ hy ((hJ y).anticomm_ψ b))

omit [DecidableEq κ] [DecidableEq m] in
/-- **An operator that commutes with the total parity preserves the parity of the excitations.** -/
theorem parity_eq_of_repr_ne_zero {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hA : Commute ((𝐒).jwStringOn τ Finset.univ) A) {x y : E ⊕ V → κ × m}
    (h : (𝐁).repr (A (𝐁 y)) x ≠ 0) :
    parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀) x =
      parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀) y := by
  have h1 := eq_of_eigenvector_of_repr_ne_zero
    (jwStringOn_configBasis (Λ := Λ) (matter := matter) (b := b) (μ₀ := μ₀) ht hτ Finset.univ)
    (x := A (𝐁 y)) (by
      rw [← mul_apply_eq_comp, hA.eq, mul_apply_eq_comp,
        jwStringOn_configBasis (μ₀ := μ₀) ht hτ, map_smul]) h
  have h2 : ∏ v, t v μ₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h0 ↦ by
    have := string_value_mul_self ht hτ v μ₀
    simp [h0] at this
  have h3 : ∀ k : E ⊕ V → κ × m,
      parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀) k =
        ∑ v, vertexParity (E := E) t μ₀ (.inr v) (k (.inr v)) := fun k ↦ by
    rw [parity, Fintype.sum_sum_type]
    simp [vertexParity]
  rw [h3, h3]
  exact paritySign_injective (mul_left_cancel₀ h2 h1)

omit [DecidableEq κ] [DecidableEq m] [Fintype E] ht hτ in
/-- A Wilson loop commutes with the total parity. -/
theorem commute_jwStringOn_wilsonLoop {x : V} (p : Λ.Path x x) :
    Commute ((𝐒).jwStringOn τ Finset.univ) ((𝐒).wilsonLoop p) :=
  (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
    (Commute.sum_right _ _ _ fun i _ ↦ (𝐒).commute_matterEmb_wilsonLine l (τ l) p i i).symm).symm

omit [DecidableEq κ] [DecidableEq m] [Fintype E] ht hτ in
/-- A hopping term commutes with the total parity. -/
theorem commute_jwStringOn_fermionHopping (hJ : ∀ v, (matter v).IsJWString (τ v)) {x y : V}
    (p : Λ.Path x y) :
    Commute ((𝐒).jwStringOn τ Finset.univ) ((𝐒).fermionHopping τ p) := by
  have hW : ∀ i j, Commute ((𝐒).jwStringOn τ Finset.univ) ((𝐒).wilsonLine p i j) := fun i j ↦
    (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      ((𝐒).commute_matterEmb_wilsonLine l (τ l) p i j).symm).symm
  simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦ ?_
  have h1 := (𝐒).jwStringOn_univ_mul_jwCreation hJ x a
  have h2 := (𝐒).jwStringOn_univ_mul_jwAnnihilation hJ y b
  change _ * _ = _ * _
  rw [← mul_assoc, h1, neg_mul, mul_assoc, ← mul_assoc _ ((𝐒).wilsonLine p a b), (hW a b).eq,
    mul_assoc, h2, mul_neg, mul_neg, neg_neg]
  simp only [mul_assoc]

/-- **Bounded operators that are local for the fermions and preserve their parity** satisfy the
conditions of the limit without a cutoff. -/
theorem isLocalFor_extendL2 {P : Type*} {S : P → Finset (E ⊕ V)}
    {A : P → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} (hA : ∀ p, ∃ C, IsL2Bounded 𝐁 (A p) C)
    (hAS : ∀ p, A p ∈ localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange t o μ₀) (S p))
    (hAp : ∀ p, Commute ((𝐒).jwStringOn τ Finset.univ) (A p)) :
    IsLocalFor (exchange t o μ₀)
      (parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀)) S fun p ↦ extendL2 𝐁 (A p) :=
  .of_mem_localAlgebra (fun _ _ ↦ parity_join (vertexParity_vacuum t o μ₀))
    (fun _ ↦ isCentral_exchange t o μ₀) hA
    (fun p _ _ ↦ parity_eq_of_repr_ne_zero (Λ := Λ) (matter := matter) (b := b) ht hτ (hAp p)) hAS

end String

end SiteOperators

/-! ### The cut -/

section Cut

variable {V E κ m : Type*} [Fintype V] [Fintype E] [LinearOrder V] [DecidableEq E]
  [DecidableEq κ] [DecidableEq m]

/-- **The exchange factor of the fermions factorizes along every cut** whose vertices come first in
the order, between any states of the sites. -/
theorem exists_factorsAlong_exchange (t : V → m → ℂ) (o : κ) (μ₀ : m) {A : Finset (E ⊕ V)}
    (hA : ∀ v w, .inr v ∈ A → .inr w ∉ A → v < w) (s : Finset (κ × m)) :
    ∃ σA σB, ((exchange t o μ₀).restrict (fun _ : E ⊕ V ↦ insert (o, μ₀) s)
      (incl_boxVacuum (o, μ₀) s)).FactorsAlong A σA σB := by
  refine exists_factorsAlong_restrict_fermionic (X := fun _ : E ⊕ V ↦ κ × m)
    (vertexParity_vacuum t o μ₀) (isOddOrder_vertexParity t μ₀) (fun e he e' he' a a' h h' ↦ ?_) _ _
  rcases e with e | v
  · exact absurd h zero_ne_one
  rcases e' with e' | w
  · exact absurd h' zero_ne_one
  · exact ⟨hA v w he he', (hA v w he he').not_gt⟩

end Cut

end MatterSites

end YangMills

end LGT

end
