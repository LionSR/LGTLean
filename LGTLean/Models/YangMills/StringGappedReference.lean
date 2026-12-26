/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.StraightString
import LGTLean.Models.YangMills.MatterLattice
import LGTLean.Models.YangMills.StringProjection
import LGTLean.Reduction.GappedReference

/-!
# A straight string of flux has a gap for the changes on small sets

Lattice gauge theory of a compact group with matter on a finite lattice of any dimension, without a
cutoff of the representations. The energy of a configuration is `a C(J)` for every link with the
representation `J` and `M δ_v` for the matter at every vertex. A string of flux in an irreducible
representation `A` with the least energy `C(A) > 0` lies on a straight path
(`LGT.IsStraightString`).

**The charge under the centre.** Let `z₀` be a central element of the group that acts in the
representation `J` as the number `χ_J`. An operator on `X` that commutes with the gauge
transformations changes the numbers `χ` of the links by a conserved flow on the links of `X`
(`LGT.YangMills.MatterSites.isConservedFlow_charge`), whatever the flux outside `X` is.

`LGT.YangMills.MatterSites.isGappedReference_string`: **if `χ_A ≠ 1`, the string satisfies the
conditions `LGT.IsGappedReference` with the gap `a C(A)`** for the sets `X` with
`a C(A) (|X ∩ S| + 1) ≤ M`, `|X ∩ S|` the number of the links of the string in `X`. The projections
are the `Π_X` of `LGTLean.Models.YangMills.StringSpace`. So by `LGT.IsGappedReference.exists_state`
the string is metastable for small bounded gauge-invariant local terms.

The reason: a change without quarks that is not a change of the colours alone moves flux to a link
of `X` outside the string, and then the number of the links with flux in `X` grows
(`LGT.IsStraightString.card_lt`). Each of them has at least the energy `a C(A)`.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {r : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : V → m}
  {A : ι} {s : Fin r → E} {p : Fin (r + 1) → V} {X : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {δ : V → m → ℝ} {t : V → m → ℂ} {rk : V ↪ ℕ}
  {z₀ : G} {χ : ι → ℂˣ}

/-! ### The charge under a central element -/

variable (Λ χ) in
/-- The factor of a site under the rotation at `v` by the central element. -/
def centreFactor (v : V) (x : E ⊕ V → (Σ J, d J × d J) × m) : E ⊕ V → ℂˣ
  | .inl e => (if Λ.src e = v then χ (x (.inl e)).1.1 else 1) *
      (if Λ.dst e = v then χ (x (.inl e)).1.1 else 1)⁻¹
  | .inr _ => 1

omit [Fintype V] in
/-- Equal products of the factors at all vertices give a conserved flow. -/
theorem isConservedFlow_of_prod_centreFactor
    (h : ∀ v, ∏ u ∈ X, centreFactor Λ χ v x u = ∏ u ∈ X, centreFactor Λ χ v y u) :
    IsConservedFlow Λ fun e ↦
      if .inl e ∈ X then χ (x (.inl e)).1.1 / χ (y (.inl e)).1.1 else 1 := by
  classical
  intro v
  have key : ∀ x : E ⊕ V → (Σ J, d J × d J) × m, ∏ u ∈ X, centreFactor Λ χ v x u =
      (∏ e with Λ.src e = v, if .inl e ∈ X then χ (x (.inl e)).1.1 else 1) /
        ∏ e with Λ.dst e = v, if .inl e ∈ X then χ (x (.inl e)).1.1 else 1 := fun x ↦ by
    let F : Finset E := Finset.univ.filter fun e ↦ .inl e ∈ X
    have h1 : ∏ u ∈ X, centreFactor Λ χ v x u =
        ∏ e ∈ F, centreFactor Λ χ v x (.inl e) := by
      symm
      refine Finset.prod_of_injOn Sum.inl Sum.inl_injective.injOn
        (fun e he ↦ (Finset.mem_filter.1 he).2) (fun u hu hu' ↦ ?_) fun _ _ ↦ rfl
      rcases u with e | w
      · exact (hu' ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, rfl⟩).elim
      · rfl
    rw [h1, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change (if _ then (if _ then _ else _) * (if _ then _ else _)⁻¹ else _) = _
    split_ifs <;> simp [div_eq_mul_inv]
  have h1 := h v
  rw [key, key] at h1
  have h2 : ∀ P : E → Prop, [DecidablePred P] → (∏ e with P e, if .inl e ∈ X then
      χ (x (.inl e)).1.1 / χ (y (.inl e)).1.1 else 1) =
      (∏ e with P e, if .inl e ∈ X then χ (x (.inl e)).1.1 else 1) /
        ∏ e with P e, if .inl e ∈ X then χ (y (.inl e)).1.1 else 1 := fun P _ ↦ by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  change (∏ e with Λ.src e = v, _) = ∏ e with Λ.dst e = v, _
  rw [h2, h2]
  rw [div_eq_div_iff_mul_eq_mul] at h1 ⊢
  rw [h1, mul_comm]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hz : ∀ J, R.rep J z₀ = (χ J : ℂ) • 1)

local notation "𝐑" => partialL2 b bm Λ matter X

include hl hr hM hb hz

/-- The rotation by a central element is a number on the configurations with invariant matter. -/
theorem partialL2_centre (v : V) (hx : ∀ w, .inr w ∈ X →
      ∀ g, ((matter w).charge g).val (bm (x (.inr w)).2) = bm (x (.inr w)).2) :
    𝐑 (Pi.mulSingle v z₀) (ketL2 x) =
      ((∏ u ∈ X, centreFactor Λ χ v x u : ℂˣ) : ℂ) • ketL2 x := by
  classical
  -- the numbers have the absolute value one
  have hstar : ∀ J, Nonempty (d J) → star (χ J : ℂ) = ((χ J)⁻¹ : ℂˣ) := fun J ⟨i⟩ ↦ by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (R.unitary J z₀)) i) i
    rw [hz, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one] at h1
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h1
  induction X using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Units.val_one, one_smul]
    exact partialL2_ketL2_of_fixed hl hr hM (fun e he ↦ absurd he (Finset.notMem_empty _))
      fun w hw ↦ absurd hw (Finset.notMem_empty _)
  | insert u Y hu ih =>
    rw [Finset.insert_eq, partialL2_union hl hr hM (Finset.disjoint_singleton_left.2 hu),
      mul_apply_eq_comp, ih fun w hw ↦ hx w (Finset.mem_insert_of_mem hw), map_smul,
      ← Finset.insert_eq, Finset.prod_insert hu, Units.val_mul, mul_comm, mul_smul]
    congr 1
    rcases u with e | w
    · obtain ⟨⟨⟨J, i, q⟩, ν⟩, hJ⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
      have hL : linkAlg V b bm e (leftHom D z₀) (configBasisL2 _ _ x) =
          (χ J : ℂ) • configBasisL2 _ _ x := by
        rw [linkAlg_leftHom_basis hb z₀ hJ.symm, hz, Fintype.sum_eq_single i fun a' ha' ↦ by
          rw [Matrix.smul_apply, Matrix.one_apply_ne ha', smul_zero, zero_smul],
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hJ,
          Function.update_eq_self]
      have hR : linkAlg V b bm e (rightHom D z₀) (configBasisL2 _ _ x) =
          (((χ J)⁻¹ : ℂˣ) : ℂ) • configBasisL2 _ _ x := by
        rw [linkAlg_rightHom_basis hb z₀ hJ.symm, hz, Fintype.sum_eq_single q fun a' ha' ↦ by
          rw [Matrix.smul_apply, Matrix.one_apply_ne ha', smul_zero, star_zero, zero_smul],
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hstar J ⟨i⟩, hJ,
          Function.update_eq_self]
      have hw : ((centreFactor Λ χ v x (.inl e) : ℂˣ) : ℂ) =
          ((if Λ.src e = v then χ J else 1 : ℂˣ) : ℂ) *
            ((if Λ.dst e = v then (χ J)⁻¹ else 1 : ℂˣ) : ℂ) := by
        rw [← Units.val_mul]
        congr 1
        change (if _ then χ (x (.inl e)).1.1 else 1) * (if _ then χ (x (.inl e)).1.1 else 1)⁻¹ = _
        rw [← hJ]
        split_ifs <;> simp
      rw [hw, ← toL2_configBasisL2, partialL2, extendL2_toL2 (isL2Bounded_partialEnd hl hr hM _ _),
        partialEnd_inl, map_mul, mul_apply_eq_comp, ← map_smul]
      congr 1
      by_cases h1 : Λ.src e = v <;> by_cases h2 : Λ.dst e = v
      · rw [h1, h2, Pi.mulSingle_eq_same, hR, map_smul, hL, ite_eq_left rfl, ite_eq_left rfl,
          smul_smul, mul_comm]
      · rw [h1, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h2, map_one, map_one,
          ite_eq_left rfl, ite_eq_right h2, Units.val_one, mul_one]
        exact hL
      · rw [h2, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h1, map_one, map_one,
          ite_eq_left rfl, ite_eq_right h1, Units.val_one, one_mul]
        exact hR
      · rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, map_one, map_one, map_one,
          ite_eq_right h1, ite_eq_right h2, Units.val_one, one_mul, one_smul]
        rfl
    · change _ = (1 : ℂ) • _
      rw [one_smul]
      refine partialL2_ketL2_of_fixed hl hr hM (fun e he ↦ by simp at he) fun w' hw' ↦ ?_
      obtain rfl : w' = w := by simpa using hw'
      exact matterAlg_basis_of_fixed (hx _ (Finset.mem_insert_self _ _) _)

variable {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
  ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}

/-- **The conservation of the charge under the centre.** The change of the charges of the links in
`X` by a covariant operator is a conserved flow. -/
theorem isConservedFlow_charge (hT : ∀ v h, Commute T (𝐑 (Pi.mulSingle v h)))
    (hxy : T (ketL2 y) x ≠ 0) (hx : ∀ w, .inr w ∈ X →
      ∀ g, ((matter w).charge g).val (bm (x (.inr w)).2) = bm (x (.inr w)).2)
    (hy : ∀ w, .inr w ∈ X →
      ∀ g, ((matter w).charge g).val (bm (y (.inr w)).2) = bm (y (.inr w)).2) :
    IsConservedFlow Λ fun e ↦
      if .inl e ∈ X then χ (x (.inl e)).1.1 / χ (y (.inl e)).1.1 else 1 := by
  refine isConservedFlow_of_prod_centreFactor fun v ↦ Units.ext ?_
  set cx : ℂ := ((∏ u ∈ X, centreFactor Λ χ v x u : ℂˣ) : ℂ) with hcx
  set cy : ℂ := ((∏ u ∈ X, centreFactor Λ χ v y u : ℂˣ) : ℂ) with hcy
  have h1 := partialL2_centre (X := X) (matter := matter) hl hr hM hb hz v hx
  have h2 := partialL2_centre (X := X) (matter := matter) hl hr hM hb hz v hy
  rw [← hcx] at h1
  rw [← hcy] at h2
  -- the value at `x` after the rotation
  have h3 : ∀ φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m),
      𝐑 (Pi.mulSingle v z₀) φ x = cx * φ x := fun φ ↦ by
    have hnorm : star cx * cx = 1 := by
      have h4 := partialL2_isometry (Λ := Λ) (matter := matter) hl hr hM X
        (Pi.mulSingle v z₀) (ketL2 x) (ketL2 x)
      rw [h1, inner_smul_left, inner_smul_right, inner_ketL2, ketL2_apply, ite_eq_left rfl,
        mul_one] at h4
      exact h4
    have h5 := partialL2_isometry (Λ := Λ) (matter := matter) hl hr hM X
        (Pi.mulSingle v z₀) (ketL2 x) φ
    rw [h1, inner_smul_left, inner_ketL2, inner_ketL2] at h5
    have h6 : cx * star cx = 1 := by rw [mul_comm, hnorm]
    calc _ = cx * star cx * 𝐑 (Pi.mulSingle v z₀) φ x := by rw [h6, one_mul]
      _ = cx * (starRingEnd ℂ cx * 𝐑 (Pi.mulSingle v z₀) φ x) := mul_assoc _ _ _
      _ = _ := by rw [h5]
  have h4 := congrArg (fun φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) ↦ φ x)
    (DFunLike.congr_fun (hT v z₀).eq (ketL2 y))
  change T (𝐑 _ (ketL2 y)) x = 𝐑 _ (T (ketL2 y)) x at h4
  rw [h2, h3, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h4
  exact (mul_right_cancel₀ hxy h4).symm

end MatterSites

end YangMills

end LGT

end
