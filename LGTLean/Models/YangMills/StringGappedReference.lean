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

omit [Fintype V] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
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

section Centre

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hz : ∀ J, R.rep J z₀ = (χ J : ℂ) • 1)

local notation "𝐑" => partialL2 b bm Λ matter X

include hl hr hM hb hz

omit hl hr hM hb [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The numbers have the absolute value one. -/
private theorem star_centre {J : ι} (i : d J) : star (χ J : ℂ) = ((χ J)⁻¹ : ℂˣ) := by
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (R.unitary J z₀)) i) i
  rw [hz, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right h1

omit hl hr hM [Fintype V] [Fintype E] in
private theorem linkAlg_left_centre (e : E) : linkAlg V b bm e (leftHom D z₀)
    (configBasisL2 _ _ x) = (χ (x (.inl e)).1.1 : ℂ) • configBasisL2 _ _ x := by
  obtain ⟨⟨⟨J, i, q⟩, ν⟩, hJ⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
  rw [linkAlg_leftHom_basis hb z₀ hJ.symm, hz, Fintype.sum_eq_single i fun a' ha' ↦ by
    rw [Matrix.smul_apply, Matrix.one_apply_ne ha', smul_zero, zero_smul],
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hJ,
    Function.update_eq_self, ← hJ]

omit hl hr hM [Fintype V] [Fintype E] in
private theorem linkAlg_right_centre (e : E) : linkAlg V b bm e (rightHom D z₀)
    (configBasisL2 _ _ x) = (((χ (x (.inl e)).1.1)⁻¹ : ℂˣ) : ℂ) • configBasisL2 _ _ x := by
  obtain ⟨⟨⟨J, i, q⟩, ν⟩, hJ⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
  rw [linkAlg_rightHom_basis hb z₀ hJ.symm, hz, Fintype.sum_eq_single q fun a' ha' ↦ by
    rw [Matrix.smul_apply, Matrix.one_apply_ne ha', smul_zero, star_zero, zero_smul],
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_centre hz i, hJ,
    Function.update_eq_self, ← hJ]

omit hl hr hM [Fintype V] [Fintype E] in
private theorem linkAlg_centre (v : V) (e : E) :
    linkAlg V b bm e (leftHom D ((Pi.mulSingle v z₀ : V → G) (Λ.src e)) *
        rightHom D ((Pi.mulSingle v z₀ : V → G) (Λ.dst e))) (configBasisL2 _ _ x) =
      ((centreFactor Λ χ v x (.inl e) : ℂˣ) : ℂ) • configBasisL2 _ _ x := by
  have hw : ((centreFactor Λ χ v x (.inl e) : ℂˣ) : ℂ) =
      ((if Λ.src e = v then χ (x (.inl e)).1.1 else 1 : ℂˣ) : ℂ) *
        ((if Λ.dst e = v then (χ (x (.inl e)).1.1)⁻¹ else 1 : ℂˣ) : ℂ) := by
    rw [← Units.val_mul]
    congr 1
    change _ * (if _ then _ else _)⁻¹ = _
    split_ifs <;> simp
  have hL := linkAlg_left_centre (V := V) (bm := bm) (x := x) hb hz e
  have hR := linkAlg_right_centre (V := V) (bm := bm) (x := x) hb hz e
  rw [hw, map_mul, mul_apply_eq_comp]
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
      ite_eq_right h1, ite_eq_right h2, Units.val_one, one_mul, one_smul, map_one]
    rfl

/-- The rotation of one link by a central element. -/
private theorem partialL2_centre_link (v : V) (e : E) :
    partialL2 b bm Λ matter {.inl e} (Pi.mulSingle v z₀) (ketL2 x) =
      ((centreFactor Λ χ v x (.inl e) : ℂˣ) : ℂ) • ketL2 x := by
  rw [← toL2_configBasisL2, partialL2, extendL2_toL2 (isL2Bounded_partialEnd hl hr hM _ _),
    partialEnd_inl, linkAlg_centre hb hz v e, map_smul]

/-- The rotation by a central element is a number on the configurations with invariant matter. -/
theorem partialL2_centre (v : V) (hx : ∀ w, .inr w ∈ X →
      ∀ g, ((matter w).charge g).val (bm (x (.inr w)).2) = bm (x (.inr w)).2) :
    𝐑 (Pi.mulSingle v z₀) (ketL2 x) =
      ((∏ u ∈ X, centreFactor Λ χ v x u : ℂˣ) : ℂ) • ketL2 x := by
  classical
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
    · exact partialL2_centre_link hl hr hM hb hz v e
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
  have h1 := partialL2_centre (Λ := Λ) (X := X) (matter := matter) hl hr hM hb hz v hx
  have h2 := partialL2_centre (Λ := Λ) (X := X) (matter := matter) hl hr hM hb hz v hy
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

end Centre

/-! ### The energies -/

/-- The energy of the links and of the matter in `X`. -/
def partEnergy (C : ι → ℝ) (δ : V → m → ℝ) (a M : ℝ) (X : Finset (E ⊕ V))
    (x : E ⊕ V → (Σ J, d J × d J) × m) : ℝ :=
  ∑ e with .inl e ∈ X, a * C (x (.inl e)).1.1 + ∑ v with .inr v ∈ X, M * δ v (x (.inr v)).2

variable {C : ι → ℝ} {a M : ℝ}

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem partEnergy_congr (h : ∀ u ∈ X, x u = y u) :
    partEnergy C δ a M X x = partEnergy C δ a M X y := by
  rw [partEnergy, partEnergy]
  congr 1
  · exact Finset.sum_congr rfl fun e he ↦ by rw [h _ (Finset.mem_filter.1 he).2]
  · exact Finset.sum_congr rfl fun v hv ↦ by rw [h _ (Finset.mem_filter.1 hv).2]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem latticeEnergy_sub_eq (h : ∀ u ∉ X, x u = y u) :
    MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) (fun v ν ↦ M * δ v ν) x -
        MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) (fun v ν ↦ M * δ v ν) y =
      partEnergy C δ a M X x - partEnergy C δ a M X y := by
  have h1 : ∀ x : E ⊕ V → (Σ J, d J × d J) × m,
      MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) (fun v ν ↦ M * δ v ν) x =
        partEnergy C δ a M X x + partEnergy C δ a M Xᶜ x := fun x ↦ by
    rw [MatterLattice.latticeEnergy, partEnergy, partEnergy,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ fun e : E ↦ (.inl e : E ⊕ V) ∈ X,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ fun v : V ↦ (.inr v : E ⊕ V) ∈ X]
    simp only [Finset.mem_compl]
    ring
  rw [h1, h1, partEnergy_congr (X := Xᶜ) (x := x) (y := y) fun u hu ↦ h u (Finset.mem_compl.1 hu)]
  ring

/-- The number of the links of the string in `X`. -/
def stringCard (s : Fin r → E) (X : Finset (E ⊕ V)) : ℕ :=
  (Finset.univ.filter fun k ↦ .inl (s k) ∈ X).card

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The energy of the reference in `X`. -/
theorem IsRefOn.partEnergy_eq (h : IsRefOn o μ₀ μ A s X x) (hs : Function.Injective s)
    (hC : C o.1 = 0) (hδ : ∀ v, δ v (μ v) = 0) :
    partEnergy C δ a M X x = a * C A * stringCard s X := by
  have h1 : ∑ v with .inr v ∈ X, M * δ v (x (.inr v)).2 = 0 := Finset.sum_eq_zero fun v hv ↦ by
    rw [h.site v (Finset.mem_filter.1 hv).2, hδ, mul_zero]
  have h2 : ∑ e with .inl e ∈ X, a * C (x (.inl e)).1.1 =
      ∑ e ∈ (Finset.univ.filter fun k ↦ .inl (s k) ∈ X).image s, a * C (x (.inl e)).1.1 := by
    symm
    refine Finset.sum_subset (fun e he ↦ ?_) fun e he he' ↦ ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩
    · have heX := (Finset.mem_filter.1 he).2
      rw [h.off e heX fun k hk ↦ he' (Finset.mem_image.2
        ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hk]⟩, hk⟩), hC, mul_zero]
  rw [partEnergy, h1, h2, add_zero, Finset.sum_image hs.injOn,
    Finset.sum_congr rfl fun k hk ↦ by rw [h.on k (Finset.mem_filter.1 hk).2], Finset.sum_const,
    nsmul_eq_mul, stringCard, mul_comm]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
open Classical in
/-- **The energy of a configuration with flux on many links**, or with a quark. -/
theorem le_partEnergy (ha : 0 ≤ a) (hM : 0 ≤ M) (hC : ∀ J, J ≠ o.1 → C A ≤ C J)
    (hA : 0 ≤ C A) (hC₀ : C o.1 = 0) (hδ₀ : ∀ v ν, 0 ≤ δ v ν) :
    a * C A * (Finset.univ.filter fun e ↦ .inl e ∈ X ∧ (x (.inl e)).1.1 ≠ o.1).card ≤
        partEnergy C δ a M X x ∧
      ∀ v, .inr v ∈ X → 1 ≤ δ v (x (.inr v)).2 → M ≤ partEnergy C δ a M X x := by
  have h0 : ∀ J, 0 ≤ C J := fun J ↦ by
    by_cases h : J = o.1
    · rw [h, hC₀]
    · exact hA.trans (hC J h)
  have h1 : 0 ≤ ∑ v with .inr v ∈ X, M * δ v (x (.inr v)).2 :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg hM (hδ₀ _ _)
  have h2 : 0 ≤ ∑ e with .inl e ∈ X, a * C (x (.inl e)).1.1 :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg ha (h0 _)
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_right h1)
    calc _ = ∑ e with .inl e ∈ X ∧ (x (.inl e)).1.1 ≠ o.1, a * C A := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e with .inl e ∈ X ∧ (x (.inl e)).1.1 ≠ o.1, a * C (x (.inl e)).1.1 :=
          Finset.sum_le_sum fun e he ↦
            mul_le_mul_of_nonneg_left (hC _ (Finset.mem_filter.1 he).2.2) ha
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
          have := (Finset.mem_filter.1 he).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1⟩)
            fun e _ _ ↦ mul_nonneg ha (h0 _)
  · intro v hv h3
    refine le_trans ?_ (le_add_of_nonneg_left h2)
    refine le_trans ?_ (Finset.single_le_sum (f := fun v ↦ M * δ v (x (.inr v)).2)
      (fun v _ ↦ mul_nonneg hM (hδ₀ _ _)) (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩))
    exact le_mul_of_one_le_right hM h3

/-! ### The net and the reference -/

/-- The configurations with the idle factor of the site `u` in its idle state. -/
def idleSet (o : Σ J, d J × d J) (μ₀ : m) : E ⊕ V → Set (E ⊕ V → (Σ J, d J × d J) × m)
  | .inl e => {x | (x (.inl e)).2 = μ₀}
  | .inr v => {x | (x (.inr v)).1 = o}

variable (b bm Λ matter o) in
/-- **The net of the gauge-invariant even operators** that preserve the idle states. -/
def gaugeEvenNet (t : V → m → ℂ) (μ₀ : m) (rk : V ↪ ℕ) :
    LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) :=
  (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).commutant
    (Set.range (gaugeL2 b bm Λ matter) ∪ Set.range fun u ↦ cut (idleSet o μ₀ u))

/-- The states with the idle factors of all sites in their idle states. -/
def idleSubmodule (o : Σ J, d J × d J) (μ₀ : m) :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) :=
  ⨅ u, LinearMap.ker (cut (idleSet o μ₀ u) - 1 : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)).toLinearMap

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] in
theorem mem_idleSubmodule {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} :
    ψ ∈ idleSubmodule o μ₀ ↔ ∀ z, ψ z ≠ 0 → ∀ u, z ∈ idleSet o μ₀ u := by
  rw [idleSubmodule, Submodule.mem_iInf]
  refine ⟨fun h z hz u ↦ by_contra fun hu ↦ hz ?_, fun h u ↦ ?_⟩
  · have h1 : cut (idleSet o μ₀ u) ψ = ψ := sub_eq_zero.1 (LinearMap.mem_ker.1 (h u))
    rw [← h1, cut_apply_of_notMem hu]
  · refine LinearMap.mem_ker.2 (sub_eq_zero.2 (lp.ext (funext fun z ↦ ?_)))
    change cut (idleSet o μ₀ u) ψ z = ψ z
    by_cases hu : z ∈ idleSet o μ₀ u
    · rw [cut_apply_of_mem hu]
    · rw [cut_apply_of_notMem hu]
      exact (not_ne_iff.1 fun h0 ↦ hu (h z h0 u)).symm

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] in
theorem isClosed_idleSubmodule : IsClosed ((idleSubmodule o μ₀ :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) :
      Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) := by
  rw [idleSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun u ↦ ContinuousLinearMap.isClosed_ker _

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem apply_mem_idleSubmodule {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hT : T ∈ (gaugeEvenNet b bm Λ matter o t μ₀ rk).region X)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (hψ : ψ ∈ idleSubmodule o μ₀) :
    T ψ ∈ idleSubmodule o μ₀ := by
  rw [gaugeEvenNet, LocalNet.mem_commutant_region] at hT
  rw [idleSubmodule, Submodule.mem_iInf] at hψ ⊢
  intro u
  have h1 : cut (idleSet o μ₀ u) ψ = ψ := sub_eq_zero.1 (LinearMap.mem_ker.1 (hψ u))
  have h2 : cut (idleSet o μ₀ u) (T ψ) = T (cut (idleSet o μ₀ u) ψ) :=
    DFunLike.congr_fun (hT.2 _ (.inr ⟨u, rfl⟩)) ψ
  rw [h1] at h2
  exact LinearMap.mem_ker.2 (sub_eq_zero.2 h2)

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem mem_gaugeEvenNet {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} :
    T ∈ (gaugeEvenNet b bm Λ matter o t μ₀ rk).region X ↔
      T ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X ∧
      (∀ g, Commute T (gaugeL2 b bm Λ matter g)) ∧
        ∀ x y, T (ketL2 y) x ≠ 0 → ∀ u, x ∈ idleSet o μ₀ u ↔ y ∈ idleSet o μ₀ u := by
  rw [gaugeEvenNet, LocalNet.mem_commutant_region]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun g ↦ (h _ (.inl ⟨g, rfl⟩)).symm,
    fun x y hxy u ↦ ?_⟩, fun h ↦ ?_⟩
  · have h1 := congrArg (fun φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) ↦ φ x)
      (DFunLike.congr_fun (h _ (.inr ⟨u, rfl⟩)) (ketL2 y))
    change cut (idleSet o μ₀ u) (T (ketL2 y)) x = T (cut (idleSet o μ₀ u) (ketL2 y)) x at h1
    constructor
    · intro hx
      by_contra hy
      rw [cut_apply_of_mem hx, LocalCutoff.cut_ketL2_of_notMem hy, map_zero] at h1
      exact hxy h1
    · intro hy
      by_contra hx
      rw [cut_apply_of_notMem hx, LocalCutoff.cut_ketL2_of_mem hy] at h1
      exact hxy h1.symm
  · rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩)
    · exact (h.1 g).eq.symm
    · exact (commute_cut_of_apply_ne_zero fun x y hxy ↦ h.2 x y hxy u).eq

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem isClosed_gaugeEvenNet : IsClosed ((gaugeEvenNet b bm Λ matter o t μ₀ rk).region X :
    Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) := by
  have h1 : ((gaugeEvenNet b bm Λ matter o t μ₀ rk).region X :
      Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
        ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) =
      ((evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X : Set _) ∩
        ⋂ g ∈ Set.range (gaugeL2 b bm Λ matter) ∪ Set.range fun u ↦ cut (idleSet o μ₀ u),
          {T | g * T = T * g} := by
    ext T
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact LocalNet.mem_commutant_region
  rw [h1]
  let _ := rankOrder rk
  refine IsClosed.inter (PatternGap.isClosed_fermionRegion (X := X))
    (isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ isClosed_eq
      (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem star_mem_gaugeEvenNet (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v))
    {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hT : T ∈ (gaugeEvenNet b bm Λ matter o t μ₀ rk).region X) :
    star T ∈ (gaugeEvenNet b bm Λ matter o t μ₀ rk).region X := by
  obtain ⟨h1, h2, h3⟩ := mem_gaugeEvenNet.1 hT
  refine mem_gaugeEvenNet.2 ⟨star_mem_evenNet h1, fun g ↦ ?_, fun x y hxy u ↦ ?_⟩
  · have h4 := (h2 g⁻¹).star_star
    rwa [ContinuousLinearMap.star_eq_adjoint (gaugeL2 _ _ _ _ _), adjoint_gaugeL2 hl hr hM,
      inv_inv] at h4
  · rw [star_ketL2_apply] at hxy
    exact (h3 y x (fun h ↦ hxy (by rw [h, star_zero])) u).symm

/-! ### The gap -/

variable {I : Type*} [Fintype I] [DecidableEq I] {σ : E → Option I} {i : Fin r → I}

/-- **The conditions on the energies and on the reference**: the electric energy vanishes without
flux and is least for the representation `A` of the string among the others; the energy of the
matter vanishes in the reference state `μ_v` only; and `μ_v` is gauge invariant. The central element
`z₀` acts in the representation `J` as the number `χ_J`, and `χ_A ≠ 1`. -/
structure IsStringEnergy (R : IrrepFamily G d) (bm : Module.Basis m ℂ Mm)
    (matter : V → Matter D (Module.End ℂ Mm)) (o : Σ J, d J × d J) (μ : V → m) (A : ι)
    (z₀ : G) (χ : ι → ℂˣ) (C : ι → ℝ) (δ : V → m → ℝ) (t : V → m → ℂ) : Prop where
  trivial : IsTrivialIrrep R o.1
  vacuum : C o.1 = 0
  pos : 0 < C A
  le : ∀ J, J ≠ o.1 → C A ≤ C J
  centre : ∀ J, R.rep J z₀ = (χ J : ℂ) • 1
  ne_one : χ A ≠ 1
  matter_nonneg : ∀ v ν, 0 ≤ δ v ν
  matter_ref : ∀ v, δ v (μ v) = 0
  one_le : ∀ v ν, ν ≠ μ v → 1 ≤ δ v ν
  charge : ∀ v g, ((matter v).charge g).val (bm (μ v)) = bm (μ v)
  invariant : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν
  parity : ∀ v ν ν', δ v ν = δ v ν' → t v ν = t v ν'

variable (hS : IsStringEnergy R bm matter o μ A z₀ χ C δ t)

omit [DecidableEq V] [Fintype V] in
include hS in
theorem IsStringEnergy.eq_ref (v : V) (ν : m) (h : δ v ν = δ v (μ v)) : ν = μ v := by
  by_contra hne
  have := hS.one_le v ν hne
  rw [h, hS.matter_ref] at this
  linarith

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hp : IsStringPath Λ s p) (hs : IsStraightString ℂˣ Λ s σ i)
  {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}

include hS hl hr hM hb hp hs

/-- **A change on a small set costs energy.** -/
theorem partEnergy_gap (ha : 0 < a) (hMX : a * C A * (stringCard s X + 1) ≤ M)
    (hT : T ∈ (gaugeEvenNet b bm Λ matter o t μ₀ rk).region X)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (h0 : ((1 - stringProj b bm Λ matter o μ₀ μ A s p X) * T *
      stringProj b bm Λ matter o μ₀ μ A s p X) ψ x ≠ 0) :
    a * C A * stringCard s X + a * C A ≤ partEnergy C δ a M X x := by
  classical
  obtain ⟨hT1, hT2, hT3⟩ := mem_gaugeEvenNet.1 hT
  have hc := hS.pos
  have hac : 0 < a * C A := mul_pos ha hc
  have hM0 : 0 ≤ M := le_trans (by positivity) hMX
  have hTg : ∀ v h, Commute T (partialL2 b bm Λ matter X (Pi.mulSingle v h)) := fun v h ↦
    commute_partialL2 hl hr hM hb hS.invariant hS.parity _ hT1 (hT2 _)
  obtain ⟨hx, y, hy, hxy⟩ := labels_of_sub_ne_zero hl hr hM hb hp hS.trivial hS.charge
    hS.invariant hS.eq_ref hTg h0
  obtain ⟨h1, h2⟩ := le_partEnergy (x := x) (X := X) (δ := δ) ha.le hM0 hS.le hc.le hS.vacuum
    hS.matter_nonneg
  -- a quark
  by_cases hq : ∃ v, .inr v ∈ X ∧ (x (.inr v)).2 ≠ μ v
  · obtain ⟨v, hv, hne⟩ := hq
    have := h2 v hv (hS.one_le v _ hne)
    linarith
  push Not at hq
  -- flux outside the string
  have hidle : ∀ u, x ∈ idleSet o μ₀ u ↔ y ∈ idleSet o μ₀ u := hT3 x y hxy
  have hoff : ∃ e, .inl e ∈ X ∧ (∀ k, s k ≠ e) ∧ (x (.inl e)).1.1 ≠ o.1 := by
    by_contra! h
    refine hx ⟨h, fun e he ↦ (hidle (.inl e)).2 (hy.idle e he), fun v hv ↦ ?_⟩
    exact Prod.ext ((hidle (.inr v)).2 (congrArg Prod.fst (hy.site v hv))) (hq v hv)
  obtain ⟨e₀, he₀, he₀s, he₀J⟩ := hoff
  have hχo : χ o.1 = 1 := by
    have h3 := hS.centre o.1
    rw [hS.trivial.rep_eq] at h3
    have h4 := congrFun (congrFun h3 o.2.1) o.2.1
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
    exact Units.ext h4.symm
  have hflow := isConservedFlow_charge hl hr hM hb hS.centre hTg hxy
    (fun w hw g ↦ by rw [hq w hw]; exact hS.charge w g)
    (fun w hw g ↦ by rw [hy.site w hw]; exact hS.charge w g)
  have h3 := hs.card_lt (c := fun e ↦ χ (x (.inl e)).1.1) (q := χ A) hS.ne_one
    (F := Finset.univ.filter fun e ↦ .inl e ∈ X)
    (N := Finset.univ.filter fun e ↦ .inl e ∈ X ∧ (x (.inl e)).1.1 ≠ o.1) hflow
    (fun e he ↦ ite_eq_right fun h ↦ he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    (fun e he he' ↦ by
      have heX := (Finset.mem_filter.1 he).2
      change (if _ then _ else _) = _
      rw [ite_eq_left heX, hy.off e heX he', hχo, div_one])
    (fun k hk ↦ by
      have hkX := (Finset.mem_filter.1 hk).2
      change (if _ then _ else _) * _ = _
      rw [ite_eq_left hkX, hy.on k hkX, div_mul_cancel])
    (fun e he he' ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2,
      fun h ↦ he' (by change χ (x (.inl e)).1.1 = 1; rw [h, hχo])⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ e₀, he₀, he₀J⟩) he₀s
  have h4 : stringCard s X + 1 ≤
      (Finset.univ.filter fun e ↦ .inl e ∈ X ∧ (x (.inl e)).1.1 ≠ o.1).card := by
    refine Nat.succ_le_of_lt (lt_of_eq_of_lt ?_ h3)
    rw [stringCard]
    exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ by simp)
  refine le_trans ?_ h1
  calc _ = a * C A * ((stringCard s X + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by gcongr

omit [Fintype I] [DecidableEq I] hs in
/-- The projections fix a gauge-invariant vector with the labels of the string. -/
theorem stringProj_apply_state {Ω : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hΩr : ∀ x, Ω x ≠ 0 → IsRefOn o μ₀ μ A s Finset.univ x)
    (hΩg : ∀ k l : Fin r, k.succ = l.castSucc → ∀ h,
      gaugeL2 b bm Λ matter (Pi.mulSingle (p k.succ) h) Ω = Ω) :
    stringProj b bm Λ matter o μ₀ μ A s p X Ω = Ω := by
  refine refProj_eq_self ⟨fun x hx ↦ (hΩr x hx).mono (Finset.subset_univ X),
    fun v hv h ↦ ?_⟩
  obtain ⟨k, l, hkl, hk, hl', rfl⟩ := hv
  -- the sites outside `X` are neutral
  have h1 : partialL2 b bm Λ matter Xᶜ (Pi.mulSingle (p k.succ) h) Ω = Ω := by
    have h2 := (hasSum_smul_ketL2 Ω).mapL
      (partialL2 b bm Λ matter Xᶜ (Pi.mulSingle (p k.succ) h))
    refine h2.unique ((hasSum_smul_ketL2 Ω).congr_fun fun x ↦ ?_)
    rw [map_smul]
    by_cases hx : Ω x = 0
    · rw [hx, zero_smul, zero_smul]
    · rw [partialL2_ketL2_neutral hl hr hM hb (((hΩr x hx).mono
        (Finset.subset_univ Xᶜ)).toIsQuietOn.isNeutralAt hp hS.trivial hS.charge _
          fun j hj h3 ↦ ?_)]
      refine (Finset.mem_compl.1 hj ?_).elim
      rcases h3 with h3 | h3
      · rw [hkl] at h3
        rwa [Fin.castSucc_injective _ h3]
      · rwa [Fin.succ_injective _ h3]
  have h3 := hΩg k l hkl h
  rwa [← partialL2_mul_compl hl hr hM X, mul_apply_eq_comp, h1] at h3

/-- **A straight string of flux is a reference state with a gap.** Let `Ω` be a unit vector with the
labels of the string on all sites that is invariant under the gauge transformations at the inner
vertices of the string. Then every change by a gauge-invariant even operator on a set `X` with
`a C(A) (|X ∩ S| + 1) ≤ M` costs at least the energy `a C(A)`. -/
theorem isGappedReference_string (ha : 0 < a) {Ω : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hΩ : ‖Ω‖ = 1) (hΩr : ∀ x, Ω x ≠ 0 → IsRefOn o μ₀ μ A s Finset.univ x)
    (hΩg : ∀ k l : Fin r, k.succ = l.castSucc → ∀ h,
      gaugeL2 b bm Λ matter (Pi.mulSingle (p k.succ) h) Ω = Ω) :
    IsGappedReference (gaugeEvenNet b bm Λ matter o t μ₀ rk)
      (MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) fun v ν ↦ M * δ v ν)
      (fun X ↦ a * C A * (stringCard s X + 1) ≤ M) (a * C A) (partEnergy C δ a M)
      (fun X ↦ a * C A * stringCard s X) (stringProj b bm Λ matter o μ₀ μ A s p)
      (a * C A * r) Ω where
  gap_pos := mul_pos ha hS.pos
  isClosed X := isClosed_gaugeEvenNet
  star_mem X T hT := star_mem_gaugeEvenNet hl hr hM hT
  proj_mem X hX := by
    refine mem_gaugeEvenNet.2 ⟨stringProj_mem_evenNet hl hr hM,
      commute_stringProj_gaugeL2 hl hr hM hb hS.invariant hS.eq_ref, fun x y hxy u ↦ ?_⟩
    by_cases hu : u ∈ X
    · obtain ⟨h1, h2⟩ := of_refProj_ne_zero hxy
      rcases u with e | v
      · exact iff_of_true (h1.idle e hu) (h2.idle e hu)
      · exact iff_of_true (congrArg Prod.fst (h1.site v hu)) (congrArg Prod.fst (h2.site v hu))
    · have h1 : x u = y u := by_contra fun hne ↦ hxy ((mem_configNet_region_iff.1
        (stringProj_mem_configNet hl hr hM)).1 x y ⟨u, hu, hne⟩)
      rcases u with e | v
      · change (x _).2 = _ ↔ (y _).2 = _
        rw [h1]
      · change (x _).1 = _ ↔ (y _).1 = _
        rw [h1]
  star_proj _ _ := star_refProj
  proj_mul_self _ _ := refProj_mul_self
  cutoff_mem X hX θ C' hθ := by
    refine mem_gaugeEvenNet.2 ⟨?_, fun g ↦ ?_, fun x y hxy u ↦ ?_⟩
    · let _ := rankOrder rk
      exact mulOp_mem_fermionRegion _ fun x x' h ↦ by rw [partEnergy_congr h]
    · refine ext_ketL2_apply fun x y ↦ ?_
      change (θ (partEnergy C δ a M X x) : ℂ) * gaugeL2 b bm Λ matter g (ketL2 y) x =
        gaugeL2 b bm Λ matter g (mulOp _ C' _ (ketL2 y)) x
      have h1 : mulOp (fun x ↦ θ (partEnergy C δ a M X x)) C' (fun _ ↦ hθ _) (ketL2 y) =
          (θ (partEnergy C δ a M X y) : ℂ) • ketL2 y := lp.ext (funext fun z ↦ by
        rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
        split_ifs with h
        · rw [h]
        · rw [mul_zero, mul_zero])
      rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h2 : gaugeL2 b bm Λ matter g (ketL2 y) x = 0
      · rw [h2, mul_zero, mul_zero]
      · have h3 := sameSector_of_gaugeL2_ne_zero hl hr hM hb hS.invariant g h2
        have h4 : partEnergy C δ a M X x = partEnergy C δ a M X y := by
          rw [partEnergy, partEnergy]
          simp only [h3.link, h3.matter]
        rw [h4]
    · rw [mulOp_apply, ketL2_apply] at hxy
      rw [show x = y from by_contra fun h ↦ hxy (by rw [ite_eq_right h, mul_zero])]
  energy X hX T hT x y hxy := latticeEnergy_sub_eq fun u hu ↦ by_contra fun hne ↦
    let _ := rankOrder rk
    hxy (apply_eq_zero_of_mem_fermionRegion (mem_gaugeEvenNet.1 hT).1 ⟨u, hu, hne⟩)
  low X hX ψ x hx :=
    ((refProj_mem_space ψ).1 x hx).partEnergy_eq hp.link_injective hS.vacuum hS.matter_ref
  gap X hX T hT ψ x hx := by
    have h1 := partEnergy_gap hS hl hr hM hb hp hs ha hX hT hx
    exact le_trans (by linarith) (le_abs_self _)
  scalar X hX T hT := by
    obtain ⟨h1, h2, -⟩ := mem_gaugeEvenNet.1 hT
    obtain ⟨c, hc⟩ := exists_stringProj_mul_mul hl hr hM hb hp hS.trivial hS.charge hS.invariant
      hS.eq_ref h1 fun v h ↦ commute_partialL2 hl hr hM hb hS.invariant hS.parity _ h1 (h2 _)
    have h3 := stringProj_apply_state (X := X) hS hl hr hM hb hp hΩr hΩg
    refine ⟨c, ?_⟩
    have h4 := DFunLike.congr_fun hc Ω
    change stringProj b bm Λ matter o μ₀ μ A s p X
      (T (stringProj b bm Λ matter o μ₀ μ A s p X Ω)) =
        c • stringProj b bm Λ matter o μ₀ μ A s p X Ω at h4
    rwa [h3] at h4
  norm_state := hΩ
  proj_state X _ := stringProj_apply_state hS hl hr hM hb hp hΩr hΩg
  energy_state x hx := by
    have h1 := latticeEnergy_sub_eq (C := C) (a := a) (M := M) (δ := δ) (X := Finset.univ)
      (x := x) (y := x) fun _ _ ↦ rfl
    have h2 : MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) (fun v ν ↦ M * δ v ν) x =
        partEnergy C δ a M Finset.univ x := by
      rw [MatterLattice.latticeEnergy, partEnergy]
      simp
    rw [h2, (hΩr x hx).partEnergy_eq hp.link_injective hS.vacuum hS.matter_ref]
    simp [stringCard]

end MatterSites

end YangMills

end LGT

end
