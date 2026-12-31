/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupPhysicalThermal
import LGTLean.Models.YangMills.EvenFermionNet
import LGTLean.Models.YangMills.SymmetryProjections
import LGTLean.Reduction.ProductVacuum.GaussLattice

/-!
# The Gauss laws of a lattice gauge theory as projections of cells

The cells are the vertices. The projection of a vertex `v` is that onto the functions that are fixed
by the gauge transformations at `v` and by the signs of the idle factors of `v` and of the links
that end there (`LGT.YangMills.MatterSites.cellProjection`). A function is physical if and only if
all these projections fix it. The energies, the terms and these projections satisfy the assumptions
of `LGT.ProductVacuum.GaussLattice` (`LGT.YangMills.IsLinkBasis.gaussLattice`).
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.ProductVacuum
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-- The vertices of a site: the two ends of a link, or the vertex. -/
def siteEnds (Λ : Lattice V E) : E ⊕ V → Finset V :=
  Sum.elim (fun e ↦ {Λ.src e, Λ.dst e}) fun v ↦ {v}

/-- The vertices of a symmetry. -/
def symmetryCells (Λ : Lattice V E) : V ⊕ (E ⊕ V) → Finset V :=
  Sum.elim (fun v ↦ {v}) (siteEnds Λ)

variable (b bm Λ matter) in
/-- **The symmetries of a vertex**: the gauge transformations at `v` and the signs of the idle
factors of `v` and of the links that end there. -/
def cellSymmetries (o : κ) (μ₀ : m) (v : V) :
    Set (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) :=
  {U | ∃ i, v ∈ symmetryCells Λ i ∧ U ∈ localSymmetries b bm Λ matter o μ₀ i}

variable (b bm Λ matter) in
/-- **The projection of a vertex.** -/
def cellProjection (o : κ) (μ₀ : m) (v : V) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  fixedProjection (cellSymmetries b bm Λ matter o μ₀ v)

theorem mem_physicalSymmetries_of_cell {o : κ} {μ₀ : m} {v : V}
    {U : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hU : U ∈ cellSymmetries b bm Λ matter o μ₀ v) : U ∈ physicalSymmetries b bm Λ matter o μ₀ := by
  obtain ⟨i, -, h⟩ := hU
  exact mem_physicalSymmetries_iff.2 ⟨i, h⟩

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem star_mem_cellSymmetries (o : κ) (μ₀ : m) (v : V) :
    ∀ U ∈ cellSymmetries b bm Λ matter o μ₀ v, star U ∈ cellSymmetries b bm Λ matter o μ₀ v := by
  rintro U ⟨i, hi, hU⟩
  exact ⟨i, hi, star_mem_localSymmetries hl hr hM o μ₀ i U hU⟩

theorem mem_physicalSubspace_iff_cellProjection (o : κ) (μ₀ : m)
    {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    ψ ∈ physicalSubspace b bm Λ matter o μ₀ ↔ ∀ v, cellProjection b bm Λ matter o μ₀ v ψ = ψ := by
  rw [mem_physicalSubspace_iff_symmetries hl hr hM]
  refine ⟨fun h v ↦ fixedProjection_apply_eq_self_iff.2 fun U hU ↦
    h U (mem_physicalSymmetries_of_cell hU), fun h U hU ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_physicalSymmetries_iff.1 hU
  obtain ⟨v, hv⟩ : (symmetryCells Λ i).Nonempty := by
    rcases i with v | e | v
    exacts [singleton_nonempty _, insert_nonempty _ _, singleton_nonempty _]
  exact fixedProjection_apply_eq_self_iff.1 (h v) U ⟨i, hv, hi⟩

theorem commute_cellProjection (o : κ) (μ₀ : m) (v v' : V) :
    Commute (cellProjection b bm Λ matter o μ₀ v) (cellProjection b bm Λ matter o μ₀ v') := by
  by_cases hvv : v = v'
  · rw [hvv]
  refine commute_fixedProjection_fixedProjection (star_mem_cellSymmetries hl hr hM o μ₀ v)
    (star_mem_cellSymmetries hl hr hM o μ₀ v') ?_
  rintro U ⟨i, hi, hU⟩ U' ⟨i', hi', hU'⟩
  rcases i with w | s <;> rcases i' with w' | s'
  · obtain ⟨g, rfl⟩ := hU
    obtain ⟨g', rfl⟩ := hU'
    refine commute_vertexGaugeL2 hl hr hM (fun h ↦ hvv ?_) g g'
    rw [mem_singleton.1 hi, mem_singleton.1 hi', h]
  · obtain ⟨g, rfl⟩ := hU
    obtain rfl := hU'
    exact commute_gaugeL2_idleSign hl hr hM o μ₀ _ s'
  · obtain rfl := hU
    obtain ⟨g, rfl⟩ := hU'
    exact (commute_gaugeL2_idleSign hl hr hM o μ₀ _ s).symm
  · obtain rfl := hU
    obtain rfl := hU'
    refine ext_ketL2 fun y ↦ ?_
    ext x
    change extendL2 𝐁 _ (extendL2 𝐁 _ (ketL2 y)) x = extendL2 𝐁 _ (extendL2 𝐁 _ (ketL2 y)) x
    simp only [extendL2_idleSign_apply]
    ring

/-- An operator that commutes with all symmetries commutes with the projections. -/
theorem commute_cellProjection_of_forall {o : κ} {μ₀ : m} (v : V)
    {X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hX : ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, Commute X U) :
    Commute (cellProjection b bm Λ matter o μ₀ v) X :=
  (commute_fixedProjection (star_mem_cellSymmetries hl hr hM o μ₀ v) fun U hU ↦
    hX U (mem_physicalSymmetries_of_cell hU)).symm

/-- **The projection of a vertex acts on the vertex and the links that end there.** -/
theorem cellProjection_mem_configNet (o : κ) (μ₀ : m) (v : V) :
    cellProjection b bm Λ matter o μ₀ v ∈
      (configNet (E ⊕ V) (κ × m)).region (univ.filter fun s ↦ v ∈ siteEnds Λ s) := by
  have h1 : ∀ U ∈ cellSymmetries b bm Λ matter o μ₀ v,
      U ∈ (configNet (E ⊕ V) (κ × m)).region (univ.filter fun s ↦ v ∈ siteEnds Λ s) := by
    rintro U ⟨i, hi, hU⟩
    rcases i with w | s
    · obtain ⟨g, rfl⟩ := hU
      obtain rfl := mem_singleton.1 hi
      refine (configNet (E ⊕ V) (κ × m)).mono (fun s hs ↦ mem_filter.2 ⟨mem_univ s, ?_⟩)
        (vertexGaugeL2_mem hl hr hM v g)
      rcases mem_insert.1 hs with rfl | hs
      · exact mem_singleton_self v
      · obtain ⟨e, he, rfl⟩ := mem_map.1 hs
        change v ∈ ({Λ.src e, Λ.dst e} : Finset V)
        rcases (mem_filter.1 he).2 with h | h <;> simp [h]
    · obtain rfl := hU
      exact (configNet (E ⊕ V) (κ × m)).mono
        (singleton_subset_iff.2 (mem_filter.2 ⟨mem_univ s, hi⟩))
        (extendL2_siteAction_mem _ (isL2Bounded_idleSign o μ₀ s))
  refine Subalgebra.mem_centralizer_iff ℂ |>.2 fun X hX ↦ ?_
  exact ((commute_fixedProjection (star_mem_cellSymmetries hl hr hM o μ₀ v) fun U hU ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 (h1 U hU) X hX).symm).eq.symm

/-- **The projections do not change the conserved functions of the state of a site.** -/
theorem cellProjection_conserve (o : κ) (μ₀ : m) {u : E ⊕ V → κ × m → ℝ}
    (hu : ∀ g s x y, gaugeMatrices b bm Λ matter g s x y ≠ 0 → u s x = u s y) (v : V)
    {x y : E ⊕ V → κ × m} (h : cellProjection b bm Λ matter o μ₀ v (ketL2 y) x ≠ 0)
    (s : E ⊕ V) : u s (x s) = u s (y s) :=
  fixedProjection_conserve (star_mem_cellSymmetries hl hr hM o μ₀ v)
    (w := fun x : E ⊕ V → κ × m ↦ u s (x s))
    (fun U hU x y hxy ↦ physicalSymmetries_conserve hl hr hM o μ₀ hu U
      (mem_physicalSymmetries_of_cell hU) x y s hxy) h

/-- **The state without flux and matter is physical**, if the state `μ₀` of the matter is gauge
invariant. -/
theorem ketL2_vacuum_mem_physicalSubspace {o : κ} {μ₀ : m}
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r)
    (hμ₀ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) :
    ketL2 (fun _ ↦ (o, μ₀)) ∈ physicalSubspace b bm Λ matter o μ₀ := by
  classical
  refine ⟨fun g ↦ lp.ext (funext fun x ↦ ?_), fun x s hx ↦ ?_⟩
  · have h1 : gaugeL2 b bm Λ matter g (ketL2 fun _ ↦ (o, μ₀)) x =
        ∏ s, gaugeMatrices b bm Λ matter g s (x s) (o, μ₀) := by
      rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _), toL2_apply]
      exact isSiteProduct_gauge _ x _
    have h2 : ∀ s, gaugeMatrices b bm Λ matter g s (x s) (o, μ₀) =
        if x s = (o, μ₀) then 1 else 0 := fun s ↦ by
      have h3 : b.repr (b o) (x s).1 * bm.repr (bm μ₀) (x s).2 =
          if x s = (o, μ₀) then 1 else 0 := by
        rw [b.repr_self, bm.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        have h6 : x s = (o, μ₀) ↔ o = (x s).1 ∧ μ₀ = (x s).2 :=
          ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun h ↦ Prod.ext h.1.symm h.2.symm⟩
        rw [if_congr h6 rfl rfl]
        by_cases h4 : o = (x s).1 <;> by_cases h5 : μ₀ = (x s).2 <;> simp only [h4, h5, and_self,
          and_true, and_false, ite_true, ite_false, mul_one, mul_zero]
      rcases s with e | v
      · rw [gaugeMatrices_inl, ← h3]
        congr 3
        obtain ⟨c, hc⟩ := ho
        rw [hc]
        exact RepFunctions.ext fun x ↦ rfl
      · rw [gaugeMatrices_inr, hμ₀, h3]
    rw [h1, prod_congr rfl fun s _ ↦ h2 s, ketL2_apply]
    split_ifs with h3
    · exact prod_eq_one fun s _ ↦ ite_eq_left (by rw [h3])
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 h3
      exact prod_eq_zero (mem_univ s) (ite_eq_right hs)
  · rw [ketL2_apply]
    refine ite_eq_right ?_
    rintro rfl
    refine hx ?_
    rcases s with e | v <;> simp [idleValue]

/-! ### The projections in the net of the even operators -/

omit hl hr hM [Fintype V] [Fintype E] in
/-- **An operator on the tensor factors of a region with one odd site**, that does not change the
parity of this site, is an even operator of the region: it needs no string. The statement belongs in
QICLean. -/
theorem _root_.LGT.ProductVacuum.mem_fermionRegion_of_single {𝔼 κ : Type*} [Fintype 𝔼]
    [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r] {S : Finset 𝔼}
    {e₁ : 𝔼} (hS : ∀ e ∈ S, e ≠ e₁ → ∀ a, p e a = 0) {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region S)
    (hpar : ∀ x y, O (ketL2 y) x ≠ 0 → p e₁ (x e₁) = p e₁ (y e₁)) : O ∈ fermionRegion p r S := by
  have hp : ∀ x y, O (ketL2 y) x ≠ 0 → ∀ e, p e (x e) = p e (y e) := fun x y hxy e ↦ by
    by_cases he : e ∈ S
    · by_cases h1 : e = e₁
      · rw [h1]
        exact hpar x y hxy
      · rw [hS e he h1, hS e he h1]
    · by_contra hne
      exact hxy ((mem_configNet_region_iff.1 hO).1 x y ⟨e, he, fun h ↦ hne (by rw [h])⟩)
  have h1 : Commute O (signOp (cutExponent p r S)) := commute_signOp_iff.2 fun x y hxy ↦ by
    rw [cutExponent, pairExponent, pairExponent]
    simp only [hp x y hxy]
  refine mem_fermionRegion.2 ⟨?_, commute_signOp_iff.2 fun x y hxy ↦
    sum_congr rfl fun e _ ↦ hp x y hxy e⟩
  rwa [← h1.eq, mul_assoc, signOp_mul_self, mul_one]

omit hl hr hM [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The gauge transformations do not change the parity of the fermions. -/
theorem vertexParity_eq_of_gaugeMatrices {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    (hF : IsFermionMatter bm matter τ q) (μ₀ : m) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (g : V → G) (s : E ⊕ V) (x y : κ × m)
    (h : gaugeMatrices b bm Λ matter g s x y ≠ 0) :
    vertexParity (E := E) q μ₀ s x = vertexParity q μ₀ s y := by
  rcases s with e | v
  · rfl
  · have h1 : diagonalEnd bm (q v) = τ v := bm.ext fun μ ↦ by
      rw [diagonalEnd_basis, hF.string_apply]
    have h2 := (eq_of_gaugeMatrices_ne_zero hT hev h).2.2 v rfl (q v) (by
      rw [h1]
      exact (Matter.mem_invariants_iff _).1 (hF.string v).mem_invariants (g v))
    simp only [vertexParity, h2]

/-- **The projection of a vertex is an even operator** of the vertex and the links that end there.
-/
theorem cellProjection_mem_evenNet {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    (hF : IsFermionMatter bm matter τ q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (r : V ↪ ℕ) (o : κ) (μ₀ : m) (v : V) :
    cellProjection b bm Λ matter o μ₀ v ∈
      (evenNet (E := E) κ q μ₀ r).region (univ.filter fun s ↦ v ∈ siteEnds Λ s) := by
  let _ := rankOrder r
  refine mem_fermionRegion_of_single (e₁ := .inr v) (fun s hs hne a ↦ ?_)
    (cellProjection_mem_configNet hl hr hM o μ₀ v) fun x y hxy ↦ ?_
  · rcases s with e | w
    · rfl
    · exact absurd (congrArg Sum.inr (mem_singleton.1 (mem_filter.1 hs).2).symm) hne
  · have h1 := cellProjection_conserve hl hr hM o μ₀
      (u := fun s x ↦ ((vertexParity (E := E) q μ₀ s x).val : ℝ)) (fun g s x y h ↦ by
        rw [vertexParity_eq_of_gaugeMatrices hF μ₀ hT hev g s x y h]) v hxy (.inr v)
    exact ZMod.val_injective 2 (by exact_mod_cast h1)

end MatterSites

open MatterSites MatterLattice GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}
  {μ₀ : m} {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {q : V → m → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {M : V → m → ℝ} {β : P → ℂ}
  {t : E → ℂ} {f : κ → ℕ} {a₀ Δ₀ β₀ ε : ℝ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The weights of the excited states of a link**, idle factor included. -/
theorem sum_exp_link_le [Fintype m] [DecidableEq κ] [DecidableEq m] (ha₀ : 0 < a₀)
    (hae : ∀ e, a₀ ≤ a e) (hev : ∀ k, 0 ≤ ev k)
    (hβ₀ : 0 < β₀) (hε : ε ≤ 1)
    (hex : ∀ F : Finset κ, ∑ k ∈ F.erase o, Real.exp (-(β₀ * (a₀ * ev k))) ≤ ε / 4)
    (hΔ : Fintype.card m * Real.exp (-(β₀ * Δ₀)) ≤ ε / 4) (e : E) (F : Finset (κ × m)) :
    ∑ x ∈ F.erase (o, μ₀),
      Real.exp (-(β₀ * siteWeight (V := V) ev a a₀ Δ₀ μ₀ M (.inl e) x)) ≤ ε := by
  set w : κ → ℝ := fun k ↦ Real.exp (-(β₀ * (a₀ * ev k))) with hw
  set δ := Real.exp (-(β₀ * Δ₀)) with hδ
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ (Real.exp_pos _).le
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  set g : κ × m → ℝ := fun x ↦ if x.2 = μ₀ then w x.1 else w x.1 * δ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    rw [hg]
    dsimp only
    split_ifs
    exacts [hw0 _, mul_nonneg (hw0 _) hδ0]
  have h1 : ∀ x : κ × m, Real.exp (-(β₀ * siteWeight (V := V) ev a a₀ Δ₀ μ₀ M (.inl e) x)) ≤
      g x := fun x ↦ by
      have h2 : β₀ * (a₀ * ev x.1) ≤ β₀ * (a e * ev x.1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hae e) (hev _)) hβ₀.le
      have h3 : siteWeight (V := V) ev a a₀ Δ₀ μ₀ M (.inl e) x =
          a e * ev x.1 + if x.2 = μ₀ then 0 else Δ₀ := by
        simp only [MatterSites.siteWeight, electricWeight, matterWeight, Sum.elim_inl]
        congr
      rw [h3, hg]
      dsimp only
      split_ifs
      · refine Real.exp_le_exp.2 ?_
        rw [add_zero]
        linarith
      · rw [hw, hδ, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [mul_add]
        linarith
  set K := insert o (F.image Prod.fst) with hK
  have hdis : Disjoint (K.erase o ×ˢ ({μ₀} : Finset m)) (K ×ˢ univ.erase μ₀) :=
    disjoint_left.2 fun x hx hx' ↦ (mem_erase.1 (mem_product.1 hx').2).1
      (mem_singleton.1 (mem_product.1 hx).2)
  have hsub : F.erase (o, μ₀) ⊆ (K.erase o ×ˢ ({μ₀} : Finset m)) ∪ (K ×ˢ univ.erase μ₀) :=
    fun x hx ↦ by
      obtain ⟨h2, h3⟩ := mem_erase.1 hx
      have h4 : x.1 ∈ K := mem_insert_of_mem (mem_image_of_mem _ h3)
      by_cases h5 : x.2 = μ₀
      · exact mem_union_left _ (mem_product.2 ⟨mem_erase.2 ⟨fun h6 ↦ h2 (Prod.ext h6 h5), h4⟩,
          mem_singleton.2 h5⟩)
      · exact mem_union_right _ (mem_product.2 ⟨h4, mem_erase.2 ⟨h5, mem_univ _⟩⟩)
  have hK1 : ∑ k ∈ K, w k ≤ 1 + ε / 4 := by
    rw [← add_sum_erase _ _ (mem_insert_self o _)]
    refine add_le_add (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)) (hex K)
    exact mul_nonneg hβ₀.le (mul_nonneg ha₀.le (hev o))
  calc _ ≤ ∑ x ∈ F.erase (o, μ₀), g x := sum_le_sum fun x _ ↦ h1 x
    _ ≤ ∑ x ∈ (K.erase o ×ˢ ({μ₀} : Finset m)) ∪ (K ×ˢ univ.erase μ₀), g x :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hg0 x
    _ = ∑ k ∈ K.erase o, w k + ∑ k ∈ K, ∑ _ν ∈ univ.erase μ₀, w k * δ := by
        rw [sum_union hdis, sum_product, sum_product]
        congr 1
        · refine sum_congr rfl fun k _ ↦ ?_
          rw [sum_singleton]
          exact ite_eq_left rfl
        · exact sum_congr rfl fun k _ ↦ sum_congr rfl fun ν hν ↦ ite_eq_right (mem_erase.1 hν).1
    _ ≤ ε / 4 + (1 + ε / 4) * (Fintype.card m * δ) := by
        refine add_le_add (hex K) ?_
        calc ∑ k ∈ K, ∑ _ν ∈ univ.erase μ₀, w k * δ ≤ ∑ k ∈ K, w k * (Fintype.card m * δ) := by
              refine sum_le_sum fun k _ ↦ ?_
              rw [sum_const, nsmul_eq_mul, mul_left_comm]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hδ0) (hw0 k)
              exact_mod_cast card_le_univ _
          _ = (∑ k ∈ K, w k) * (Fintype.card m * δ) := (sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (by positivity)
    _ ≤ ε := by
        have h2 : 0 ≤ Fintype.card m * δ := by positivity
        nlinarith

/-- **The Gauss laws, the energies and the terms of a compact lattice gauge theory with fermions**
satisfy the assumptions of `LGT.ProductVacuum.GaussLattice`. The state `μ₀` of the matter is gauge
invariant and has no energy, for example the state without fermions. The energy `Δ₀` of the idle
factors is not seen by the physical states and can be chosen as large as needed. -/
theorem IsLinkBasis.gaussLattice [Fintype m] [DecidableEq κ] [DecidableEq m]
    (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (hF : IsFermionMatter bm matter τ q)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hlinks : ∀ p, (plaq p).2.links.Nonempty) (hM0 : ∀ v ν, 0 ≤ M v ν) (hMμ : ∀ v, M v μ₀ = 0)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (hμ₀ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) (ha₀ : 0 < a₀) (hae : ∀ e, a₀ ≤ a e)
    (hΔ₀ : 0 ≤ Δ₀) (hβ₀ : 0 < β₀) (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hex : ∀ F : Finset κ, ∑ k ∈ F.erase o, Real.exp (-(β₀ * (a₀ * ev k))) ≤ ε / 4)
    (hΔ : Fintype.card m * Real.exp (-(β₀ * Δ₀)) ≤ ε / 4) :
    letI := rankOrder r
    GaussLattice (vertexParity (E := E) (κ := κ) q μ₀) vertexRel (siteWeight ev a a₀ Δ₀ μ₀ M)
      (fun x ↦ ev x.1) (fermionCoupling b bm Λ matter τ r plaq β t) (fermionSites plaq)
      (cellProjection b bm Λ matter o μ₀) (siteEnds Λ) (univ.map Function.Embedding.inl) .inr
      (fun _ ↦ (o, μ₀)) β₀ (2 * Fintype.card m) 0 ε := by
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev := hb.ev_nonneg hc
  have hgm := fun (g : V → G) (s : E ⊕ V) (x y : κ × m)
    (h : gaugeMatrices b bm Λ matter g s x y ≠ 0) ↦ eq_of_gaugeMatrices_ne_zero hT hb.casimir_eq h
  exact
  { order := isOddOrder_vertexParity q μ₀
    even_link := fun s hs x ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hs
      rfl
    nonneg := fun s x ↦ by
      rcases s with e | v
      · refine add_nonneg (mul_nonneg (ha₀.le.trans (hae e)) (hev _)) ?_
        simp only [matterWeight, Sum.elim_inl]
        split_ifs
        exacts [le_rfl, hΔ₀]
      · exact add_nonneg (mul_nonneg ha₀.le (hev _)) (hM0 v _)
    finite_level := fun c ↦ ((hb.finite c).prod (Set.finite_univ (α := m))).subset fun x hx ↦
      ⟨hx, Set.mem_univ _⟩
    term_mem := fun k ↦ hF.fermionCoupling_mem_evenNet r hf k
    isSelfAdjoint_term := fun k ↦ hF.isSelfAdjoint hf r k
    nonempty_term := fun k ↦ by
      rcases k with p | e
      · exact (hlinks p).map
      · exact ⟨_, mem_insert_self _ _⟩
    proj_mem := fun v ↦ cellProjection_mem_evenNet hl hr hF.unitary hF hT hb.casimir_eq r o μ₀ v
    isStarProjection := fun v ↦ isStarProjection_fixedProjection _
    commute_proj := commute_cellProjection hl hr hF.unitary o μ₀
    commute_term := fun v k ↦ by
      refine commute_cellProjection_of_forall hl hr hF.unitary v ?_
      rintro _ (⟨w, g, rfl⟩ | ⟨s, rfl⟩)
      · exact (hF.commute_gaugeL2 hf r hl hr _ k).symm
      · exact (hF.commute_idleSign hf r o μ₀ s k).symm
    level_eq := fun v x y h s ↦ cellProjection_conserve hl hr hF.unitary o μ₀
      (u := fun _ x ↦ ev x.1) (fun g s x y h ↦ (hgm g s x y h).1) v h s
    energy_eq := fun v x y h s ↦ cellProjection_conserve hl hr hF.unitary o μ₀
      (u := siteWeight ev a a₀ Δ₀ μ₀ M) (fun g s x y h ↦ by
        obtain ⟨h1, h2, h3⟩ := hgm g s x y h
        rw [MatterSites.siteWeight, MatterSites.siteWeight, h1]
        congr 1
        rcases s with e | w
        · simp only [matterWeight, Sum.elim_inl, h2 e rfl]
        · exact_mod_cast h3 w rfl _ (hmass w (g w))) v h s
    vacuum_iff := fun v x y h s hs ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hs
      have hev0 : ∀ k, ev k = 0 ↔ k = o := fun k ↦
        ⟨fun h0 ↦ by_contra fun hne ↦ absurd (hb.le_ev k hne) (by rw [h0]; exact not_le.2 hc),
          fun h0 ↦ by rw [h0, hb.ev_vacuum]⟩
      have h1 := cellProjection_conserve hl hr hF.unitary o μ₀
        (u := fun s x ↦ Sum.elim (fun _ : E ↦ if x = (o, μ₀) then (1 : ℝ) else 0) (fun _ ↦ 0) s)
        (fun g s x y h ↦ by
          rcases s with e | w
          · obtain ⟨h1, h2, -⟩ := hgm g _ x y h
            have h4 : x = (o, μ₀) ↔ y = (o, μ₀) := by
              rw [Prod.ext_iff, Prod.ext_iff, ← hev0, ← hev0, h1, h2 e rfl]
            simp only [Sum.elim_inl, h4]
          · rfl) v h (.inl e)
      simp only [Sum.elim_inl] at h1
      change x (.inl e) = (o, μ₀) ↔ y (.inl e) = (o, μ₀)
      by_cases h2 : x (.inl e) = (o, μ₀) <;> by_cases h3 : y (.inl e) = (o, μ₀) <;>
        simp_all
    beta_pos := hβ₀
    nonempty_ends := fun s ↦ by
      rcases s with e | v
      exacts [insert_nonempty _ _, singleton_nonempty _]
    matter_iff := fun s v ↦ by
      rcases s with e | w
      · simp
      · simp [siteEnds, eq_comm]
    matter_injective := Sum.inr_injective
    vacuum_energy := fun s hs ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hs
      simp [MatterSites.siteWeight, matterWeight, hb.ev_vacuum]
    excited_le := fun s hs F ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hs
      exact sum_exp_link_le ha₀ hae hev hβ₀ hε hex hΔ e F
    excited_nonneg := hε0
    excited_le_one := hε
    matter_le := fun v F ↦ by
      set K := insert o (F.image Prod.fst) with hK
      have h1 : ∀ x : κ × m, Real.exp (-(β₀ * siteWeight ev a a₀ Δ₀ μ₀ M (.inr v) x)) ≤
          Real.exp (-(β₀ * (a₀ * ev x.1))) := fun x ↦ by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ₀.le))
        exact le_add_of_nonneg_right (hM0 v _)
      calc _ ≤ ∑ x ∈ K ×ˢ (univ : Finset m), Real.exp (-(β₀ * (a₀ * ev x.1))) :=
            (sum_le_sum fun x _ ↦ h1 x).trans (sum_le_sum_of_subset_of_nonneg (fun x hx ↦
              mem_product.2 ⟨mem_insert_of_mem (mem_image_of_mem _ hx), mem_univ _⟩)
                fun _ _ _ ↦ (Real.exp_pos _).le)
        _ = (∑ k ∈ K, Real.exp (-(β₀ * (a₀ * ev k)))) * Fintype.card m := by
            rw [sum_product, sum_mul]
            refine sum_congr rfl fun k _ ↦ ?_
            change ∑ _ν : m, Real.exp (-(β₀ * (a₀ * ev k))) = _
            rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ 2 * Fintype.card m := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [← add_sum_erase _ _ (mem_insert_self o _), hb.ev_vacuum, mul_zero, mul_zero,
              neg_zero, Real.exp_zero]
            linarith [hex K]
    exists_fixed := fun v ↦ by
      refine ⟨Finsupp.single (o, μ₀) 1, ?_, fun x hx ↦ ?_, ?_⟩
      · rw [Finsupp.support_single _ one_ne_zero, sum_singleton]
        simp
      · rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at hx
        rw [hx]
        simp [MatterSites.siteWeight, matterWeight, hb.ev_vacuum, hMμ]
      · rw [Finsupp.support_single _ one_ne_zero, sum_singleton, Function.update_eq_self,
          Finsupp.single_eq_same, one_smul]
        exact (mem_physicalSubspace_iff_cellProjection hl hr hF.unitary o μ₀).1
          (ketL2_vacuum_mem_physicalSubspace hl hr hF.unitary hb.vacuum hμ₀) v }

end YangMills

end LGT

end
