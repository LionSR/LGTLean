/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Reflection positivity of dimer coverings

A finite multigraph with edges `ε` and vertices `V` is given by the set `ends e` of the ends of each
edge. A dimer covering of a set `W` of vertices is a set of edges that covers every vertex of `W`
once and no other vertex. For a reflection whose fixed edges are the edges that cross its axis, the
partition function of `W` is a sum over the crossing dimers `U` of `w(U) f(U, W) f(U, τ W)`, where
`f` is a partition function of one half. The Cauchy–Schwarz inequality bounds it by those of the
two symmetric sets that agree with `W` on one half.

The statements mention no gauge theory; they move to QICLean with its next pin.

## Main definitions

* `Dimer.IsCover`, `Dimer.partition` — dimer coverings and their weighted number.
* `Dimer.Reflection` — reflections of the multigraph.

## Main results

* `Dimer.partition_mul_partition_le` — coverings of two disjoint sets combine.
* `Dimer.partition_eq_sum_at` — the expansion at a vertex.
* `Dimer.Reflection.partition_eq` — the decomposition along the axis.
* `Dimer.Reflection.crossingPartition_eq` — the coverings with given crossing dimers.
* `Dimer.Reflection.partition_sq_le` — **reflection positivity.**
-/

noncomputable section

namespace Dimer

attribute [local instance] Classical.propDecidable

variable {ε V : Type*} [Fintype ε]

/-- The number of edges of `M` at the vertex `v`. -/
def degree (ends : ε → Set V) (M : Finset ε) (v : V) : ℕ := (M.filter fun e ↦ v ∈ ends e).card

/-- The edges `M` cover the vertices of `W` once and no other vertex. -/
def IsCover (ends : ε → Set V) (W : Set V) (M : Finset ε) : Prop :=
  ∀ v, degree ends M v = if v ∈ W then 1 else 0

/-- **The partition function** of the dimer coverings of `W` with edge weights `w`. -/
def partition (ends : ε → Set V) (w : ε → ℝ) (W : Set V) : ℝ :=
  ∑ M : Finset ε, if IsCover ends W M then ∏ e ∈ M, w e else 0

theorem partition_nonneg (ends : ε → Set V) {w : ε → ℝ} (hw : ∀ e, 0 ≤ w e) (W : Set V) :
    0 ≤ partition ends w W :=
  Finset.sum_nonneg fun M _ ↦ by
    split_ifs
    · exact Finset.prod_nonneg fun e _ ↦ hw e
    · exact le_rfl

omit [Fintype ε] in
theorem not_mem_ends_of_isCover {ends : ε → Set V} {W : Set V} {M : Finset ε}
    (h : IsCover ends W M) {e : ε} (he : e ∈ M) {v : V} (hv : v ∈ ends e) : v ∈ W := by
  by_contra hW
  have h1 := h v
  rw [ite_eq_right hW, degree, Finset.card_eq_zero] at h1
  exact Finset.notMem_empty e (h1 ▸ Finset.mem_filter.mpr ⟨he, hv⟩)

/-- **Superadditivity**: coverings of two disjoint sets combine. -/
theorem partition_mul_partition_le {ends : ε → Set V} {w : ε → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hne : ∀ e, (ends e).Nonempty) {W W' : Set V} (hd : Disjoint W W') :
    partition ends w W * partition ends w W' ≤ partition ends w (W ∪ W') := by
  have key : ∀ {M M' : Finset ε}, IsCover ends W M → IsCover ends W' M' → Disjoint M M' := by
    intro M M' h h'
    refine Finset.disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨v, hv⟩ := hne e
    exact Set.disjoint_left.mp hd (not_mem_ends_of_isCover h he hv)
      (not_mem_ends_of_isCover h' he' hv)
  have hcov : ∀ {M M' : Finset ε}, IsCover ends W M → IsCover ends W' M' →
      IsCover ends (W ∪ W') (M ∪ M') := by
    intro M M' h h' v
    rw [degree, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (key h h'))]
    have h1 := h v
    have h2 := h' v
    rw [degree] at h1 h2
    rw [h1, h2]
    have h3 : v ∈ W → v ∉ W' := fun h ↦ Set.disjoint_left.mp hd h
    by_cases h4 : v ∈ W <;> by_cases h5 : v ∈ W' <;> simp_all
  have hrec : ∀ {M M' : Finset ε}, IsCover ends W M → IsCover ends W' M' →
      (M ∪ M').filter (fun e ↦ ends e ⊆ W) = M := by
    intro M M' h h'
    ext e
    rw [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right fun h3 ↦ ?_, fun h1 ↦
      ⟨Or.inl h1, fun v hv ↦ not_mem_ends_of_isCover h h1 hv⟩⟩
    obtain ⟨v, hv⟩ := hne e
    exact Set.disjoint_left.mp hd (h2 hv) (not_mem_ends_of_isCover h' h3 hv)
  have hrec' : ∀ {M M' : Finset ε}, IsCover ends W M → IsCover ends W' M' →
      (M ∪ M').filter (fun e ↦ ends e ⊆ W') = M' := by
    intro M M' h h'
    ext e
    rw [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left fun h3 ↦ ?_, fun h1 ↦
      ⟨Or.inr h1, fun v hv ↦ not_mem_ends_of_isCover h' h1 hv⟩⟩
    obtain ⟨v, hv⟩ := hne e
    exact Set.disjoint_left.mp hd (not_mem_ends_of_isCover h h3 hv) (h2 hv)
  unfold partition
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hmem : ∀ x ∈ Finset.univ.filter (IsCover ends W) ×ˢ Finset.univ.filter (IsCover ends W'),
      IsCover ends W x.1 ∧ IsCover ends W' x.2 := fun x hx ↦ by simpa using hx
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (s := (Finset.univ.filter (IsCover ends W) ×ˢ Finset.univ.filter (IsCover ends W')).image
      fun x ↦ x.1 ∪ x.2) ?_ fun M _ _ ↦ Finset.prod_nonneg fun e _ ↦ hw e)
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun x hx ↦
        (Finset.prod_union (key (hmem x hx).1 (hmem x hx).2)).symm
    · intro x hx y hy hxy
      have h1 := hmem x hx
      have h2 := hmem y hy
      dsimp only at hxy
      refine Prod.ext ?_ ?_
      · rw [← hrec h1.1 h1.2, hxy, hrec h2.1 h2.2]
      · rw [← hrec' h1.1 h1.2, hxy, hrec' h2.1 h2.2]
  · intro M hM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hM
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov (hmem x hx).1 (hmem x hx).2⟩

/-- A single covering bounds the partition function from below. -/
theorem prod_le_partition {ends : ε → Set V} {w : ε → ℝ} (hw : ∀ e, 0 ≤ w e) {W : Set V}
    {M : Finset ε} (hM : IsCover ends W M) : ∏ e ∈ M, w e ≤ partition ends w W := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun M ↦ if IsCover ends W M then ∏ e ∈ M, w e else 0) (fun M _ ↦ by
      split_ifs
      · exact Finset.prod_nonneg fun e _ ↦ hw e
      · exact le_rfl) (Finset.mem_univ M)
  rw [ite_eq_left hM] at h
  exact h

/-- A relabelling of the edges and vertices that respects the ends of the edges inside `W`. -/
theorem partition_le_of_equiv {ends : ε → Set V} {w : ε → ℝ} (hw : ∀ e, 0 ≤ w e) (g : ε ≃ ε)
    (h : V ≃ V) {W : Set V} (hg : ∀ e, ends e ⊆ W → ∀ v, v ∈ ends (g e) ↔ h.symm v ∈ ends e)
    (hwg : ∀ e, w (g e) = w e) : partition ends w W ≤ partition ends w (h.symm ⁻¹' W) := by
  unfold partition
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hcov : ∀ M : Finset ε, IsCover ends W M → IsCover ends (h.symm ⁻¹' W) (M.map g) := by
    intro M hM v
    rw [Set.mem_preimage, ← hM (h.symm v), degree, degree, Finset.filter_map, Finset.card_map]
    congr 1
    refine Finset.filter_congr fun e he ↦ ?_
    exact hg e (fun v hv ↦ not_mem_ends_of_isCover hM he hv) v
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (s := (Finset.univ.filter (IsCover ends W)).map (Finset.mapEmbedding g.toEmbedding).toEmbedding)
    ?_ fun M _ _ ↦ Finset.prod_nonneg fun e _ ↦ hw e)
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    change _ = ∏ e ∈ M.map g.toEmbedding, w e
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun e _ ↦ (hwg e).symm
  · intro M hM
    obtain ⟨M', hM', rfl⟩ := Finset.mem_map.mp hM
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov M' (Finset.mem_filter.mp hM').2⟩

omit [Fintype ε] in
/-- Removing the dimer `e` from a covering. -/
theorem isCover_insert_iff {ends : ε → Set V} {W : Set V} {e : ε} {M : Finset ε} (he : e ∉ M)
    (hW : ends e ⊆ W) : IsCover ends W (insert e M) ↔ IsCover ends (W \ ends e) M := by
  refine forall_congr' fun v ↦ ?_
  have h : degree ends (insert e M) v = degree ends M v + if v ∈ ends e then 1 else 0 := by
    rw [degree, degree, Finset.filter_insert]
    split_ifs with hv
    · exact Finset.card_insert_of_notMem fun h ↦ he (Finset.mem_filter.mp h).1
    · rfl
  rw [h]
  by_cases h1 : v ∈ ends e
  · simp [h1, hW h1]
  · simp [h1]

/-- **The expansion of the partition function at a vertex.** -/
theorem partition_eq_sum_at (ends : ε → Set V) (w : ε → ℝ) {W : Set V} {v : V} (hv : v ∈ W) :
    partition ends w W =
      ∑ e, if v ∈ ends e ∧ ends e ⊆ W then w e * partition ends w (W \ ends e) else 0 := by
  have h1 : ∀ M : Finset ε, (if IsCover ends W M then ∏ e ∈ M, w e else 0) =
      ∑ e, if v ∈ ends e ∧ e ∈ M ∧ IsCover ends W M then ∏ e ∈ M, w e else 0 := by
    intro M
    by_cases hM : IsCover ends W M
    · have h2 := hM v
      rw [ite_eq_left hv, degree, Finset.card_eq_one] at h2
      obtain ⟨e₀, he₀⟩ := h2
      have h3 : ∀ e, (e ∈ M ∧ v ∈ ends e) ↔ e = e₀ := fun e ↦ by
        rw [← Finset.mem_filter (p := fun e ↦ v ∈ ends e), he₀, Finset.mem_singleton]
      rw [ite_eq_left hM, Finset.sum_eq_single e₀]
      · rw [ite_eq_left ⟨((h3 e₀).mpr rfl).2, ((h3 e₀).mpr rfl).1, hM⟩]
      · intro e _ hne
        exact ite_eq_right fun h ↦ hne ((h3 e).mp ⟨h.2.1, h.1⟩)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp [hM]
  rw [partition, Finset.sum_congr rfl fun M _ ↦ h1 M, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : v ∈ ends e ∧ ends e ⊆ W
  · rw [ite_eq_left he, partition, Finset.mul_sum, ← Finset.sum_filter]
    have h2 : ∀ M : Finset ε, (w e * if IsCover ends (W \ ends e) M then ∏ e ∈ M, w e else 0) =
        if IsCover ends (W \ ends e) M then w e * ∏ e ∈ M, w e else 0 := fun M ↦ by
      split_ifs
      · rfl
      · exact mul_zero _
    rw [Finset.sum_congr rfl fun M _ ↦ h2 M, ← Finset.sum_filter]
    have h3 : ∀ {M : Finset ε}, IsCover ends (W \ ends e) M → e ∉ M := fun hM hm ↦
      (not_mem_ends_of_isCover hM hm he.1).2 he.1
    refine Finset.sum_nbij' (fun M ↦ M.erase e) (fun M ↦ insert e M) (fun M hM ↦ ?_)
      (fun M hM ↦ ?_) (fun M hM ↦ ?_) (fun M hM ↦ ?_) (fun M hM ↦ ?_)
    · have hM' := (Finset.mem_filter.mp hM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← isCover_insert_iff (Finset.notMem_erase e M) he.2, Finset.insert_erase hM'.2.1]
      exact hM'.2.2
    · have hM' := (Finset.mem_filter.mp hM).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1, Finset.mem_insert_self _ _,
        (isCover_insert_iff (h3 hM') he.2).mpr hM'⟩
    · exact Finset.insert_erase (Finset.mem_filter.mp hM).2.2.1
    · exact Finset.erase_insert (h3 (Finset.mem_filter.mp hM).2)
    · exact (Finset.mul_prod_erase _ _ (Finset.mem_filter.mp hM).2.2.1).symm
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun M _ ↦ ite_eq_right fun h ↦ he ⟨h.1, fun x hx ↦ ?_⟩
    exact not_mem_ends_of_isCover h.2.2 h.2.1 hx

/-- A reflection of a multigraph: involutions of the edges and of the vertices that exchange the
two sides, such that an edge which is not fixed lies on one side. -/
structure Reflection (ends : ε → Set V) (w : ε → ℝ) where
  /-- The reflection of the edges. -/
  θ : ε → ε
  /-- The reflection of the vertices. -/
  τ : V → V
  /-- The vertices of the first side. -/
  side : V → Prop
  /-- The edges of the first side, among those that are not fixed. -/
  edgeSide : ε → Prop
  θ_θ : ∀ e, θ (θ e) = e
  τ_τ : ∀ v, τ (τ v) = v
  side_τ : ∀ v, side (τ v) ↔ ¬ side v
  mem_ends_θ : ∀ e v, v ∈ ends (θ e) ↔ τ v ∈ ends e
  w_θ : ∀ e, w (θ e) = w e
  edgeSide_θ : ∀ e, θ e ≠ e → (edgeSide (θ e) ↔ ¬ edgeSide e)
  side_of_mem : ∀ e, θ e ≠ e → edgeSide e → ∀ v ∈ ends e, side v

namespace Reflection

variable {ends : ε → Set V} {w : ε → ℝ} (R : Reflection ends w)

/-- The crossing edges. -/
def crossing : Finset ε := Finset.univ.filter fun e ↦ R.θ e = e

/-- The edges of the first side. -/
def firstSide : Finset ε := Finset.univ.filter fun e ↦ R.θ e ≠ e ∧ R.edgeSide e

/-- The partition function of the first side, with the crossing dimers `U`. -/
def halfPartition (U : Finset ε) (W : Set V) : ℝ :=
  ∑ A ∈ R.firstSide.powerset,
    if ∀ v, R.side v → degree ends (U ∪ A) v = if v ∈ W then 1 else 0 then ∏ e ∈ A, w e else 0

omit [Fintype ε] in
theorem θ_injective : Function.Injective R.θ := fun a b h ↦ by rw [← R.θ_θ a, h, R.θ_θ]

theorem mem_crossing {e : ε} : e ∈ R.crossing ↔ R.θ e = e := by simp [crossing]

theorem mem_firstSide {e : ε} : e ∈ R.firstSide ↔ R.θ e ≠ e ∧ R.edgeSide e := by simp [firstSide]

/-- An edge of the first side has no end on the other side. -/
theorem not_mem_ends_of_firstSide {e : ε} (he : e ∈ R.firstSide) {v : V} (hv : ¬ R.side v) :
    v ∉ ends e := fun h ↦
  hv (R.side_of_mem e (R.mem_firstSide.mp he).1 (R.mem_firstSide.mp he).2 v h)

/-- The covering made of crossing dimers and two sets of edges of the first side. -/
def glue (x : Finset ε × Finset ε × Finset ε) : Finset ε := x.1 ∪ x.2.1 ∪ x.2.2.image R.θ

theorem degree_glue_side {U A B : Finset ε} (hB : B ⊆ R.firstSide) {v : V} (hv : R.side v) :
    degree ends (R.glue (U, A, B)) v = degree ends (U ∪ A) v := by
  unfold degree glue
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h | ⟨b, hb, rfl⟩, hve⟩
    · exact ⟨h, hve⟩
    · rw [R.mem_ends_θ] at hve
      exact absurd hve (R.not_mem_ends_of_firstSide (hB hb)
        (by rw [R.side_τ]; exact not_not.mpr hv))
  · rintro ⟨h, hve⟩
    exact ⟨Or.inl h, hve⟩

theorem degree_glue_not_side {U A B : Finset ε} (hU : U ⊆ R.crossing) (hA : A ⊆ R.firstSide)
    {v : V} (hv : ¬ R.side v) :
    degree ends (R.glue (U, A, B)) v = degree ends (U ∪ B) (R.τ v) := by
  unfold degree glue
  rw [← Finset.card_image_of_injective _ R.θ_injective]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨e', ⟨(h | h) | ⟨b, hb, rfl⟩, hve⟩, rfl⟩
    · rw [R.mem_crossing.mp (hU h)]
      refine ⟨Or.inl h, ?_⟩
      rwa [← R.mem_ends_θ, R.mem_crossing.mp (hU h)]
    · exact absurd hve (R.not_mem_ends_of_firstSide (hA h) hv)
    · rw [R.θ_θ]
      exact ⟨Or.inr hb, (R.mem_ends_θ _ _).mp hve⟩
  · rintro ⟨h | h, hve⟩
    · refine ⟨e, ⟨Or.inl (Or.inl h), ?_⟩, R.mem_crossing.mp (hU h)⟩
      rwa [← R.mem_crossing.mp (hU h), R.mem_ends_θ]
    · exact ⟨R.θ e, ⟨Or.inr ⟨e, h, rfl⟩, (R.mem_ends_θ _ _).mpr hve⟩, R.θ_θ e⟩

theorem isCover_glue {U A B : Finset ε} (hU : U ⊆ R.crossing) (hA : A ⊆ R.firstSide)
    (hB : B ⊆ R.firstSide) (W : Set V) : IsCover ends W (R.glue (U, A, B)) ↔
      (∀ v, R.side v → degree ends (U ∪ A) v = if v ∈ W then 1 else 0) ∧
      ∀ v, R.side v → degree ends (U ∪ B) v = if v ∈ R.τ ⁻¹' W then 1 else 0 := by
  constructor
  · intro h
    refine ⟨fun v hv ↦ by rw [← R.degree_glue_side hB hv]; exact h v, fun v hv ↦ ?_⟩
    have h1 := h (R.τ v)
    rwa [R.degree_glue_not_side hU hA (by rw [R.side_τ]; exact not_not.mpr hv), R.τ_τ] at h1
  · rintro ⟨h1, h2⟩ v
    by_cases hv : R.side v
    · rw [R.degree_glue_side hB hv]
      exact h1 v hv
    · rw [R.degree_glue_not_side hU hA hv]
      have := h2 (R.τ v) ((R.side_τ v).mpr hv)
      simpa only [Set.mem_preimage, R.τ_τ] using this

theorem prod_glue {U A B : Finset ε} (hU : U ⊆ R.crossing) (hA : A ⊆ R.firstSide)
    (hB : B ⊆ R.firstSide) :
    ∏ e ∈ R.glue (U, A, B), w e = (∏ e ∈ U, w e) * (∏ e ∈ A, w e) * ∏ e ∈ B, w e := by
  have h1 : Disjoint U A := Finset.disjoint_left.mpr fun e he he' ↦
    (R.mem_firstSide.mp (hA he')).1 (R.mem_crossing.mp (hU he))
  have h2 : Disjoint (U ∪ A) (B.image R.θ) := by
    refine Finset.disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he'
    have hb' := R.mem_firstSide.mp (hB hb)
    rcases Finset.mem_union.mp he with h | h
    · have := R.mem_crossing.mp (hU h)
      rw [R.θ_θ] at this
      exact hb'.1 this.symm
    · exact (R.edgeSide_θ b hb'.1).mp (R.mem_firstSide.mp (hA h)).2 hb'.2
  rw [glue, Finset.prod_union h2, Finset.prod_union h1,
    Finset.prod_image fun a _ b _ h ↦ R.θ_injective h]
  simp only [R.w_θ]

/-- Every edge is crossing, on the first side, or the reflection of an edge of the first side,
and only one of these. -/
theorem mem_glue_parts {U A B : Finset ε} (hU : U ⊆ R.crossing) (hA : A ⊆ R.firstSide)
    (hB : B ⊆ R.firstSide) (e : ε) :
    (e ∈ R.glue (U, A, B) ∧ e ∈ R.crossing ↔ e ∈ U) ∧
    (e ∈ R.glue (U, A, B) ∧ e ∈ R.firstSide ↔ e ∈ A) ∧
    (R.θ e ∈ R.glue (U, A, B) ∧ e ∈ R.firstSide ↔ e ∈ B) := by
  have hc : ∀ {x}, x ∈ R.crossing → x ∉ R.firstSide := fun hx hx' ↦
    (R.mem_firstSide.mp hx').1 (R.mem_crossing.mp hx)
  have hf : ∀ {x}, x ∈ R.firstSide → R.θ x ∉ R.firstSide := fun {x} hx hx' ↦
    (R.edgeSide_θ x (R.mem_firstSide.mp hx).1).mp (R.mem_firstSide.mp hx').2
      (R.mem_firstSide.mp hx).2
  have hcθ : ∀ {x}, R.θ x ∈ R.crossing → x ∈ R.crossing := fun {x} hx ↦ by
    rw [R.mem_crossing] at hx ⊢
    exact R.θ_injective hx
  simp only [glue, Finset.mem_union, Finset.mem_image]
  refine ⟨⟨?_, fun h ↦ ⟨Or.inl (Or.inl h), hU h⟩⟩, ⟨?_, fun h ↦ ⟨Or.inl (Or.inr h), hA h⟩⟩,
    ⟨?_, fun h ↦ ⟨Or.inr ⟨e, h, rfl⟩, hB h⟩⟩⟩
  · rintro ⟨(h | h) | ⟨b, hb, rfl⟩, he⟩
    · exact h
    · exact absurd (hA h) (hc he)
    · exact absurd (hB hb) (hc (hcθ he))
  · rintro ⟨(h | h) | ⟨b, hb, rfl⟩, he⟩
    · exact absurd he (hc (hU h))
    · exact h
    · exact absurd he (hf (hB hb))
  · rintro ⟨(h | h) | ⟨b, hb, h⟩, he⟩
    · exact absurd he (hc (hcθ (hU h)))
    · exact absurd (hA h) (hf he)
    · exact R.θ_injective h ▸ hb

/-- A sum over all sets of edges, in terms of their parts. -/
theorem sum_eq_sum_glue (F : Finset ε → ℝ) : ∑ M, F M = ∑ x ∈ R.crossing.powerset ×ˢ
    (R.firstSide.powerset ×ˢ R.firstSide.powerset), F (R.glue x) := by
  symm
  refine Finset.sum_nbij' R.glue (fun M ↦ (M.filter fun e ↦ e ∈ R.crossing,
    M.filter fun e ↦ e ∈ R.firstSide, R.firstSide.filter fun e ↦ R.θ e ∈ M))
    (fun _ _ ↦ Finset.mem_univ _) (fun M _ ↦ ?_) ?_ (fun M _ ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨fun e he ↦ (Finset.mem_filter.mp he).2, fun e he ↦ (Finset.mem_filter.mp he).2,
      fun e he ↦ (Finset.mem_filter.mp he).1⟩
  · rintro ⟨U, A, B⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have hp := R.mem_glue_parts hx.1 hx.2.1 hx.2.2
    refine Prod.ext (Finset.ext fun e ↦ ?_) (Prod.ext (Finset.ext fun e ↦ ?_)
      (Finset.ext fun e ↦ ?_))
    · exact Finset.mem_filter.trans (hp e).1
    · exact Finset.mem_filter.trans (hp e).2.1
    · exact (Finset.mem_filter.trans and_comm).trans (hp e).2.2
  · ext e
    simp only [glue, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ((h | h) | ⟨b, hb, rfl⟩)
      exacts [h.1, h.1, hb.2]
    · intro h
      by_cases h1 : R.θ e = e
      · exact Or.inl (Or.inl ⟨h, R.mem_crossing.mpr h1⟩)
      · by_cases h2 : R.edgeSide e
        · exact Or.inl (Or.inr ⟨h, R.mem_firstSide.mpr ⟨h1, h2⟩⟩)
        · refine Or.inr ⟨R.θ e, ⟨R.mem_firstSide.mpr ⟨?_, (R.edgeSide_θ e h1).mpr h2⟩, ?_⟩,
            R.θ_θ e⟩
          · rw [R.θ_θ]
            exact Ne.symm h1
          · rwa [R.θ_θ]

/-- The coverings with the crossing dimers `U`. -/
theorem sum_glue_eq (W : Set V) {U : Finset ε} (hU : U ⊆ R.crossing) :
    ∑ y ∈ R.firstSide.powerset ×ˢ R.firstSide.powerset,
      (if IsCover ends W (R.glue (U, y)) then ∏ e ∈ R.glue (U, y), w e else 0) =
    (∏ e ∈ U, w e) * (R.halfPartition U W * R.halfPartition U (R.τ ⁻¹' W)) := by
  rw [Finset.sum_product, halfPartition, halfPartition, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [Finset.mem_powerset] at hA hB
  simp only [R.isCover_glue hU hA hB, R.prod_glue hU hA hB]
  split_ifs <;> simp_all [mul_assoc]

/-- **The decomposition of the partition function along the axis of a reflection.** -/
theorem partition_eq (W : Set V) : partition ends w W =
    ∑ U ∈ R.crossing.powerset, (∏ e ∈ U, w e) *
      (R.halfPartition U W * R.halfPartition U (R.τ ⁻¹' W)) := by
  rw [partition, R.sum_eq_sum_glue, Finset.sum_product]
  exact Finset.sum_congr rfl fun U hU ↦ R.sum_glue_eq W (Finset.mem_powerset.mp hU)

/-- The weighted number of the coverings of `W` whose crossing dimers are `U`. -/
def crossingPartition (W : Set V) (U : Finset ε) : ℝ :=
  ∑ M : Finset ε,
    if IsCover ends W M ∧ M.filter (fun e ↦ R.θ e = e) = U then ∏ e ∈ M, w e else 0

/-- **The coverings with given crossing dimers** factorize into the two sides. -/
theorem crossingPartition_eq (W : Set V) {U : Finset ε} (hU : U ⊆ R.crossing) :
    R.crossingPartition W U =
      (∏ e ∈ U, w e) * (R.halfPartition U W * R.halfPartition U (R.τ ⁻¹' W)) := by
  rw [crossingPartition, R.sum_eq_sum_glue, Finset.sum_product, Finset.sum_eq_single U,
    ← R.sum_glue_eq W hU]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_product, Finset.mem_powerset] at hy
    have h : (R.glue (U, y)).filter (fun e ↦ R.θ e = e) = U := by
      ext e
      rw [Finset.mem_filter, ← R.mem_crossing]
      exact (R.mem_glue_parts hU hy.1 hy.2 e).1
    simp only [h, and_true]
  · intro U' hU' hne
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [Finset.mem_product, Finset.mem_powerset] at hy
    refine ite_eq_right fun h ↦ hne ?_
    rw [← h.2]
    ext e
    rw [Finset.mem_filter, ← R.mem_crossing]
    exact (R.mem_glue_parts (Finset.mem_powerset.mp hU') hy.1 hy.2 e).1.symm
  · intro h
    exact absurd (Finset.mem_powerset.mpr hU) h

/-- The symmetric set that agrees with `W` on the first side. -/
def symmetrize (W : Set V) : Set V := {v | if R.side v then v ∈ W else R.τ v ∈ W}

omit [Fintype ε] in
theorem mem_symmetrize_of_side {W : Set V} {v : V} (hv : R.side v) :
    v ∈ R.symmetrize W ↔ v ∈ W := by simp [symmetrize, hv]

omit [Fintype ε] in
theorem τ_mem_symmetrize_of_side {W : Set V} {v : V} (hv : R.side v) :
    R.τ v ∈ R.symmetrize W ↔ v ∈ W := by
  have h : ¬ R.side (R.τ v) := by rw [R.side_τ]; exact not_not.mpr hv
  simp [symmetrize, h, R.τ_τ]

theorem halfPartition_congr (U : Finset ε) {W W' : Set V}
    (h : ∀ v, R.side v → (v ∈ W ↔ v ∈ W')) : R.halfPartition U W = R.halfPartition U W' := by
  unfold halfPartition
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  congr 1
  refine propext (forall_congr' fun v ↦ imp_congr_right fun hv ↦ ?_)
  simp only [h v hv]

theorem partition_symmetrize (W : Set V) : partition ends w (R.symmetrize W) =
    ∑ U ∈ R.crossing.powerset, (∏ e ∈ U, w e) * (R.halfPartition U W * R.halfPartition U W) := by
  rw [R.partition_eq]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [R.halfPartition_congr U (W := R.symmetrize W) (W' := W) fun v hv ↦
      R.mem_symmetrize_of_side hv,
    R.halfPartition_congr U (W := R.τ ⁻¹' R.symmetrize W) (W' := W) fun v hv ↦
      R.τ_mem_symmetrize_of_side hv]

/-- **Reflection positivity of dimer coverings.** -/
theorem partition_sq_le (hw : ∀ e, 0 ≤ w e) (W : Set V) : partition ends w W ^ 2 ≤
    partition ends w (R.symmetrize W) * partition ends w (R.symmetrize (R.τ ⁻¹' W)) := by
  rw [R.partition_eq W, R.partition_symmetrize, R.partition_symmetrize]
  have h0 : ∀ U : Finset ε, 0 ≤ ∏ e ∈ U, w e := fun U ↦ Finset.prod_nonneg fun e _ ↦ hw e
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun U _ ↦ mul_nonneg (h0 U) (mul_self_nonneg _))
    (fun U _ ↦ mul_nonneg (h0 U) (mul_self_nonneg _)) fun U _ ↦ le_of_eq ?_
  ring

end Reflection

end Dimer
