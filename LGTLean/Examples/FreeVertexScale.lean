/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexDensity
import LGTLean.Reduction.SecondScale
import LGTLean.Reduction.SinglePattern

/-!
# The second scale of energies of a free sublattice

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`. Let `g` be the
filling of `A` in a uniform state: all vertices of `A` empty (`g = false`) or full (`g = true`).
This file defines the energies above this state at the scale of the fourth order,

* `D₁` for every vertex `v` of `A` whose number of fermions is not that of the pattern `g`,
* `W m_z (m_z - 1) / 2` for every vertex `z` of the full sublattice, `m_z` the number of the links
  at `z` that lead to such a vertex

(`LGT.YangMills.MatterSites.scaleEnergy`), and proves what the conversion of
`LGTLean/Reduction/SecondScale.lean` needs: they are determined by the numbers of the fermions
(`LGT.YangMills.MatterSites.isWallRefinement_scaleEnergy`), the uniform state is the only
configuration without energy (`LGT.YangMills.MatterSites.IsFreeModel.eq_uniformState`), and the
operators on `X` change only the energies inside a set `nearSites X`, whose size is bounded by that
of `X` (`LGT.YangMills.MatterSites.card_nearSites_le`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {Ji m₀ : ℝ} {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ} {g : Bool} {D₁ W J₂ : ℝ}
  {x y : E ⊕ V → κ × Finset n}

/-! ### The energies -/

variable (n) in
omit [LinearOrder n] in
/-- The number of the fermions at a vertex of `A` in the uniform state. -/
def patternCard (g : Bool) : ℕ := if g then Fintype.card n else 0

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
variable (g) in
/-- The vertices with another number of fermions than in the pattern `g`. -/
def isOff (x : E ⊕ V → κ × Finset n) (v : V) : Bool :=
  decide ((x (.inr v)).2.card ≠ patternCard n g)

variable (Λ s) in
/-- A vertex `z` with the ends in `A` of the links at `z`, if `z ∈ B`. -/
def scaleStar (z : V) : Finset (E ⊕ V) :=
  (insert z ((Finset.univ.filter fun e ↦ fullEnd Λ s e = z).image (freeEnd Λ s))).map
    Function.Embedding.inr

variable (Λ s g D₁ W) in
/-- **The energies of the second scale.** -/
def scaleEnergy : V ⊕ V → (E ⊕ V → κ × Finset n) → ℝ
  | .inl v, x => if s v = false ∧ isOff g x v = true then D₁ else 0
  | .inr z, x => W * ((fullNeighbours Λ s (isOff g x) z).choose 2 : ℝ)

variable (Λ s) in
/-- The supports of the energies of the second scale. -/
def scaleSupport : V ⊕ V → Finset (E ⊕ V)
  | .inl v => {.inr v}
  | .inr z => scaleStar Λ s z

omit [Fintype V] in
theorem inr_mem_scaleStar {z v : V} : (.inr v : E ⊕ V) ∈ scaleStar Λ s z ↔
    v = z ∨ ∃ e, fullEnd Λ s e = z ∧ freeEnd Λ s e = v := by
  simp [scaleStar]

omit [Fintype V] in
theorem inl_notMem_scaleStar {z : V} {e : E} : (.inl e : E ⊕ V) ∉ scaleStar Λ s z := by
  simp [scaleStar]

omit [Fintype V] in
theorem scaleSupport_nonempty (i : V ⊕ V) : (scaleSupport Λ s i).Nonempty := by
  rcases i with v | z
  · exact Finset.singleton_nonempty _
  · exact ⟨.inr z, inr_mem_scaleStar.2 (.inl rfl)⟩

omit [Fintype V] [LinearOrder n] in
/-- The energies are functions of the numbers of the fermions on their supports. -/
theorem scaleEnergy_congr (i : V ⊕ V)
    (h : ∀ v, .inr v ∈ scaleSupport Λ s i → (x (.inr v)).2.card = (y (.inr v)).2.card) :
    scaleEnergy Λ s g D₁ W i x = scaleEnergy Λ s g D₁ W i y := by
  rcases i with v | z
  · have h1 : isOff g x v = isOff g y v := by
      rw [isOff, isOff, h v (Finset.mem_singleton_self _)]
    simp only [scaleEnergy, h1]
  · have h1 : fullNeighbours Λ s (isOff g x) z = fullNeighbours Λ s (isOff g y) z := by
      refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ and_congr_right fun he ↦ ?_)
      rw [isOff, isOff, h (freeEnd Λ s e) (inr_mem_scaleStar.2 (.inr ⟨e, he, rfl⟩))]
    simp only [scaleEnergy, h1]

omit [Fintype V] [LinearOrder n] in
theorem scaleEnergy_eq_zero_or_le (hJ₂ : 0 ≤ J₂) (hD₁ : J₂ ≤ D₁) (hW : J₂ ≤ W) (i : V ⊕ V)
    (x : E ⊕ V → κ × Finset n) :
    scaleEnergy Λ s g D₁ W i x = 0 ∨ J₂ ≤ scaleEnergy Λ s g D₁ W i x := by
  rcases i with v | z
  · simp only [scaleEnergy]
    split_ifs
    exacts [.inr hD₁, .inl rfl]
  · simp only [scaleEnergy]
    rcases Nat.eq_zero_or_pos ((fullNeighbours Λ s (isOff g x) z).choose 2) with h | h
    · exact .inl (by rw [h, Nat.cast_zero, mul_zero])
    · refine .inr (hW.trans (le_mul_of_one_le_right (hJ₂.trans hW) ?_))
      exact_mod_cast h

omit [LinearOrder n] in
/-- **The sum of the energies of the second scale.** -/
theorem sum_scaleEnergy (x : E ⊕ V → κ × Finset n) : ∑ i, scaleEnergy Λ s g D₁ W i x =
    D₁ * freeNumber s (isOff g x) +
      W * ∑ z, ((fullNeighbours Λ s (isOff g x) z).choose 2 : ℝ) := by
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  simp only [scaleEnergy]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [LinearOrder n] in
/-- **Energies of the numbers of the fermions refine the first scale.** -/
theorem isWallRefinement_of_card {B' : Type*} {w : B' → (E ⊕ V → κ × Finset n) → ℝ}
    {I' : B' → Finset (E ⊕ V)} (hnn : ∀ i (x : E ⊕ V → κ × Finset n),
    0 ≤ freeEnergy o u s m₀ Ji i x) (hw : ∀ i x, 0 ≤ w i x)
    (hwc : ∀ i x y, (∀ v, .inr v ∈ I' i → (x (.inr v)).2.card = (y (.inr v)).2.card) →
      w i x = w i y) :
    IsWallRefinement (withZero (freeEnergy (n := n) o u s m₀ Ji) B')
      (Sum.elim (freeEnergy o u s m₀ Ji) w)
      (Sum.elim freeSupport I') (Fintype.card n + 1) where
  nonneg i x := by
    rcases i with i | i
    exacts [hnn i x, le_rfl]
  le i x := by
    rcases i with i | i
    · exact le_rfl
    · exact hw i x
  exists_label X := by
    let φ : (X → Fin (Fintype.card n + 1)) ≃ Fin (Fintype.card (X → Fin (Fintype.card n + 1))) :=
      Fintype.equivFin _
    refine ⟨_, fun x ↦ φ fun c ↦ ⟨(x c).2.card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩,
      le_of_eq (by simp), fun x y h1 h2 ↦ funext fun i ↦ ?_, fun x y h1 _ ↦ funext fun i ↦ ?_⟩
    · have h3 : ∀ c ∈ X, (x c).2.card = (y c).2.card := fun c hc ↦
        congrArg Fin.val (congrFun (φ.injective h2) ⟨c, hc⟩)
      rcases i with i | i
      · exact congrFun h1 (.inl i)
      · by_cases hi : Sum.elim (freeSupport (E := E)) I' (.inr i) ⊆ X
        · exact (ite_eq_left hi).trans
            ((hwc i _ _ fun v hv ↦ h3 _ (hi hv)).trans (ite_eq_left hi).symm)
        · exact (ite_eq_right hi).trans (ite_eq_right hi).symm
    · rcases i with i | i
      · exact congrFun h1 (.inl i)
      · simp only [energyLabel, Sum.elim_inr]

omit [LinearOrder n] in
/-- **The second scale refines the first one**: the numbers of the fermions determine it. -/
theorem isWallRefinement_scaleEnergy (hnn : ∀ i (x : E ⊕ V → κ × Finset n),
    0 ≤ freeEnergy o u s m₀ Ji i x) (hD₁ : 0 ≤ D₁) (hW : 0 ≤ W) :
    IsWallRefinement (withZero (freeEnergy (n := n) o u s m₀ Ji) (V ⊕ V))
      (Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (Fintype.card n + 1) :=
  isWallRefinement_of_card hnn (fun i x ↦ (scaleEnergy_eq_zero_or_le (Λ := Λ) (s := s) (g := g)
    le_rfl hD₁ hW i x).elim (fun h ↦ h.ge) id) fun i _ _ h ↦ scaleEnergy_congr i h

/-! ### The uniform state -/

variable (n E o s) in
/-- **The uniform state**: no flux, `B` full, and all vertices of `A` empty or full. -/
abbrev uniformState (g : Bool) : E ⊕ V → κ × Finset n := fillingState n E o s fun _ ↦ g

omit [LinearOrder n] in
theorem card_fill_patternCard (g : Bool) : (fill n g).card = patternCard n g := by
  rw [card_fill, patternCard]

omit [Fintype V] [LinearOrder n] in
/-- Without deviations there are no energies of the second scale. -/
theorem scaleEnergy_eq_zero (h : ∀ v, s v = false → isOff g x v = false)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) (i : V ⊕ V) :
    scaleEnergy Λ s g D₁ W i x = 0 := by
  rcases i with v | z
  · simp only [scaleEnergy]
    refine ite_eq_right fun h1 ↦ ?_
    rw [h v h1.1] at h1
    exact Bool.false_ne_true h1.2
  · have h1 : fullNeighbours Λ s (isOff g x) z = 0 := by
      rw [fullNeighbours, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro e - ⟨-, h2⟩
      rw [h _ (s_freeEnd hs e)] at h2
      exact Bool.false_ne_true h2
    simp only [scaleEnergy, h1]
    simp

/-! ### The larger sets -/

variable (Λ s) in
/-- **The set outside of which an operator on `X` changes no energy**, with the links at `X`. -/
def nearSites (X : Finset (E ⊕ V)) : Finset (E ⊕ V) :=
  withLinks Λ X ∪ (Finset.univ.filter fun z ↦ (scaleStar Λ s z ∩ X).Nonempty).biUnion
    (scaleStar Λ s)

theorem withLinks_subset_nearSites (X : Finset (E ⊕ V)) : withLinks Λ X ⊆ nearSites Λ s X :=
  Finset.subset_union_left

theorem subset_nearSites (X : Finset (E ⊕ V)) : X ⊆ nearSites Λ s X :=
  (subset_withLinks X).trans (withLinks_subset_nearSites X)

theorem disjoint_of_not_subset_nearSites {X : Finset (E ⊕ V)} {i : V ⊕ V}
    (h : ¬scaleSupport Λ s i ⊆ nearSites Λ s X) {c : E ⊕ V} (hc : c ∈ scaleSupport Λ s i) :
    c ∉ X := fun hX ↦ h (by
  rcases i with v | z
  · obtain rfl := Finset.mem_singleton.1 hc
    exact Finset.singleton_subset_iff.2 (subset_nearSites X hX)
  · exact (Finset.subset_biUnion_of_mem (scaleStar Λ s) (Finset.mem_filter.2 ⟨Finset.mem_univ z,
      c, Finset.mem_inter.2 ⟨hc, hX⟩⟩)).trans Finset.subset_union_right)

section Degree

variable {q : ℕ} (hq : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q)

include hq

omit [Fintype V] in
theorem card_fullEnd_le (z : V) : (Finset.univ.filter fun e ↦ fullEnd Λ s e = z).card ≤ q :=
  (Finset.card_le_card fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    have h1 := (Finset.mem_filter.1 he).2
    rw [fullEnd] at h1
    split_ifs at h1
    exacts [.inl h1, .inr h1]⟩).trans (hq z)

omit [Fintype V] in
theorem card_freeEnd_le (z : V) : (Finset.univ.filter fun e ↦ freeEnd Λ s e = z).card ≤ q :=
  (Finset.card_le_card fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    have h1 := (Finset.mem_filter.1 he).2
    rw [freeEnd] at h1
    split_ifs at h1
    exacts [.inr h1, .inl h1]⟩).trans (hq z)

omit [Fintype V] in
theorem card_scaleStar_le (z : V) : (scaleStar Λ s z).card ≤ 1 + q := by
  rw [scaleStar, Finset.card_map, add_comm]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    (Finset.card_image_le.trans (card_fullEnd_le hq z)))

/-- The stars that contain a site. -/
theorem card_stars_le (c : E ⊕ V) :
    (Finset.univ.filter fun z ↦ c ∈ scaleStar Λ s z).card ≤ 1 + q := by
  rcases c with e | v
  · rw [Finset.filter_false_of_mem fun z _ ↦ inl_notMem_scaleStar]
    simp
  · have h1 : (Finset.univ.filter fun z ↦ (.inr v : E ⊕ V) ∈ scaleStar Λ s z) ⊆
        insert v ((Finset.univ.filter fun e ↦ freeEnd Λ s e = v).image (fullEnd Λ s)) := by
      intro z hz
      rcases inr_mem_scaleStar.1 (Finset.mem_filter.1 hz).2 with rfl | ⟨e, h1, h2⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h1⟩)
    rw [add_comm]
    exact (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      (Finset.card_image_le.trans (card_freeEnd_le hq v))))

/-- **The size of the larger sets.** -/
theorem card_nearSites_le (X : Finset (E ⊕ V)) :
    (nearSites Λ s X).card ≤ (1 + q + (1 + q) * (1 + q)) * X.card := by
  have h1 : (withLinks Λ X).card ≤ (1 + q) * X.card := by
    have h2 : (Finset.univ.filter fun e ↦ .inr (Λ.src e) ∈ X ∨ .inr (Λ.dst e) ∈ X) ⊆
        X.biUnion fun c ↦ Sum.elim (fun _ ↦ ∅)
          (fun v ↦ Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v) c := fun e he ↦ by
      rcases (Finset.mem_filter.1 he).2 with h | h
      · exact Finset.mem_biUnion.2 ⟨_, h, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl rfl⟩⟩
      · exact Finset.mem_biUnion.2 ⟨_, h, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr rfl⟩⟩
    have h3 := (Finset.card_le_card h2).trans (Finset.card_biUnion_le_card_mul X _ q
      fun c _ ↦ by
        rcases c with e | v
        exacts [by simp, hq v])
    rw [withLinks]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map]
    linarith
  have h2 : (Finset.univ.filter fun z ↦ (scaleStar Λ s z ∩ X).Nonempty).card ≤
      (1 + q) * X.card := by
    have h3 : (Finset.univ.filter fun z ↦ (scaleStar Λ s z ∩ X).Nonempty) ⊆
        X.biUnion fun c ↦ Finset.univ.filter fun z ↦ c ∈ scaleStar Λ s z := fun z hz ↦ by
      obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hz).2
      obtain ⟨h4, h5⟩ := Finset.mem_inter.1 hc
      exact Finset.mem_biUnion.2 ⟨c, h5, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩⟩
    refine (Finset.card_le_card h3).trans ((Finset.card_biUnion_le_card_mul X _ (1 + q)
      fun c _ ↦ card_stars_le hq c).trans (le_of_eq (mul_comm _ _)))
  have h3 := (Finset.card_biUnion_le_card_mul
    (Finset.univ.filter fun z ↦ (scaleStar Λ s z ∩ X).Nonempty) (scaleStar Λ s) (1 + q)
      fun z _ ↦ card_scaleStar_le hq z).trans (Nat.mul_le_mul_right _ h2)
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add h1 h3).trans (le_of_eq ?_))
  ring

/-- **The sites that bring a given site into the larger set.** -/
theorem exists_near (c : E ⊕ V) : ∃ S : Finset (E ⊕ V), S.card ≤ 3 + (1 + q) * (1 + q) ∧
    ∀ X, c ∈ nearSites Λ s X → ∃ c' ∈ S, c' ∈ X := by
  rcases c with e | v
  · refine ⟨{.inl e, .inr (Λ.src e), .inr (Λ.dst e)},
      Finset.card_le_three.trans (Nat.le_add_right _ _), fun X hX ↦ ?_⟩
    rcases Finset.mem_union.1 hX with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ⟨_, by simp, h⟩
      · obtain ⟨e', h1, h2⟩ := Finset.mem_map.1 h
        obtain rfl : e' = e := Sum.inl.inj h2
        rcases (Finset.mem_filter.1 h1).2 with h | h
        exacts [⟨_, by simp, h⟩, ⟨_, by simp, h⟩]
    · obtain ⟨z, -, h1⟩ := Finset.mem_biUnion.1 h
      exact absurd h1 inl_notMem_scaleStar
  · refine ⟨insert (.inr v) ((Finset.univ.filter fun z ↦ (.inr v : E ⊕ V) ∈
      scaleStar Λ s z).biUnion (scaleStar Λ s)), ?_, fun X hX ↦ ?_⟩
    · have h1 := (Finset.card_biUnion_le_card_mul (Finset.univ.filter fun z ↦
        (.inr v : E ⊕ V) ∈ scaleStar Λ s z) (scaleStar Λ s) (1 + q)
          fun z _ ↦ card_scaleStar_le hq z).trans (Nat.mul_le_mul_right _ (card_stars_le hq _))
      refine (Finset.card_insert_le _ _).trans ?_
      omega
    · rcases Finset.mem_union.1 hX with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · obtain ⟨e', -, h2⟩ := Finset.mem_map.1 h
          cases h2
      · obtain ⟨z, h1, h2⟩ := Finset.mem_biUnion.1 h
        obtain ⟨c, hc⟩ := (Finset.mem_filter.1 h1).2
        obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hc
        exact ⟨c, Finset.mem_insert_of_mem (Finset.mem_biUnion.2
          ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h3⟩), h4⟩

end Degree

end MatterSites

end YangMills

end LGT

end
