/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.LoopOrder
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The reduction of a minor sum to a few directed links

Tools for the lowest coefficient of a Wilson loop of the pure gauge `SU(2)` state of
arXiv:1607.08115 with `t = x = 0`:

* the sum of the minors can be restricted to the directed links that contribute to the average;
* the determinant of `1 + z H` on directed links that form closed walks of three and of four steps
  through a set of links is a determinant on this set;
* the hopping matrix between directed links given by integer coordinates;
* the average over all links of a function of loops with one free link each is the average over
  independent group elements.

## Main results

* `LGT.LoopPattern.integral_mul_hopMinorSum_eq` — the restriction.
* `LGT.LoopPattern.det_one_add_smul_cycleBlocks` — the elimination.
* `LGT.LoopPattern.link_of_mem` — the links of the smallest sets that contribute.
* `LGT.LoopPattern.hop_submatrix` — the hopping matrix in coordinates.
* `LGT.LoopPattern.integral_comp_free` — the average over free links.
-/

open Finset Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace LoopPattern

open LoopMinor PlaquetteExpansion RectangleTransfer RectangleAverage RectangleMinor
  RectangleExpansion FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus

/-! ### The restriction to some directed links -/

section Restriction

variable {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The restriction of the average of a minor sum** to the directed links in the range of `f`, if
the other sets do not contribute. -/
theorem integral_mul_hopMinorSum_eq {F : ((ZMod L × ZMod L) × Bool → SU2) → ℂ} (hF : Continuous F)
    (k : ℕ) (f : κ ↪ HopMode L)
    (hf : ∀ T : Finset (HopMode L), T.card = k →
      ∫ g, F g * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2) ≠ 0 → ∀ m ∈ T, m ∈ Set.range f) :
    ∫ g, F g * hopMinorSum g k ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ g, F g * ∑ T ∈ univ.powersetCard k, (((hop g).submatrix f f).submatrix
        (Subtype.val : T → κ) (Subtype.val : T → κ)).det
          ∂Measure.pi (fun _ ↦ haarSU2) := by
  have h1 : ∀ g (T : Finset κ), hopMinor g (T.map f) = (((hop g).submatrix f f).submatrix
      (Subtype.val : T → κ) (Subtype.val : T → κ)).det := by
    intro g T
    rw [hopMinor, ← det_submatrix_equiv_self (T.equivMap f)]
    rfl
  simp only [← h1, mul_sum]
  rw [integral_mul_hopMinorSum hF, integral_finsetSum (μ := Measure.pi fun _ ↦ haarSU2)
    (univ.powersetCard k) (f := fun T g ↦ F g * hopMinor g (T.map f)) fun T _ ↦ (hF.mul
      (continuous_hopMinor _)).integrable_of_hasCompactSupport (.of_compactSpace _)]
  refine Eq.trans ?_ (sum_map (univ.powersetCard k) (mapEmbedding f).toEmbedding
    fun T ↦ ∫ g, F g * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2))
  refine (sum_subset (fun T _ ↦ ?_) fun T hT hT' ↦ ?_).symm
  · simp_all [mem_powersetCard]
    grind [card_map]
  · by_contra h
    refine hT' ?_
    have h2 := hf T (mem_powersetCard.mp hT).2 h
    rw [mem_map]
    refine ⟨T.preimage f f.injective.injOn, ?_, ?_⟩
    · rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [← (mem_powersetCard.mp hT).2, ← card_map f]
      congr 1
      ext m
      simp only [mem_map, mem_preimage]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hm ↦ by
        obtain ⟨a, rfl⟩ := h2 m hm
        exact ⟨a, hm, rfl⟩⟩
    · ext m
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map, mem_preimage]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hm ↦ by
        obtain ⟨a, rfl⟩ := h2 m hm
        exact ⟨a, hm, rfl⟩⟩

end Restriction

/-! ### The links of the smallest sets -/

section Pattern

open LoopOrder

variable {L : ℕ} [NeZero L] {y : ZMod L × ZMod L} {l w : ℕ} {T : Finset (HopMode L)}

/-- The vertical links that are used by the smallest sets: the sides, and the links from the other
two sides to the inside. -/
def InPattern (l w i j : ℕ) : Prop :=
  (i = 1 ∨ i = l + 1) ∧ 1 ≤ j ∧ j ≤ w ∨ 1 < i ∧ i ≤ l ∧ (j = 1 ∨ j = w)

instance (l w i j : ℕ) : Decidable (InPattern l w i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **The links of the smallest sets of directed links that contribute** to the average of the loop:
the links of the loop and the links from it to the inside. -/
theorem link_of_mem (hT : boxAverage y l w T ≠ 0) (hl : 2 ≤ l) (hw : 2 ≤ w) (hlL : l + 1 < L)
    (hwL : w + 1 < L) (hc : T.card = 6 * (l + w) - 8) {m : HopMode L} (hm : m ∈ T) :
    ∃ i j, linkOf m = (pos y i j, true) ∧ InPattern l w i j ∨
      linkOf m = (pos y i j, false) ∧ InPattern w l j i := by
  have hu := isLoopUse hT (by lia) (by lia) hlL hwL
  have h1 := hu.le_sum hw hwL (by lia) hlL
  have h2 := hu.swap.le_sum hl hlL (by lia) hwL
  rw [sum_comm] at h2
  have h3 := card_eq_sum y T
  have ev := fun i j ↦ hu.eq_of_sum_eq hw hwL (by lia) hlL (by lia) (i := i) (j := j)
  have eh := fun i j ↦ hu.swap.eq_of_sum_eq hl hlL (by lia) hwL (by rw [sum_comm]; lia)
    (i := j) (j := i)
  obtain ⟨⟨u, a⟩, hu'⟩ : ∃ e, e = linkOf m := ⟨_, rfl⟩
  have hne : linkUse T (u, a) ≠ 0 :=
    card_ne_zero_of_mem (mem_filter.mpr ⟨hm, hu'.symm⟩)
  obtain ⟨i, hi, j, hj, rfl⟩ := exists_pos y u
  have hbal := fun v ↦ legUse_eq_of_integral hT v false
  have hsub : ∀ i j b, 1 ≤ (if b then j else i) → pos y i j - unitVec b =
      if b then pos y i (j - 1) else pos y (i - 1) j := by
    intro i j b h
    rw [sub_eq_iff_eq_add]
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [pos_add_unitVec, ite_eq_right (by simp), Nat.sub_add_cancel h]
    · simp only [ite_true] at h ⊢
      rw [pos_add_unitVec, ite_eq_left rfl, Nat.sub_add_cancel h]
  refine ⟨i, j, ?_⟩
  cases a
  · refine Or.inr ⟨hu'.symm, ?_⟩
    rcases eh i j hj hi hne with h | ⟨h4, h5, h6⟩
    · exact Or.inl h
    refine Or.inr ⟨h4, h5, ?_⟩
    by_contra h7
    have h8 : ∀ i' < L, i' = 0 ∨ i' = l + 2 → linkUse T (pos y i' j, true) = 0 ∧
        linkUse T (pos y i' (j - 1), true) = 0 := by
      intro i' hi' h
      constructor <;> by_contra h9
      · have := ev i' j hi' hj h9
        lia
      · have := ev i' (j - 1) hi' (by lia) h9
        lia
    have h10 : i = 0 ∨ i = l + 1 := by lia
    rcases h10 with rfl | rfl
    · have h := hbal (pos y 0 j)
      rw [legUse, legUse, Bool.not_false, hsub 0 j true (by simp; lia), ite_eq_left rfl,
        (h8 0 hi (Or.inl rfl)).1, (h8 0 hi (Or.inl rfl)).2] at h
      lia
    · obtain ⟨i', hi', h11, h12⟩ : ∃ i' < L, (i' = 0 ∨ i' = l + 2) ∧
          pos y i' j = pos y (l + 1) j + unitVec false := by
        rw [pos_add_unitVec, ite_eq_right (by simp)]
        rcases Nat.lt_or_ge (l + 2) L with h | h
        · exact ⟨l + 2, h, Or.inr rfl, rfl⟩
        · obtain rfl : L = l + 2 := by lia
          refine ⟨0, by lia, Or.inl rfl, ?_⟩
          have := ZMod.natCast_self (l + 2)
          refine Prod.ext (congrArg (y.1 + ·) (Nat.cast_zero.trans this.symm)) rfl
      have h := hbal (pos y i' j)
      rw [legUse, legUse, Bool.not_false, hsub i' j true (by simp; lia), ite_eq_left rfl,
        (h8 i' hi' h11).1, (h8 i' hi' h11).2, h12, add_sub_cancel_right] at h
      lia
  · refine Or.inl ⟨hu'.symm, ?_⟩
    rcases ev i j hi hj hne with h | ⟨h4, h5, h6⟩
    · exact Or.inl h
    refine Or.inr ⟨h4, h5, ?_⟩
    by_contra h7
    have h8 : ∀ j' < L, j' = 0 ∨ j' = w + 2 → linkUse T (pos y i j', false) = 0 ∧
        linkUse T (pos y (i - 1) j', false) = 0 := by
      intro j' hj' h
      constructor <;> by_contra h9
      · have := eh i j' hj' hi h9
        lia
      · have := eh (i - 1) j' hj' (by lia) h9
        lia
    have h10 : j = 0 ∨ j = w + 1 := by lia
    rcases h10 with rfl | rfl
    · have h := hbal (pos y i 0)
      rw [legUse, legUse, Bool.not_false, hsub i 0 false (by simp; lia), ite_eq_right (by simp),
        (h8 0 hj (Or.inl rfl)).1, (h8 0 hj (Or.inl rfl)).2] at h
      lia
    · obtain ⟨j', hj', h11, h12⟩ : ∃ j' < L, (j' = 0 ∨ j' = w + 2) ∧
          pos y i j' = pos y i (w + 1) + unitVec true := by
        rw [pos_add_unitVec, ite_eq_left rfl]
        rcases Nat.lt_or_ge (w + 2) L with h | h
        · exact ⟨w + 2, h, Or.inr rfl, rfl⟩
        · obtain rfl : L = w + 2 := by lia
          refine ⟨0, by lia, Or.inl rfl, ?_⟩
          have := ZMod.natCast_self (w + 2)
          refine Prod.ext rfl (congrArg (y.2 + ·) (Nat.cast_zero.trans this.symm))
      have h := hbal (pos y i j')
      rw [legUse, legUse, Bool.not_false, hsub i j' false (by simp; lia), ite_eq_right (by simp),
        (h8 j' hj' h11).1, (h8 j' hj' h11).2, h12, add_sub_cancel_right] at h
      lia

end Pattern

/-! ### Directed links in coordinates -/

section Coordinates

variable {L : ℕ}

/-- A directed link in coordinates: the vertex where it starts and its leg there. -/
abbrev Step : Type :=
  (ℕ × ℕ) × TorusLeg

/-- The end of a directed link. -/
def Step.next : Step → ℕ × ℕ
  | ((i, j), (false, true)) => (i + 1, j)
  | ((i, j), (false, false)) => (i - 1, j)
  | ((i, j), (true, true)) => (i, j + 1)
  | ((i, j), (true, false)) => (i, j - 1)

/-- The reversed directed link. -/
def Step.rev (c : Step) : Step :=
  (c.next, c.2.opp)

/-- The coordinates of both ends lie between `1` and `n`. -/
def Step.Within (n : ℕ) (c : Step) : Prop :=
  (1 ≤ c.1.1 ∧ c.1.1 ≤ n ∧ 1 ≤ c.1.2 ∧ c.1.2 ≤ n) ∧
    1 ≤ c.next.1 ∧ c.next.1 ≤ n ∧ 1 ≤ c.next.2 ∧ c.next.2 ≤ n

instance (n : ℕ) (c : Step) : Decidable (c.Within n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The directed link of the torus. -/
def Step.at (y : ZMod L × ZMod L) (c : Step) : (ZMod L × ZMod L) × TorusLeg :=
  (pos y c.1.1 c.1.2, c.2)

/-- The group element along a directed link. -/
def Step.element (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2) (c : Step) : SU2 :=
  legElement g (pos y c.1.1 c.1.2) c.2

/-- The signs of a turn. -/
def turnSign : TorusLeg → TorusLeg → ℤ
  | (false, false), (true, false) => 1
  | (false, false), (true, true) => 1
  | (false, true), (true, true) => 1
  | (false, true), (true, false) => -1
  | (true, false), (false, false) => -1
  | (true, false), (false, true) => 1
  | (true, true), (false, true) => -1
  | (true, true), (false, false) => -1
  | (false, _), (false, _) => 0
  | (true, _), (true, _) => 0

theorem stepWeight_eq (P Q : TorusLeg) :
    stepWeight P Q = Complex.I / √2 * (turnSign P Q : ℂ) := by
  obtain ⟨_ | _, _ | _⟩ := P <;> obtain ⟨_ | _, _ | _⟩ := Q <;>
    simp [stepWeight, cornerSign, turnSign] <;> ring

/-- The sign of the hop from a directed link to another one. -/
def hopSign (c c' : Step) : ℤ :=
  if c.next = c'.1 then turnSign c.2 c'.2 else 0

theorem nbr_pos (y : ZMod L × ZMod L) {n : ℕ} {c : Step} (hc : c.Within n) :
    nbr (pos y c.1.1 c.1.2) c.2 = pos y c.next.1 c.next.2 := by
  obtain ⟨⟨i, j⟩, _ | _, _ | _⟩ := c <;> obtain ⟨⟨h1, -, h2, -⟩, -⟩ := hc <;>
    simp [nbr, unitVec, pos, Step.next, Nat.cast_sub h1, Nat.cast_sub h2, add_assoc, add_sub_assoc]

/-- The group element along the reversed link. -/
theorem element_rev (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2) {n : ℕ} {c : Step}
    (hc : c.Within n) : c.rev.element y g = (c.element y g)⁻¹ := by
  rw [Step.element, Step.rev, ← nbr_pos y hc, Step.element]
  obtain ⟨⟨i, j⟩, a, _ | _⟩ := c <;> simp [legElement, nbr, TorusLeg.opp]

/-- **The hopping matrix in coordinates.** -/
theorem hop_submatrix {κ κ' : Type*} (y : ZMod L × ZMod L) {n : ℕ} (hn : n < L) {f : κ → Step}
    {f' : κ' → Step} (hf : ∀ k, (f k).Within n) (hf' : ∀ k, (f' k).Within n)
    (g : (ZMod L × ZMod L) × Bool → SU2) :
    (hop g).submatrix (fun p : κ × Fin 2 ↦ ((f p.1).at y, p.2))
        (fun p : κ' × Fin 2 ↦ ((f' p.1).at y, p.2)) =
      of fun p q ↦ Complex.I / √2 * (hopSign (f p.1) (f' q.1) : ℂ) *
        doublet ((f p.1).element y g) p.2 q.2 := by
  ext ⟨k, s⟩ ⟨k', s'⟩
  have h1 := (hf k).2
  have h2 := (hf' k').1
  rw [submatrix_apply, hop_apply, of_apply, hopSign, Step.at, Step.at, nbr_pos y (hf k),
    stepWeight_eq]
  by_cases h : (f k).next = (f' k').1
  · rw [h, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h, ite_eq_right, Int.cast_zero, mul_zero, zero_mul]
    rw [pos_inj y (by lia) (by lia) (by lia) (by lia)]
    exact fun h3 ↦ h (Prod.ext_iff.mpr ⟨h3.1.symm, h3.2.symm⟩)

theorem at_injOn (y : ZMod L × ZMod L) {n : ℕ} (hn : n < L) {c c' : Step} (hc : c.Within n)
    (hc' : c'.Within n) (h : c.at y = c'.at y) : c = c' := by
  have h1 := hc.1
  have h2 := hc'.1
  obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h
  obtain ⟨h5, h6⟩ := (pos_inj y (by lia) (by lia) (by lia) (by lia)).mp h3
  exact Prod.ext (Prod.ext h5 h6) h4

/-- The link of a directed link. -/
def Step.link (c : Step) : (ℕ × ℕ) × Bool :=
  (if c.2.2 then c.1 else c.next, c.2.1)

/-- The link of the torus with given coordinates. -/
def linkAt (y : ZMod L × ZMod L) (e : (ℕ × ℕ) × Bool) : (ZMod L × ZMod L) × Bool :=
  (pos y e.1.1 e.1.2, e.2)

theorem linkAt_inj (y : ZMod L × ZMod L) {n : ℕ} (hn : n < L) {e e' : (ℕ × ℕ) × Bool}
    (he : e.1.1 ≤ n ∧ e.1.2 ≤ n) (he' : e'.1.1 ≤ n ∧ e'.1.2 ≤ n) :
    linkAt y e = linkAt y e' ↔ e = e' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h
  obtain ⟨h5, h6⟩ := (pos_inj y (by lia) (by lia) (by lia) (by lia)).mp h3
  exact Prod.ext (Prod.ext h5 h6) h4

/-- The group element along a directed link, by its link. -/
theorem element_eq_link (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2) {n : ℕ}
    {c : Step} (hc : c.Within n) :
    c.element y g = if c.2.2 then g (linkAt y c.link) else (g (linkAt y c.link))⁻¹ := by
  have h := nbr_pos y hc
  obtain ⟨⟨i, j⟩, a, _ | _⟩ := c
  · simp only [Step.element, legElement, Step.link, linkAt, Bool.false_eq_true, ite_false, ← h, nbr]
  · rfl

/-- The group element along a directed link when some links are replaced. -/
theorem element_extend {ι : Type*} (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2)
    (v : ι → SU2) {n : ℕ} (hn : n < L) {c : Step} (hc : c.Within n) {ℓ : ι → (ℕ × ℕ) × Bool}
    (hℓ : ∀ k, (ℓ k).1.1 ≤ n ∧ (ℓ k).1.2 ≤ n) (h : ∀ k, c.link ≠ ℓ k) :
    c.element y (Function.extend (fun k ↦ linkAt y (ℓ k)) v g) = c.element y g := by
  have h1 : c.link.1.1 ≤ n ∧ c.link.1.2 ≤ n := by
    have := hc.1
    have := hc.2
    rw [Step.link]
    split_ifs <;> simp only <;> lia
  rw [element_eq_link y _ hc, element_eq_link y _ hc, Function.extend_apply']
  rintro ⟨k, hk⟩
  exact h k ((linkAt_inj y hn (hℓ k) h1).mp hk).symm

/-- The group element along a directed link that is replaced. -/
theorem element_extend_self {ι : Type*} (y : ZMod L × ZMod L)
    (g : (ZMod L × ZMod L) × Bool → SU2) (v : ι → SU2) {n : ℕ} (hn : n < L) {c : Step}
    (hc : c.Within n) {ℓ : ι → (ℕ × ℕ) × Bool} (hℓ : ∀ k, (ℓ k).1.1 ≤ n ∧ (ℓ k).1.2 ≤ n)
    (hi : ℓ.Injective) {k : ι} (h : c.link = ℓ k) :
    c.element y (Function.extend (fun k ↦ linkAt y (ℓ k)) v g) =
      if c.2.2 then v k else (v k)⁻¹ := by
  have h2 : Function.Injective fun k ↦ linkAt y (ℓ k) := fun a b hab ↦
    hi ((linkAt_inj y hn (hℓ a) (hℓ b)).mp hab)
  rw [element_eq_link y _ hc, h, h2.extend_apply]

/-- A directed link on a link with coordinates. -/
theorem eq_at_of_linkOf (y : ZMod L × ZMod L) {m : HopMode L} {i j : ℕ} {a : Bool}
    (h : linkOf m = (pos y i j, a)) : m.1 = Step.at y ((i, j), (a, true)) ∨
      m.1 = Step.at y (Step.rev ((i, j), (a, true))) := by
  obtain ⟨⟨x, b, _ | _⟩, s⟩ := m
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only [linkOf, Bool.false_eq_true, ite_false] at h1 h2
    subst h2
    rw [sub_eq_iff_eq_add, pos_add_unitVec] at h1
    refine Or.inr ?_
    subst h1
    cases b <;> rfl
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only [linkOf, ite_true] at h1 h2
    subst h1 h2
    exact Or.inl rfl

end Coordinates

/-! ### The elimination -/

section Elimination

variable {ρ α β μ ν : Type*} [Fintype ρ] [Fintype α] [Fintype β] [Fintype μ] [Fintype ν]
  [DecidableEq ρ] [DecidableEq α] [DecidableEq β] [DecidableEq μ] [DecidableEq ν]

/-- The hops `ρ → α → β → ν → ρ` and `ρ → μ → ν`. -/
def cycleBlocks (A : Matrix ρ α ℂ) (B : Matrix α β ℂ) (C : Matrix β ν ℂ) (D : Matrix ν ρ ℂ)
    (M : Matrix ρ μ ℂ) (N : Matrix μ ν ℂ) :
    Matrix ((((ρ ⊕ α) ⊕ β) ⊕ μ) ⊕ ν) ((((ρ ⊕ α) ⊕ β) ⊕ μ) ⊕ ν) ℂ :=
  fromBlocks (fromBlocks (fromBlocks (fromBlocks 0 A 0 0) (fromRows 0 B) 0 0)
    (fromRows (fromRows M 0) 0) 0 0) (fromRows (fromRows 0 C) N)
      (fromCols (fromCols (fromCols D 0) 0) 0) 0

theorem det_one_add_smul_cycleBlocks (A : Matrix ρ α ℂ) (B : Matrix α β ℂ) (C : Matrix β ν ℂ)
    (D : Matrix ν ρ ℂ) (M : Matrix ρ μ ℂ) (N : Matrix μ ν ℂ) (z : ℂ) :
    (1 + z • cycleBlocks A B C D M N).det =
      (1 - z ^ 4 • (A * B * C * D) + z ^ 3 • (M * N * D)).det := by
  have h1 : 1 + z • cycleBlocks A B C D M N = fromBlocks
      (1 + z • fromBlocks (fromBlocks (fromBlocks 0 A 0 0) (fromRows 0 B) 0 0)
        (fromRows (fromRows M 0) 0) 0 0) (z • fromRows (fromRows 0 C) N)
      (z • fromCols (fromCols (fromCols D 0) 0) 0) 1 := by
    rw [cycleBlocks, fromBlocks_smul, ← fromBlocks_one, fromBlocks_add]
    simp
  have h2 : 1 + z • fromBlocks (fromBlocks (fromBlocks 0 A 0 0) (fromRows 0 B) 0 0)
        (fromRows (fromRows M 0) 0) 0 0 -
      (z • fromRows (fromRows 0 C) N) * (z • fromCols (fromCols (fromCols D 0) 0) 0) =
      fromBlocks (1 + z • fromBlocks (fromBlocks 0 A 0 0) (fromRows 0 B) 0 0 -
        z ^ 2 • fromRows 0 C * fromCols (fromCols D 0) 0) (z • fromRows (fromRows M 0) 0)
          (-z ^ 2 • (N * fromCols (fromCols D 0) 0)) 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromRows_mul_fromCols]
    ext (_ | _) (_ | _) <;> simp [Matrix.one_apply, sq]
  rw [h1, det_fromBlocks_one₂₂, h2, det_fromBlocks_one₂₂]
  have h3 : 1 + z • fromBlocks (fromBlocks 0 A 0 0) (fromRows 0 B) 0 0 -
        z ^ 2 • fromRows 0 C * fromCols (fromCols D 0) 0 - (z • fromRows (fromRows M 0) 0) *
          (-z ^ 2 • (N * fromCols (fromCols D 0) 0)) =
      fromBlocks (fromBlocks (1 + z ^ 3 • (M * N * D)) (z • A) 0 1) (z • fromRows 0 B)
        (-z ^ 2 • (C * fromCols D 0)) 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromRows_mul_fromCols]
    ext ((_ | _) | _) ((_ | _) | _) <;>
      simp [Matrix.one_apply, Matrix.fromRows_mul, Matrix.mul_fromCols, pow_succ, Matrix.mul_assoc]
  rw [h3, det_fromBlocks_one₂₂]
  have h4 : fromBlocks (1 + z ^ 3 • (M * N * D)) (z • A) 0 1 -
      (z • fromRows 0 B) * (-z ^ 2 • (C * fromCols D 0)) =
      fromBlocks (1 + z ^ 3 • (M * N * D)) (z • A) (z ^ 3 • (B * C * D)) 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext (_ | _) (_ | _) <;>
      simp [Matrix.one_apply, Matrix.fromRows_mul, Matrix.mul_fromCols, pow_succ, Matrix.mul_assoc]
  rw [h4, det_fromBlocks_one₂₂]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', Matrix.mul_assoc A B C,
    Matrix.mul_assoc A]
  abel

end Elimination

/-! ### The average over free links -/

section Free

variable {E ι : Type*} [Fintype E] [Fintype ι]

/-- Two independent choices for the links `ℓ` and for the others. -/
theorem measurePreserving_extend {ℓ : ι → E} (hℓ : ℓ.Injective) :
    MeasurePreserving (fun p : (ι → SU2) × (E → SU2) ↦ Function.extend ℓ p.1 p.2)
      ((Measure.pi fun _ ↦ haarSU2).prod (Measure.pi fun _ ↦ haarSU2))
      (Measure.pi fun _ ↦ haarSU2) := by
  classical
  have hm : Measurable fun p : (ι → SU2) × (E → SU2) ↦ Function.extend ℓ p.1 p.2 := by
    refine Measurable.of_eval fun e ↦ ?_
    by_cases h : ∃ i, ℓ i = e
    · obtain ⟨i, rfl⟩ := h
      simp only [hℓ.extend_apply]
      fun_prop
    · simp only [Function.extend_apply' _ _ _ h]
      fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have h1 : (fun p : (ι → SU2) × (E → SU2) ↦ Function.extend ℓ p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i ↦ s (ℓ i)) ×ˢ
        Set.univ.pi fun e ↦ if e ∈ Set.range ℓ then Set.univ else s e := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · refine fun h ↦ ⟨fun i ↦ by simpa [hℓ.extend_apply] using h (ℓ i), fun e ↦ ?_⟩
      split_ifs with he
      · trivial
      · simpa [Function.extend_apply' _ _ _ he] using h e
    · rintro ⟨h2, h3⟩ e
      by_cases he : ∃ i, ℓ i = e
      · obtain ⟨i, rfl⟩ := he
        simpa [hℓ.extend_apply] using h2 i
      · have h4 := h3 e
        rw [ite_eq_right (show e ∉ Set.range ℓ from he)] at h4
        rwa [Function.extend_apply' _ _ _ he]
  rw [h1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← prod_mul_prod_compl (univ.map ⟨ℓ, hℓ⟩) fun e ↦ haarSU2 (s e), prod_map]
  congr 1
  rw [← prod_mul_prod_compl (univ.map ⟨ℓ, hℓ⟩), prod_eq_one, one_mul]
  · refine prod_congr rfl fun e he ↦ ?_
    rw [ite_eq_right (by simpa using he)]
  · intro e he
    rw [ite_eq_left (by simpa using he), measure_univ]

/-- **The average of a function of loops with a free link each**: the loop `i` contains the link
`ℓ i` once, in the direction `σ i`, and no other of these links. -/
theorem integral_comp_free {ℓ : ι → E} (hℓ : ℓ.Injective) {D : (E → SU2) → ι → SU2}
    (hD : Continuous D) (A B : (E → SU2) → ι → SU2) (σ : ι → Bool)
    (h : ∀ (g : E → SU2) (v : ι → SU2) i, D (Function.extend ℓ v g) i =
      A g i * (if σ i then v i else (v i)⁻¹) * B g i)
    {Φ : (ι → SU2) → ℂ} (hΦ : Continuous Φ) :
    ∫ g, Φ (D g) ∂Measure.pi (fun _ ↦ haarSU2) = ∫ v, Φ v ∂Measure.pi (fun _ ↦ haarSU2) := by
  have hp := measurePreserving_extend (E := E) hℓ
  have hi : Integrable (fun g ↦ Φ (D g)) (Measure.pi fun _ : E ↦ haarSU2) :=
    (hΦ.comp hD).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 := integral_map (μ := (Measure.pi fun _ : ι ↦ haarSU2).prod
    (Measure.pi fun _ : E ↦ haarSU2)) hp.measurable.aemeasurable (f := fun g ↦ Φ (D g)) (by
      rw [hp.map_eq]
      exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at h1
  refine h1.trans ?_
  refine (integral_prod_symm _ (hp.integrable_comp_of_integrable hi)).trans ?_
  have h2 : ∀ g : E → SU2, ∫ v, Φ (D (Function.extend ℓ v g)) ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ v, Φ v ∂Measure.pi (fun _ ↦ haarSU2) := by
    intro g
    have h5 : ∀ b : Bool, MeasurePreserving (fun x : SU2 ↦ if b then x else x⁻¹)
        haarSU2 haarSU2 := by
      rintro (_ | _)
      · exact Measure.measurePreserving_inv haarSU2
      · exact MeasurePreserving.id _
    have h3 : ∀ i, MeasurePreserving (fun x : SU2 ↦ A g i * (if σ i then x else x⁻¹) * B g i)
        haarSU2 haarSU2 := fun i ↦
      ((measurePreserving_mul_right haarSU2 (B g i)).comp
        (measurePreserving_mul_left haarSU2 (A g i))).comp (h5 (σ i))
    have h4 := measurePreserving_pi (fun _ : ι ↦ haarSU2) (fun _ ↦ haarSU2) h3
    conv_rhs => rw [← h4.map_eq]
    rw [integral_map h4.measurable.aemeasurable hΦ.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun v ↦ congrArg Φ (funext fun i ↦ h g v i))
  refine (integral_congr_ae (.of_forall h2)).trans ?_
  simp only [integral_const, probReal_univ, one_smul]

end Free

end LoopPattern

end LGT

end
