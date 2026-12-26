/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PatternEnergy
import LGTLean.Reduction.VacuumPair

/-!
# The two patterns of staggered quarks with a small mass

A staggered mass `m` of the quarks gives the energies `m n_v` at the vertices of one colour of a
bipartite lattice and `m (N - n_v)` at those of the other one, up to a constant. With the energies
`Σ_e (a_e E_e² + J w_e)` of the massless quarks at strong coupling
(`LGT.YangMills.MatterSites.patternEnergy`) this distinguishes the two patterns: one of them has the
energy zero, and the other one the energy `m N` at every vertex.

`LGT.YangMills.MatterSites.IsPatternEnergy.isVacuumPair`: **these energies have a vacuum and a false
vacuum in the sense of `LGT.PatternGap.IsVacuumPair`**, for every mass `m > 0`, on the supports
`LGT.YangMills.MatterSites.linkSupports`. A support `X` is small if `4 m N |X| ≤ J / N`.

No Gauss law and no charge conjugation is used here.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {V E κ n : Type*} [Fintype n] [DecidableEq V] [DecidableEq E]

/-! ### The energies -/

/-- The distance of the number of the fermions at `v` from its value in the pattern `c`. -/
def defect (c : V → Bool) (v : V) (x : E ⊕ V → κ × Finset n) : ℝ :=
  if c v then Fintype.card n - (x (.inr v)).2.card else (x (.inr v)).2.card

/-- **The energies with a mass**: those of the walls, and `m` times the defect at every vertex. -/
def massEnergy (Λ : Lattice V E) (o : κ) (u : Bool → E → κ → ℝ) (J Ji m : ℝ) (c : V → Bool) :
    (E × Bool ⊕ (E ⊕ V)) ⊕ V → (E ⊕ V → κ × Finset n) → ℝ :=
  Sum.elim (patternEnergy Λ o u J Ji) fun v x ↦ m * defect c v x

/-- The sites on which the energies depend. -/
def massSupport (Λ : Lattice V E) : (E × Bool ⊕ (E ⊕ V)) ⊕ V → Finset (E ⊕ V) :=
  Sum.elim (patternSupport Λ) fun v ↦ {.inr v}

variable {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je m : ℝ} {c : V → Bool}
  {X : Finset (E ⊕ V)}

omit [DecidableEq V] [DecidableEq E] in
theorem defect_nonneg (v : V) (x : E ⊕ V → κ × Finset n) : 0 ≤ defect c v x := by
  rw [defect]
  split_ifs
  · exact sub_nonneg.2 (by exact_mod_cast Finset.card_le_univ _)
  · positivity

omit [DecidableEq V] [DecidableEq E] in
theorem defect_le (v : V) (x : E ⊕ V → κ × Finset n) : defect c v x ≤ Fintype.card n := by
  rw [defect]
  split_ifs
  · exact sub_le_self _ (by positivity)
  · exact_mod_cast Finset.card_le_univ _

omit [DecidableEq V] [DecidableEq E] in
theorem defect_pattern (v : V) : defect c v (pattern (E := E) (n := n) o c) = 0 := by
  rw [defect]
  change (if c v then _ - ((fill n (c v)).card : ℝ) else ((fill n (c v)).card : ℝ)) = 0
  rw [card_fill]
  cases c v <;> simp

omit [DecidableEq V] [DecidableEq E] in
theorem defect_pattern_not (v : V) :
    defect c v (pattern (E := E) (n := n) o fun v ↦ !c v) = Fintype.card n := by
  rw [defect]
  change (if c v then _ - ((fill n !c v).card : ℝ) else ((fill n !c v).card : ℝ)) = _
  rw [card_fill]
  cases c v <;> simp

theorem massSupport_nonempty (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) : (massSupport Λ b).Nonempty := by
  rcases b with b | v
  exacts [patternSupport_nonempty b, Finset.singleton_nonempty _]

theorem massEnergy_congr (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) {x y : E ⊕ V → κ × Finset n}
    (h : ∀ s ∈ massSupport Λ b, x s = y s) :
    massEnergy Λ o u J Ji m c b x = massEnergy Λ o u J Ji m c b y := by
  rcases b with b | v
  · exact patternEnergy_congr b h
  · change m * defect c v x = m * defect c v y
    rw [defect, defect, h (.inr v) (Finset.mem_singleton_self _)]

theorem massLabel_congr {x y : E ⊕ V → κ × Finset n} (h : ∀ s ∈ X, x s = y s) :
    energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x =
      energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X y := by
  funext b
  rw [energyLabel, energyLabel]
  split_ifs with hb
  exacts [massEnergy_congr b fun s hs ↦ h s (hb hs), rfl]

/-- The value of the label at a vertex. -/
theorem massLabel_inr (v : V) (x : E ⊕ V → κ × Finset n) :
    energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x (.inr v) =
      if .inr v ∈ X then m * defect c v x else 0 := by
  rw [energyLabel]
  exact if_congr Finset.singleton_subset_iff rfl rfl

/-- The vertices of a support. -/
def supportVertices [Fintype V] (X : Finset (E ⊕ V)) : Finset V :=
  Finset.univ.filter fun v ↦ .inr v ∈ X

/-- **A support has at most `d + 1` sites for each of its vertices**, if every vertex has at most
`d` links. -/
theorem card_le_mul_card_supportVertices [Fintype V] [Fintype E] {d : ℕ}
    (hd : ∀ v : V, (Finset.univ.filter fun e ↦ (.inr v : E ⊕ V) ∈ hopSites Λ e).card ≤ d)
    (hX : X ∈ linkSupports Λ) : X.card ≤ (d + 1) * (supportVertices X).card := by
  classical
  obtain ⟨F, -, rfl⟩ := hX
  set X := F.biUnion (hopSites Λ) with hX
  have h1 : F ⊆ (supportVertices X).biUnion fun v ↦
      Finset.univ.filter fun e ↦ (.inr v : E ⊕ V) ∈ hopSites Λ e := fun e he ↦ by
    have h2 : (.inr (Λ.src e) : E ⊕ V) ∈ hopSites Λ e := inr_mem_hopSites.2 (.inl rfl)
    exact Finset.mem_biUnion.2 ⟨Λ.src e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨e, he, h2⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
  have h2 : F.card ≤ (supportVertices X).card * d :=
    (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ hd v)
  have h3 : X ⊆ F.map Function.Embedding.inl ∪
      (supportVertices X).map Function.Embedding.inr := fun s hs ↦ by
    rcases s with e | v
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (inl_mem_biUnion.1 hs))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ v, hs⟩))
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.card_map] at h4
  linarith

theorem supportVertices_nonempty [Fintype V] (hX : X ∈ linkSupports Λ) :
    (supportVertices X).Nonempty := by
  obtain ⟨F, ⟨⟨e, he⟩, -⟩, rfl⟩ := hX
  exact ⟨Λ.src e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.mem_biUnion.2 ⟨e, he, inr_mem_hopSites.2 (.inl rfl)⟩⟩⟩

theorem card_supportVertices_le [Fintype V] (X : Finset (E ⊕ V)) :
    (supportVertices X).card ≤ X.card := by
  rw [← Finset.card_map (Function.Embedding.inr : V ↪ E ⊕ V)]
  refine Finset.card_le_card fun s hs ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hs
  exact (Finset.mem_filter.1 hv).2

/-! ### The low configurations -/

/-- The small supports. -/
def IsSmallSupport (n : Type*) [Fintype n] (J m : ℝ) (X : Finset (E ⊕ V)) : Prop :=
  4 * (m * Fintype.card n * X.card) ≤ J / Fintype.card n

variable (Λ o u J Ji m c) in
/-- The labels of the vacuum and, inside a small support, of the false vacuum; all labels for the
sets that are not supports. -/
def massLow (n : Type*) [Fintype n] (X : Finset (E ⊕ V)) :
    Set ((E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) :=
  {l | X ∈ linkSupports Λ →
    l = energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X (pattern o c) ∨
      IsSmallSupport n J m X ∧
        l = energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X
          (pattern o fun v ↦ !c v)}

variable [Fintype V] [Fintype E]

omit [DecidableEq V] [DecidableEq E] in
theorem labelEnergy_sum (l : (E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) :
    labelEnergy l = labelEnergy (l ∘ .inl) + ∑ v, |l (.inr v)| :=
  Fintype.sum_sum_type _

/-- The energy of the mass of a configuration inside `X`. -/
theorem sum_massLabel_inr (hm : 0 ≤ m) (x : E ⊕ V → κ × Finset n) :
    ∑ v, |energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x (.inr v)| =
      ∑ v ∈ supportVertices X, m * defect c v x := by
  rw [supportVertices, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [massLabel_inr]
  split_ifs
  · exact abs_of_nonneg (mul_nonneg hm (defect_nonneg v x))
  · exact abs_zero

theorem sum_massLabel_inr_le (hm : 0 ≤ m) (x : E ⊕ V → κ × Finset n) :
    ∑ v, |energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x (.inr v)| ≤
      m * Fintype.card n * X.card := by
  rw [sum_massLabel_inr hm]
  refine (Finset.sum_le_card_nsmul _ _ (m * Fintype.card n) fun v _ ↦
    mul_le_mul_of_nonneg_left (defect_le v x) hm).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_supportVertices_le X) (by positivity)

variable [Nonempty n] (hE : IsPatternEnergy n o u J Ji Je)

include hE

/-- The energy of the vacuum. -/
theorem IsPatternEnergy.massLabel_pattern (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e)) :
    energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X (pattern o c) = 0 := by
  funext b
  rw [energyLabel]
  split_ifs
  swap
  · rfl
  rcases b with b | v
  · exact hE.pattern_eq_zero hc b
  · change m * defect c v _ = 0
    rw [defect_pattern, mul_zero]

/-- The energies of the walls vanish on the false vacuum. -/
theorem IsPatternEnergy.massLabel_pattern_not_inl (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (b : E × Bool ⊕ (E ⊕ V)) : massEnergy (n := n) Λ o u J Ji m c (.inl b)
      (pattern o fun v ↦ !c v) = 0 :=
  hE.pattern_eq_zero (fun e ↦ by rw [hc]) b

/-- The energy of the false vacuum inside `X` is `m N` for every vertex. -/
theorem IsPatternEnergy.labelEnergy_pattern_not (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hm : 0 ≤ m) : labelEnergy (energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X
      (pattern o fun v ↦ !c v)) = m * Fintype.card n * (supportVertices X).card := by
  rw [labelEnergy_sum, sum_massLabel_inr hm, labelEnergy, Finset.sum_eq_zero fun b _ ↦ ?_, zero_add]
  · simp only [defect_pattern_not, Finset.sum_const, nsmul_eq_mul]
    ring
  · change |energyLabel _ _ _ _ (Sum.inl b)| = 0
    rw [energyLabel]
    split_ifs
    · rw [hE.massLabel_pattern_not_inl hc, abs_zero]
    · exact abs_zero

/-- The excess from the false vacuum is the energy of the walls. -/
theorem IsPatternEnergy.excess_pattern_not (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e)) (hm : 0 < m)
    (l : (E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) :
    excess (massEnergy (n := n) Λ o u J Ji m c) (pattern o fun v ↦ !c v) l =
      labelEnergy (l ∘ .inl) := by
  rw [excess, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset V)), add_zero]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [excessAt, ite_eq_left (hE.massLabel_pattern_not_inl hc b)]; rfl
  · intro v _
    rw [excessAt, ite_eq_right]
    change m * defect c v _ ≠ 0
    rw [defect_pattern_not]
    have h1 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    positivity

/-- **A configuration that is not low has a wall inside `X`**, or it is the false vacuum there and
`X` is not small. -/
theorem IsPatternEnergy.walls_or (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    {x : E ⊕ V → κ × Finset n}
    (hx : energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X x ∉
      massLow Λ o u J Ji m c n X) :
    X ∈ linkSupports Λ ∧ (J / Fintype.card n ≤ labelEnergy
        (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x ∘ Sum.inl) ∨
      ¬IsSmallSupport n J m X ∧ energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x =
        energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X
          (pattern o fun v ↦ !c v)) := by
  rw [massLow, Set.mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨hX, hx⟩ := hx
  push Not at hx
  refine ⟨hX, ?_⟩
  by_cases h0 : ∀ b, patternSupport Λ b ⊆ X → patternEnergy Λ o u J Ji b x = 0
  · rcases hE.eq_or_eq_pattern hc hX h0 with h1 | h1
    · exact absurd (massLabel_congr h1) hx.1
    · exact .inr ⟨fun hs ↦ hx.2 hs (massLabel_congr h1), massLabel_congr h1⟩
  · push Not at h0
    obtain ⟨b, hb, hbx⟩ := h0
    left
    have h1 := (hE.eq_zero_or_le (Λ := Λ) b x).resolve_left hbx
    refine h1.trans ?_
    have h2 : (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x ∘ Sum.inl) b =
        patternEnergy Λ o u J Ji b x := ite_eq_left hb
    refine le_trans (le_trans (le_abs_self _) (le_of_eq (by rw [h2])))
      (Finset.single_le_sum (f := fun b ↦
        |(energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x ∘ Sum.inl) b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b))

/-- **The patterns of quarks with a mass are a vacuum and a false vacuum**: `J / N` is the energy of
a wall, `m N` the energy of the false vacuum at a vertex, and `θ = 1 / (4 (d + 1))`, if every vertex
has at most `d` links. -/
theorem IsPatternEnergy.isVacuumPair (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e)) (hm : 0 < m) {d : ℕ}
    (hd : ∀ v : V, (Finset.univ.filter fun e ↦ (.inr v : E ⊕ V) ∈ hopSites Λ e).card ≤ d) :
    IsVacuumPair (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) (J / Fintype.card n)
      (1 / (4 * (d + 1))) (m * Fintype.card n) (pattern o c) (pattern o fun v ↦ !c v)
      (linkSupports Λ) (IsSmallSupport n J m) (massLow Λ o u J Ji m c n) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hJ := hE.div_pos
  have hmN : 0 < m * Fintype.card n := mul_pos hm hN
  have hθ1 : (1 / (4 * (d + 1)) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hcard : ∀ X ∈ linkSupports Λ, (X.card : ℝ) ≤ (d + 1) * (supportVertices X).card :=
    fun X hX ↦ by exact_mod_cast card_le_mul_card_supportVertices hd hX
  have hθmass : ∀ X ∈ linkSupports Λ, 4 * (1 / (4 * (d + 1)) * (m * Fintype.card n * X.card)) ≤
      m * Fintype.card n * (supportVertices X).card := fun X hX ↦ by
    calc _ = m * Fintype.card n * (X.card / (d + 1)) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hmN.le
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact hcard X hX
  refine
    { nonneg := fun b x ↦ ?_
      zero := fun b ↦ ?_
      small_mono := fun X Z hXZ hZ ↦ ?_
      mem_iff := fun X hX l ↦ ⟨fun h ↦ h hX, fun h _ ↦ h⟩
      mem_of_notMem := fun X hX l h ↦ absurd h hX
      ne := fun X hX _ h ↦ ?_
      gap := fun X x hx ↦ ?_
      gap_small := fun X x hS hx ↦ ?_
      change_small := fun X x hS hx ↦ ?_
      cap_small := fun X x hS ↦ ?_
      mass := fun X hX ↦ ?_
      mass_small := fun X hS ↦ ?_ }
  · rcases b with b | v
    exacts [hE.nonneg b x, mul_nonneg hm.le (defect_nonneg v x)]
  · rcases b with b | v
    · exact hE.pattern_eq_zero hc b
    · change m * defect c v _ = 0
      rw [defect_pattern, mul_zero]
  · refine le_trans ?_ hZ
    have h1 : (X.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hXZ
    have h2 := mul_le_mul_of_nonneg_left h1 hmN.le
    linarith
  · obtain ⟨v, hv⟩ := supportVertices_nonempty hX
    have h1 := congrFun h (.inr v)
    rw [massLabel_inr, massLabel_inr, ite_eq_left (Finset.mem_filter.1 hv).2,
      ite_eq_left (Finset.mem_filter.1 hv).2, defect_pattern, defect_pattern_not, mul_zero] at h1
    exact hmN.ne h1
  · obtain ⟨hX, h1 | ⟨h1, h2⟩⟩ := hE.walls_or hc hx
    · refine (mul_le_of_le_one_left hJ.le hθ1).trans (h1.trans ?_)
      rw [labelEnergy_sum]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    · rw [h2, hE.labelEnergy_pattern_not hc hm.le]
      refine le_trans ?_ (hθmass X hX)
      rw [IsSmallSupport, not_le] at h1
      calc _ ≤ 1 / (4 * (d + 1)) * (4 * (m * Fintype.card n * X.card)) :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ = _ := by ring
  · rw [hE.excess_pattern_not hc hm]
    exact (hE.walls_or hc hx).2.resolve_right fun h ↦ h.1 hS
  · have h1 := (hE.walls_or hc hx).2.resolve_right fun h ↦ h.1 hS
    rw [hE.excess_pattern_not hc hm, hE.labelEnergy_pattern_not hc hm.le, labelEnergy_sum]
    have h2 : 0 ≤ ∑ v, |energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x (.inr v)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h3 : m * Fintype.card n * (supportVertices X).card ≤ m * Fintype.card n * X.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast card_supportVertices_le X) hmN.le
    have h4 : 4 * (m * Fintype.card n * X.card) ≤ J / Fintype.card n := hS
    have h5 : 0 ≤ m * Fintype.card n * X.card := by positivity
    linarith
  · rw [hE.excess_pattern_not hc hm, labelEnergy_sum]
    have h1 := sum_massLabel_inr_le (Λ := Λ) (o := o) (u := u) (J := J) (Ji := Ji) (c := c)
      (X := X) hm.le x
    have h4 : 4 * (m * Fintype.card n * X.card) ≤ J / Fintype.card n := hS
    have h5 : 0 ≤ m * Fintype.card n * X.card := by positivity
    linarith
  · rw [hE.labelEnergy_pattern_not hc hm.le]
    have h1 := hθmass X hX
    have h2 : 0 ≤ 1 / (4 * (d + 1)) * (m * Fintype.card n * X.card) := by positivity
    linarith
  · have h4 : 4 * (m * Fintype.card n * X.card) ≤ J / Fintype.card n := hS
    have h5 : 0 ≤ m * Fintype.card n * X.card := by positivity
    linarith

end MatterSites

end YangMills

end LGT

end
