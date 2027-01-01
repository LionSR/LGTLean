/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PatternMass
import LGTLean.Reduction.VacuumExchangeSpace

/-!
# The local operators above the two patterns of quarks with a mass

The energies of the walls and of a staggered mass have a vacuum and a false vacuum
(`LGT.YangMills.MatterSites.IsPatternEnergy.isVacuumPair`). This file gives the spaces of local
operators for the theorem on the gap above them (`LGT.PatternGap.exists_vacuum_transform`). They
are the even operators on the supports that commute with a set `𝒲` of symmetries which preserve the
numbers of the fermions, such as the gauge transformations, and that a charge conjugation maps to
such operators (`LGT.YangMills.MatterSites.massSpace`). The operators need not commute with the
charge conjugation, since the mass does not.

* `LGT.YangMills.MatterSites.IsPatternEnergy.isVacuumSpace`: these operators are constants on each
  of the two patterns, and on small supports that do not contain all vertices they do not connect
  them.
* `LGT.YangMills.MatterSites.IsPatternEnergy.excess_le`: the energy of a configuration that such an
  operator reaches from the false vacuum inside a small support is larger than that of the false
  vacuum by at least half of the whole change of the energies.
* `LGT.YangMills.MatterSites.IsConjugationOp.isExchange`: the charge conjugation exchanges the two
  patterns, preserves the energies of the walls and changes the energy of the mass inside `X` by at
  most `m N |X|`.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {V E κ n : Type*} [Fintype n] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je m : ℝ} {c : V → Bool}
  {g : ℝ} {Sm : Finset (E ⊕ V) → Prop} {X : Finset (E ⊕ V)}
  {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
  {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}

/-! ### The symmetries -/

/-- **A symmetry of the energies that preserves the numbers of the fermions.** -/
structure IsNumberSymmetry (o : κ) (u : Bool → E → κ → ℝ)
    (U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) : Prop
    extends IsEnergySymmetry o u U where
  /-- The numbers of fermions do not change. -/
  card_eq : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ v, (x (.inr v)).2.card = (y (.inr v)).2.card

/-- Such a symmetry preserves the energies with the mass. -/
theorem IsNumberSymmetry.massEnergy_eq
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hU : IsNumberSymmetry o u U) (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) {x y : E ⊕ V → κ × Finset n}
    (hxy : U (ketL2 y) x ≠ 0) : massEnergy Λ o u J Ji m c b x = massEnergy Λ o u J Ji m c b y := by
  rcases b with b | v
  · exact hU.patternEnergy_eq b hxy
  · change m * defect c v x = m * defect c v y
    rw [defect, defect, hU.card_eq x y hxy]

/-- **The spaces.** They depend on the energies only through the condition that an operator does not
change those outside its support. -/
def massSpace (Λ : Lattice V E) (o : κ) (u : Bool → E → κ → ℝ) (J Ji : ℝ) (q : V → Finset n → ℂ)
    (r : V ↪ ℕ) (𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :
    Finset (E ⊕ V) →
      Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  letI := rankOrder r
  exchangeSpace (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
    (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) 𝒲) C

variable {q : V → Finset n → ℂ} {r : V ↪ ℕ}

/-- An operator of the space of `X` is an even operator on `X`. -/
theorem exists_region_of_mem_massSpace (hX : X ∈ linkSupports Λ)
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ massSpace Λ o u J Ji q r 𝒲 C X) :
    letI := rankOrder r
    A ∈ fermionRegion (vertexParity (E := E) (κ := κ) q ∅) vertexRel X ∧
      IsAdmissible (patternEnergy Λ o u J Ji) (patternSupport Λ) X A := by
  let _ := rankOrder r
  exact ⟨((mem_symmetricSpace hX).1 hA.1).1, ((mem_symmetricSpace hX).1 hA.1).2.1⟩

/-- An operator of the space of `X` does not change the sites outside `X`. -/
theorem eq_of_mem_massSpace
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : letI := rankOrder r
      A ∈ fermionRegion (vertexParity (E := E) (κ := κ) q ∅) vertexRel X)
    {x y : E ⊕ V → κ × Finset n} (hxy : A (ketL2 y) x ≠ 0) {s : E ⊕ V} (hs : s ∉ X) :
    x s = y s := by
  let _ := rankOrder r
  by_contra h0
  exact hxy (apply_eq_zero_of_mem_fermionRegion hA ⟨s, hs, h0⟩)

/-- An operator on `X` that does not change the energies of the walls outside `X` does not change
the energies with the mass there. -/
theorem isAdmissible_massEnergy
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : letI := rankOrder r
      A ∈ fermionRegion (vertexParity (E := E) (κ := κ) q ∅) vertexRel X)
    (hA' : IsAdmissible (patternEnergy Λ o u J Ji) (patternSupport Λ) X A) :
    IsAdmissible (massEnergy Λ o u J Ji m c) (massSupport Λ) X A := by
  rintro (b | v) hb x y hxy
  · exact hA' b hb x y hxy
  · have h1 : x (.inr v) = y (.inr v) :=
      eq_of_mem_massSpace hA hxy fun h2 ↦ hb (Finset.singleton_subset_iff.2 h2)
    change m * defect c v x = m * defect c v y
    rw [defect, defect, h1]

/-- **The spaces are local for the energies with the mass.** -/
theorem isLocalSpace_massSpace (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U)
    (hC : star C * C = 1) :
    IsLocalSpace (massEnergy Λ o u J Ji m c) (massSupport Λ) (massSpace Λ o u J Ji q r 𝒲 C) := by
  let _ := rankOrder r
  have h0 : IsLocalSpace (massEnergy Λ o u J Ji m c) (massSupport Λ)
      (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) 𝒲) := by
    refine isLocalSpace_symmetricSpace (isOddOrder_vertexParity q ∅)
      (fun _ hX _ hY ↦ union_mem_linkSupports hX hY) (fun U hU ↦ (h𝒲 U hU).mem_unitary)
      fun X hX A hA ↦ ?_
    exact isAdmissible_massEnergy ((mem_symmetricSpace hX).1 hA).1
      ((mem_symmetricSpace hX).1 hA).2.1
  exact isLocalSpace_exchangeSpace h0 hC

/-- **The spaces are local for the electric energies.** -/
theorem isLocalSpace_massSpace_electric (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U)
    (hC : star C * C = 1) (Ji' : ℝ) :
    IsLocalSpace (patternEnergy Λ o u 0 Ji') (patternSupport Λ)
      (massSpace Λ o u J Ji q r 𝒲 C) :=
  isLocalSpace_exchangeSpace (isPatternSpace_electric (fun U hU ↦ (h𝒲 U hU).toIsEnergySymmetry)
    Ji' q r).toIsLocalSpace hC

/-! ### The charge conjugation -/

/-- The change of the energies by the charge conjugation: `t` becomes `m N - t` at the vertices of
`X`, and the other energies do not change. -/
def massFlip (n : Type*) [Fintype n] (m : ℝ) (X : Finset (E ⊕ V))
    (l : (E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) : (E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ :=
  Sum.elim (fun b ↦ l (.inl b)) fun v ↦
    if .inr v ∈ X then m * Fintype.card n - l (.inr v) else l (.inr v)

omit [Fintype V] [Fintype E] in
theorem massFlip_inr (l : (E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) (v : V) : massFlip n m X l (.inr v) =
    if .inr v ∈ X then m * Fintype.card n - l (.inr v) else l (.inr v) := rfl

theorem involutive_massFlip (X : Finset (E ⊕ V)) : Function.Involutive (massFlip n m X) := by
  intro l
  funext b
  rcases b with b | v
  · rfl
  · rw [massFlip_inr, massFlip_inr]
    split_ifs
    · rw [sub_sub_cancel]
    · rfl

omit [Fintype V] [Fintype E] in
theorem defect_add_defect (hC : IsConjugationOp o u C) {x y : E ⊕ V → κ × Finset n}
    (hxy : C (ketL2 y) x ≠ 0) (v : V) : defect c v x = Fintype.card n - defect c v y := by
  have h1 : ((x (.inr v)).2.card : ℝ) + (y (.inr v)).2.card = Fintype.card n := by
    exact_mod_cast hC.card_add x y hxy v
  rw [defect, defect]
  split_ifs <;> linarith

theorem IsConjugationOp.massLabel_eq (hC : IsConjugationOp o u C) (X : Finset (E ⊕ V))
    {x y : E ⊕ V → κ × Finset n} (hxy : C (ketL2 y) x ≠ 0) :
    energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x =
      massFlip n m X (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X y) := by
  funext b
  rcases b with b | v
  · change (if patternSupport Λ b ⊆ X then patternEnergy Λ o u J Ji b x else 0) =
      if patternSupport Λ b ⊆ X then patternEnergy Λ o u J Ji b y else 0
    rw [hC.patternEnergy_eq b hxy]
  · rw [massFlip_inr, massLabel_inr, massLabel_inr, defect_add_defect hC hxy]
    split_ifs
    · ring
    · rfl

/-- The conjugation of the restriction to a label. -/
theorem IsConjugationOp.conj_labelCut_mass (hC : IsConjugationOp o u C) (X : Finset (E ⊕ V))
    (k : (E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) :
    conj C (labelCut (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X) k) =
      labelCut (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X) (massFlip n m X k) :=
  conj_labelCut (Unitary.mem_iff.1 hC.mem_unitary).2 (involutive_massFlip X)
    (fun _ _ hxy ↦ hC.massLabel_eq X hxy) k

variable [Nonempty n]

/-- **The charge conjugation exchanges the vacuum and the false vacuum.** -/
theorem IsConjugationOp.isExchange (hE : IsPatternEnergy n o u J Ji Je)
    (hC : IsConjugationOp o u C) (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e)) (hm : 0 < m)
    (hg : 0 ≤ g) :
    IsExchange (massWeight g) (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ)
      (g * m * Fintype.card n) (pattern o c) (pattern o fun v ↦ !c v) Sm
      (massSpace Λ o u J Ji q r 𝒲 C) C (massFlip n m) where
  mem_unitary := hC.mem_unitary
  mem X T hT := conj_mem_exchangeSpace hT
  conj_conj X T hT := hT.2.2
  cut X _ k := hC.conj_labelCut_mass X k
  involutive X := involutive_massFlip X
  vacuum X _ := by
    rw [hE.massLabel_pattern hc]
    funext b
    rcases b with b | v
    · change 0 = energyLabel _ _ _ _ (Sum.inl b)
      rw [energyLabel]
      split_ifs
      exacts [(hE.massLabel_pattern_not_inl hc b).symm, rfl]
    · rw [massFlip_inr, massLabel_inr, defect_pattern_not, Pi.zero_apply, sub_zero]
  excess X _ k b := by
    rw [excessAt, excessAt, hE.massLabel_pattern hc, Pi.zero_apply, sub_zero]
    congr 1
    rcases b with b | v
    · have h1 : energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X
          (pattern o fun v ↦ !c v) (.inl b) = 0 := by
        rw [energyLabel]
        split_ifs
        exacts [hE.massLabel_pattern_not_inl hc b, rfl]
      rw [h1, sub_zero]; rfl
    · rw [massFlip_inr, massLabel_inr, defect_pattern_not]
      split_ifs
      · rw [sub_sub_cancel_left, abs_neg]
      · rw [sub_zero]
  energy X _ x := by
    have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    rw [weightedEnergy_massWeight hg, weightedEnergy_massWeight hg]
    have h1 : massFlip n m X (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x) ∘
        Sum.inl = energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x ∘ Sum.inl := rfl
    rw [h1, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg hg, mul_assoc g, mul_assoc g]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hg
    have h2 : ∀ v, |(|massFlip n m X (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x)
        (.inr v)| - |energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x (.inr v)|)| ≤
          if .inr v ∈ X then m * Fintype.card n else 0 := fun v ↦ by
      rw [massFlip_inr, massLabel_inr]
      split_ifs
      · have h3 := mul_nonneg hm.le (defect_nonneg (c := c) v x)
        have h4 := mul_le_mul_of_nonneg_left (defect_le (c := c) v x) hm.le
        rw [abs_of_nonneg h3, abs_of_nonneg (sub_nonneg.2 h4), abs_le]
        constructor <;> linarith
      · simp
    refine (Finset.sum_le_sum fun v _ ↦ h2 v).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_supportVertices_le X) (by positivity)

/-! ### The operators on the vacua -/

/-- The energies inside a support determine the vacuum there. -/
theorem IsPatternEnergy.eq_of_massLabel (hE : IsPatternEnergy n o u J Ji Je)
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e)) (hm : 0 < m) (hX : X ∈ linkSupports Λ)
    {w : E ⊕ V → κ × Finset n} (hw : w = pattern o c ∨ w = pattern o fun v ↦ !c v)
    {x : E ⊕ V → κ × Finset n}
    (hx : energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X x =
      energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X w) :
    ∀ s ∈ X, x s = w s := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h0 : ∀ b, patternSupport Λ b ⊆ X → patternEnergy Λ o u J Ji b x = 0 := fun b hb ↦ by
    have h1 := congrFun hx (.inl b)
    rw [energyLabel, energyLabel, ite_eq_left (show massSupport Λ (.inl b) ⊆ X from hb),
      ite_eq_left (show massSupport Λ (.inl b) ⊆ X from hb)] at h1
    refine h1.trans ?_
    rcases hw with rfl | rfl
    exacts [hE.pattern_eq_zero hc b, hE.massLabel_pattern_not_inl hc b]
  obtain ⟨v, hv⟩ := supportVertices_nonempty hX
  have hv' := (Finset.mem_filter.1 hv).2
  have hvac : energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X (pattern o c) ≠
      energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X
        (pattern o fun v ↦ !c v) :=
    fun h ↦ by
      have h1 := congrFun h (.inr v)
      rw [massLabel_inr, massLabel_inr, ite_eq_left hv', ite_eq_left hv', defect_pattern,
        defect_pattern_not, mul_zero] at h1
      exact (mul_pos hm hN).ne h1
  rcases hE.eq_or_eq_pattern hc hX h0 with h1 | h1 <;> rcases hw with rfl | rfl
  · exact h1
  · exact absurd ((massLabel_congr h1).symm.trans hx) hvac
  · exact absurd ((massLabel_congr h1).symm.trans hx).symm hvac
  · exact h1

/-- **The change of the energy from the false vacuum**: a configuration that a local operator on a
small support reaches has all its walls inside, so that the energy of the walls is larger than the
energy of the mass that it gains. -/
theorem IsPatternEnergy.excess_le (hE : IsPatternEnergy n o u J Ji Je)
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e)) (hm : 0 < m) (hg : 0 ≤ g) {θ : ℝ}
    (hS : IsSmallClass Λ o u J Ji c n θ g m Sm) (hX : X ∈ linkSupports Λ) (hs : Sm X)
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ massSpace Λ o u J Ji q r 𝒲 C X)
    (hAq : A * vacCut (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ)
      (pattern o fun v ↦ !c v) X = A)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} {x : E ⊕ V → κ × Finset n} (hx : A ψ x ≠ 0)
    (hxa : energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X x ≠
      energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X (pattern o c)) :
    excess (massWeight g) (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ)
        (pattern o fun v ↦ !c v) X
          (energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X x) ≤
      2 * (weightedEnergy (massWeight g)
          (energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X x) -
        weightedEnergy (massWeight g) (energyLabel (massEnergy (n := n) Λ o u J Ji m c)
          (massSupport Λ) X (pattern o fun v ↦ !c v))) := by
  classical
  let _ := rankOrder r
  obtain ⟨h1, h2⟩ := exists_region_of_mem_massSpace hX hA
  set p : E ⊕ V → κ × Finset n := pattern o fun v ↦ !c v with hp
  set y := X.piecewise x p with hy
  have hyx : ∀ s ∈ X, x s = y s := fun s hs ↦ (Finset.piecewise_eq_of_mem _ _ _ hs).symm
  have hwall : ∀ b, ¬patternSupport Λ b ⊆ X → patternEnergy Λ o u J Ji b y = 0 := fun b hb ↦
    piecewise_eq_zero_of_apply_ne_zero h1 h2 hAq
      (fun x hx ↦ hE.eq_of_massLabel hc hm hX (.inr rfl) hx)
      (fun b ↦ hE.massLabel_pattern_not_inl (m := m) hc b) hx hb
  have h3 := hS.walls X hX hs y (fun s hs ↦ Finset.piecewise_eq_of_notMem _ _ _ hs) hwall
    fun h ↦ hxa (massLabel_congr fun s hs ↦ (hyx s hs).trans (h s hs))
  rw [massLabel_congr hyx, hE.excess_pattern_not hc hg, weightedEnergy_massWeight hg,
    weightedEnergy_massWeight hg]
  have h4 : labelEnergy (energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X y ∘
      Sum.inl) = ∑ b, patternEnergy Λ o u J Ji b y := Finset.sum_congr rfl fun b _ ↦ by
    change |energyLabel _ _ _ _ (Sum.inl b)| = _
    rw [energyLabel]
    split_ifs with hb
    · exact abs_of_nonneg (hE.nonneg b y)
    · rw [abs_zero, hwall b hb]
  have h5 : labelEnergy (energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X p ∘
      Sum.inl) = 0 := Finset.sum_eq_zero fun b _ ↦ by
    change |energyLabel _ _ _ _ (Sum.inl b)| = 0
    rw [energyLabel]
    split_ifs
    · rw [hE.massLabel_pattern_not_inl hc, abs_zero]
    · exact abs_zero
  rw [h4, h5, zero_add, sum_massLabel_inr hm.le, sum_massLabel_inr hm.le]
  have h6 : ∑ v, |energyLabel (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) X y (.inr v) -
      if .inr v ∈ X then m * Fintype.card n else 0| =
        ∑ v ∈ supportVertices X, m * (Fintype.card n - defect c v y) := by
    rw [supportVertices, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [massLabel_inr]
    split_ifs
    · rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hm.le (sub_nonneg.2 (defect_le v y)))]
    · rw [sub_zero, abs_zero]
  have h7 : ∑ v ∈ supportVertices X, m * defect c v p = ∑ v ∈ supportVertices X,
      m * defect c v y + ∑ v ∈ supportVertices X, m * (Fintype.card n - defect c v y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hp, defect_pattern_not]
    ring
  rw [h6, h7]
  rw [mul_assoc g, Finset.mul_sum] at h3
  linarith

/-- **The local operators are constants on the vacuum and on the false vacuum**, and do not connect
them on small supports with fewer than `n₀` sites, if such supports do not contain all vertices. -/
theorem IsPatternEnergy.isVacuumSpace_of_isSmallClass (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 < m) (hg : 0 ≤ g) {θ : ℝ} (hS : IsSmallClass Λ o u J Ji c n θ g m Sm) {n₀ : ℕ}
    (hn₀ : ∀ X, Sm X → X.card < n₀ → ∃ v : V, (.inr v : E ⊕ V) ∉ X) :
    IsVacuumSpace (massWeight g) (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) (pattern o c)
      (pattern o fun v ↦ !c v) (linkSupports Λ) Sm (massSpace Λ o u J Ji q r 𝒲 C) n₀ := by
  classical
  let _ := rankOrder r
  have hCC := Unitary.mem_iff.1 hC.mem_unitary
  have hzero : ∀ X ∉ linkSupports Λ, ∀ A ∈ massSpace Λ o u J Ji q r 𝒲 C X, A = 0 :=
    fun X hX A hA ↦ eq_zero_of_mem_symmetricSpace hX hA.1
  refine
    { toIsLocalSpace := isLocalSpace_massSpace h𝒲 hCC.1
      eq_zero := hzero
      union_mem := fun X hX Y hY ↦ union_mem_linkSupports hX hY
      diagonal_mul := fun X A hA D g hD ↦ ?_
      const := fun X A hA hAs w hw ↦ ?_
      offdiag := fun X hs hcard A hA ↦ ?_
      change := fun X hs A hA hAq ψ x hx hxa ↦ ?_ }
  · have h0 : ∀ A ∈ symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) 𝒲 X,
        ∀ (D : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
          (g : ((E × Bool ⊕ (E ⊕ V)) ⊕ V → ℝ) → ℂ),
        (∀ ψ x, D ψ x = g (energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x) * ψ x) →
          D * A ∈ symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
            (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) 𝒲 X :=
      fun A hA D g hD ↦ diagonal_mul_mem_symmetricSpace (fun b x y ↦ massEnergy_congr b)
        (fun U hU b x y hxy ↦ (h𝒲 U hU).massEnergy_eq b hxy) hA hD
    exact diagonal_mul_mem_exchangeSpace hCC.1 (involutive_massFlip X)
      (fun k ↦ hC.conj_labelCut_mass X k) h0 hA hD
  · by_cases hX : X ∈ linkSupports Λ
    swap
    · refine ⟨0, ?_, ?_⟩
      · rw [hzero X hX A hA]; simp
      · rw [Complex.ofReal_zero, zero_smul]; exact zero_mem _
    refine ⟨_, vacCut_mul_mul_vacCut (exists_region_of_mem_massSpace hX hA).1 hAs
      fun x hx ↦ hE.eq_of_massLabel hc hm hX hw hx, Submodule.smul_mem _ _ ?_⟩
    refine mem_exchangeSpace_of_commute hCC.2 (Commute.one_right C)
      ((mem_symmetricSpace hX).2 ⟨one_mem _, fun b _ x y hxy ↦ ?_, fun U _ ↦ Commute.one_right U⟩)
    by_contra h0
    refine hxy ?_
    change ketL2 y x = 0
    rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (by rw [h1])]
  · by_cases hX : X ∈ linkSupports Λ
    swap
    · rw [hzero X hX A hA, mul_zero, zero_mul]
    obtain ⟨h1, h2⟩ := exists_region_of_mem_massSpace hX hA
    obtain ⟨v₀, hv₀⟩ := hn₀ X hs hcard
    obtain ⟨b, hb⟩ := hE.exists_piecewise_ne_zero_of_notMem (Ji := Ji) hc hconn hX hv₀
    refine vacCut_mul_mul_vacCut_of_ne h1 h2
      (fun x hx ↦ hE.eq_of_massLabel hc hm hX (.inl rfl) hx)
      (fun x hx ↦ hE.eq_of_massLabel hc hm hX (.inr rfl) hx) (hE.pattern_eq_zero hc)
      ⟨b, fun hbX ↦ hb ?_, hb⟩
    rw [patternEnergy_congr (y := pattern o fun v ↦ !c v) b fun s hs ↦
      Finset.piecewise_eq_of_mem _ _ _ (hbX hs)]
    exact hE.pattern_eq_zero (fun e ↦ by rw [hc]) b
  · by_cases hX : X ∈ linkSupports Λ
    · exact hE.excess_le hc hm hg hS hX hs hA hAq hx hxa
    · exact absurd (by rw [hzero X hX A hA]; rfl) hx

/-- **The local operators are constants on the vacuum and on the false vacuum**, and do not connect
them on supports with fewer sites than there are vertices. The small supports are those with a small
energy of the mass. -/
theorem IsPatternEnergy.isVacuumSpace (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 < m) :
    IsVacuumSpace (massWeight 1) (massEnergy (n := n) Λ o u J Ji m c) (massSupport Λ) (pattern o c)
      (pattern o fun v ↦ !c v) (linkSupports Λ) (IsSmallSupport n J m)
      (massSpace Λ o u J Ji q r 𝒲 C) (Fintype.card V) := by
  refine hE.isVacuumSpace_of_isSmallClass h𝒲 hC hc hconn hm zero_le_one
    (hE.isSmallClass_isSmallSupport (d := Fintype.card E) hc hm fun v ↦ Finset.card_le_univ _)
    fun X _ hcard ↦ ?_
  by_contra! hall
  refine hcard.not_ge ?_
  rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.inr : V ↪ E ⊕ V)]
  refine Finset.card_le_card fun s hs ↦ ?_
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hs
  exact hall v

end MatterSites

end YangMills

end LGT

end
