/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexScale

/-!
# The local operators at the second scale of a free sublattice

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, and the energies of
the second scale above a uniform state, `LGTLean/Examples/FreeVertexScale.lean`.

* The gauge-invariant even local operators that preserve the number of the fermions satisfy the
  hypotheses of the effective theory for the energies of both scales, with the uniform state as the
  only pattern (`LGT.YangMills.MatterSites.IsFreeModel.isPatternSpace_scale`).
* The effective terms `F_X` of the orders two to four act on the gauge-invariant states without
  energy near `X` as diagonal operators
  (`LGT.YangMills.MatterSites.patternPart_effectiveTerms_apply`). The sum of these operators is the
  energy `Φ(ν)` of the filling (`LGT.YangMills.MatterSites.sum_localEnergy`). A chemical potential
  is included: a vertex that is neither empty nor full is not seen by the filling, and the
  difference is an operator that vanishes on the gauge-invariant states without flux near the
  vertex.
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
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ} {g : Bool} {D₁ W : ℝ} {x y : E ⊕ V → κ × Finset n}

/-! ### The filling and the number of the fermions -/

variable (g) in
/-- **The filling of a configuration relative to the pattern `g`**: a vertex with another number of
fermions than in the pattern has the other filling. -/
def nearFilling (x : E ⊕ V → κ × Finset n) (v : V) : Bool := isOff g x v ^^ g

variable (s g) in
/-- The number of the fermions at a vertex without that of the filling. -/
def numberDefect (x : E ⊕ V → κ × Finset n) (v : V) : ℝ :=
  (x (.inr v)).2.card - Fintype.card n * (if (s v || nearFilling g x v) = true then 1 else 0)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
theorem abs_numberDefect_le (x : E ⊕ V → κ × Finset n) (v : V) :
    |numberDefect s g x v| ≤ Fintype.card n := by
  have h1 : ((x (.inr v)).2.card : ℝ) ≤ Fintype.card n := by
    exact_mod_cast (x (.inr v)).2.card_le_univ
  have h2 : (0 : ℝ) ≤ (x (.inr v)).2.card := Nat.cast_nonneg _
  rw [numberDefect, abs_le]
  split_ifs <;> constructor <;> linarith

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] in
/-- The sum of the defects. -/
theorem sum_numberDefect (x : E ⊕ V → κ × Finset n) : ∑ v, numberDefect s g x v =
    (totalNumber Finset.card x : ℝ) - Fintype.card n * fullNumber s (nearFilling g x) := by
  rw [totalNumber, fullNumber, Finset.card_filter]
  simp only [numberDefect]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
theorem isOff_congr {v : V} (h : (x (.inr v)).2.card = (y (.inr v)).2.card) :
    isOff g x v = isOff g y v := by rw [isOff, isOff, h]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
theorem numberDefect_congr {v : V} (h : (x (.inr v)).2.card = (y (.inr v)).2.card) :
    numberDefect s g x v = numberDefect s g y v := by
  rw [numberDefect, numberDefect, nearFilling, nearFilling, isOff_congr h, h]

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

/-! ### The uniform state is the only pattern -/

include hm in
omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **A configuration without energy of both scales** agrees with the uniform state. -/
theorem IsFreeModel.eq_uniformState (hD₁ : D₁ ≠ 0) (X : Finset (E ⊕ V))
    (x : E ⊕ V → κ × Finset n) (hx : ∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
      Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x = 0) :
    ∀ c ∈ X, x c = uniformState n E o s g c := by
  have h0 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport X x = 0 :=
    energyLabel_eq_zero_iff.2 fun i hi ↦ hx (.inl i) hi
  have hidle : ∀ c ∈ X, idleValue o ∅ c x = 1 := fun c hc ↦ by
    have h1 := hx (.inl (.inr (.inr c))) (Finset.singleton_subset_iff.2 hc)
    by_contra h2
    change (if idleValue o ∅ c x = 1 then 0 else Ji) = 0 at h1
    rw [ite_eq_right h2] at h1
    linarith [hm.pos, hm.le_idle]
  rintro (e | v) hc
  · exact Prod.ext (hm.link_eq h0 hc) (idleValue_inl_eq_one.1 (hidle _ hc))
  · refine Prod.ext (idleValue_inr_eq_one.1 (hidle _ hc)) ?_
    change (x (.inr v)).2 = fill n (s v || g)
    by_cases hv : s v = true
    · rw [hv, Bool.true_or]
      exact Finset.eq_univ_of_card _ (hm.card_eq h0 hc hv)
    · rw [Bool.not_eq_true] at hv
      have h1 := hx (.inr (.inl v)) (Finset.singleton_subset_iff.2 hc)
      change (if s v = false ∧ isOff g x v = true then D₁ else 0) = 0 at h1
      have h2 : (x (.inr v)).2.card = patternCard n g := by
        by_contra h2
        rw [ite_eq_left ⟨hv, decide_eq_true h2⟩] at h1
        exact hD₁ h1
      rw [hv, Bool.false_or]
      cases g
      · exact Finset.card_eq_zero.1 h2
      · exact Finset.eq_univ_of_card _ h2

include hm in
omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The uniform state has no energy. -/
theorem IsFreeModel.energy_uniformState (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ (V ⊕ V)) :
    Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i (uniformState n E o s g) = 0 := by
  rcases i with i | i
  · exact (isFreeVacuum_fillingState _).freeEnergy_eq_zero hm.vacuum i
  · refine scaleEnergy_eq_zero (fun v hv ↦ ?_) hm.bipartite i
    refine decide_eq_false (not_not.2 ?_)
    change (fill n (s v || g)).card = _
    rw [hv, Bool.false_or, card_fill_patternCard]

/-! ### The spaces -/

variable (b Λ o u s m₀ Ji g D₁ W) in
/-- **The local operators for the energies of both scales.** -/
def scaleSpace (r : V ↪ ℕ) : Finset (E ⊕ V) →
    Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  letI := rankOrder r
  symmetricSpace (Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W))
    (Sum.elim freeSupport (scaleSupport Λ s))
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel Set.univ (freeSymmetries b Λ o)

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

omit [Fintype V] [Fintype E] [LinearOrder n] [Nonempty n] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- The energies of both scales are functions of the sites of their supports. -/
theorem bothEnergies_congr [Fintype E] (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ (V ⊕ V))
    (x y : E ⊕ V → κ × Finset n)
    (h : ∀ c ∈ Sum.elim freeSupport (scaleSupport Λ s) i, x c = y c) :
    Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x =
      Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i y := by
  rcases i with i | i
  · exact freeEnergy_congr i (h _ (Finset.mem_singleton_self _))
  · exact scaleEnergy_congr i fun v hv ↦ by rw [h _ hv]

omit [Fintype V] [Fintype E] [Nonempty n] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- A symmetry that preserves the numbers of the fermions preserves the energies of both scales. -/
theorem bothEnergies_eq [Fintype V] [Fintype E]
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hU : IsNumberSymmetry o u U) (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ (V ⊕ V))
    {x y : E ⊕ V → κ × Finset n} (h : U (ketL2 y) x ≠ 0) :
    Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x =
      Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i y := by
  rcases i with i | i
  · exact hU.freeEnergy_eq i h
  · exact scaleEnergy_congr i fun v _ ↦ hU.card_eq x y h v

section Space

include hb htr

omit [Nonempty n] in
/-- The symmetries preserve the numbers of the fermions. -/
theorem isNumberSymmetry_of_mem_freeSymmetries {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
    ConfigL2 (E ⊕ V) (κ × Finset n)} (hUm : U ∈ freeSymmetries (n := n) b Λ o) :
    IsNumberSymmetry o u U := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  rcases hUm with hU' | ⟨ζ, hζ, rfl⟩
  exacts [isNumberSymmetry_of_mem (Λ := Λ) (o := o) hl hr hU htr U hU',
    isNumberSymmetry_numberPhase hl hζ]

include hm in
omit [Nonempty n] in
/-- **The spaces satisfy the hypotheses of the effective theory** with one pattern. -/
theorem IsFreeModel.isPatternSpace_scale (hD₁ : D₁ ≠ 0) (n₀ : ℕ) :
    IsPatternSpace (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (scaleEnergy Λ s g D₁ W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (scaleSpace b Λ o u Ji m₀ s g D₁ W r) n₀ := by
  let _ := rankOrder r
  have hsym := fun U hU' ↦ isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) hU hb htr (U := U) hU'
  exact isPatternSpace_of_single (h := Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W))
    (I := Sum.elim freeSupport (scaleSupport Λ s)) (𝒲 := freeSymmetries (n := n) b Λ o)
    (p := uniformState n E o s g) (isOddOrder_vertexParity (fockSign V n) ∅)
    (fun U hU' ↦ (hsym U hU').mem_unitary) bothEnergies_congr
      (fun U hU' i x y hxy ↦ bothEnergies_eq (hsym U hU') i hxy)
        (fun X x hx ↦ hm.eq_uniformState hD₁ X x hx) n₀

omit [Nonempty n] hU hb htr in
/-- **The local operators of the first scale** are local operators on the larger sets. -/
theorem mem_scaleSpace {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ freeSpace b Λ o u Ji m₀ s r X) :
    A ∈ scaleSpace b Λ o u Ji m₀ s g D₁ W r (nearSites Λ s X) := by
  let _ := rankOrder r
  obtain ⟨h1, h2⟩ := (mem_freeSpace r).1 hA
  have h3 : A ∈ fermionRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel
      (nearSites Λ s X) :=
    (fermionNet (isOddOrder_vertexParity (fockSign V n) ∅)).mono (subset_nearSites X) h1
  refine (mem_symmetricSpace (Set.mem_univ _)).2 ⟨h3, ?_, h2⟩
  rintro (i | i) hi x y hxy
  · exact isAdmissible_of_mem_fermionRegion r h3 i hi x y hxy
  · refine scaleEnergy_congr i fun v hv ↦ ?_
    by_contra h0
    exact hxy (apply_eq_zero_of_mem_fermionRegion h1
      ⟨_, disjoint_of_not_subset_nearSites hi hv, fun h ↦ h0 (by rw [h])⟩)

end Space

/-! ### The diagonal operators -/

variable (b plaq β t g) in
/-- **The local energies**: the expectation of the effective term on `X` in the state of the filling
of the configuration, and the chemical potential of the defects, for the sets of one vertex. -/
def localEnergy [Fintype P] (ξ : ℝ) (X : Finset (E ⊕ V)) (x : E ⊕ V → κ × Finset n) : ℝ :=
  (effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
    (∑ i, couplingFamily b Λ plaq β t r i) X (ketL2 (fillingState n E o s (nearFilling g x)))
      (fillingState n E o s (nearFilling g x))).re +
    ξ * ∑ v with ({.inr v} : Finset (E ⊕ V)) = X, numberDefect s g x v

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The sum of the local energies** is the energy of the filling and the chemical potential of the
defects. -/
theorem sum_localEnergy [Fintype P] (ξ : ℝ) (x : E ⊕ V → κ × Finset n) :
    ∑ X, localEnergy b plaq β t g r hm ξ X x = fillingEnergy b plaq β t r hm (nearFilling g x) +
      ξ * ((totalNumber Finset.card x : ℝ) -
        Fintype.card n * fullNumber s (nearFilling g x)) := by
  rw [← sum_numberDefect, ← Finset.sum_fiberwise Finset.univ
    (fun v : V ↦ ({.inr v} : Finset (E ⊕ V))) (numberDefect s g x), Finset.mul_sum,
    fillingEnergy, couplingEnergy]
  change _ = ∑ X, _ + _
  rw [← Finset.sum_add_distrib]
  rfl

section Diagonal

variable [Fintype P]

include hU hUl hb htr in
/-- The effective terms are local operators. -/
theorem effectiveTerms_mem_freeSpace (X : Finset (E ⊕ V)) :
    effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
      (∑ i, couplingFamily b Λ plaq β t r i) X ∈ freeSpace b Λ o u Ji m₀ s r X := by
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  exact effectiveTerms_mem (isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ)
    (o := o) hl hr hU r htr) hm.pos (hm.eq_zero_or_le (n := n))
      (couplingFamily_mem hl hr hU r hUl (β := β) (t := t) (plaq := plaq) Finset.univ) X

include hU hUl hb htr in
/-- The local energies are functions of the numbers of the fermions in the set. -/
theorem localEnergy_congr (ξ : ℝ) {X : Finset (E ⊕ V)}
    (h : ∀ v, .inr v ∈ X → (x (.inr v)).2.card = (y (.inr v)).2.card) :
    localEnergy b plaq β t g r hm ξ X x = localEnergy b plaq β t g r hm ξ X y := by
  let _ := rankOrder r
  rw [localEnergy, localEnergy]
  congr 2
  · refine apply_self_congr ((mem_freeSpace r).1
      (effectiveTerms_mem_freeSpace r hm hU hUl hb htr X)).1 fun c hc ↦ ?_
    rcases c with e | v
    · rfl
    · change (o, fill n (s v || nearFilling g x v)) = (o, fill n (s v || nearFilling g y v))
      rw [nearFilling, nearFilling, isOff_congr (h v hc)]
  · refine Finset.sum_congr rfl fun v hv ↦ numberDefect_congr (h v ?_)
    rw [← (Finset.mem_filter.1 hv).2]
    exact Finset.mem_singleton_self _

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The size of the local energies.** -/
theorem abs_localEnergy_le (ξ : ℝ) {w : Finset (E ⊕ V) → ℝ}
    (hw : ∀ X, ‖patternPart (freeEnergy o u s m₀ Ji) freeSupport X (effectiveTerms freeSupport
      hm.pos (hm.eq_zero_or_le (n := n)) (∑ i, couplingFamily b Λ plaq β t r i) X)‖ ≤ w X * J)
    (X : Finset (E ⊕ V)) (x : E ⊕ V → κ × Finset n) : |localEnergy b plaq β t g r hm ξ X x| ≤
      (w X + ∑ v with ({.inr v} : Finset (E ⊕ V)) = X, Fintype.card n * |ξ| / J) * J := by
  classical
  set z := fillingState n E o s (nearFilling g x) with hz
  set F := effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
    (∑ i, couplingFamily b Λ plaq β t r i) with hF
  have hvac : ∀ i, freeEnergy (n := n) o u s m₀ Ji i z = 0 := fun i ↦
    (isFreeVacuum_fillingState _).freeEnergy_eq_zero hm.vacuum i
  have h0 := patternCut_ketL2_of_forall (I := freeSupport) hvac X
  have h1 : patternPart (freeEnergy o u s m₀ Ji) freeSupport X (F X) (ketL2 z) z =
      F X (ketL2 z) z := by
    change patternCut (freeEnergy o u s m₀ Ji) freeSupport X
      (F X (patternCut (freeEnergy o u s m₀ Ji) freeSupport X (ketL2 z))) z = _
    rw [h0, patternCut, labelCut_apply, ite_eq_left (energyLabel_eq_zero_of_forall hvac X)]
  have h2 : |(F X (ketL2 z) z).re| ≤ w X * J := by
    rw [← h1]
    refine (Complex.abs_re_le_norm _).trans ((lp.norm_apply_le_norm two_ne_zero _ _).trans ?_)
    refine ((patternPart _ _ X (F X)).le_opNorm _).trans ?_
    rw [LocalCutoff.norm_ketL2_eq_one, mul_one]
    exact hw X
  rw [localEnergy, add_mul]
  refine (abs_add_le _ _).trans (add_le_add h2 ?_)
  rw [abs_mul, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [div_mul_cancel₀ _ hm.pos.ne', mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_numberDefect_le x v) (abs_nonneg _)

include hU hUl hb htr in
/-- **The local energies are local operators.** -/
theorem mem_scaleSpace_of_localEnergy (ξ : ℝ) {X : Finset (E ⊕ V)}
    {O : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hO : ∀ ψ x, O ψ x = (localEnergy b plaq β t g r hm ξ X x : ℂ) * ψ x) :
    O ∈ scaleSpace b Λ o u Ji m₀ s g D₁ W r (nearSites Λ s X) := by
  let _ := rankOrder r
  refine diagonal_mem_symmetricSpace (Set.mem_univ _) hO (fun x y hxy ↦ ?_)
    fun U hU' x y hxy ↦ ?_
  · rw [localEnergy_congr r hm hU hUl hb htr ξ fun v hv ↦ by rw [hxy _ (subset_nearSites X hv)]]
  · rw [localEnergy_congr r hm hU hUl hb htr ξ fun v _ ↦
      (isNumberSymmetry_of_mem_freeSymmetries hU hb htr hU').card_eq x y hxy v]

include hm hU hb hζ hz₀ in
omit [Fintype P] in
/-- In a gauge-invariant state a configuration without energy near a set agrees on the set with the
state of its filling relative to the pattern. -/
theorem eq_fillingState_nearFilling {χ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ : χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hy : χ y ≠ 0) {X : Finset (E ⊕ V)}
    (h0 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (withLinks Λ X) y = 0) {c : E ⊕ V}
    (hc : c ∈ X) : y c = fillingState n E o s (nearFilling g y) c := by
  have h1 := eq_fillingState_of_mem hm hU hb hζ hz₀ hχ hy h0 hc
  rcases c with e | v
  · exact h1
  · rw [h1]
    change (o, fill n (s v || fillingOf y v)) = (o, fill n (s v || nearFilling g y v))
    cases hv : s v
    · have h2 : (y (.inr v)).2.card = (fill n (fillingOf y v)).card := by
        have h3 : (y (.inr v)).2 = fill n (s v || fillingOf y v) := congrArg Prod.snd h1
        rw [h3, hv, Bool.false_or]
      have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
      have h4 : fillingOf y v = nearFilling g y v := by
        rw [nearFilling, isOff, h2, card_fill, patternCard]
        cases fillingOf y v <;> cases g <;> simp [hN, hN.symm]
      rw [h4]
    · rfl

include hU hUl hb hζ hz₀ htr in
/-- **The effective terms are diagonal on the gauge-invariant states** without energy in a
set that contains `X` and the links at `X`. -/
theorem patternPart_effectiveTerms_apply_of_subset (hN : 3 ≤ Fintype.card n) (ξ : ℝ)
    {X Y : Finset (E ⊕ V)}
    (hwX : withLinks Λ X ⊆ Y)
    {O : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hO : ∀ ψ x, O ψ x = (localEnergy b plaq β t g r hm ξ X x : ℂ) * ψ x)
    {χ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ : χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    patternPart (freeEnergy o u s m₀ Ji) freeSupport X (effectiveTerms freeSupport hm.pos
      (hm.eq_zero_or_le (n := n)) (∑ i, couplingFamily b Λ plaq β t r i) X)
        (patternCut (freeEnergy o u s m₀ Ji) freeSupport Y χ) =
      O (patternCut (freeEnergy o u s m₀ Ji) freeSupport Y χ) := by
  classical
  let _ := rankOrder r
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set F := effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
    (∑ i, couplingFamily b Λ plaq β t r i) X with hF
  have hFm : F ∈ freeSpace b Λ o u Ji m₀ s r X := effectiveTerms_mem_freeSpace r hm hU hUl hb htr X
  have hFr := ((mem_freeSpace r).1 hFm).1
  have hFs : IsSelfAdjoint F := isSelfAdjoint_effectiveTerms hm.pos hm.eq_zero_or_le
    (isSelfAdjoint_couplingFamily hU r hUl Finset.univ) X
  set h := freeEnergy (n := n) o u s m₀ Ji with hh
  set χ₁ := patternCut h freeSupport Y χ with hχ₁
  have hχ₁K : χ₁ ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅ := by
    refine mul_mem_physicalSubspace (fun ψ x ↦ patternCut_apply_eq ψ x) (fun g x y hxy ↦ ?_) hχ
    have h1 := isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (o := o) (u := u) hU hb htr
      (U := gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g)
      (.inl (.inr (.inl ⟨g, rfl⟩)))
    have h2 : energyLabel h freeSupport Y x =
        energyLabel h freeSupport Y y := funext fun i ↦ by
      have h3 : h i x = h i y := h1.freeEnergy_eq i hxy
      rw [energyLabel, energyLabel, h3]
    rw [h2]
  -- the support of `χ₁`
  have hsupp : ∀ y, χ₁ y ≠ 0 → ∀ i, freeSupport i ⊆ Y → h i y = 0 := fun y hy ↦ by
    refine energyLabel_eq_zero_iff.1 ?_
    by_contra h0
    refine hy ?_
    rw [hχ₁, patternCut, labelCut_apply, ite_eq_right h0]
  have hP : patternCut h freeSupport X χ₁ = χ₁ :=
    DFunLike.congr_fun (patternCut_mul_patternCut (h := h) (I := freeSupport)
      ((subset_withLinks X).trans hwX)) χ
  refine lp.ext (funext fun x ↦ ?_)
  change patternCut h freeSupport X (F (patternCut h freeSupport X χ₁)) x = O χ₁ x
  rw [hP, hO, patternCut, labelCut_apply]
  by_cases hx : energyLabel h freeSupport X x = 0
  swap
  · have h1 : χ₁ x = 0 := by
      by_contra h0
      exact hx (energyLabel_eq_zero_iff.2 fun i hi ↦
        hsupp x h0 i (hi.trans ((subset_withLinks X).trans hwX)))
    rw [ite_eq_right hx, h1, mul_zero]
  rw [ite_eq_left hx]
  by_cases h00 : F χ₁ x = 0 ∧ χ₁ x = 0
  · rw [h00.1, h00.2, mul_zero]
  -- `x` is in the support of a gauge-invariant state, and has no energy near `X`
  obtain ⟨χ', hχ', hx'⟩ : ∃ χ' ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅, χ' x ≠ 0 := by
    by_cases h1 : F χ₁ x = 0
    · exact ⟨χ₁, hχ₁K, fun h2 ↦ h00 ⟨h1, h2⟩⟩
    · exact ⟨F χ₁, freeSpace_apply_mem_physicalSubspace hl hr hU r hFm hχ₁K, h1⟩
  have hx0 : energyLabel h freeSupport (withLinks Λ X) x = 0 := by
    refine energyLabel_eq_zero_iff.2 fun i hi ↦ ?_
    by_cases h1 : χ₁ x = 0
    · have h2 : F χ₁ x ≠ 0 := fun h2 ↦ h00 ⟨h2, h1⟩
      obtain ⟨y, hy, hyx⟩ : ∃ y, χ₁ y ≠ 0 ∧ F (ketL2 y) x ≠ 0 := by
        by_contra! h3
        refine h2 ((hasSum_apply_ketL2 F χ₁ x).unique (hasSum_zero.congr_fun fun y ↦ ?_))
        by_cases h4 : χ₁ y = 0
        · rw [h4, zero_mul]
        · rw [h3 y h4, mul_zero]
      by_cases h3 : freeSupport i ⊆ X
      · exact energyLabel_eq_zero_iff.1 hx i h3
      · have h4 : h i x = h i y := isAdmissible_of_mem_fermionRegion r hFr i h3 x y hyx
        exact h4.trans (hsupp y hy i (hi.trans hwX))
    · exact hsupp x h1 i (hi.trans hwX)
  have hval : F χ₁ x = χ₁ x * F (ketL2 x) x := by
    refine (hasSum_apply_ketL2 F χ₁ x).unique (hasSum_single x fun y hyx ↦ ?_)
    by_cases hy : χ₁ y = 0
    · rw [hy, zero_mul]
    · rw [effectiveTerms_apply_eq_zero r hm hU hb hζ hz₀ hN hUl htr hχ' hχ₁K hx' hy hx0
        (energyLabel_eq_zero_iff.2 fun i hi ↦ hsupp y hy i (hi.trans hwX)) (Ne.symm hyx), mul_zero]
  have hagree : ∀ c ∈ X, x c = fillingState n E o s (nearFilling g x) c := fun c hc ↦
    eq_fillingState_nearFilling hm hU hb hζ hz₀ hχ' hx' hx0 hc
  have hloc : (localEnergy b plaq β t g r hm ξ X x : ℂ) = F (ketL2 x) x := by
    have h1 : ∑ v with ({.inr v} : Finset (E ⊕ V)) = X, numberDefect s g x v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have h2 : (.inr v : E ⊕ V) ∈ X := (Finset.mem_filter.1 hv).2 ▸ Finset.mem_singleton_self _
      have h3 : (x (.inr v)).2 = fill n (s v || nearFilling g x v) :=
        congrArg Prod.snd (hagree _ h2)
      rw [numberDefect, h3, card_fill]
      split_ifs <;> simp
    rw [localEnergy, h1, mul_zero, add_zero]
    have h2 : F (ketL2 (fillingState n E o s (nearFilling g x)))
        (fillingState n E o s (nearFilling g x)) = F (ketL2 x) x :=
      apply_self_congr hFr fun c hc ↦ (hagree c hc).symm
    change (((F _ _).re : ℝ) : ℂ) = _
    rw [h2]
    refine Complex.conj_eq_iff_re.1 ?_
    have h3 := star_ketL2_apply F x x
    rw [hFs.star_eq] at h3
    exact h3.symm
  rw [hval, hloc, mul_comm]

include hU hUl hb hζ hz₀ htr in
/-- **The effective terms are diagonal on the gauge-invariant states** without energy near `X`. -/
theorem patternPart_effectiveTerms_apply (hN : 3 ≤ Fintype.card n) (ξ : ℝ) {X : Finset (E ⊕ V)}
    {O : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hO : ∀ ψ x, O ψ x = (localEnergy b plaq β t g r hm ξ X x : ℂ) * ψ x)
    {χ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ : χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    patternPart (freeEnergy o u s m₀ Ji) freeSupport X (effectiveTerms freeSupport hm.pos
      (hm.eq_zero_or_le (n := n)) (∑ i, couplingFamily b Λ plaq β t r i) X)
        (patternCut (freeEnergy o u s m₀ Ji) freeSupport (nearSites Λ s X) χ) =
      O (patternCut (freeEnergy o u s m₀ Ji) freeSupport (nearSites Λ s X) χ) :=
  patternPart_effectiveTerms_apply_of_subset r hm hU hUl hb hζ hz₀ htr hN ξ
    (withLinks_subset_nearSites X) hO hχ

end Diagonal

end MatterSites

end YangMills

end LGT

end
