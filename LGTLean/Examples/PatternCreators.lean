/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTerms

/-!
# The second order of the hopping terms and plaquettes

For the electric energies alone, without the energy of the walls, a hopping term or a plaquette
creates one flux quantum on each of its links, and the products of two different terms vanish
between the states without flux (`LGT.YangMills.MatterSites.IsQuarkModel.isCreatorFamily`), if two
different plaquettes have different sets of links. The squares are

* `|t_e|² N (1 - w_e)` for a hopping term, with the energy `w_e` of the wall on the link
  (`LGT.wallEnergy`),
* `2 |β_p|²` for a plaquette

(`LGT.YangMills.MatterSites.IsQuarkModel.quarkTerm_sq`). So the second order of the steps that remove the flux is
the energy of the walls and a constant.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji Je : ℝ}

/-- The states without energy inside a set. -/
theorem energyLabel_eq_zero_iff {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ}
    {I : B → Finset 𝔼} {X : Finset 𝔼} {x : 𝔼 → κ} :
    energyLabel h I X x = 0 ↔ ∀ b, I b ⊆ X → h b x = 0 := by
  refine ⟨fun h1 b hb ↦ ?_, fun h1 ↦ funext fun b ↦ ?_⟩
  · have h2 := congrFun h1 b
    rwa [energyLabel, ite_eq_left hb] at h2
  · rw [energyLabel]
    split_ifs with hb
    exacts [h1 b hb, rfl]

/-- An operator between the states without energy vanishes if its matrix elements do. -/
theorem patternCut_mul_mul_patternCut_eq {𝔼 κ B : Type*} [DecidableEq 𝔼]
    {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {X : Finset 𝔼}
    {A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : ∀ x y, energyLabel h I X x = 0 → energyLabel h I X y = 0 →
      A (ketL2 y) x = A' (ketL2 y) x) :
    patternCut h I X * A * patternCut h I X = patternCut h I X * A' * patternCut h I X := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  have hP : patternCut h I X (ketL2 y) =
      (if energyLabel h I X y = 0 then 1 else 0 : ℂ) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [patternCut, labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hz : z = y
    · subst hz; simp
    · simp [hz]
  change patternCut h I X (A (patternCut h I X (ketL2 y))) x =
    patternCut h I X (A' (patternCut h I X (ketL2 y))) x
  rw [hP, patternCut, labelCut_apply, labelCut_apply]
  split_ifs with hx hy
  · rw [one_smul, hA x y hx hy]
  · rw [zero_smul, map_zero, map_zero]
  · rfl

section Vacuum

variable (hJe : 0 < Je) (hle : ∀ f e, ∀ k ≠ o, Je ≤ u f e k)

omit [LinearOrder n] [Fintype V] [Fintype E] in
include hJe hle in
/-- The states without electric energy inside the support have no flux on its links. -/
theorem link_eq_vacuum {X : Finset (E ⊕ V)} {x : E ⊕ V → κ × Finset n}
    (hx : energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X x = 0) {e : E}
    (he : hopSites Λ e ⊆ X) : (x (.inl e)).1 = o := by
  by_contra h1
  have h2 : u true e (x (.inl e)).1 = 0 := energyLabel_eq_zero_iff.1 hx (.inl (e, true)) he
  linarith [hle true e _ h1]

end Vacuum

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {ev : κ → ℝ} {c C : ℝ} {a : E → ℝ}

variable (Λ plaq C a) in
/-- The energy that a term creates: `a_e C` on each of its links. -/
def quarkEnergy (i : P ⊕ E) : ℝ :=
  ∑ e with .inl e ∈ fermionSites (Λ := Λ) plaq i, a e * C

/-- **The conditions on the model**: the two parts of the electric energy of a link are zero without
flux and at least `Je > 0` otherwise, their sum is `a_e E_e²`, the energy of one flux quantum is
`C > 0`, the links of a plaquette are different, at least two, and other ones for another
plaquette. -/
structure IsQuarkModel (n : Type*) [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    (T : ι → lieAlgebra D) (plaq : P → Σ x : V, Λ.Path x x) (o : κ) (ev : κ → ℝ) (a : E → ℝ)
    (u : Bool → E → κ → ℝ) (C Je : ℝ) : Prop where
  vacuum : ∀ f e, u f e o = 0
  pos : 0 < Je
  le_electric : ∀ f e, ∀ k ≠ o, Je ≤ u f e k
  add_eq : ∀ e k, u false e k + u true e k = a e * ev k
  casimir : ∑ i, (T i).val * (T i).val = (C : ℂ) • (1 : Matrix n n ℂ)
  flux_pos : 0 < C
  coupling_pos : ∀ e, 0 < a e
  nodup : ∀ p, (plaq p).2.linkList.Nodup
  two_le : ∀ p, 2 ≤ (plaq p).2.links.card
  injective : ∀ p p', (plaq p).2.links = (plaq p').2.links → p = p'

namespace IsQuarkModel

variable (hm : IsQuarkModel n T plaq o ev a u C Je)

include hm

omit [DecidableEq V] [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem linkList_ne_nil (p : P) : (plaq p).2.linkList ≠ [] := fun h ↦ by
  have h1 := hm.two_le p
  rw [Lattice.Path.links_eq_toFinset_linkList, h] at h1
  simp at h1

omit [DecidableEq V] [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem nonneg (f : Bool) (e : E) (k : κ) : 0 ≤ u f e k := by
  by_cases hk : k = o
  · rw [hk, hm.vacuum]
  · exact hm.pos.le.trans (hm.le_electric f e k hk)

omit [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- Every term has a link that another term does not have, or the other way round. -/
theorem exists_link (i j : P ⊕ E) (hij : i ≠ j) :
    ∃ e, ((.inl e : E ⊕ V) ∈ fermionSites plaq i ∧ (.inl e : E ⊕ V) ∉ fermionSites plaq j) ∨
      ((.inl e : E ⊕ V) ∉ fermionSites plaq i ∧ (.inl e : E ⊕ V) ∈ fermionSites plaq j) := by
  have hp : ∀ p e, (.inl e : E ⊕ V) ∈ fermionSites (Λ := Λ) plaq (.inl p) ↔
      e ∈ (plaq p).2.links := fun p e ↦ by simp [fermionSites]
  have he : ∀ e' e, (.inl e : E ⊕ V) ∈ fermionSites (Λ := Λ) plaq (.inr e') ↔ e = e' :=
    fun e' e ↦ inl_mem_hopSites
  have key : ∀ p e', ∃ e ∈ (plaq p).2.links, e ≠ e' := fun p e' ↦
    Finset.exists_mem_ne (by have := hm.two_le p; omega) e'
  rcases i with p | e <;> rcases j with p' | e'
  · by_contra! h
    refine hij (congrArg _ (hm.injective p p' (Finset.ext fun e ↦ ?_)))
    have := h e
    rw [hp, hp] at this
    tauto
  · obtain ⟨e, h1, h2⟩ := key p e'
    exact ⟨e, .inl ⟨(hp p e).2 h1, fun h3 ↦ h2 ((he e' e).1 h3)⟩⟩
  · obtain ⟨e₁, h1, h2⟩ := key p' e
    exact ⟨e₁, .inr ⟨fun h3 ↦ h2 ((he e e₁).1 h3), (hp p' e₁).2 h1⟩⟩
  · exact ⟨e, .inl ⟨(he e e).2 rfl, fun h ↦ hij (congrArg _ ((he e' e).1 h))⟩⟩

variable (hb : IsLinkBasis μ hD hU T b ev o c)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include hb hUl

/-- **The hopping terms and the plaquettes create one flux quantum on each of their links, and the
products of different terms vanish between the states without flux.** -/
theorem isCreatorFamily : IsCreatorFamily (patternEnergy Λ o u 0 Ji) (patternSupport Λ)
    (quarkSites Λ plaq) (quarkTerm b Λ plaq β t r) (quarkEnergy Λ plaq C a) := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hlink : ∀ i e, (.inl e : E ⊕ V) ∈ fermionSites plaq i →
      hopSites Λ e ⊆ quarkSites Λ plaq i := fun i e he ↦
    Finset.subset_biUnion_of_mem (hopSites Λ)
      (inl_mem_biUnion.1 (fermionSites_subset_quarkSites i he))
  have hne : ∀ {k : κ}, ev k = C → k ≠ o := fun {k} hk h ↦ by
    rw [h, hb.ev_vacuum] at hk
    exact hm.flux_pos.ne hk
  -- the projection onto the states without flux on a link
  let R : E → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    fun e ↦ labelCut (fun x ↦ (x (.inl e)).1) o
  have hRk : ∀ e y, R e (ketL2 y) = (if (y (.inl e)).1 = o then 1 else 0 : ℂ) • ketL2 y :=
    fun e y ↦ by
      refine lp.ext (funext fun z ↦ ?_)
      rw [labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hz : z = y
      · subst hz; simp
      · simp [hz]
  have hRa : ∀ e ψ x, R e ψ x = if (x (.inl e)).1 = o then ψ x else 0 := fun e ψ x ↦
    labelCut_apply _ _ _
  have hRc : ∀ i e, (.inl e : E ⊕ V) ∉ fermionSites plaq i →
      Commute (R e) (quarkTerm b Λ plaq β t r i) := fun i e he ↦ ext_ketL2_apply fun x y ↦ by
    change R e (quarkTerm b Λ plaq β t r i (ketL2 y)) x =
      quarkTerm b Λ plaq β t r i (R e (ketL2 y)) x
    rw [hRa, hRk, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : quarkTerm b Λ plaq β t r i (ketL2 y) x = 0
    · rw [h0]; simp
    · rw [hF.link_eq_of_ne_zero hUl r he h0]
      split_ifs <;> simp
  have hR0 : ∀ i e, (.inl e : E ⊕ V) ∈ fermionSites plaq i →
      R e * quarkTerm b Λ plaq β t r i * R e = 0 := fun i e he ↦ ext_ketL2_apply fun x y ↦ by
    change R e (quarkTerm b Λ plaq β t r i (R e (ketL2 y))) x = 0
    rw [hRa, hRk, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with hx hy
    · rw [one_mul]
      by_contra h0
      exact hne (hF.energy_eq_of_ne_zero hUl r hb hm.nodup hm.casimir he hy h0) hx
    · rw [zero_mul]
    · rfl
  have hRP : ∀ X e, hopSites Λ e ⊆ X →
      R e * patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X =
          patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X ∧
        patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X * R e =
          patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X := fun X e he ↦ by
    have h1 : ∀ (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) x,
        patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X ψ x =
        if energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X x = 0 then ψ x else 0 :=
      fun ψ x ↦ labelCut_apply _ _ _
    constructor <;> refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    · change R e (patternCut _ _ X ψ) x = _
      rw [hRa, h1]
      split_ifs with h2 h3 h3
      exacts [rfl, rfl, absurd (link_eq_vacuum hm.pos hm.le_electric h3 he) h2, rfl]
    · change patternCut _ _ X (R e ψ) x = _
      rw [h1, h1, hRa]
      split_ifs with h2 h3
      exacts [rfl, absurd (link_eq_vacuum hm.pos hm.le_electric h2 he) h3, rfl]
  have hex : ∀ i, ∃ e, (.inl e : E ⊕ V) ∈ fermionSites plaq i := fun i ↦ by
    rcases i with p | e
    · obtain ⟨e, he⟩ := Finset.card_pos.1 (two_pos.trans_le (hm.two_le p))
      exact ⟨e, Finset.mem_map_of_mem _ he⟩
    · exact ⟨e, inl_mem_hopSites.2 rfl⟩
  refine ⟨fun i ↦ hF.isSelfAdjoint hUl r i, fun i ↦ ?_, fun i ↦ ?_, fun i x y hy hxy ↦ ?_,
    fun i j hij X hi hj ↦ ?_⟩
  · obtain ⟨e, he⟩ := hex i
    exact ⟨_, fermionSites_subset_quarkSites i he⟩
  · obtain ⟨e, he⟩ := hex i
    obtain ⟨h1, h2⟩ := hRP _ e (hlink i e he)
    set A := quarkTerm b Λ plaq β t r i
    set Q := patternCut (patternEnergy (n := n) Λ o u 0 Ji) (patternSupport Λ) (quarkSites Λ plaq i)
    calc Q * A * Q = Q * R e * A * (R e * Q) := by rw [h1, h2]
      _ = Q * (R e * A * R e) * Q := by simp only [mul_assoc]
      _ = 0 := by rw [hR0 i e he, mul_zero, zero_mul]
  · rw [labelEnergy, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∀ s : E ⊕ V, |energyLabel (patternEnergy (n := n) Λ o u 0 Ji) (patternSupport Λ)
        (quarkSites Λ plaq i) x (.inr s)| = 0 := fun s ↦ by
      rw [abs_eq_zero, energyLabel]
      split_ifs with hs
      · have h2 := energyLabel_eq_zero_iff.1 hy (.inr s) hs
        rw [← h2]
        change (if idleValue o ∅ s x = 1 then 0 else Ji) = if idleValue o ∅ s y = 1 then 0 else Ji
        rw [hF.idleValue_eq_of_ne_zero hUl r o ∅ s hxy]
      · rfl
    rw [Finset.sum_eq_zero fun s _ ↦ h1 s, add_zero, quarkEnergy, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool]
    by_cases he' : hopSites Λ e ⊆ quarkSites Λ plaq i
    · have h2 := link_eq_vacuum hm.pos hm.le_electric hy he'
      have h3 : energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) (quarkSites Λ plaq i) x
          (.inl (e, true)) = u true e (x (.inl e)).1 := ite_eq_left he'
      have h4 : energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) (quarkSites Λ plaq i) x
          (.inl (e, false)) = u false e (x (.inl e)).1 :=
        (ite_eq_left he').trans (by rw [patternEnergy, zero_mul, add_zero])
      rw [h3, h4, abs_of_nonneg (hm.nonneg _ _ _), abs_of_nonneg (hm.nonneg _ _ _), add_comm,
        hm.add_eq]
      split_ifs with he
      · rw [hF.energy_eq_of_ne_zero hUl r hb hm.nodup hm.casimir he h2 hxy]
      · rw [hF.link_eq_of_ne_zero hUl r he hxy, h2, hb.ev_vacuum, mul_zero]
    · have h3 : ∀ f, energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ)
          (quarkSites Λ plaq i) x (.inl (e, f)) = 0 := fun f ↦ ite_eq_right he'
      rw [h3, h3, abs_zero, add_zero, ite_eq_right fun he ↦ he' (hlink i e he)]
  · set A := quarkTerm b Λ plaq β t r i
    set A' := quarkTerm b Λ plaq β t r j
    set Q := patternCut (patternEnergy (n := n) Λ o u 0 Ji) (patternSupport Λ) X
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hm.exists_link i j hij
    · obtain ⟨h3, h4⟩ := hRP X e ((hlink i e h1).trans hi)
      calc Q * (A * A') * Q = Q * R e * (A * A') * (R e * Q) := by rw [h3, h4]
        _ = Q * (R e * A * (A' * R e)) * Q := by simp only [mul_assoc]
        _ = Q * (R e * A * R e) * A' * Q := by
          have h5 : A' * R e = R e * A' := (hRc j e h2).eq.symm
          rw [h5]; simp only [mul_assoc]
        _ = 0 := by rw [hR0 i e h1, mul_zero, zero_mul, zero_mul]
    · obtain ⟨h3, h4⟩ := hRP X e ((hlink j e h2).trans hj)
      calc Q * (A * A') * Q = Q * R e * (A * A') * (R e * Q) := by rw [h3, h4]
        _ = Q * ((R e * A) * A' * R e) * Q := by simp only [mul_assoc]
        _ = Q * A * (R e * A' * R e) * Q := by
          have h5 : R e * A = A * R e := (hRc i e h1).eq
          rw [h5]; simp only [mul_assoc]
        _ = 0 := by rw [hR0 j e h2, mul_zero, zero_mul]

variable (β t) in
/-- The square of a term between the states without flux. -/
def _root_.LGT.YangMills.MatterSites.quarkSq (i : P ⊕ E) (y : E ⊕ V → κ × Finset n) : ℝ :=
  Sum.elim (fun p ↦ 2 * ‖β p‖ ^ 2) (fun e ↦ ‖t e‖ ^ 2 * Fintype.card n *
    (1 - wallEnergy (Fintype.card n) (y (.inr (Λ.src e))).2.card (y (.inr (Λ.dst e))).2.card)) i

/-- **The squares of the terms between the states without flux.** -/
theorem quarkTerm_sq [Nonempty n] (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hne : ∀ e, Λ.src e ≠ Λ.dst e) (i : P ⊕ E) {x y : E ⊕ V → κ × Finset n}
    (hx : ∀ e, .inl e ∈ fermionSites (Λ := Λ) plaq i → (x (.inl e)).1 = o)
    (hy : ∀ e, .inl e ∈ fermionSites (Λ := Λ) plaq i → (y (.inl e)).1 = o) :
    (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i) (ketL2 y) x =
      (quarkSq (Λ := Λ) β t i y : ℂ) * ketL2 y x := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  rcases i with p | e
  · have hmem : ∀ e ∈ (plaq p).2.linkList, (.inl e : E ⊕ V) ∈
        fermionSites (Λ := Λ) plaq (.inl p) := fun e he ↦ Finset.mem_map_of_mem _ (by
      rw [Lattice.Path.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 he)
    exact hF.plaquette_sq hUl r hb hm.nodup hQ p (hm.linkList_ne_nil p)
      (fun e he ↦ hx e (hmem e he)) fun e he ↦ hy e (hmem e he)
  · let _ := rankOrder r
    have hx' := hx e (inl_mem_hopSites.2 rfl)
    have hy' := hy e (inl_mem_hopSites.2 rfl)
    set S := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D with hS
    set H : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ) :=
      S.hopTerm (fun _ ↦ FermionFock.parity) t e with hH
    have hbd : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) H _ :=
      hF.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hUl r (t e) (.inr e)
    have hsq : quarkTerm b Λ plaq β t r (.inr e) * quarkTerm b Λ plaq β t r (.inr e) =
        extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (H * H) :=
      (extendL2_mul (by positivity) hbd hbd).symm
    rw [hsq, extendL2_ketL2_apply (hbd.mul (by positivity) hbd)]
    have hnum : ∀ v, S.matterEmb v (S.matter v).number (configBasisL2 (E ⊕ V) (κ × Finset n) y) =
        ((y (.inr v)).2.card : ℂ) • configBasisL2 (E ⊕ V) (κ × Finset n) y := fun v ↦ by
      refine (isFactorAction_siteAction (b.tensorProduct (FermionFock.basis n))
        (Sum.inr v)).apply_of_eigen (A := ((FermionFock.matter D).number).lTensor (Space D))
        (a := fun x ↦ (x.2.card : ℂ)) (fun x ↦ ?_) y
      rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
        show (FermionFock.matter D).number = FermionFock.totalNumber n from rfl,
        FermionFock.totalNumber_basis, TensorProduct.tmul_smul]
    have hproj : S.linkEmb e (constProj μ hD) = diagonalEnd (configBasisL2 (E ⊕ V) (κ × Finset n))
        fun x ↦ if (x (.inl e)).1 = o then (1 : ℂ) else 0 := by
      rw [← hb.vacuumEnd_eq_constProj]
      exact linkAlg_diagonalEnd V b (FermionFock.basis n) e _
    have h1 := S.corner_hopTerm_mul_hopTerm_apply (τ := fun _ ↦ FermionFock.parity)
      hF.string hF.car (e := e) (p := constProj μ hD) hQ (hne e) t
      (Ψ := configBasisL2 (E ⊕ V) (κ × Finset n) y)
      (by rw [hproj, diagonalEnd_basis, ite_eq_left hy', one_smul]) (hnum _) (hnum _)
      Fintype.card_ne_zero
    have h2 := congrArg (fun v ↦ (configBasisL2 (E ⊕ V) (κ × Finset n)).repr v x) h1
    simp only [hproj, repr_diagonalEnd, ite_eq_left hx', one_mul, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at h2
    refine Eq.trans h2 (congrArg₂ _ rfl ?_)
    rw [(configBasisL2 (E ⊕ V) (κ × Finset n)).repr_self, ketL2_apply, Finsupp.single_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]

end IsQuarkModel

end MatterSites

end YangMills

end LGT

end
