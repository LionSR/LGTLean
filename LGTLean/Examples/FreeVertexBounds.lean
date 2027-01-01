/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexEnergy
import LGTLean.Examples.PatternVacua
import LGTLean.Reduction.EffectiveReach

/-!
# The gauge-invariant states of fermions with a free sublattice, in the fourth order

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, for a gauge group
whose centre contains a primitive `N`-th root of unity, `N ≥ 3`. This file proves the hypotheses of
`LGT.PatternGap.exists_effective_energy` on the gauge-invariant states:

* a vertex of `A` without flux on its links is empty or full (Gauss' law), so a configuration
  without energy in a neighbourhood of a set `X` agrees on `X` with the state of a filling
  (`LGT.YangMills.MatterSites.eq_fillingState_of_mem`);
* the effective terms of the orders two to four do not connect two different fillings, since `N`
  fermions have to leave one vertex and go to another one, which takes `2 N ≥ 6` hops
  (`LGT.YangMills.MatterSites.effectiveTerms_apply_eq_zero`). For `N = 2` this fails.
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
  {s : V → Bool} {x y : E ⊕ V → κ × Finset n} {ν : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n]

/-! ### The filling of a configuration -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] [Nonempty n] in
/-- The full vertices of a configuration. -/
def fillingOf (y : E ⊕ V → κ × Finset n) (v : V) : Bool :=
  decide ((y (.inr v)).2.card = Fintype.card n)

variable (Λ) in
/-- A set of sites with the links at its vertices. -/
def withLinks (X : Finset (E ⊕ V)) : Finset (E ⊕ V) :=
  X ∪ (Finset.univ.filter fun e ↦ .inr (Λ.src e) ∈ X ∨ .inr (Λ.dst e) ∈ X).map
    Function.Embedding.inl

omit [Fintype V] in
theorem subset_withLinks (X : Finset (E ⊕ V)) : X ⊆ withLinks Λ X := Finset.subset_union_left

omit [Fintype V] in
theorem inl_mem_withLinks {X : Finset (E ⊕ V)} {e : E} {v : V} (hv : .inr v ∈ X)
    (he : Λ.src e = v ∨ Λ.dst e = v) : .inl e ∈ withLinks Λ X := by
  refine Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_filter.2
    ⟨Finset.mem_univ e, ?_⟩))
  rcases he with rfl | rfl
  exacts [.inl hv, .inr hv]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hb : IsLinkBasis μ hD hU T b ev o c)
  {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)

include hm hb hζ hz₀

/-- **Gauss' law**: in a gauge-invariant state a configuration without energy near a set agrees on
the set with the state of its filling. -/
theorem eq_fillingState_of_mem {χ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ : χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hy : χ y ≠ 0) {X : Finset (E ⊕ V)}
    (h0 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (withLinks Λ X) y = 0) {c : E ⊕ V}
    (hc : c ∈ X) : y c = fillingState n E o s (fillingOf y) c := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hidle : ∀ c, idleValue o ∅ c y = 1 := fun c ↦ by
    by_contra h
    exact hy (hχ.2 y c h)
  have hfill : ∀ (S : Finset n) (q : Bool), S.card = (if q then Fintype.card n else 0) →
      S = fill n q := fun S q h ↦ by
    cases q
    · exact Finset.card_eq_zero.1 h
    · exact Finset.eq_univ_of_card S h
  rcases c with e | v
  · exact Prod.ext (hm.link_eq h0 (subset_withLinks X hc)) (idleValue_inl_eq_one.1 (hidle _))
  · refine Prod.ext (idleValue_inr_eq_one.1 (hidle _)) (hfill _ _ ?_)
    by_cases hv : s v = true
    · rw [hv, Bool.true_or, ite_eq_left rfl]
      exact hm.card_eq h0 (subset_withLinks X hc) hv
    · have h1 := card_eq_of_mem_physicalSubspace_of_incident hl hr hU hb.vacuum hζ hz₀ hχ hy v
        fun e he ↦ hm.link_eq h0 (inl_mem_withLinks hc he)
      rw [Bool.not_eq_true] at hv
      rw [hv, Bool.false_or, fillingOf]
      rcases h1 with h1 | h1
      · have h2 : 0 ≠ Fintype.card n := Fintype.card_ne_zero.symm
        rw [h1, decide_eq_false h2]; rfl
      · rw [h1, decide_eq_true rfl]; rfl

/-! ### The number of steps between two configurations -/

omit hm hb hζ hz₀ [DecidableEq V] [DecidableEq E] [LinearOrder n] [Nonempty n] [Fintype E]
  [Fintype n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
variable (s) in
/-- **The number of the fermions that have moved** to or from the vertices of `A`. -/
def freeDistance (x y : E ⊕ V → κ × Finset n) : ℕ :=
  ∑ v, if s v then 0 else ((x (.inr v)).2.card - (y (.inr v)).2.card) +
    ((y (.inr v)).2.card - (x (.inr v)).2.card)

omit hm hb hζ hz₀ [DecidableEq V] [DecidableEq E] [LinearOrder n] [Nonempty n] [Fintype E]
  [Fintype n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem isConfigDistance_freeDistance :
    IsConfigDistance (freeDistance (κ := κ) (E := E) (n := n) s) where
  self x := by simp [freeDistance]
  comm x y := Finset.sum_congr rfl fun v _ ↦ by rw [add_comm]
  triangle x y z := by
    rw [freeDistance, freeDistance, freeDistance, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs <;> omega

omit hb hζ hz₀ [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- A coupling moves at most one fermion. -/
theorem reaches_couplingFamily (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (S : Finset (P ⊕ E)) (X : Finset (E ⊕ V)) :
    Reaches (freeDistance s) 1 ((∑ i ∈ S, couplingFamily b Λ plaq β t r i) X) := by
  rw [Finset.sum_apply]
  refine Reaches.sum fun i _ ↦ ?_
  rw [couplingFamily]
  split_ifs
  swap
  · exact reaches_zero
  intro x y hxy
  rcases i with p | e
  · refine (Finset.sum_eq_zero fun v _ ↦ ?_).trans_le zero_le_one
    rw [card_of_quarkTerm_plaquette_ne_zero hU hUl r p hxy v]
    simp
  · obtain ⟨h1, h2⟩ := card_of_hop hm.bipartite hU hUl r hxy
    rw [freeDistance, Finset.sum_eq_single (freeEnd Λ s e)]
    · rw [s_freeEnd hm.bipartite]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · intro v _ hv
      split_ifs with hs
      · rfl
      · rw [h2 v hv fun h ↦ hs (by rw [h]; exact s_fullEnd hm.bipartite e)]
        simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The effective terms do not connect different fillings**, for `N ≥ 3`: `N` fermions have to
leave a vertex and go to another one, which takes `2 N` hops. -/
theorem effectiveTerms_apply_eq_zero [Fintype P] (hN : 3 ≤ Fintype.card n)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
      Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))
    {χ χ' : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ' : χ' ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hχ : χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hx : χ' x ≠ 0) (hy : χ y ≠ 0) {X : Finset (E ⊕ V)}
    (hx0 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (withLinks Λ X) x = 0)
    (hy0 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (withLinks Λ X) y = 0) (hxy : x ≠ y) :
    effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
      (∑ i, couplingFamily b Λ plaq β t r i) X (ketL2 y) x = 0 := by
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  by_contra h
  have hmem := effectiveTerms_mem (isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ)
    (o := o) hl hr hU r htr) hm.pos (hm.eq_zero_or_le (n := n))
      (couplingFamily_mem hl hr hU r hUl (β := β) (t := t) (plaq := plaq) Finset.univ) X
  have hreach := reaches_effectiveTerms (I := freeSupport)
    (isConfigDistance_freeDistance (s := s)) hm.pos (hm.eq_zero_or_le (n := n))
    (reaches_couplingFamily r hm (β := β) (t := t) (plaq := plaq) (b := b) hU hUl Finset.univ)
    X x y h
  have hcount := fermionCount_eq_of_mem_freeSpace hl r hmem h
  have hout : ∀ c ∉ X, x c = y c := fun c hc ↦ by
    by_contra h0
    exact h (apply_eq_zero_of_mem_fermionRegion ((mem_freeSpace r).1 hmem).1 ⟨c, hc, h0⟩)
  have hxf : ∀ c ∈ X, x c = fillingState n E o s (fillingOf x) c := fun _ hc ↦
    eq_fillingState_of_mem hm hU hb hζ hz₀ hχ' hx hx0 hc
  have hyf : ∀ c ∈ X, y c = fillingState n E o s (fillingOf y) c := fun _ hc ↦
    eq_fillingState_of_mem hm hU hb hζ hz₀ hχ hy hy0 hc
  -- the vertices of `B` do not change
  have hB : ∀ v, s v = true → x (.inr v) = y (.inr v) := fun v hv ↦ by
    by_cases hc : (.inr v : E ⊕ V) ∈ X
    · rw [hxf _ hc, hyf _ hc]
      change (o, fill n (s v || _)) = (o, fill n (s v || _))
      rw [hv, Bool.true_or, Bool.true_or]
    · exact hout _ hc
  -- a vertex that changes
  obtain ⟨a, ha⟩ : ∃ a : V, fillingOf x a ≠ fillingOf y a ∧ (.inr a : E ⊕ V) ∈ X := by
    by_contra! h0
    refine hxy (funext fun c ↦ ?_)
    by_cases hc : c ∈ X
    · rw [hxf c hc, hyf c hc]
      rcases c with e | v
      · rfl
      · by_cases hv : fillingOf x v = fillingOf y v
        · change (o, fill n (s v || _)) = (o, fill n (s v || _))
          rw [hv]
        · exact absurd hc (h0 v hv)
    · exact hout c hc
  have hsa : ¬s a = true := fun h0 ↦ ha.1 (by rw [fillingOf, fillingOf, hB a h0])
  have hca : ((x (.inr a)).2.card = 0 ∧ (y (.inr a)).2.card = Fintype.card n) ∨
      ((x (.inr a)).2.card = Fintype.card n ∧ (y (.inr a)).2.card = 0) := by
    have hsa' : s a = false := by simpa using hsa
    have h1 : (x (.inr a)).2 = fill n (fillingOf x a) := by
      have h2 := hxf _ ha.2
      change x (.inr a) = (o, fill n (s a || _)) at h2
      rw [h2, hsa', Bool.false_or]
    have h2 : (y (.inr a)).2 = fill n (fillingOf y a) := by
      have h2 := hyf _ ha.2
      change y (.inr a) = (o, fill n (s a || _)) at h2
      rw [h2, hsa', Bool.false_or]
    rw [h1, h2, card_fill, card_fill]
    have h3 := ha.1
    cases h4 : fillingOf x a <;> cases h5 : fillingOf y a <;> simp_all
  -- the count
  set p := ∑ v, ((x (.inr v)).2.card - (y (.inr v)).2.card) with hp
  set q := ∑ v, ((y (.inr v)).2.card - (x (.inr v)).2.card) with hq
  have hdist : freeDistance s x y = p + q := by
    rw [freeDistance, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [hB v hv]; simp
    · rfl
  have hbal : p = q := by
    have h1 : ∑ v, (x (.inr v)).2.card + q = ∑ v, (y (.inr v)).2.card + p := by
      rw [hp, hq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by omega
    have h2 : ∑ v, (x (.inr v)).2.card = ∑ v, (y (.inr v)).2.card := hcount
    omega
  have hle1 := Finset.single_le_sum (f := fun v ↦ (x (.inr v)).2.card - (y (.inr v)).2.card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hle2 := Finset.single_le_sum (f := fun v ↦ (y (.inr v)).2.card - (x (.inr v)).2.card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  rw [hdist] at hreach
  rcases hca with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hle1 hle2 <;> omega

end MatterSites

end YangMills

end LGT

end
