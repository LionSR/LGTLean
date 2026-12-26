/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexPairs

/-!
# The energy of a filling of the free sublattice in the fourth order

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`. For a filling
`ν : V → Bool` let `Φ(ν)` be the energy in the orders two to four of the state without flux in which
the vertices `x ∈ A` with `ν_x = 1` are full and the others empty
(`LGT.YangMills.MatterSites.fillingEnergy`). By the centre of the gauge group only single couplings
and pairs of couplings contribute (`LGTLean/Examples/FreeVertexWords.lean`), and a pair couples two
vertices of `A` only if it consists of two links with a common vertex of `B`. So

`Φ(ν) = Φ(0) + ∑_x ν_x (Φ(1_x) - Φ(0)) + W τ⁴ ∑_{z ∈ B} n_z (n_z - 1) / 2`

(`LGT.YangMills.MatterSites.IsFreeModel.fillingEnergy_eq`), if all hopping amplitudes have the
modulus `τ`, where `n_z` is the number of the links from `z` to full vertices and `W` the repulsion
of `LGTLean/Examples/FreeVertexPairs.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### Functions of a filling that depend on few vertices -/

section Filling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The filling with one full vertex. -/
def oneFilled (x : V) : V → Bool := fun v ↦ decide (v = x)

/-- The part of a function of a filling that is not a constant and a sum over the full vertices. -/
def nonlinearPart (g : (V → Bool) → ℝ) (ν : V → Bool) : ℝ :=
  g ν - g (fun _ ↦ false) - ∑ x, if ν x then g (oneFilled x) - g (fun _ ↦ false) else 0

theorem nonlinearPart_sum {ι : Type*} (S : Finset ι) (g : ι → (V → Bool) → ℝ) (ν : V → Bool) :
    nonlinearPart (fun ν ↦ ∑ i ∈ S, g i ν) ν = ∑ i ∈ S, nonlinearPart (g i) ν := by
  simp only [nonlinearPart, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · rw [Finset.sum_sub_distrib]
  · rw [Finset.sum_const_zero]

theorem nonlinearPart_add (g g' : (V → Bool) → ℝ) (ν : V → Bool) :
    nonlinearPart (fun ν ↦ g ν + g' ν) ν = nonlinearPart g ν + nonlinearPart g' ν := by
  have h1 := nonlinearPart_sum (Finset.univ : Finset Bool) (fun i ↦ if i then g else g') ν
  simpa using h1

theorem nonlinearPart_const {g : (V → Bool) → ℝ} (hg : ∀ ν ν', g ν = g ν') (ν : V → Bool) :
    nonlinearPart g ν = 0 := by
  have h1 : ∀ x, g (oneFilled x) - g (fun _ ↦ false) = 0 := fun x ↦ sub_eq_zero.2 (hg _ _)
  simp only [nonlinearPart, h1, ite_self, Finset.sum_const_zero, sub_zero]
  exact sub_eq_zero.2 (hg _ _)

/-- A function of one vertex has no nonlinear part. -/
theorem nonlinearPart_eq_zero {g : (V → Bool) → ℝ} (a : V)
    (hg : ∀ ν ν' : V → Bool, ν a = ν' a → g ν = g ν') (ν : V → Bool) : nonlinearPart g ν = 0 := by
  have h1 : ∀ x ≠ a, g (oneFilled x) = g fun _ ↦ false := fun x hx ↦
    hg _ _ (decide_eq_false (Ne.symm hx))
  rw [nonlinearPart, Finset.sum_eq_single a (fun x _ hx ↦ by rw [h1 x hx, sub_self, ite_self])
    fun h ↦ absurd (Finset.mem_univ a) h]
  split_ifs with h
  · rw [hg ν (oneFilled a) (by rw [h]; exact (decide_eq_true rfl).symm)]; ring
  · rw [hg ν (fun _ ↦ false) (by simpa using h)]; ring

/-- The nonlinear part of a function of two vertices. -/
theorem nonlinearPart_eq_of_pair {g : (V → Bool) → ℝ} {a a' : V} (haa : a ≠ a')
    (hg : ∀ ν ν' : V → Bool, ν a = ν' a → ν a' = ν' a' → g ν = g ν') {w : ℝ} {ν₂ : V → Bool}
    (h1 : ν₂ a = true) (h2 : ν₂ a' = true)
    (hw : g ν₂ + g (fun _ ↦ false) - g (oneFilled a) - g (oneFilled a') = w) (ν : V → Bool) :
    nonlinearPart g ν = if ν a = true ∧ ν a' = true then w else 0 := by
  have h3 : ∀ x, x ≠ a → x ≠ a' → g (oneFilled x) = g fun _ ↦ false := fun x hx hx' ↦
    hg _ _ (decide_eq_false (Ne.symm hx)) (decide_eq_false (Ne.symm hx'))
  have e1 : oneFilled a a = true := decide_eq_true rfl
  have e2 : oneFilled a a' = false := decide_eq_false (Ne.symm haa)
  have e3 : oneFilled a' a' = true := decide_eq_true rfl
  have e4 : oneFilled a' a = false := decide_eq_false haa
  rw [nonlinearPart, ← Finset.sum_subset (Finset.subset_univ {a, a'}) fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [h3 x hx.1 hx.2, sub_self, ite_self], Finset.sum_pair haa]
  by_cases ha : ν a = true <;> by_cases ha' : ν a' = true
  · rw [ite_eq_left ha, ite_eq_left ha', ite_eq_left ⟨ha, ha'⟩, ← hw,
      hg ν ν₂ (by rw [ha, h1]) (by rw [ha', h2])]
    ring
  · rw [ite_eq_left ha, ite_eq_right ha', ite_eq_right fun h ↦ ha' h.2,
      hg ν (oneFilled a) (by rw [ha, e1]) (by rw [e2]; simpa using ha')]
    ring
  · rw [ite_eq_right ha, ite_eq_left ha', ite_eq_right fun h ↦ ha h.1,
      hg ν (oneFilled a') (by rw [e4]; simpa using ha) (by rw [ha', e3])]
    ring
  · rw [ite_eq_right ha, ite_eq_right ha', ite_eq_right fun h ↦ ha h.1,
      hg ν (fun _ ↦ false) (by simpa using ha) (by simpa using ha')]
    ring

end Filling

/-! ### Locality of the effective terms -/

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
  {T : OpFamily 𝔼 κ} {Y : Finset 𝔼}

/-- The effective terms of a family on subsets of `Y` live on subsets of `Y`. -/
theorem IsSupportedIn.effectiveTerms (hT : IsSupportedIn Y T) :
    IsSupportedIn Y (effectiveTerms I hJ hh T) := by
  have hK : IsSupportedIn Y (PatternGap.creatorMap h I T) := hT.creatorMap
  have hR : IsSupportedIn Y (PatternGap.diagonalMap h I T) := hT.diagonalMap
  have h1 : ∀ {V : OpFamily 𝔼 κ}, IsSupportedIn Y V →
      IsSupportedIn Y (PatternGap.stepMap I hJ hh T V) := fun hV ↦ hT.stepMap hJ hh hV
  have hc : ∀ r r' : ℝ, IsSupportedIn Y
      (r • PatternGap.diagonalMap h I T + r' • PatternGap.creatorMap h I T) :=
    fun r r' ↦ (hR.smul r).add (hK.smul r')
  have h2 : IsSupportedIn Y (secondMap I hJ hh T T) := by
    rw [secondMap_apply]
    exact h1 (hR.add (hK.smul _))
  have h3 : IsSupportedIn Y (PatternGap.creatorMap h I (secondMap I hJ hh T T)) := h2.creatorMap
  rw [effectiveTerms_eq_words, wordTwo, wordThree, wordFour]
  exact ((h1 (hK.smul _)).add (h1 (h1 (hc _ _)))).add
    ((h1 (h1 (h1 (hc _ _)))).add (h2.stepMap hJ hh (h3.smul _)))

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {x y : E ⊕ V → κ × Finset n} {ν : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}

variable (n E o s) in
/-- **The state without flux with a given filling of `A`** and full vertices of `B`. -/
def fillingState (ν : V → Bool) : E ⊕ V → κ × Finset n
  | .inl _ => (o, ∅)
  | .inr v => (o, fill n (s v || ν v))

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- It has no energy. -/
theorem isFreeVacuum_fillingState (ν : V → Bool) :
    IsFreeVacuum o s (fillingState n E o s ν) where
  link _ := rfl
  idle c := by
    rcases c with e | v
    exacts [idleValue_inl_eq_one.2 rfl, idleValue_inr_eq_one.2 rfl]
  full v hv := by
    change fill n (s v || ν v) = Finset.univ
    rw [hv]; rfl

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

variable (b plaq β t) in
/-- **The energy of a filling in the orders two to four.** -/
def fillingEnergy [Fintype P] (ν : V → Bool) : ℝ :=
  couplingEnergy b Λ plaq β t hm r Finset.univ (fillingState n E o s ν)

include hb hUl htr

/-- The energy depends only on the sites of the couplings. -/
theorem couplingEnergy_congr (S : Finset (P ⊕ E))
    (hxy : ∀ i ∈ S, ∀ c ∈ fermionSites (Λ := Λ) plaq i, x c = y c) :
    couplingEnergy b Λ plaq β t hm r S x = couplingEnergy b Λ plaq β t hm r S y := by
  classical
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set F := effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
    (∑ i ∈ S, couplingFamily b Λ plaq β t r i) with hF
  have h1 : IsSupportedIn (S.biUnion fun i ↦ fermionSites (Λ := Λ) plaq i) F := by
    refine IsSupportedIn.effectiveTerms hm.pos hm.eq_zero_or_le fun X hX ↦ ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ isSupportedIn_couplingFamily r i X fun h ↦ hX ?_
    exact h.trans (Finset.subset_biUnion_of_mem (fun i ↦ fermionSites (Λ := Λ) plaq i) hi)
  have h2 : ∀ X, F X ∈ freeSpace b Λ o u Ji m₀ s r X :=
    effectiveTerms_mem (isPatternSpace_free hl hr hU r htr) hm.pos hm.eq_zero_or_le
      (couplingFamily_mem hl hr hU r hUl S)
  refine Finset.sum_congr rfl fun X _ ↦ congrArg Complex.re ?_
  by_cases hX : X ⊆ S.biUnion fun i ↦ fermionSites (Λ := Λ) plaq i
  · refine apply_self_congr ((mem_freeSpace r).1 (h2 X)).1 fun c hc ↦ ?_
    obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.1 (hX hc)
    exact hxy i hi c hci
  · change F X (ketL2 x) x = F X (ketL2 y) y
    rw [h1 X hX]; rfl

/-- The energy of two fillings that agree at the ends in `A` of the hopping terms. -/
theorem couplingEnergy_fillingState_congr (S : Finset (P ⊕ E)) {ν ν' : V → Bool}
    (h : ∀ e, .inr e ∈ S → ν (freeEnd Λ s e) = ν' (freeEnd Λ s e)) :
    couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν) =
      couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν') := by
  refine couplingEnergy_congr r hm hU hUl hb htr S fun i hi c hc ↦ ?_
  rcases i with p | e
  · obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 hc
    rfl
  · rcases c with e' | v
    · rfl
    · change (o, fill n (s v || ν v)) = (o, fill n (s v || ν' v))
      rcases (inr_mem_hopSites_iff (s := s) v).1 hc with rfl | rfl
      · rw [s_fullEnd hm.bipartite]; rfl
      · rw [h e hi]

/-- **The interaction of two couplings has a nonlinear part only for two links with a common vertex
of `B`** and different ends in `A`. -/
theorem nonlinearPart_pair [DecidableEq P] (hsp : HasSimplePlaquettes plaq)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {i j : P ⊕ E} (hij : i ≠ j) (ν : V → Bool) :
    nonlinearPart (fun ν ↦ couplingEnergy b Λ plaq β t hm r {i, j} (fillingState n E o s ν) -
      ∑ k ∈ ({i, j} : Finset (P ⊕ E)),
        couplingEnergy b Λ plaq β t hm r {k} (fillingState n E o s ν)) ν =
      if ∃ e e', i = .inr e ∧ j = .inr e' ∧ fullEnd Λ s e = fullEnd Λ s e' ∧
        freeEnd Λ s e ≠ freeEnd Λ s e' ∧ ν (freeEnd Λ s e) = true ∧ ν (freeEnd Λ s e') = true then
          Sum.elim (fun _ ↦ 0) (fun e ↦ Sum.elim (fun _ ↦ 0)
            (fun e' ↦ repulsion n (a₀ * C) m₀ * (‖t e‖ ^ 2 * ‖t e'‖ ^ 2)) j) i else 0 := by
  classical
  -- functions of one vertex
  have hone : ∀ a : V, (∀ e, .inr e ∈ ({i, j} : Finset (P ⊕ E)) → freeEnd Λ s e = a) →
      nonlinearPart (fun ν ↦ couplingEnergy b Λ plaq β t hm r {i, j} (fillingState n E o s ν) -
        ∑ k ∈ ({i, j} : Finset (P ⊕ E)),
          couplingEnergy b Λ plaq β t hm r {k} (fillingState n E o s ν)) ν = 0 := fun a ha ↦ by
    refine nonlinearPart_eq_zero a (fun ν ν' hν ↦ ?_) ν
    have h1 : ∀ S ⊆ ({i, j} : Finset (P ⊕ E)),
        couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν) =
          couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν') := fun S hS ↦
      couplingEnergy_fillingState_congr r hm hU hUl hb htr S fun e he ↦ by rw [ha e (hS he), hν]
    rw [h1 _ subset_rfl, Finset.sum_congr rfl fun k hk ↦
      h1 {k} (Finset.singleton_subset_iff.2 hk)]
  rcases i with p | e
  · rw [ite_eq_right (by rintro ⟨e, e', h, -⟩; cases h)]
    rcases j with q | e'
    · obtain ⟨e, -⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (hsp.four_le p))
      exact hone (Λ.src e) fun e he ↦ by simp at he
    · exact hone (freeEnd Λ s e') fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq] at he
        rw [he]
  · rcases j with q | e'
    · rw [ite_eq_right (by rintro ⟨e, e', -, h, -⟩; cases h)]
      exact hone (freeEnd Λ s e) fun e₁ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
          Sum.inr.injEq] at he
        rw [he]
    · have hee : e ≠ e' := fun h ↦ hij (by rw [h])
      by_cases hfr : freeEnd Λ s e = freeEnd Λ s e'
      · rw [ite_eq_right (by
          rintro ⟨e₁, e₂, h1, h2, -, h3, -⟩
          rw [← Sum.inr.inj h1, ← Sum.inr.inj h2] at h3
          exact h3 hfr)]
        exact hone (freeEnd Λ s e) fun e₁ he ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at he
          rcases he with rfl | rfl
          exacts [rfl, hfr.symm]
      have hcond : (∃ e₁ e₂, (.inr e : P ⊕ E) = .inr e₁ ∧ (.inr e' : P ⊕ E) = .inr e₂ ∧
          fullEnd Λ s e₁ = fullEnd Λ s e₂ ∧ freeEnd Λ s e₁ ≠ freeEnd Λ s e₂ ∧
            ν (freeEnd Λ s e₁) = true ∧ ν (freeEnd Λ s e₂) = true) ↔
          fullEnd Λ s e = fullEnd Λ s e' ∧
            (ν (freeEnd Λ s e) = true ∧ ν (freeEnd Λ s e') = true) := by
        constructor
        · rintro ⟨e₁, e₂, h1, h2, h3, h4, h5⟩
          rw [← Sum.inr.inj h1, ← Sum.inr.inj h2] at h3 h5
          exact ⟨h3, h5⟩
        · exact fun h ↦ ⟨e, e', rfl, rfl, h.1, hfr, h.2⟩
      have hint : ∀ ν : V → Bool, couplingEnergy b Λ plaq β t hm r {.inr e, .inr e'}
          (fillingState n E o s ν) - ∑ k ∈ ({.inr e, .inr e'} : Finset (P ⊕ E)),
            couplingEnergy b Λ plaq β t hm r {k} (fillingState n E o s ν) =
          linkInteraction b plaq β t hm r e e' (fillingState n E o s ν) := fun ν ↦ by
        rw [Finset.sum_pair (fun h ↦ hij h), linkInteraction]; ring
      simp only [hint, hcond]
      by_cases hff : fullEnd Λ s e = fullEnd Λ s e'
      · have hfill : ∀ (ν : V → Bool) (e₁ : E),
            (fillingState n E o s ν (.inr (freeEnd Λ s e₁))).2 = fill n (ν (freeEnd Λ s e₁)) :=
          fun ν e₁ ↦ by
            change fill n (s _ || ν _) = _
            rw [s_freeEnd hm.bipartite, Bool.false_or]
        have e1 : oneFilled (freeEnd Λ s e) (freeEnd Λ s e) = true := decide_eq_true rfl
        have e2 : oneFilled (freeEnd Λ s e) (freeEnd Λ s e') = false :=
          decide_eq_false (Ne.symm hfr)
        have e3 : oneFilled (freeEnd Λ s e') (freeEnd Λ s e') = true := decide_eq_true rfl
        have e4 : oneFilled (freeEnd Λ s e') (freeEnd Λ s e) = false := decide_eq_false hfr
        have key := hm.linkInteraction_second_difference hU hUl r hb hsp htr (β := β) (t := t) hQ
          hee hff hfr (y := fun i j ↦ fillingState n E o s (if i then if j then fun _ ↦ true else
            oneFilled (freeEnd Λ s e) else if j then oneFilled (freeEnd Λ s e') else fun _ ↦ false))
          (fun _ _ ↦ isFreeVacuum_fillingState _) (fun i j ↦ by
            rw [hfill]; cases i <;> cases j <;> simp [e1, e4])
          fun i j ↦ by rw [hfill]; cases i <;> cases j <;> simp [e2, e3]
        have h1 := nonlinearPart_eq_of_pair (g := fun ν ↦
          linkInteraction b plaq β t hm r e e' (fillingState n E o s ν)) hfr (fun ν ν' h1 h2 ↦ by
            have h3 : ∀ S ⊆ ({.inr e, .inr e'} : Finset (P ⊕ E)),
                couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν) =
                  couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν') := fun S hS ↦
              couplingEnergy_fillingState_congr r hm hU hUl hb htr S fun e₁ he ↦ by
                have h4 := hS he
                simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at h4
                rcases h4 with rfl | rfl
                exacts [h1, h2]
            rw [linkInteraction, linkInteraction, h3 _ subset_rfl, h3 _ (by simp), h3 _ (by simp)])
          (ν₂ := fun _ ↦ true) rfl rfl key ν
        rw [h1]
        simp only [hff, true_and]
        rfl
      · rw [ite_eq_right fun h ↦ hff h.1]
        have hdis : Disjoint (fermionSites (Λ := Λ) plaq (.inr e))
            (fermionSites plaq (.inr e')) := by
          rw [Finset.disjoint_left]
          rintro (e₁ | v) h1 h2
          · exact hee ((inl_mem_hopSites.1 h1).symm.trans (inl_mem_hopSites.1 h2))
          · rcases (inr_mem_hopSites_iff (s := s) v).1 h1 with h1 | h1 <;>
              rcases (inr_mem_hopSites_iff (s := s) v).1 h2 with h2 | h2
            · exact hff (h1.symm.trans h2)
            · exact fullEnd_ne_freeEnd hm.bipartite e e' (h1.symm.trans h2)
            · exact fullEnd_ne_freeEnd hm.bipartite e' e (h2.symm.trans h1)
            · exact hfr (h1.symm.trans h2)
        have h0 : ∀ ν : V → Bool,
            linkInteraction b plaq β t hm r e e' (fillingState n E o s ν) = 0 := fun ν ↦ by
          have h1 := effectiveTerms_add_of_disjoint (I := freeSupport) hm.pos
            (hm.eq_zero_or_le (n := n)) hdis
            (isSupportedIn_couplingFamily (b := b) (β := β) (t := t) r (.inr e))
            (isSupportedIn_couplingFamily (b := b) (β := β) (t := t) r (.inr e'))
          rw [linkInteraction, couplingEnergy, couplingEnergy, couplingEnergy,
            Finset.sum_pair (fun h ↦ hij h), Finset.sum_singleton, Finset.sum_singleton, h1,
            map_add]
          ring
        simp only [h0]
        simp [nonlinearPart]

variable (Λ s) in
/-- The number of the links from `z ∈ B` to full vertices of `A`. -/
def fullNeighbours (ν : V → Bool) (z : V) : ℕ :=
  (Finset.univ.filter fun e ↦ fullEnd Λ s e = z ∧ ν (freeEnd Λ s e) = true).card

/-- **The decomposition into single couplings and pairs.** The gauge group has a central element
that acts by a phase `ω ≠ 1` with `ω ^ N₀ = 1`. -/
theorem fillingEnergy_eq_sum_pairs [Fintype P] [DecidableEq P] (hsp : HasSimplePlaquettes plaq)
    {z₀ : G} {ω : ℂˣ} (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hω : ω ^ N₀ = 1) (hω1 : ω ≠ 1) (ν : V → Bool) :
    fillingEnergy b plaq β t r hm ν =
      ∑ i, couplingEnergy b Λ plaq β t hm r {i} (fillingState n E o s ν) +
        ∑ v ∈ Finset.powersetCard 2 Finset.univ,
          (couplingEnergy b Λ plaq β t hm r v (fillingState n E o s ν) -
            ∑ i ∈ v, couplingEnergy b Λ plaq β t hm r {i} (fillingState n E o s ν)) := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hav := fun {i : P ⊕ E} {S : Finset (P ⊕ E)} ↦
    isAveraged_coupling (m₀ := m₀) (Ji := Ji) (s := s) (β := β) (t := t) hl hU hUl r hsp
      (fun g e x ↦ (htr g e x).1) hb.vacuum hz₀ hN₀ hω hω1
      (isFreeVacuum_fillingState (n := n) (E := E) (o := o) (s := s) ν).link (i := i) (S := S)
  have h1 := effectiveTerms_sum_eq_pairs hm.pos (hm.eq_zero_or_le (n := n))
    (t := couplingFamily b Λ plaq β t r)
    (L := expectation (fillingState n E o s ν)) (fun i S hi hS ↦ hav hi (.inl hS)) fun v hv ↦ by
      by_cases h : ∃ p, .inl p ∈ v
      · obtain ⟨p, hp⟩ := h
        exact ⟨.inl p, hp, hav (Finset.notMem_erase _ _)
          (.inr ⟨by rw [Finset.card_erase_of_mem hp, hv], .inl ⟨p, rfl⟩⟩)⟩
      · obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < v.card)
        refine ⟨i, hi, hav (Finset.notMem_erase _ _)
          (.inr ⟨by rw [Finset.card_erase_of_mem hi, hv], .inr fun j hj ↦ ?_⟩)⟩
        rcases j with p | e
        · exact absurd ⟨p, Finset.mem_of_mem_erase hj⟩ h
        · exact ⟨e, rfl⟩
  have h2 : ∀ i, couplingEnergy b Λ plaq β t hm r {i} (fillingState n E o s ν) =
      expectation (fillingState n E o s ν) (effectiveTerms freeSupport hm.pos hm.eq_zero_or_le
        (couplingFamily b Λ plaq β t r i)) := fun i ↦ by
    rw [couplingEnergy, Finset.sum_singleton]
  simp only [h2]
  exact h1

/-- **The energy of a filling in the orders two to four** is a constant, a sum over the full
vertices, and the repulsion `W τ⁴` for every pair of links from a vertex of `B` to two full
vertices. The gauge group has a central element that acts by a phase `ω ≠ 1` with `ω ^ N₀ = 1`. -/
theorem fillingEnergy_eq [Fintype P] (hsp : HasSimplePlaquettes plaq)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {z₀ : G} {ω : ℂˣ}
    (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) (hω : ω ^ N₀ = 1)
    (hω1 : ω ≠ 1)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e') {θ : ℝ}
    (hθ : ∀ e, ‖t e‖ = θ) (ν : V → Bool) :
    fillingEnergy b plaq β t r hm ν = fillingEnergy b plaq β t r hm (fun _ ↦ false) +
      (∑ x, if ν x then fillingEnergy b plaq β t r hm (oneFilled x) -
        fillingEnergy b plaq β t r hm (fun _ ↦ false) else 0) +
      repulsion n (a₀ * C) m₀ * θ ^ 4 * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) := by
  classical
  have hdec := fillingEnergy_eq_sum_pairs r hm hU hUl hb htr (β := β) (t := t) hsp hz₀ hN₀ hω hω1
  -- the nonlinear parts
  have hsingle : ∀ i : P ⊕ E, nonlinearPart (fun ν ↦
      couplingEnergy b Λ plaq β t hm r {i} (fillingState n E o s ν)) ν = 0 := fun i ↦ by
    rcases i with p | e
    · exact nonlinearPart_const (fun ν ν' ↦ couplingEnergy_fillingState_congr r hm hU hUl hb htr _
        fun e he ↦ by simp at he) ν
    · exact nonlinearPart_eq_zero (freeEnd Λ s e) (fun ν ν' h ↦
        couplingEnergy_fillingState_congr r hm hU hUl hb htr _ fun e₁ he ↦ by
          simp only [Finset.mem_singleton, Sum.inr.injEq] at he
          rw [he, h]) ν
  let S : V → Finset (P ⊕ E) := fun z ↦
    (Finset.univ.filter fun e ↦ fullEnd Λ s e = z ∧ ν (freeEnd Λ s e) = true).map
      Function.Embedding.inr
  have hS : ∀ z i, i ∈ S z ↔ ∃ e, i = .inr e ∧ fullEnd Λ s e = z ∧ ν (freeEnd Λ s e) = true :=
    fun z i ↦ by
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.inr_apply]
      exact ⟨fun ⟨e, h, h'⟩ ↦ ⟨e, h'.symm, h⟩, fun ⟨e, h, h'⟩ ↦ ⟨e, h', h.symm⟩⟩
  set w := repulsion n (a₀ * C) m₀ * θ ^ 4 with hw
  have hpair : ∀ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (P ⊕ E)),
      nonlinearPart (fun ν ↦ couplingEnergy b Λ plaq β t hm r v (fillingState n E o s ν) -
        ∑ i ∈ v, couplingEnergy b Λ plaq β t hm r {i} (fillingState n E o s ν)) ν =
          ∑ z, if v ⊆ S z then w else 0 := fun v hv ↦ by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hv).2
    rw [nonlinearPart_pair r hm hU hUl hb htr hsp hQ hij ν]
    split_ifs with h
    · obtain ⟨e, e', rfl, rfl, h1, -, h3, h4⟩ := h
      rw [Finset.sum_eq_single (fullEnd Λ s e)]
      · rw [ite_eq_left]
        · change repulsion n (a₀ * C) m₀ * (‖t e‖ ^ 2 * ‖t e'‖ ^ 2) = w
          rw [hθ, hθ, hw]; ring
        · intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          exacts [(hS _ _).2 ⟨e, rfl, rfl, h3⟩, (hS _ _).2 ⟨e', rfl, h1.symm, h4⟩]
      · intro z _ hz
        refine ite_eq_right fun h5 ↦ hz ?_
        obtain ⟨e₁, h6, h7, -⟩ := (hS z _).1 (h5 (Finset.mem_insert_self _ _))
        rw [Sum.inr.inj h6, h7]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · symm
      refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h5 ↦ h ?_
      obtain ⟨e, rfl, h1, h2⟩ := (hS z _).1 (h5 (Finset.mem_insert_self _ _))
      obtain ⟨e', rfl, h3, h4⟩ := (hS z _).1 (h5 (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
      exact ⟨e, e', rfl, rfl, h1.trans h3.symm, fun h6 ↦ hij (by
        rw [hΛ e e' (h1.trans h3.symm) h6]), h2, h4⟩
  have key : nonlinearPart (fillingEnergy b plaq β t r hm) ν =
      w * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) := by
    rw [show fillingEnergy b plaq β t r hm = _ from funext hdec, nonlinearPart_add,
      nonlinearPart_sum, nonlinearPart_sum, Finset.sum_eq_zero fun i _ ↦ hsingle i, zero_add,
      Finset.sum_congr rfl hpair, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have h1 : (Finset.powersetCard 2 Finset.univ).filter (fun v ↦ v ⊆ S z) =
        Finset.powersetCard 2 (S z) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [h1, Finset.card_powersetCard, Finset.card_map]
    rfl
  rw [nonlinearPart] at key
  linarith

end MatterSites

end YangMills

end LGT

end
