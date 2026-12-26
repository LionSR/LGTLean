/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexDensity

/-!
# The coefficients of the energy of a filling

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`.

* If the energy of one full vertex is the same for all vertices of `A`, the energy of a filling in
  the orders two to four is `Φ₀ + κ₁ K + W ∑_z n_z (n_z - 1) / 2`, with `K` the number of the full
  vertices of `A` (`LGT.YangMills.MatterSites.exists_hasFillingEnergy`). The number `κ₁` is not
  computed here.
* `|κ₁| ≤ 13 a J`, with `a` the size of the couplings
  (`LGT.YangMills.MatterSites.abs_fillingEnergy_oneFilled_sub_le`): the effective terms on the sets
  that do not contain the vertex do not change.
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
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

omit [DecidableEq E] [Fintype E] in
/-- A vertex of `B` is full in every filling. -/
theorem fillingState_oneFilled {x : V} (hx : s x = true) :
    fillingState n E o s (oneFilled x) = fillingState n E o s fun _ ↦ false := by
  funext c'
  rcases c' with e | v
  · rfl
  · change (o, fill n (s v || oneFilled x v)) = (o, fill n (s v || false))
    by_cases h : v = x
    · rw [h, hx, Bool.true_or, Bool.true_or]
    · rw [show oneFilled x v = false from decide_eq_false h]

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

include hUl hb htr

/-- **The energy of a filling**, if all vertices of `A` are equivalent. -/
theorem exists_hasFillingEnergy [Fintype P] (hsp : HasSimplePlaquettes plaq)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {z₀ : G} {ω : ℂˣ}
    (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) (hω : ω ^ N₀ = 1)
    (hω1 : ω ≠ 1)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e') {θ : ℝ}
    (hθ : ∀ e, ‖t e‖ = θ) (heq : ∀ x x', s x = false → s x' = false →
      fillingEnergy b plaq β t r hm (oneFilled x) = fillingEnergy b plaq β t r hm (oneFilled x'))
    (hm₀ : 0 ≤ m₀) {x₀ : V} (hx₀ : s x₀ = false) :
    HasFillingEnergy r hm b plaq β t
      (fillingEnergy b plaq β t r hm (oneFilled x₀) - fillingEnergy b plaq β t r hm fun _ ↦ false)
      (repulsion n (a₀ * C) m₀ * θ ^ 4) where
  eq ν := by
    have h1 := fillingEnergy_eq r hm hU hUl hb htr (β := β) (t := t) hsp hQ hz₀ hN₀ hω hω1 hΛ hθ ν
    refine h1.trans ?_
    congr 2
    rw [freeNumber, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : s x = true
    · have h2 : fillingEnergy b plaq β t r hm (oneFilled x) =
          fillingEnergy b plaq β t r hm fun _ ↦ false := by
        rw [fillingEnergy, fillingEnergy, fillingState_oneFilled hx]
      rw [h2, sub_self, ite_self, ite_eq_right (by rw [hx]; simp), mul_zero]
    · rw [Bool.not_eq_true] at hx
      rw [heq x x₀ hx hx₀]
      by_cases hν : ν x = true
      · rw [ite_eq_left hν, ite_eq_left ⟨hx, hν⟩, mul_one]
      · rw [ite_eq_right hν, ite_eq_right fun h ↦ hν h.2, mul_zero]
  nonneg := by
    have h1 : 0 < a₀ * C := mul_pos hm.coupling_pos hm.flux_pos
    rw [repulsion]
    positivity

/-- **The energy of one full vertex** is at most `13 a J`. -/
theorem abs_fillingEnergy_oneFilled_sub_le [Fintype P] (hsp : HasSimplePlaquettes plaq)
    {τ : Finset (E ⊕ V) → ℝ} {a : ℝ}
    (hT : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
      (∑ i, couplingFamily b Λ plaq β t r i) τ) (hτ : HasWeight 4 τ a) (ha0 : 0 < a)
    (ha : a ≤ 1 / 400) (x : V) :
    |fillingEnergy b plaq β t r hm (oneFilled x) - fillingEnergy b plaq β t r hm fun _ ↦ false| ≤
      13 * a * J := by
  classical
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have h𝒞 := isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ) (o := o) hl hr hU r htr
  set F := effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
    (∑ i, couplingFamily b Λ plaq β t r i) with hF
  have hmem : ∀ X, F X ∈ freeSpace b Λ o u Ji m₀ s r X :=
    effectiveTerms_mem h𝒞 hm.pos hm.eq_zero_or_le
      (couplingFamily_mem hl hr hU r hUl Finset.univ)
  obtain ⟨hTP, hT₀⟩ := patternPart_couplingFamily r hm hU hUl hb hsp (β := β) (t := t)
  obtain ⟨w, hw0, hw, hwt⟩ := exists_norm_patternPart_effectiveTerms_le (c := 4) (δ := 1) h𝒞 hm.pos
    (hm.eq_zero_or_le (n := n)) hT (isSelfAdjoint_couplingFamily hU r hUl Finset.univ) hTP hT₀ hτ
    ha0.le one_pos ha (by norm_num)
  have hvac : ∀ ν i, freeEnergy (n := n) o u s m₀ Ji i (fillingState n E o s ν) = 0 := fun ν i ↦
    (isFreeVacuum_fillingState ν).freeEnergy_eq_zero hm.vacuum i
  -- one term
  have hval : ∀ X ν, |(F X (ketL2 (fillingState n E o s ν)) (fillingState n E o s ν)).re| ≤
      w X * J := fun X ν ↦ by
    set z := fillingState n E o s ν with hz
    have h0 := patternCut_ketL2_of_forall (I := freeSupport) (hvac ν) X
    have h1 : patternPart (freeEnergy o u s m₀ Ji) freeSupport X (F X) (ketL2 z) z =
        F X (ketL2 z) z := by
      change patternCut (freeEnergy o u s m₀ Ji) freeSupport X
        (F X (patternCut (freeEnergy o u s m₀ Ji) freeSupport X (ketL2 z))) z = _
      rw [h0, patternCut, labelCut_apply, ite_eq_left (energyLabel_eq_zero_of_forall (hvac ν) X)]
    rw [← h1]
    refine (Complex.abs_re_le_norm _).trans ((lp.norm_apply_le_norm two_ne_zero _ _).trans ?_)
    refine ((patternPart _ _ X (F X)).le_opNorm _).trans ?_
    rw [LocalCutoff.norm_ketL2_eq_one, mul_one]
    exact hw X
  have hsum : fillingEnergy b plaq β t r hm (oneFilled x) -
      fillingEnergy b plaq β t r hm (fun _ ↦ false) = ∑ X with (.inr x : E ⊕ V) ∈ X,
        ((F X (ketL2 (fillingState n E o s (oneFilled x))) (fillingState n E o s (oneFilled x))).re -
          (F X (ketL2 (fillingState n E o s fun _ ↦ false)) (fillingState n E o s fun _ ↦ false)).re)
          := by
    have h1 : ∀ ν, fillingEnergy b plaq β t r hm ν =
        ∑ X, (F X (ketL2 (fillingState n E o s ν)) (fillingState n E o s ν)).re := fun ν ↦ rfl
    rw [h1, h1, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun X _ hX ↦ ?_).symm
    have hX' : (.inr x : E ⊕ V) ∉ X := fun h ↦ hX (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [apply_self_congr ((mem_freeSpace r).1 (hmem X)).1 (x' := fillingState n E o s fun _ ↦ false)
      fun c' hc' ↦ ?_, sub_self]
    rcases c' with e | v
    · rfl
    · have h2 : v ≠ x := fun h ↦ hX' (h ▸ hc')
      change (o, fill n (s v || oneFilled x v)) = (o, fill n (s v || false))
      rw [show oneFilled x v = false from decide_eq_false h2]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ X with (.inr x : E ⊕ V) ∈ X, 2 * (w X * J) := Finset.sum_le_sum fun X _ ↦
        (abs_sub _ _).trans (by linarith [hval X (oneFilled x), hval X fun _ ↦ false])
    _ = 2 * J * ∑ X with (.inr x : E ⊕ V) ∈ X, w X := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun X _ ↦ by ring
    _ ≤ 2 * J * (6 * a + 2 * 10 ^ 9 * (a / 1) ^ 4 * a) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [hm.pos])
        have h1 := hwt (.inr x)
        rw [mul_one, sub_self] at h1
        simpa only [zero_mul, Real.exp_zero, one_mul] using h1
    _ ≤ _ := by
        have ha4 : a ^ 4 ≤ (1 / 400) ^ 4 := pow_le_pow_left₀ ha0.le ha 4
        have h2 : 2 * (6 * a + 2 * 10 ^ 9 * (a / 1) ^ 4 * a) ≤ 13 * a := by
          rw [div_one]
          nlinarith
        nlinarith [hm.pos]

end MatterSites

end YangMills

end LGT

end
