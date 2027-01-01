/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexCoefficients
import LGTLean.Examples.FreeVertexSymmetry
import LGTLean.Reduction.EffectiveSecondOrder

/-!
# The energy of one full vertex to the second order

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`. A link with an
empty end in `A` has the energy `-N |t_e|² / (a₀ C + m₀)` by a hop and its return, and a link with a
full end none. There is no contribution of the third order, for all couplings together: a coupling
that occurs once averages to zero over the centre of the gauge group, and the energy of a single
hopping term does not depend on the phase of its amplitude. So the energy `κ₁` of one full vertex of
`A` with `q` links is

`|κ₁ - q N τ² / (a₀ C + m₀)| ≤ 6·10⁵ a⁴ J`

for hopping amplitudes of the absolute value `τ` and couplings of the size `a`
(`LGT.YangMills.MatterSites.abs_oneFilled_sub_second_le`). The fourth order is not computed.
-/

open LGT.Z2Chains (oneBit)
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
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

include hUl in
omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
include hU in
/-- The hopping term with the opposite amplitude. -/
theorem couplingFamily_neg (e : E) : couplingFamily b Λ plaq β (fun e ↦ -t e) r (.inr e) =
    -couplingFamily b Λ plaq β t r (.inr e) := by
  funext X
  rw [Pi.neg_apply, couplingFamily, couplingFamily]
  split_ifs
  · rw [quarkTerm_eq_parts hU hUl, quarkTerm_eq_parts hU hUl]
    simp only [Sum.elim_inr, star_neg, neg_smul, neg_add]
  · rw [neg_zero]

include hUl hb htr

/-- **One link in the orders two and three.** -/
theorem expectation_lowWords_hop [DecidableEq P] (hsp : HasSimplePlaquettes plaq)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (e : E) (ν : V → Bool) :
    expectation (fillingState n E o s ν) (lowWords freeSupport hm.pos (hm.eq_zero_or_le (n := n))
      (couplingFamily b Λ plaq β t r (.inr e))) =
      if ν (freeEnd Λ s e) = true then 0 else -(Fintype.card n * ‖t e‖ ^ 2 / (a₀ * C + m₀)) := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have : Nonempty κ := ⟨o⟩
  have h𝒞 := isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ) (o := o) hl hr hU r htr
  have hy := isFreeVacuum_fillingState (n := n) (E := E) (o := o) (s := s) ν
  set y := fillingState n E o s ν with hydef
  have hS := hm.isStar hU hUl r hb hsp (β := β) (t := t) hQ hy (z := fullEnd Λ s e)
    (S := {.inr e}) fun i hi ↦ ⟨e, Finset.mem_singleton.1 hi, rfl⟩
  have hsum : ∑ X, couplingFamily b Λ plaq β t r (.inr e) X =
      quarkTerm b Λ plaq β t r (.inr e) := by
    simp [couplingFamily]
  have hmem : ∀ X, couplingFamily b Λ plaq β t r (.inr e) X ∈ freeSpace b Λ o u Ji m₀ s r X :=
    fun X ↦ by
      have h1 := couplingFamily_mem (Λ := Λ) (o := o) (u := u) (Ji := Ji) (m₀ := m₀) (s := s)
        (β := β) (t := t) (plaq := plaq) hl hr hU r hUl {.inr e} X
      rwa [Finset.sum_singleton] at h1
  have h2 := expectation_wordTwo hm.pos (hm.eq_zero_or_le (n := n)) h𝒞 hmem hS.vacuum hS.pos
    fun x hx ↦ hS.energy (.inr e) (Finset.mem_singleton_self _) x (by rwa [hsum] at hx)
  have h3 : expectation y (wordThree freeSupport hm.pos (hm.eq_zero_or_le (n := n))
      (couplingFamily b Λ plaq β t r (.inr e)) (couplingFamily b Λ plaq β t r (.inr e))
        (couplingFamily b Λ plaq β t r (.inr e))) = 0 := by
    refine wordThree_eq_zero hm.pos (hm.eq_zero_or_le (n := n)) ?_
    have h4 := couplingEnergy_congr_norm r hm hU hUl hb htr (β := β) (t := t) (t' := fun e ↦ -t e)
      (plaq := plaq) (S := {.inr e}) (by simp) hy hΛ fun e ↦ norm_neg _
    rw [couplingEnergy, couplingEnergy, Finset.sum_singleton, Finset.sum_singleton,
      couplingFamily_neg r hU hUl] at h4
    exact h4
  rw [lowWords, map_add, h2, h3, add_zero, hsum, hm.sq_norm_hop_ketL2 hU hUl r hb hsp hQ hy,
    quarkSq_hop, hy.full _ (s_fullEnd hm.bipartite e), Finset.card_univ]
  have h5 : (y (.inr (freeEnd Λ s e))).2 = fill n (ν (freeEnd Λ s e)) := by
    change fill n (s _ || ν _) = _
    rw [s_freeEnd hm.bipartite, Bool.false_or]
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h5, card_fill]
  split_ifs
  · simp
  · rw [Nat.cast_zero]
    field_simp
    ring

/-- **The energy of one full vertex** with `q` links to the second order. -/
theorem abs_oneFilled_sub_second_le [Fintype P] [DecidableEq P] (hsp : HasSimplePlaquettes plaq)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {z₀ : G} {ω : ℂˣ}
    (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) (hω : ω ^ N₀ = 1)
    (hω1 : ω ≠ 1)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e') {θ : ℝ}
    (hθ : ∀ e, ‖t e‖ = θ) {τ : Finset (E ⊕ V) → ℝ} {a : ℝ}
    (hT : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
      (∑ i, couplingFamily b Λ plaq β t r i) τ) (hτ : HasWeight 4 τ a) (ha0 : 0 ≤ a) {x : V} {q : ℕ}
    (hq : (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q) :
    |fillingEnergy b plaq β t r hm (oneBit x) - fillingEnergy b plaq β t r hm (fun _ ↦ false) -
        q * (Fintype.card n * θ ^ 2 / (a₀ * C + m₀))| ≤ 6 * 10 ^ 5 * a ^ 4 * J := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have : Nonempty κ := ⟨o⟩
  let _ := rankOrder r
  have h𝒞 := isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ) (o := o) hl hr hU r htr
  have hh := hm.eq_zero_or_le (n := n)
  set F := ∑ i, couplingFamily b Λ plaq β t r i with hF
  -- the orders two and three
  have hlow : ∀ ν, expectation (fillingState n E o s ν) (lowWords freeSupport hm.pos hh F) =
      ∑ i, expectation (fillingState n E o s ν)
        (lowWords freeSupport hm.pos hh (couplingFamily b Λ plaq β t r i)) := fun ν ↦
    lowWords_sum_eq hm.pos hh fun i S hi hS ↦ isAveraged_coupling hl hU hUl r hsp
      (fun g e x ↦ (htr g e x).1) hb.vacuum hz₀ hN₀ hω hω1
      (isFreeVacuum_fillingState (n := n) (E := E) (o := o) (s := s) ν).link hi (.inl hS)
  -- a plaquette does not see the filling
  have hplaq : ∀ p, expectation (fillingState n E o s (oneBit x))
      (lowWords freeSupport hm.pos hh (couplingFamily b Λ plaq β t r (.inl p))) =
        expectation (fillingState n E o s fun _ ↦ false)
          (lowWords freeSupport hm.pos hh (couplingFamily b Λ plaq β t r (.inl p))) := fun p ↦ by
    have h1 : ∀ X, lowWords freeSupport hm.pos hh (couplingFamily b Λ plaq β t r (.inl p)) X ∈
        freeSpace b Λ o u Ji m₀ s r X := lowWords_mem hm.pos hh h𝒞 fun X ↦ by
      have h1 := couplingFamily_mem (Λ := Λ) (o := o) (u := u) (Ji := Ji) (m₀ := m₀) (s := s)
        (β := β) (t := t) (plaq := plaq) hl hr hU r hUl {.inl p} X
      rwa [Finset.sum_singleton] at h1
    have h2 := (isSupportedIn_couplingFamily (b := b) (β := β) (t := t) (plaq := plaq) r
      (.inl p)).lowWords (I := freeSupport) hm.pos hh
    refine Finset.sum_congr rfl fun X _ ↦ congrArg Complex.re ?_
    by_cases hX : X ⊆ fermionSites (Λ := Λ) plaq (.inl p)
    · refine apply_self_congr ((mem_freeSpace r).1 (h1 X)).1 fun c hc ↦ ?_
      obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 (hX hc)
      rfl
    · rw [h2 X hX]; rfl
  have hdiff : expectation (fillingState n E o s (oneBit x)) (lowWords freeSupport hm.pos hh F) -
      expectation (fillingState n E o s fun _ ↦ false) (lowWords freeSupport hm.pos hh F) =
        q * (Fintype.card n * θ ^ 2 / (a₀ * C + m₀)) := by
    rw [hlow, hlow, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.sum_congr rfl fun p _ ↦ hplaq p, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← hq, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [expectation_lowWords_hop r hm hU hUl hb htr hsp hQ hΛ,
      expectation_lowWords_hop r hm hU hUl hb htr hsp hQ hΛ, hθ]
    by_cases he : freeEnd Λ s e = x
    · rw [ite_eq_left (show oneBit x (freeEnd Λ s e) = true from decide_eq_true he),
        ite_eq_right Bool.false_ne_true, ite_eq_left he]
      ring
    · rw [ite_eq_right (show ¬oneBit x (freeEnd Λ s e) = true from fun h ↦
        he (of_decide_eq_true h)), ite_eq_right Bool.false_ne_true, ite_eq_right he, sub_self]
  -- the fourth order
  obtain ⟨w, hw, hwt⟩ := HasSize.wordFour (c := 4) (δ := 1) h𝒞 hm.pos hh ⟨τ, hT, hτ⟩ ha0 one_pos
    (by norm_num)
  have hfour := abs_expectation_oneFilled_sub_le r hm hw.mem hw.nonneg
    (fun X ↦ norm_patternPart_le hm.pos.le (hw.column X)) hwt (by norm_num) x
  have hE : ∀ ν, fillingEnergy b plaq β t r hm ν =
      expectation (fillingState n E o s ν) (lowWords freeSupport hm.pos hh F) +
        expectation (fillingState n E o s ν) (wordFour freeSupport hm.pos hh F F F F) := fun ν ↦ by
    rw [← map_add, ← effectiveTerms_eq_lowWords]
    rfl
  rw [hE, hE, ← hdiff]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hfour.trans (le_of_eq ?_))
  · ring
  · rw [div_one]; ring

end MatterSites

end YangMills

end LGT

end
