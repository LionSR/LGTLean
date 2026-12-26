/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexBounds
import LGTLean.Examples.MatterClustering
import LGTLean.Reduction.EffectiveVacua

/-!
# The energies of fermions with a free sublattice, in the fourth order

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, for a gauge group
whose centre contains a primitive `N`-th root of unity, `N ≥ 3`, and matrices of determinant one.
On the gauge-invariant states with a given number of fermions there is a unitary operator that
brings the Hamiltonian to the energies `Φ(ν)` of the fillings in the orders two to four, up to an
error of the fifth order for each site (`LGT.YangMills.MatterSites.exists_form_fillings`):

* `H` is at least `(1 - 137 a) H₀ + Φ(ν)` in the rotated configurations, where `ν` is the filling of
  the configuration, `H₀` its energy without couplings, and `a` the size of the couplings;
* for every filling `ν` there is a state with the energy at most `Φ(ν)`.

This is `LGT.PatternGap.exists_effective_energy` with the hypotheses proved in
`LGTLean/Examples/FreeVertexBounds.lean`.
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

/-- The sum over the sets with a given site in their neighbourhood. -/
theorem sum_withLinks_le {w : Finset (E ⊕ V) → ℝ} {a : ℝ} (hw0 : ∀ X, 0 ≤ w X)
    (hw : HasWeight 0 w a) (c : E ⊕ V) : ∑ X with {c} ⊆ withLinks Λ X, w X ≤ 3 * a := by
  have hw' : ∀ c, ∑ X with c ∈ X, w X ≤ a := fun c ↦ by
    have h := hw c
    simpa only [zero_mul, Real.exp_zero, one_mul] using h
  have ha : 0 ≤ a := (Finset.sum_nonneg fun X _ ↦ hw0 X).trans (hw' c)
  rcases c with e | v
  · have h1 : (Finset.univ.filter fun X ↦ {.inl e} ⊆ withLinks Λ X) ⊆
        (Finset.univ.filter fun X ↦ (.inl e : E ⊕ V) ∈ X) ∪
          ((Finset.univ.filter fun X ↦ (.inr (Λ.src e) : E ⊕ V) ∈ X) ∪
            Finset.univ.filter fun X ↦ (.inr (Λ.dst e) : E ⊕ V) ∈ X) := fun X hX ↦ by
      have h2 := Finset.singleton_subset_iff.1 (Finset.mem_filter.1 hX).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.1 h2 with h2 | h2
      · exact .inl h2
      · obtain ⟨e', h3, h4⟩ := Finset.mem_map.1 h2
        obtain rfl : e' = e := Sum.inl.inj h4
        exact .inr (Finset.mem_filter.1 h3).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun X _ _ ↦ hw0 X).trans ?_
    have h3 : ∀ S S' : Finset (Finset (E ⊕ V)), ∑ X ∈ S ∪ S', w X ≤ ∑ X ∈ S, w X + ∑ X ∈ S', w X :=
      fun S S' ↦ by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun X _ ↦ hw0 X)
    refine (h3 _ _).trans ((add_le_add_right (h3 _ _) _).trans ?_)
    linarith [hw' (.inl e), hw' (.inr (Λ.src e)), hw' (.inr (Λ.dst e))]
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun X hX ↦ ?_) fun X _ _ ↦ hw0 X)
      ((hw' (.inr v)).trans (by linarith))
    have h2 := Finset.singleton_subset_iff.1 (Finset.mem_filter.1 hX).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 h2 with h2 | h2
    · exact h2
    · obtain ⟨e', -, h4⟩ := Finset.mem_map.1 h2
      cases h4

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] in
/-- The states with a given number of fermions form a closed subspace. -/
theorem isClosed_numberSubspace (M₁ : ℕ) :
    IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := by
  have h1 : (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) =
        ⋂ k, ⋂ _ : totalNumber Finset.card k ≠ M₁, {ψ | ⟪ketL2 k, ψ⟫_ℂ = 0} := by
    ext ψ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, inner_ketL2]
    rfl
  rw [h1]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))
  {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)

include hm hUl hb

/-- **The couplings have no elements between the states without energy**, and none of them is
on the empty set. -/
theorem patternPart_couplingFamily [Fintype P] (hsp : HasSimplePlaquettes plaq) :
    (∀ X, patternPart (freeEnergy o u s m₀ Ji) freeSupport X
      ((∑ i, couplingFamily b Λ plaq β t r i) X) = 0) ∧
        (∑ i, couplingFamily b Λ plaq β t r i) ∅ = 0 := by
  have hTX : ∀ X, X ∉ Set.range (fermionSites (Λ := Λ) plaq) →
      (∑ i, couplingFamily b Λ plaq β t r i) X = 0 := fun X hX ↦ by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hX ⟨i, h⟩
  have hTP : ∀ X, patternPart (freeEnergy o u s m₀ Ji) freeSupport X
      ((∑ i, couplingFamily b Λ plaq β t r i) X) = 0 := fun X ↦ by
    have h1 : ∀ i, patternPart (freeEnergy o u s m₀ Ji) freeSupport X
        (couplingFamily b Λ plaq β t r i X) = 0 := fun i ↦ by
      rw [couplingFamily]
      split_ifs with h
      · subst h
        exact hm.patternPart_quarkTerm hU hUl r hb hsp i
      · rw [patternPart, mul_zero, zero_mul]
    rw [Finset.sum_apply, patternPart, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦ h1 i
  have hT₀ : (∑ i, couplingFamily b Λ plaq β t r i) ∅ = 0 := hTX _ (by
    rintro ⟨i, hi⟩
    rcases i with p | e
    · have h1 := hsp.four_le p
      have h2 := Finset.map_eq_empty.1 hi
      rw [h2] at h1
      simp at h1
    · have h1 : (.inl e : E ⊕ V) ∈ hopSites Λ e := inl_mem_hopSites.2 rfl
      have h2 : hopSites Λ e = ∅ := hi
      rw [h2] at h1
      exact absurd h1 (Finset.notMem_empty _))
  exact ⟨hTP, hT₀⟩

include htr hζ hz₀

/-- **The energies in the fourth order** on the gauge-invariant states with `M₁` fermions. The
couplings are a family of the size `a ≤ 1/400` with the weight `e^{4 |X|}`. -/
theorem exists_form_fillings [Fintype P] (hN : 3 ≤ Fintype.card n)
    (hsp : HasSimplePlaquettes plaq) {τ : Finset (E ⊕ V) → ℝ} {a : ℝ}
    (hT : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
      (∑ i, couplingFamily b Λ plaq β t r i) τ) (hτ : HasWeight 4 τ a) (ha0 : 0 < a)
    (ha : a ≤ 1 / 400) (M₁ : ℕ) {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))}
    (hK : K = physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
      numberSubspace κ V E Finset.card M₁) :
    ∃ U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)),
      (∀ ψ ∈ K, U ψ ∈ K) ∧ (∀ ψ ∈ K, star U ψ ∈ K) ∧
      (∀ ψ ∈ K, ∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
        (∀ x, φ x = ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x) →
        (Summable fun x ↦ (∑ i, freeEnergy o u s m₀ Ji i x) * ‖U ψ x‖ ^ 2) ∧
        (1 - 137 * a) * ∑' x, (∑ i, freeEnergy o u s m₀ Ji i x) * ‖U ψ x‖ ^ 2 +
          ∑' y, fillingEnergy b plaq β t r hm (fillingOf y) * ‖U ψ y‖ ^ 2 -
          3 * 10 ^ 9 * a ^ 5 * J * Fintype.card (E ⊕ V) * ‖ψ‖ ^ 2 ≤
            (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re) ∧
      ∀ ν, ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
        (∀ x, φ x = ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) *
          (star U (ketL2 (fillingState n E o s ν))) x) ∧
        (⟪star U (ketL2 (fillingState n E o s ν)),
          φ + (∑ i, quarkTerm b Λ plaq β t r i) (star U (ketL2 (fillingState n E o s ν)))⟫_ℂ).re ≤
          fillingEnergy b plaq β t r hm ν + 3 * 10 ^ 9 * a ^ 5 * J * Fintype.card (E ⊕ V) := by
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hvac : ∀ ν i, freeEnergy (n := n) o u s m₀ Ji i (fillingState n E o s ν) = 0 := fun ν i ↦
    (isFreeVacuum_fillingState ν).freeEnergy_eq_zero hm.vacuum i
  obtain ⟨hTP, hT₀⟩ := patternPart_couplingFamily r hm hU hUl hb hsp (β := β) (t := t)
  have ha4 : a ^ 4 ≤ (1 / 400) ^ 4 := pow_le_pow_left₀ ha0.le ha 4
  obtain ⟨U, hU0, hU1, hU2, hU3, hU4⟩ := exists_effective_energy (c := 4) (δ := 1)
    (A := 3 * (6 * a + 2 * 10 ^ 9 * a ^ 4 * a)) (N := withLinks Λ)
    (isPatternSpace_free hl hr hU r htr) hm.pos (hm.eq_zero_or_le (n := n)) freeSupport_nonempty hT
    (isSelfAdjoint_couplingFamily hU r hUl Finset.univ) hTP hT₀ hτ ha0 one_pos ha (by norm_num)
    subset_withLinks (fun w hw0 hw i ↦ sum_withLinks_le hw0 (by
      rwa [mul_one, sub_self, div_one] at hw) (freeSite i)) (K := K)
    (by rw [hK]; exact isClosed_physicalSubspace.inter (isClosed_numberSubspace M₁))
    (fun X O hO ψ hψ ↦ by
      rw [hK] at hψ ⊢
      exact ⟨freeSpace_apply_mem_physicalSubspace hl hr hU r hO hψ.1,
        freeSpace_apply_mem_numberSubspace hl r hO hψ.2⟩)
    (z := fun y ↦ fillingState n E o s (fillingOf y)) (fun y i ↦ hvac _ i)
    (fun X O hO χ hχ y hy h0 ↦ apply_self_congr ((mem_freeSpace r).1 hO).1 fun c hc ↦
      eq_fillingState_of_mem hm hU hb hζ hz₀ (by rw [hK] at hχ; exact hχ.1) hy h0 hc)
    fun X χ hχ x y hx hy hx0 hy0 hxy ↦ effectiveTerms_apply_eq_zero r hm hU hb hζ hz₀ hN hUl htr
      (by rw [hK] at hχ; exact hχ.1) (by rw [hK] at hχ; exact hχ.1) hx hy hx0 hy0 hxy
  have hsum : ∑ X, (∑ i, couplingFamily b Λ plaq β t r i) X = ∑ i, quarkTerm b Λ plaq β t r i :=
    sum_couplingFamily_apply r Finset.univ
  have herr : 3 * 10 ^ 9 * (a / 1) ^ 4 * a * J * (Fintype.card (E ⊕ V) : ℝ) =
      3 * 10 ^ 9 * a ^ 5 * J * Fintype.card (E ⊕ V) := by rw [div_one]; ring
  rw [hsum, herr] at hU3 hU4
  refine ⟨U, hU0, hU1, hU2, fun ψ hψ φ hφ ↦ ?_, fun ν ↦ hU4 _ (hvac ν)⟩
  obtain ⟨h1, h2⟩ := hU3 ψ hψ φ hφ
  refine ⟨h1, le_trans ?_ h2⟩
  refine sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun x ↦
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ hm.nonneg i x) (sq_nonneg _))) le_rfl) _
  nlinarith

end MatterSites

end YangMills

end LGT

end
