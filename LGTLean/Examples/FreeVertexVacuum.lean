/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexScaleSpace
import LGTLean.Reduction.DiagonalPenalty
import LGTLean.Reduction.EffectiveStages
import LGTLean.Reduction.VacuumTransport

/-!
# The uniform ground states of a free sublattice with a chemical potential

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, for a gauge group
whose centre contains a primitive `N`-th root of unity, `N ≥ 3`, and matrices of determinant one,
with a chemical potential `ξ`. Suppose that the energies `Φ(ν)` of the fillings of `A` in the orders
two to four, with the chemical potential, are

`Φ(ν) - ξ N K(ν) = const + D₁ m + W ∑_z m_z (m_z - 1) / 2`,

`m` the number of the vertices of `A` whose filling is not `g`, and `m_z` that of the links from `z`
to such vertices. If the terms of the fifth order are small compared to `D₁` and `W`, the
Hamiltonian has on the gauge-invariant states, for all numbers of fermions together, one ground
state with the gap `(1 - ε) D₁`, and it has exactly the number of fermions of the uniform state `g`
(`LGT.YangMills.MatterSites.exists_uniform_groundState`). The bounds do not depend on the volume.

The proof is a change of scale. Four local Schrieffer–Wolff steps leave terms of the fifth order
apart from the energies `Φ(ν)`. These become the energies of a second problem of the same kind,
which has the uniform state as its only configuration without energy.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Model

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {Ji m₀ : ℝ} {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ} {g : Bool} {D₁ W : ℝ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {J : ℝ}
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Fintype V] [LinearOrder n] in
/-- The energies of the second scale are not negative. -/
theorem scaleEnergy_nonneg (hD₁ : 0 ≤ D₁) (hW : 0 ≤ W) (i : V ⊕ V) (x : E ⊕ V → κ × Finset n) :
    0 ≤ scaleEnergy Λ s g D₁ W i x := by
  rcases scaleEnergy_eq_zero_or_le (Λ := Λ) (s := s) (g := g) le_rfl hD₁ hW i x with h | h
  exacts [h.ge, h]

include hm in
omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The spectral gap of the energies of both scales.** -/
theorem IsFreeModel.le_sum_energies (hD₁ : 0 < D₁) (hDJ : D₁ ≤ J) (hW : 0 ≤ W)
    {x : E ⊕ V → κ × Finset n} (hx : x ≠ uniformState n E o s g) :
    D₁ ≤ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x := by
  have hnn : ∀ i, 0 ≤ Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x := by
    rintro (i | i)
    · exact hm.nonneg i x
    · rcases scaleEnergy_eq_zero_or_le (Λ := Λ) (s := s) (g := g) le_rfl hD₁.le hW i x with h | h
      exacts [h.ge, h]
  suffices h : ∃ i, D₁ ≤ Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x by
    obtain ⟨i, hi⟩ := h
    exact hi.trans (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i))
  have hoff : ∀ v, s v = false → isOff g x v = true →
      D₁ ≤ Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) (.inr (.inl v)) x :=
    fun v h1 h2 ↦ (ite_eq_left (show s v = false ∧ isOff g x v = true from ⟨h1, h2⟩)).ge
  obtain ⟨i, hi⟩ : ∃ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x ≠ 0 := by
    by_contra! h
    exact hx (funext fun c ↦ hm.eq_uniformState hD₁.ne' Finset.univ x (fun i _ ↦ h i) c
      (Finset.mem_univ c))
  rcases i with i | v | z
  · exact ⟨.inl i, hDJ.trans ((hm.eq_zero_or_le i x).resolve_left hi)⟩
  · refine ⟨.inr (.inl v), ?_⟩
    by_cases h : s v = false ∧ isOff g x v = true
    · exact hoff v h.1 h.2
    · exact absurd (ite_eq_right h) hi
  · have h1 : fullNeighbours Λ s (isOff g x) z ≠ 0 := fun h ↦ hi (by
      change W * ((fullNeighbours Λ s (isOff g x) z).choose 2 : ℝ) = 0
      rw [h]; simp)
    obtain ⟨e, he⟩ := Finset.card_ne_zero.1 h1
    exact ⟨.inr (.inl (freeEnd Λ s e)), hoff _ (s_freeEnd hm.bipartite e)
      (Finset.mem_filter.1 he).2.2⟩

omit [LinearOrder n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq E] in
/-- The deviations in the state of a filling. -/
theorem isOff_fillingState [Nonempty n] (ν : V → Bool) {v : V} (hv : s v = false) :
    isOff g (fillingState n E o s fun v ↦ ν v ^^ g) v = ν v := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  change decide ((fill n (s v || (ν v ^^ g))).card ≠ patternCard n g) = ν v
  rw [hv, Bool.false_or, card_fill, patternCard]
  cases ν v <;> cases g <;> simp [hN, hN.symm]

include hm in
omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The energies of both scales in the state of a filling.** -/
theorem IsFreeModel.sum_energies_fillingState [Nonempty n] (ν : V → Bool) :
    ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i
      (fillingState n E o s fun v ↦ ν v ^^ g) =
        D₁ * freeNumber s ν + W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) := by
  have h1 : ∑ i, freeEnergy (n := n) o u s m₀ Ji i (fillingState n E o s fun v ↦ ν v ^^ g) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (isFreeVacuum_fillingState _).freeEnergy_eq_zero hm.vacuum i
  have h2 : freeNumber s (isOff g (fillingState n E o s fun v ↦ ν v ^^ g)) = freeNumber s ν :=
    congrArg Finset.card (Finset.filter_congr fun v _ ↦ and_congr_right fun hv ↦ by
      rw [isOff_fillingState ν hv])
  have h3 : ∀ z, fullNeighbours Λ s (isOff g (fillingState n E o s fun v ↦ ν v ^^ g)) z =
      fullNeighbours Λ s ν z := fun z ↦
    congrArg Finset.card (Finset.filter_congr fun e _ ↦ and_congr_right fun _ ↦ by
      rw [isOff_fillingState ν (s_freeEnd hm.bipartite e)])
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h1, zero_add, sum_scaleEnergy, h2]
  simp only [h3]

end Model

/-- **The terms at the second scale.** The constants depend on the number `N`, the largest number
`q` of links at a vertex, and the size `a₃`. The hypotheses are those of
`LGT.YangMills.MatterSites.exists_uniform_groundState`, without the form of the energies of the
fillings. After a unitary transformation the Hamiltonian is on the gauge-invariant states
`H₀ + ∑_Y V_Y + Φ(ν) + ξ (n - N K(ν))`, `ν` the filling of the configuration, and the terms `V_Y`
have the size `a₃` relative to the energies of both scales. -/
theorem exists_scaled_terms {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {a₃ : ℝ} (ha₃0 : 0 < a₃) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      HasSimplePlaquettes plaq →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {g : Bool} {ξ D₁ W : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < D₁ → D₁ ≤ J → 0 < W →
      a ^ 5 * J ≤ a₁ * D₁ → a ^ 5 * J ≤ a₁ * W →
      ∃ (U T' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (Vt : Finset (E ⊕ V) →
          ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (v : Finset (E ⊕ V) → ℝ),
        IsBoundedFamily (Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W))
          (Sum.elim freeSupport (scaleSupport Λ s)) (min D₁ W)
            (scaleSpace b Λ o u Ji m₀ s g D₁ W r) Vt v ∧
        (∀ Y, IsSelfAdjoint (Vt Y)) ∧ HasWeight 1 v a₃ ∧
        IsEquivalent (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) U
          (∑ i, quarkTerm b Λ plaq β t r i) T' ∧
        (∀ F : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)),
          IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
          (∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F, A ψ ∈ F) →
          (∀ ψ ∈ F, U ψ ∈ F) ∧ ∀ ψ ∈ F, star U ψ ∈ F) ∧
        ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          ∀ x, T' ψ x = (∑ Y, Vt Y) ψ x +
            ((fillingEnergy b plaq β t r hm (nearFilling g x) +
              ξ * ((totalNumber Finset.card x : ℝ) -
                Fintype.card n * fullNumber s (nearFilling g x)) : ℝ) : ℂ) * ψ x := by
  -- the constants
  set M := Fintype.card n + 1 with hM
  set c' : ℝ := 1 + 2 * Real.log M with hc'
  have hlog : 0 ≤ Real.log M := Real.log_natCast_nonneg _
  set R : ℕ := 1 + q + (1 + q) * (1 + q) with hR
  set c₁ : ℝ := R * c' with hc₁
  have hc'0 : 0 ≤ c' := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  set m : ℕ := 3 + (1 + q) * (1 + q) with hmdef
  have hm1 : (1 : ℝ) ≤ m := by rw [hmdef]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
  set S : ℝ := m * (Real.exp c₁ + 3 * 10 ^ 11) with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min (1 / 10 ^ 4) (a₃ / S), c₁ + 8, lt_min (by norm_num) (by positivity), by positivity,
    min_le_left _ _, ?_⟩
  set a₁ := min (1 / 10 ^ 4) (a₃ / S) with ha₁
  have ha₁0 : 0 < a₁ := lt_min (by norm_num) (by positivity)
  have ha₁S : S * a₁ ≤ a₃ := by
    calc S * a₁ ≤ S * (a₃ / S) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS0.le
      _ = a₃ := by field_simp
  intro V E P _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hsp hq τ a hTb hτ ha0 ha g ξ D₁ W
    hξ hD₁ hDJ hW haD haW
  classical
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hJ := hmod.pos
  have ha4 : a ≤ 1 / 10 ^ 4 := ha.trans (min_le_left _ _)
  have ha4' : a ^ 4 ≤ (1 / 10 ^ 4) ^ 4 := pow_le_pow_left₀ ha0 ha4 4
  -- the first scale
  have h𝒞 := isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ) (o := o) hl hr hU r htr
  obtain ⟨hTP, hT₀⟩ := patternPart_couplingFamily r hmod hU hUl hb hsp (β := β) (t := t)
  have hTs := isSelfAdjoint_couplingFamily hU r hUl (Finset.univ : Finset (P ⊕ E)) (b := b)
    (Λ := Λ) (plaq := plaq) (β := β) (t := t)
  set F := effectiveTerms freeSupport hJ (hmod.eq_zero_or_le (n := n))
    (∑ i, couplingFamily b Λ plaq β t r i) with hF
  obtain ⟨U, T', L, τ', k, ℓ, hs, hL, hℓ0, hℓ, hℓw, hUeq, hUF, -⟩ := exists_effective_stage (δ := 1)
    h𝒞 hJ (hmod.eq_zero_or_le (n := n)) hTb hTs hTP hT₀ hτ ha0 one_pos ha4 (by linarith)
  obtain ⟨w, hw0, hw, hww⟩ := exists_norm_patternPart_effectiveTerms_le (δ := 1) h𝒞 hJ
    (hmod.eq_zero_or_le (n := n)) hTb hTs hTP hT₀ hτ ha0 one_pos (by linarith) (by linarith)
  rw [show c₁ + 8 - 8 * 1 = c₁ by ring] at hs hℓw
  have hww' : HasWeight c₁ w (7 * a) := hww.mono hw0 (by linarith) (by rw [div_one]; nlinarith)
  -- the diagonal operators
  set εf : Finset (E ⊕ V) → ℝ := fun X ↦
    w X + ∑ v with ({.inr v} : Finset (E ⊕ V)) = X, Fintype.card n * |ξ| / J with hεf
  have hx0 : 0 ≤ Fintype.card n * |ξ| / J := by positivity
  have hεf0 : ∀ X, 0 ≤ εf X := fun X ↦ add_nonneg (hw0 X) (Finset.sum_nonneg fun _ _ ↦ hx0)
  have hεfJ : ∀ X, 0 ≤ εf X * J := fun X ↦ mul_nonneg (hεf0 X) hJ.le
  have hεw : HasWeight c₁ εf (7 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J)) := by
    have h1 := hasWeight_termFamily (s := fun v : V ↦ ({.inr v} : Finset (E ⊕ V))) (k := 1) (d := 1)
      (fun v ↦ (Finset.card_singleton _).le) (fun c ↦ Finset.card_le_one.2 fun v hv v' hv' ↦ by
        have h2 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv).2
        have h3 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv').2
        exact Sum.inr.inj (h2.symm.trans h3)) hc₁0 hx0
    simp only [Nat.cast_one, mul_one, one_mul] at h1
    exact hww'.add h1
  let O : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    fun X ↦ mulOp (localEnergy b plaq β t g r hmod ξ X) (εf X * J)
      (abs_localEnergy_le r hmod ξ hw X)
  have hO : ∀ X ψ x, O X ψ x = (localEnergy b plaq β t g r hmod ξ X x : ℂ) * ψ x :=
    fun X ψ x ↦ rfl
  have hOs : ∀ X, IsSelfAdjoint (O X) := fun X ↦ isSelfAdjoint_mulOp _ _ _
  -- the second scale
  set J₂ := min D₁ W with hJ₂
  have hJ₂0 : 0 < J₂ := lt_min hD₁ hW
  have hJ₂J : J₂ ≤ J := (min_le_left _ _).trans hDJ
  have haJ₂ : a ^ 5 * J ≤ a₁ * J₂ := by
    rcases min_choice D₁ W with h | h
    · rw [hJ₂, h]; exact haD
    · rw [hJ₂, h]; exact haW
  have h𝒞₂ := hmod.isPatternSpace_scale r hU hb htr (g := g) (W := W) hD₁.ne' 0
  have hNc : ∀ X : Finset (E ⊕ V), c' * (nearSites Λ s X).card ≤ c₁ * X.card := fun X ↦ by
    have h1 : ((nearSites Λ s X).card : ℝ) ≤ R * X.card := by
      exact_mod_cast card_nearSites_le hq X
    calc c' * (nearSites Λ s X).card ≤ c' * (R * X.card) := mul_le_mul_of_nonneg_left h1 hc'0
      _ = c₁ * X.card := by rw [hc₁]; ring
  obtain ⟨v, hV, hVs, hvw⟩ := hs.exists_second_scale (w := scaleEnergy Λ s g D₁ W)
    (I' := scaleSupport Λ s) (F := F) (O := O) (f := w) (ε := εf) (N := nearSites Λ s) (J₂ := J₂)
    (c' := c') (m := m) (M := M)
    (fun X A hA ↦ isAdmissible_of_mem_fermionRegion r ((mem_freeSpace r).1 hA).1) hJ hJ₂0
    (hmod.eq_zero_or_le (n := n)) h𝒞₂ (fun X A hA ↦ mem_scaleSpace r hA)
    (isWallRefinement_scaleEnergy hmod.nonneg hD₁.le hW.le) (Nat.succ_pos _)
    (effectiveTerms_mem_freeSpace r hmod hU hUl hb htr)
    (isSelfAdjoint_effectiveTerms hJ hmod.eq_zero_or_le hTs) hL hw0 hw hww' hℓ0 hℓ hℓw
    (fun X ↦ mem_scaleSpace_of_localEnergy r hmod hU hUl hb htr ξ (hO X)) hOs hO hεf0
    (fun X ↦ norm_mulOp_le _ _ _ (hεfJ X)) hεw subset_nearSites hNc (exists_near hq)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  -- the size of the terms
  have hsize : m * (8 * a + 7 * a + (7 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J))) +
      2 * (m * (10 ^ 11 * (a / 1) ^ 4 * a)) * J / J₂ +
        m * (3 * 10 ^ 9 * (a / 1) ^ 4 * a) * J / J₂ ≤ a₃ := by
    have h1 : Fintype.card n * |ξ| / J ≤ a₁ := (div_le_iff₀ hJ).2 hξ
    have h2 : a ^ 5 * J / J₂ ≤ a₁ := (div_le_iff₀ hJ₂0).2 haJ₂
    have h3 : m * (8 * a + 7 * a + (7 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J))) +
        2 * (m * (10 ^ 11 * (a / 1) ^ 4 * a)) * J / J₂ +
          m * (3 * 10 ^ 9 * (a / 1) ^ 4 * a) * J / J₂ =
        m * (22 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J) +
          (2 * 10 ^ 11 + 3 * 10 ^ 9) * (a ^ 5 * J / J₂)) := by ring
    rw [h3]
    refine le_trans ?_ ha₁S
    rw [hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos c₁).le
    linarith
  have hvw' : HasWeight 1 v a₃ := hvw.mono hV.nonneg (by rw [hc']; linarith) hsize
  have hsum : ∑ X, (∑ i, couplingFamily b Λ plaq β t r i) X = ∑ i, quarkTerm b Λ plaq β t r i :=
    sum_couplingFamily_apply r Finset.univ
  rw [hsum] at hUeq
  refine ⟨U, _, _, v, hV, hVs, hvw', hUeq, fun K₁ h1 h2 ↦ ⟨hUF K₁ h1 h2,
    star_apply_mem_of_forall h𝒞.star_mem hUF h1 h2⟩, fun ψ hψ x ↦ ?_⟩
  have h2 : ∀ X, secondTerm (freeEnergy o u s m₀ Ji) freeSupport (nearSites Λ s) T' F O X ψ =
      T' X ψ - O X ψ := fun X ↦ secondTerm_apply
    (patternPart_effectiveTerms_apply r hmod hU hUl hb hζ hz₀ htr hN ξ (hO X) hψ)
  have h3 : (∑ X, O X ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) x =
      ((∑ X, localEnergy b plaq β t g r hmod ξ X x : ℝ) : ℂ) * ψ x := by
    rw [lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ ↦ hO X ψ x
  rw [← sum_localEnergy, ← h3, sum_enlarge, _root_.sum_apply, _root_.sum_apply,
    Finset.sum_congr rfl fun X _ ↦ h2 X, Finset.sum_sub_distrib, lp.coeFn_sub, Pi.sub_apply,
    sub_add_cancel]

/-- **The ground state of the second problem**: terms of the size `a₃` relative to the energies of
both scales leave the uniform state with the gap `(1 - ε) D₁`. -/
theorem exists_groundState_scale {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ a₃ : ℝ, 0 < a₃ ∧ ∀ {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
      {Λ : Lattice V E} {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ),
      IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J →
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      ∀ {g : Bool} {D₁ W : ℝ}, 0 < D₁ → D₁ ≤ J → 0 < W →
      ∀ {Vt : Finset (E ⊕ V) →
          ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
        {v : Finset (E ⊕ V) → ℝ},
      IsBoundedFamily (Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W))
        (Sum.elim freeSupport (scaleSupport Λ s)) (min D₁ W)
          (scaleSpace b Λ o u Ji m₀ s g D₁ W r) Vt v →
      (∀ Y, IsSelfAdjoint (Vt Y)) → HasWeight 1 v a₃ →
      ∃ Ω ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
          numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s fun _ ↦ g), ∃ E₀ : ℝ,
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x)
          (∑ Y, Vt Y) Ω E₀ ((1 - ε) * D₁) ∧
        ∀ ν : V → Bool, HasTrialState
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
            numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s fun v ↦ ν v ^^ g))
          (fun x ↦ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x)
          (∑ Y, Vt Y) (E₀ + (1 + ε) * (D₁ * freeNumber s ν +
            W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)) + ε * D₁) := by
  obtain ⟨a₂, C₂, ha₂, hC₂, hCa₂, H⟩ := exists_isGappedGroundStateOn_of_pattern (κ₀ := 1) one_pos
  set a₃ := min a₂ (ε / (2 * (C₂ + 1))) with ha₃
  have ha₃0 : 0 < a₃ := lt_min ha₂ (by positivity)
  have hCa₃ : C₂ * a₃ ≤ ε / 2 := by
    calc C₂ * a₃ ≤ (C₂ + 1) * (ε / (2 * (C₂ + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) ha₃0.le (by linarith)
      _ = ε / 2 := by field_simp
  refine ⟨a₃, ha₃0, ?_⟩
  intro V E _ _ _ _ Λ u Ji m₀ a₀ C J s r hmod htr g D₁ W hD₁ hDJ hW Vt v hV hVs hvw'
  classical
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hJ := hmod.pos
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  set J₂ := min D₁ W with hJ₂
  have hJ₂0 : 0 < J₂ := lt_min hD₁ hW
  have hJ₂J : J₂ ≤ J := (min_le_left _ _).trans hDJ
  -- a set size
  obtain ⟨n₀, hn₀, hη⟩ : ∃ n₀ : ℕ, 0 < n₀ ∧
      3 * J₂ * Fintype.card (E ⊕ V) * Real.exp (-(1 / 2 * n₀)) ≤ ε * D₁ / 8 := by
    have h1 : Tendsto (fun n₀ : ℕ ↦ 3 * J₂ * Fintype.card (E ⊕ V) * Real.exp (-(1 / 2 * n₀)))
        atTop (𝓝 (3 * J₂ * Fintype.card (E ⊕ V) * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    rw [mul_zero] at h1
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually_le_const
      (show 0 < ε * D₁ / 8 by positivity))
    exact ⟨n₁ + 1, Nat.succ_pos _, hn₁ _ (Nat.le_succ _)⟩
  have h𝒞₂ := hmod.isPatternSpace_scale r hU hb htr (g := g) (W := W) hD₁.ne' n₀
  -- the gauge-invariant states
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  set K' := K ⊓ numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s fun _ ↦ g) with hK'
  have hKc : IsClosed (K : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_physicalSubspace
  have hsym := fun U hU' ↦ isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (o := o) (u := u) hU hb
    htr (U := U) hU'
  have hgauge : ∀ g, gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g ∈
      freeSymmetries (n := n) b Λ o := fun g ↦ .inl (.inr (.inl ⟨g, rfl⟩))
  have hfree : ∀ {X : Finset (E ⊕ V)} {A}, A ∈ scaleSpace b Λ o u Ji m₀ s g D₁ W r X →
      A ∈ freeSpace b Λ o u Ji m₀ s r X := fun {X A} hA ↦ by
    obtain ⟨h1, -, h2⟩ := (mem_symmetricSpace (Set.mem_univ _)).1 hA
    exact (mem_freeSpace r).2 ⟨h1, h2⟩
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  set h₂ := Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) with hh₂
  have hphaseK : ∀ s, ∀ ψ ∈ K, phase (fun x ↦ ∑ b, h₂ b x) s ψ ∈ K := fun s ψ hψ ↦ by
    refine mul_mem_physicalSubspace (phase_apply _ s) (fun g x y hxy ↦ ?_) hψ
    rw [Finset.sum_congr rfl fun i _ ↦ bothEnergies_eq (hsym _ (hgauge g)) i hxy]
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  let d' : (E ⊕ V → κ × Finset n) → ℝ := fun x ↦ ∑ b, h₂ b x + ∑ v, ev (x (.inr v)).1
  have hd' : Tendsto d' cofinite atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_idleEnergy (E := E) (V := V) (m := Finset n)
      (a := fun _ ↦ a₀) (M := fun _ _ ↦ 0) (M₁ := 0) hmod.coupling_pos (fun _ ↦ le_rfl) (by simp)
      hev hb.finite)
    refine add_le_add_left ?_ _
    have h1 : ∑ b, h₂ b x = ∑ i, freeEnergy o u s m₀ Ji i x + ∑ i, scaleEnergy Λ s g D₁ W i x :=
      Fintype.sum_sum_type _
    have h2 : 0 ≤ ∑ v, (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) :=
      Finset.sum_nonneg fun v _ ↦ by
        split_ifs
        · refine mul_nonneg (hJ.le.trans hmod.le_mass) (sub_nonneg.2 ?_)
          exact_mod_cast (x (.inr v)).2.card_le_univ
        · exact le_rfl
    have h3 : 0 ≤ ∑ c, if idleValue o ∅ c x = 1 then 0 else Ji := Finset.sum_nonneg fun c _ ↦ by
      split_ifs
      exacts [le_rfl, hJ.le.trans hmod.le_idle]
    have h4 : 0 ≤ ∑ i, scaleEnergy Λ s g D₁ W i x := Finset.sum_nonneg fun i _ ↦
      scaleEnergy_nonneg hD₁.le hW.le i x
    rw [MatterLattice.latticeEnergy, h1, sum_freeEnergy hmod.add_eq]
    simp only [Finset.sum_const_zero, add_zero]
    linarith
  have hdd : ∀ x ∈ {x : E ⊕ V → κ × Finset n | ∀ v, (x (.inr v)).1 = o},
      d' x = ∑ b, h₂ b x := by
    intro x hx
    have h1 : ∑ v, ev (x (.inr v)).1 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum]
    change _ + _ = _
    rw [h1, add_zero]
  have hp : ∀ x, (∀ i, h₂ i x = 0) ↔ x = uniformState n E o s g := fun x ↦ by
    refine ⟨fun h ↦ funext fun c ↦ hmod.eq_uniformState hD₁.ne' Finset.univ x (fun i _ ↦ h i) c
      (Finset.mem_univ c), ?_⟩
    rintro rfl i
    exact hmod.energy_uniformState i
  have hket : (ketL2 (uniformState n E o s g) : ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ K' :=
    ketL2_fillingState_mem hU hb hdet fun _ ↦ g
  have hCa : C₂ * a₃ ≤ 1 / 2 := by linarith
  obtain ⟨Ω, hΩ, E₀, hE₀, htrial⟩ := H
    (I := Sum.elim freeSupport (scaleSupport Λ s)) (F := K) (F' := K')
    (d' := d') (S := {x | ∀ v, (x (.inr v)).1 = o}) (D := MatterLattice.energyBox E V (Finset n) ev)
    (Δ₀ := D₁) hJ₂0 hn₀ (fun i x ↦ by
      rcases i with i | i
      · exact (hmod.eq_zero_or_le i x).imp id fun h ↦ hJ₂J.trans h
      · exact scaleEnergy_eq_zero_or_le hJ₂0.le (min_le_left _ _) (min_le_right _ _) i x)
    (fun i ↦ by
      rcases i with i | i
      exacts [freeSupport_nonempty i, scaleSupport_nonempty i])
    h𝒞₂ hV hVs hvw' ha₃0.le (min_le_left _ _) hp inf_le_left hKc
    (hKc.inter (hnum _)) hket
    (fun X A hA ψ hψ ↦ freeSpace_apply_mem_physicalSubspace hl hr hU r (hfree hA) hψ)
    (fun X A hA ψ hψ ↦ ⟨freeSpace_apply_mem_physicalSubspace hl hr hU r (hfree hA) hψ.1,
      freeSpace_apply_mem_numberSubspace hl r (hfree hA) hψ.2⟩)
    hphaseK (fun s ψ hψ ↦ ⟨hphaseK s ψ hψ.1, fun x hx ↦ by rw [phase_apply, hψ.2 x hx, mul_zero]⟩)
    hd' hdd (fun ψ hψ x hx ↦ apply_eq_zero_of_idle _ _ hψ hx) hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) hbox hD₁.le
    (fun χ hχ h0 hsum ↦ by
      rw [← tsum_norm_sq, ← tsum_mul_left]
      refine ((FluxTail.summable_norm_sq χ).mul_left D₁).tsum_le_tsum (fun x ↦ ?_) hsum
      by_cases hx : x = uniformState n E o s g
      · rw [hx, h0]; simp
      · exact mul_le_mul_of_nonneg_right (hmod.le_sum_energies hD₁ hDJ hW.le hx) (sq_nonneg _))
    rfl (by nlinarith)
  have hC1 := mul_le_mul_of_nonneg_right hCa₃ hD₁.le
  refine ⟨Ω, hΩ, E₀, ⟨hE₀.mem, hE₀.norm_eq_one, hE₀.eigen, fun y hy hfin h0 ↦ ?_⟩, fun ν ↦ ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hE₀.gap y hy hfin h0)
    nlinarith
  · have h1 := htrial (K ⊓ numberSubspace κ V E Finset.card
        (Fintype.card n * fullNumber s fun v ↦ ν v ^^ g)) (hKc.inter (hnum _))
      (fun X A hA ψ hψ ↦ ⟨freeSpace_apply_mem_physicalSubspace hl hr hU r (hfree hA) hψ.1,
        freeSpace_apply_mem_numberSubspace hl r (hfree hA) hψ.2⟩) _
      (ketL2_fillingState_mem hU hb hdet fun v ↦ ν v ^^ g)
    refine h1.mono ?_
    have h2 := hmod.sum_energies_fillingState (g := g) (D₁ := D₁) (W := W) ν
    have h3 : 0 ≤ D₁ * freeNumber s ν + W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) := by
      positivity
    rw [hh₂, h2]
    have h4 : C₂ * a₃ * (D₁ * freeNumber s ν +
        W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)) ≤ ε * (D₁ * freeNumber s ν +
          W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    have h5 : 0 < ε * D₁ := mul_pos hε hD₁
    linarith

/-- **The uniform ground states.** See the module docstring. The constants depend on the number `N`,
the largest number `q` of links at a vertex, and `ε`. The hypotheses are:

* `H₀ = ∑ freeEnergy` with the smallest energy `J`, and couplings that are a bounded family of size
  `a ≤ a₁` with the exponential weight `c₀`;
* `N |ξ| ≤ a₁ J`, `0 < D₁ ≤ J`, `0 < W` and `a⁵ J ≤ a₁ min(D₁, W)`;
* the form of the energies of the fillings.

`Ω` is the ground state of `H₀ + ∑_i t_i - ξ n` on all gauge-invariant states, `n` the number of the
fermions, with the gap `(1 - ε) D₁`, and it has `N K` fermions, `K` the number of the full vertices
of the uniform state. For every filling there is a trial state with its number of fermions and an
energy above that of `Ω` by at most `1 + ε` times that of the filling, and `ε D₁`. -/
theorem exists_uniform_groundState {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      HasSimplePlaquettes plaq →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {g : Bool} {ξ D₁ W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < D₁ → D₁ ≤ J → 0 < W →
      a ^ 5 * J ≤ a₁ * D₁ → a ^ 5 * J ≤ a₁ * W →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm (fun v ↦ ν v ^^ g) -
        ξ * (Fintype.card n * fullNumber s fun v ↦ ν v ^^ g) =
          e₀ + (D₁ * freeNumber s ν + W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ))) →
      ∃ Ω ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
          numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s fun _ ↦ g), ∃ E₀ : ℝ,
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) Ω E₀ ((1 - ε) * D₁) ∧
        ∀ ν : V → Bool, HasTrialState
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
            numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s fun v ↦ ν v ^^ g))
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) (E₀ + (1 + ε) * (D₁ * freeNumber s ν +
            W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)) + ε * D₁) := by
  obtain ⟨a₃, ha₃, H₂⟩ := exists_groundState_scale hT hc hb hdet hε hε1
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H₁⟩ := exists_scaled_terms hb hUl hζ hz₀ hN q ha₃
  refine ⟨a₁, c₀, ha₁, hc₀, ha₁', ?_⟩
  intro V E P _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hsp hq τ a hTb hτ ha0 ha g ξ D₁ W e₀
    hξ hD₁ hDJ hW haD haW hΦ
  classical
  obtain ⟨U, T', Vt, v, hV, hVs, hvw, hUeq, hUF, hT'⟩ :=
    H₁ r hmod htr hsp hq hTb hτ ha0 ha (g := g) hξ hD₁ hDJ hW haD haW
  obtain ⟨Ω, hΩ, E₀, hE₀, htrial⟩ := H₂ r hmod htr hD₁ hDJ hW hV hVs hvw
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  -- the number of the fermions as an operator
  have hcount : ∀ x : E ⊕ V → κ × Finset n,
      |-ξ * (totalNumber Finset.card x : ℕ)| ≤ |ξ| * (Fintype.card V * Fintype.card n) := fun x ↦ by
    rw [abs_mul, abs_neg, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : totalNumber Finset.card x ≤ Fintype.card V * Fintype.card n := by
      rw [totalNumber, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ (x (.inr v)).2.card_le_univ
    exact_mod_cast h1
  let Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    mulOp _ _ hcount
  have hQ : ∀ ψ x, Q ψ x = ((-ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x :=
    fun ψ x ↦ rfl
  -- the transformation
  have hUN : ∀ M₁, ∀ ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁,
      U ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ := fun M₁ ↦
    (hUF _ (hnum M₁) fun X A hA ψ hψ ↦
      freeSpace_apply_mem_numberSubspace hl r hA hψ).1
  have hUQ : Commute U Q := by
    refine ext_ketL2_apply fun x y ↦ ?_
    have h1 : Q (ketL2 y) = ((-ξ * (totalNumber Finset.card y : ℕ) : ℝ) : ℂ) • ketL2 y :=
      lp.ext (funext fun k ↦ by
        rw [hQ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
        by_cases hk : k = y
        · rw [hk]
        · rw [ite_eq_right hk, mul_zero, mul_zero])
    change U (Q (ketL2 y)) x = Q (U (ketL2 y)) x
    rw [h1, map_smul, hQ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : totalNumber Finset.card x = totalNumber Finset.card y
    · rw [hx]
    · have h2 := hUN (totalNumber Finset.card y) (ketL2 y) (fun z hz ↦ by
        rw [ketL2_apply]
        exact ite_eq_right fun h ↦ hz (by rw [h])) x hx
      rw [h2, mul_zero, mul_zero]
  obtain ⟨hUK, hUK'⟩ := hUF K isClosed_physicalSubspace fun X A hA ψ hψ ↦
    freeSpace_apply_mem_physicalSubspace hl hr hU r hA hψ
  -- the Hamiltonian after the four steps
  have hagree : ∀ ψ ∈ K, ∀ x, ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x + (T' + Q) ψ x =
      ((∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x : ℝ) : ℂ) * ψ x +
        (∑ Y, Vt Y) ψ x + e₀ * ψ x := fun ψ hψ x ↦ by
      have h3 : ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (scaleEnergy Λ s g D₁ W) i x =
          ∑ i, freeEnergy o u s m₀ Ji i x + ∑ i, scaleEnergy Λ s g D₁ W i x :=
        Fintype.sum_sum_type _
      have h5 : fillingEnergy b plaq β t r hmod (nearFilling g x) +
          ξ * ((totalNumber Finset.card x : ℝ) - Fintype.card n * fullNumber s (nearFilling g x)) =
            e₀ + ∑ i, scaleEnergy Λ s g D₁ W i x + ξ * (totalNumber Finset.card x : ℕ) := by
        rw [sum_scaleEnergy]
        have h4 : fillingEnergy b plaq β t r hmod (nearFilling g x) -
          ξ * (Fintype.card n * fullNumber s (nearFilling g x)) = _ := hΦ (isOff g x)
        linear_combination h4
      change _ + (T' ψ x + Q ψ x) = _
      rw [hT' ψ hψ x, h5, h3, hQ]
      push_cast
      ring
  have hE₁ := hE₀.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) hagree
  -- the original Hamiltonian
  have hE₂ := hE₁.of_isEquivalent (hUeq.add_commute hUQ) hUK hUK' hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) hbox
  have hback : ∀ (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n),
      ((∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i) ψ x =
      ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i + Q) ψ x + ((0 : ℝ) : ℂ) * ψ x := fun ψ x ↦ by
    change _ = _ + ((∑ i, quarkTerm b Λ plaq β t r i) ψ x + Q ψ x) + _
    rw [hQ]
    push_cast
    ring
  have hE₃ := hE₂.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x -
    ξ * (totalNumber Finset.card x : ℕ)) (T := ∑ i, quarkTerm b Λ plaq β t r i)
      fun ψ _ x ↦ hback ψ x
  refine ⟨star U Ω, ⟨hE₂.mem, (hUF _ (hnum _) fun X A hA ψ hψ ↦
    freeSpace_apply_mem_numberSubspace hl r hA hψ).2 _ hΩ.2⟩, E₀ + e₀ + 0, hE₃,
    fun ν ↦ ?_⟩
  have h1 := (htrial ν).congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x)
    fun ψ hψ x ↦ hagree ψ hψ.1 x
  have hUN' := (hUF (numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s fun v ↦
    ν v ^^ g)) (hnum _) fun X A hA ψ hψ ↦ freeSpace_apply_mem_numberSubspace hl r hA hψ).2
  have h2 := (h1.of_isEquivalent (hUeq.add_commute hUQ) fun ψ hψ ↦
    ⟨hUK' ψ hψ.1, hUN' ψ hψ.2⟩).congr_on (E' := 0) (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x -
        ξ * (totalNumber Finset.card x : ℕ)) (T := ∑ i, quarkTerm b Λ plaq β t r i)
          fun ψ _ x ↦ hback ψ x
  exact h2.mono (le_of_eq (by ring))

end MatterSites

end YangMills

end LGT

end
