/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FermionLatticePlanar
import LGTLean.Examples.PlacedFermionGap
import LGTLean.Models.YangMills.FermionTranslation

/-!
# The area law with fermions for every compact matrix group on a placed lattice

`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph`: let a lattice gauge theory of
a compact matrix group with canonical fermions, of any mass and at any coupling, be placed in a
region of the plane whose graph has plaquettes that fill every closed set of edges
(`LGT.YangMills.MatterLattice.IsPlaneGraph`). Let `Ψ` be a gauge-invariant ground state with a gap
`Δ > 0` on the gauge-invariant states, and let the electric energy of every link be larger than `ε`
with probability at most `1/4`. Then the entropy of the fermions and the links in a set `A` of
positions is at most `C |∂A|`, and `C` does not depend on the lattice, the region, `Ψ`, `A` or the
order of the vertices.

**There is no condition on the group**: no element has to act as the parity of the fermions, so that
`SU(3)` is covered. **The gap and the bound of the electric energy are hypotheses.** A region with a
hole is not covered, since a closed path around the hole is not a sum of plaquettes.

*Proof.* An auxiliary `ℤ₂` field on the edges **of the plane**, not on the links of the lattice,
absorbs the strings of the fermions. The states without strings are defined by local conditions,
also if the lattice is a folded torus with closed paths that are not contractible.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PositionParity
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

/-- **The entropy bound for an order of the vertices by their positions**, with the positions in the
region first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_fermions_sorted {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type} [LinearOrder V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [LinearOrder P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
      {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl (φ ∘ pos) b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsFermionMatter bm matter τ q → (∀ v w, pos (.inr v) < pos (.inr w) → v < w) →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2)
            fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _)))
          (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2.reverse)
            fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _))) β t p)
        Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ (A : Finset ↥Λ') (A' : Finset P), (∀ x, x ∈ A' ↔ φ x ∈ A) →
        (∀ x ∈ A', ∀ y ∉ A', x < y) → configEntropy Ψ (sitesOver (φ ∘ pos) A) ≤
          ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  have _ := Fintype.ofFinite m
  have _ : Nonempty m := ⟨μ₀⟩
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  have hB' : 0 ≤ max B M₁ := hB.trans (le_max_left _ _)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hevt := eq_of_translate_ne_zero hT hb.casimir_eq
  set 𝔅 := matterBounds (b₀ + d') (max (Fintype.card n) 1) (2 * Fintype.card m)
    (32 * (b₀ * d + 3 * b₀ + 2 * d' + 1)) 6 hC₁ ha₀ ha₁ hB' (M₁ := 0) le_rfl Z with h𝔅
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max B M₁)
    (2 * max (loopProducts (Fintype.card n)) 1) hΔ (casimirHeight C₁ ε)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + 2 * d' * Real.log 2, by positivity, ?_⟩
  intro V E Pq P F Q _ _ _ _ _ _ _ _ _ _ _ Λ pl Λ' φ pos Γ plaq ctr matter a β t M τ q Ψ E₀ hconn
    hΛ hΓ h hF hpos hΨ hε A A' hA' hfirst
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  -- the ground state for the Hamiltonian with idle factors
  have h1 : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
      (∑ p, hermitianTerm (Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p)
        (fullTerm b bm Λ pl matter τ M M₁ p) (fullTermAdjoint b bm Λ pl matter τ M M₁ p))
      Ψ E₀ Δ := h.isGappedGroundStateOn hb.ev_vacuum le_rfl hΨ
  -- the norms of the terms
  have hXb : ∀ p, IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m))
        (fullTerm b bm Λ pl matter τ M M₁ p) (max (Fintype.card n : ℝ) 1) ∧
      IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m))
        (fullTermAdjoint b bm Λ pl matter τ M M₁ p) (max (Fintype.card n : ℝ) 1) := by
    have hS := hF.isUnitary (Λ := Λ) hf
    rintro ((p | e) | v)
    · exact ⟨(hS.isL2Bounded_wilsonLoop _).mono (le_max_left _ _),
        (hS.isL2Bounded_wilsonLoop _).mono (le_max_left _ _)⟩
    · exact ⟨(hS.isL2Bounded_fermionHopping _).mono (le_max_left _ _),
        (hS.isL2Bounded_fermionHopping _).mono (le_max_left _ _)⟩
    · have h2 := isSiteTerm_massUnitary (b := b) (bm := bm) (E := E)
        (fun _ ↦ 0) M₁ M v
      exact ⟨h2.isL2Bounded.mono (le_max_right _ _),
        h2.isL2Bounded_adjoint.mono (le_max_right _ _)⟩
  -- the dressed terms, for every choice of the signs of the positions
  have hterm := fun (σ : P → ℂ) (hσ : ∀ x, σ x * σ x = 1) p ↦
    exists_dressedTerm (b := b) (pl := pl) hF hΛ hΓ h hσ hf o μ₀ p
  have hsym := fun (σ : P → ℂ) (hσ : ∀ x, σ x * σ x = 1) ↦
    shiftsParity_symmetryFamily (b := b) (Λ := Λ) (Γ := Γ) (pos := pos) hF hσ hl hr o μ₀
  -- the ground state lies in one sector
  obtain ⟨σ, hσ, hsec⟩ : ∃ σ : P → ℂ, (∀ x, σ x * σ x = 1) ∧
      Ψ ∈ PositionParity.sector Γ (positionParity κ σ pos q) := by
    have h2 : ∀ σ : P → ℂ, positionParity κ σ pos q =
        fun x k ↦ σ x * ∏ s, if pos s = x then siteSign E κ q s (k s) else 1 := fun σ ↦ rfl
    simp only [h2] at hterm hsym ⊢
    refine exists_mem_sector (w₀ := fun x k ↦ ∏ s, if pos s = x then siteSign E κ q s (k s) else 1)
      (fun x k ↦ ?_) h1 hΔ (fun σ hσ ψ ↦ ?_) (fun σ hσ ψ hψ ↦ ?_)
      (finite_energyBox (E := E) (V := V) (m := m) hb.finite) monotone_energyBox
      (exists_mem_energyBox hev)
      (fun j ψ hψ ↦ cut_energyBox_mem_physicalSubspace hl hr h.unitary hT hb.casimir_eq j hψ)
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun s _ ↦ by split_ifs; exacts [hqs _ _, one_mul 1]
    · rw [_root_.sum_apply, _root_.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      obtain ⟨Y, Y', hY, -, -⟩ := hterm σ hσ p
      exact (shiftsParity_hermitianTerm (hXb p).1 (hXb p).2 hY.shifts hY.shifts_adjoint
        _).cut_sector ψ
    · rw [mem_physicalSubspace_iff hl hr h.unitary o μ₀] at hψ ⊢
      intro i a' ha'
      rw [← (hsym σ hσ i a' ha').2.cut_sector ψ, hψ i a' ha']
  choose Y Y' hY hYs hYc using hterm σ hσ
  -- the dressed Hamiltonian
  have h2 := isGappedGroundStateOn_enlarged (a₀ := a₀) hF hσ hl hr hΓ.filled hY hYs hXb hb.ev_vacuum
    (isGappedGroundStateOn_inf h1 hsec) h.unitary
  set Φ := dress Γ (lift Γ (positionParity κ σ pos q) (o, μ₀) Ψ) with hΦ
  have hdist := edist_dressedSites_le (Λ := Λ) (pl := pl) hΛ hΓ hpos
  have hSd := fun p ↦ isSiteTerm_dressedEnd (F := F) (R := termFlips Γ Λ pos p)
    (Z := (termFlips Γ Λ pos p).biUnion Γ.dressing) (hYs p)
  have hP := isPlanarHamiltonian_enlarged (ps := fieldPos φ pos Γ) (S := dressedSites Γ Λ pl pos)
    (μ₀ := μ₀) (d := 32 * (b₀ * d + 3 * b₀ + 2 * d' + 1)) (R := 6)
    (card_fieldPos_le hΛ.toIsPlacement hΓ) (fun e ↦ ⟨h.le_electric e, h.electric_le e⟩)
    h.norm_coupling_le hev hb.ev_vacuum hC₁ ha₀ ha₁ hB' hSd
    (fun y ↦ (card_filter_dressedSites_le hΛ hΓ hpos y).trans (by nlinarith))
    (fun p ↦ edist_le_of_centre (r := 2) (by norm_num) (hdist p)) hZ'
  -- the family of the conditions
  have hsites : enlargedSites Γ pos plaq (symmetrySites Λ) = conditionSites Γ plaq Λ pos := rfl
  have h₀ := MatterSites.isUnitaryProductFamily_of_translate (Λ := Λ) (matter := matter) hl hr
    h.unitary hevt (𝔅 := 𝔅) (pos := φ ∘ pos) (Tm := (Empty.elim : Empty →
      ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)))
    (f := fun x : κ × m ↦ casimirHeight C₁ (ev x.1))
    (u := fun s x ↦ electricWeight a a₀ s * ev x.1 + 0) (fun x y hxy ↦ by simp only [hxy])
    (fun s x y hxy ↦ by simp only [hxy]) o μ₀ (fun g p ↦ p.elim) (fun s p ↦ p.elim)
    (fun w s hs s' hs' ↦ (hΛ.toIsPlacement.edist_symmetrySites_le w s hs s' hs').trans
      (by simp only [h𝔅, matterBounds]; norm_num))
    fun s ↦ (card_symmetrySites_le s).trans (by simp only [h𝔅, matterBounds]; omega)
  have hflip : ∀ p : (Pq ⊕ E) ⊕ V, termFlips Γ Λ pos p = ∅ ∨ ∃ f, termFlips Γ Λ pos p = {f} := by
    rintro ((p | e) | v)
    · exact .inl rfl
    · rcases isEdgeOf_linkEdge hΛ.toIsPlacement hΓ e with ⟨h3, -⟩ | ⟨f, h3, -⟩
      exacts [.inl h3, .inr ⟨f, h3⟩]
    · exact .inl rfl
  have hfam := isUnitaryProductFamily_enlarged (Γ := Γ) (w := positionParity κ σ pos q)
    (o := (o, μ₀)) (pos := pos) (plaq := plaq) (D := 𝔅) (ps' := fieldPos φ pos Γ)
    (R := termFlips Γ Λ pos) (z := Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)))
    (uF := fun _ x ↦ a₀ * ev x.1 + 0) h₀ hYs
    (fun p ↦ ⟨(hY p).shifts_term, (hY p).shifts_term_adjoint⟩) hflip
    (fun i a' ha' p ↦ hYc p i a' ha') (fun i a' ha' ↦ (hsym σ hσ i a' ha').2) hΓ.exists_bit
    hΓ.exists_edge_at
    (fun i ↦ edist_le_of_centre (r := 3) (by simp only [h𝔅, matterBounds]; norm_num)
      (edist_conditionSites_le hΛ hΓ i))
    fun y ↦ (card_filter_conditionSites_le hΛ hΓ y).trans (by
      simp only [h𝔅, matterBounds]; nlinarith [Nat.zero_le (b₀ * d)])
  have hK := SetLike.ext fun ψ ↦ (hfam.mem_invariantSubspace_iff hP).trans
    (mem_dressedSubspace_iff_family (B := b.tensorProduct bm) (o := (o, μ₀)) (φ := ψ) hσ hqs
      (fun i a' ha' ↦ (hsym σ hσ i a' ha').1) hΓ.exists_bit hΓ.exists_edge_at).symm
  have h3 := h2
  rw [show dressedSubspace Γ (positionParity κ σ pos q) (o, μ₀) plaq
      (fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
        extendL2 (configBasisL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) (liftEnd F i.2.val.1)) = _
    from hK.symm] at h3
  -- the heights
  have hnormJ : ∀ {ψ : ConfigL2 (E ⊕ V) (κ × m)},
      ψ ∈ PositionParity.sector Γ (positionParity κ σ pos q) →
        ‖lift Γ (positionParity κ σ pos q) (o, μ₀) ψ‖ = ‖ψ‖ := fun {ψ} hψ ↦ by
    have h4 := inner_lift (o := (o, μ₀)) hψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h4)
  have hmon : ∀ {x : ℝ}, casimirHeight C₁ ε < casimirHeight C₁ x → ε < x := fun {x} hx ↦ by
    by_contra h0
    refine hx.not_ge (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))
    exact div_le_div_of_nonneg_right (not_lt.1 h0) hC₁.le
  have hzero : ¬casimirHeight C₁ ε < casimirHeight C₁ (ev o) := by
    rw [hb.ev_vacuum]
    simp [casimirHeight]
  have hcut : ∀ y : (E ⊕ V) ⊕ F, ‖cut {K : (E ⊕ V) ⊕ F → (κ × m) × Bool |
      casimirHeight C₁ ε < casimirHeight C₁ (ev (K y).1.1)} Φ‖ ^ 2 ≤ 1 / 4 := by
    intro y
    rw [hΦ, cut_dress, norm_dress]
    rcases y with s | f
    · rw [cut_lift (A := {k : E ⊕ V → κ × m |
        casimirHeight C₁ ε < casimirHeight C₁ (ev (k s).1)}) (fun _ _ ↦ Iff.rfl),
        hnormJ (cut_mem_sector hsec _)]
      rcases s with e | v
      · exact (pow_le_pow_left₀ (norm_nonneg _)
          (norm_cut_le_of_subset (fun k hk ↦ hmon hk) Ψ) 2).trans (hε e)
      · have h4 : cut {k : E ⊕ V → κ × m |
            casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)} Ψ = 0 := by
          refine lp.ext (funext fun k ↦ ?_)
          by_cases hk : casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)
          · rw [cut_apply_of_mem hk]
            by_contra h0
            rw [fst_eq_of_mem_physicalSubspace hΨ.mem h0 v] at hk
            exact hzero hk
          · rw [cut_apply_of_notMem hk]
            rfl
        rw [h4]
        norm_num
    · rw [cut_lift (A := (∅ : Set (E ⊕ V → κ × m))) (fun _ k ↦ iff_of_false hzero id)]
      have h4 : cut (∅ : Set (E ⊕ V → κ × m)) Ψ = 0 :=
        lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) _)
      rw [h4, map_zero]
      norm_num
  -- the area law for the dressed state
  have hA := H hconn hP (fun p ↦ ((hSd p).hasSiteProducts _).mono subset_rfl
    (h.norm_coupling_le p) le_rfl) (hfam.isPlanarSymmetry hP) h3 hcut A
  -- the sign of the strings
  have h5 : dress Γ Φ = lift Γ (positionParity κ σ pos q) (o, μ₀) Ψ := dress_dress _
  have hA1 := configEntropy_dress_le (Γ := Γ) hfirst (R := sitesOver (fieldPos φ pos Γ) A)
    (fun f ↦ by rw [mem_sitesOver, hA']; rfl) h2.norm_eq_one
  rw [h5] at hA1
  -- the auxiliary field does not decrease the entropy
  have hA2 := configEntropy_le_lift (Γ := Γ) (o := (o, μ₀)) hσ hqs hsec
    (sitesOver (fieldPos φ pos Γ) A) (sitesOver (φ ∘ pos) A) fun s ↦ by
      rw [mem_sitesOver, mem_sitesOver]; rfl
  refine hA2.trans (hA1.trans ((add_le_add_left hA _).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  have h6 : ((Γ.crossing A').card : ℝ) ≤
      2 * d' * (edgeBoundary (planeDomainGraph Λ') A).card := by
    exact_mod_cast hΓ.card_crossing_le A A' hA'
  calc _ ≤ 2 * d' * (edgeBoundary (planeDomainGraph Λ') A).card * Real.log 2 :=
        mul_le_mul_of_nonneg_right h6 hlog
    _ = _ := by ring

/-- **The ground state in another order of the vertices**, for canonical fermions without a
condition on the group. -/
theorem isGappedGroundStateOn_reorder_of_isFermionMatter {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {f : κ → ℕ} (hF : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r r' : V ↪ ℕ) {o : κ} {μ₀ : m}
    {β : Pq → ℂ} {t : E → ℂ} {d : (E ⊕ V → κ × m) → ℝ} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ψ E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r' pl)
        (fermionTermAdjoint b bm Λ matter τ r' pl) β t p)
      (reorderL2 b bm Λ matter τ r r' Ψ) E₀ Δ := by
  classical
  have hτ : ∀ v, τ v * τ v = 1 := hF.mul_self
  have hτa := hF.isAdjoint_string
  have hq := hF.string_apply
  have h2 := reorderL2_reorderL2 (b := b) (Λ := Λ) (matter := matter) hq hτ hτa r r'
  have hK := fun {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) ↦
      MatterLattice.reorderL2_mem_physicalSubspace hF hl hr r r' hψ
  refine hΨ.transform (reorderL2_isometry hq hτ hτa r r') h2
    (fun y ψ ↦ cut_reorderL2 hq hτ hτa r r' _ ψ) (fun y hy ↦ hy.subset fun k hk h0 ↦ hk ?_)
    (fun _ ↦ hK) (hK hΨ.mem) fun ψ _ ↦ ?_
  · rw [reorderL2_apply hq hτ hτa, h0, mul_zero]
  · rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h3 := DFunLike.congr_fun (hF.fermionCoupling_reorderL2 (Λ := Λ) (plaq := pl) (β := β)
      (t := t) hU r r' p) (reorderL2 b bm Λ matter τ r r' ψ)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h2] at h3
    exact h3

/-- An order of the vertices in which their positions are sorted. -/
theorem exists_sorted_rank {V P : Type*} [Fintype V] (f : V → P) (ρ : P ↪ ℕ) :
    ∃ r : V ↪ ℕ, ∀ v w, ρ (f v) < ρ (f w) → r v < r w := by
  let i := Fintype.equivFin V
  have hlt : ∀ v w, ρ (f v) < ρ (f w) →
      ρ (f v) * Fintype.card V + i v < ρ (f w) * Fintype.card V + i w := fun v w h ↦ by
    have h1 := (i v).isLt
    have h2 : (ρ (f v) + 1) * Fintype.card V ≤ ρ (f w) * Fintype.card V := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h2
    omega
  refine ⟨⟨fun v ↦ ρ (f v) * Fintype.card V + i v, fun v w h ↦ ?_⟩, hlt⟩
  dsimp only at h
  rcases lt_trichotomy (ρ (f v)) (ρ (f w)) with h1 | h1 | h1
  · exact absurd h (hlt v w h1).ne
  · rw [h1] at h
    exact i.injective (Fin.ext (Nat.add_left_cancel h))
  · exact absurd h (hlt w v h1).ne'

/-- **The area law with fermions of any mass at any coupling, for every compact matrix group, on a
lattice that is placed in the plane.** Let `b` be an orthonormal basis of eigenvectors of the
electric energy of a link. For all numbers `b₀`, `d` and `d'`, all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`,
every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the following property. Let a finite lattice
be placed in a connected region of the plane (`LGT.YangMills.MatterLattice.IsPlacedLattice`), let
`Γ` be the graph of the region with plaquettes that fill every closed set of edges
(`LGT.YangMills.MatterLattice.IsPlaneGraph`), whose vertices a bijection `φ` maps to the positions,
let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be canonical fermions whose
parity is diagonal in the basis `bm` with the eigenvalues `q`
(`LGT.YangMills.MatterSites.IsFermionMatter`), and let `r` be any order of the vertices. Let `Ψ` be
a normalized eigenvector, in the space of the physical states, of the Hamiltonian with the strings
of the order `r`, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then for every set `A` of positions the entropy of the fermions at the vertices with positions in
`A` and of the links that begin there is at most `C |∂A|`.

**There is no condition on the group. Both properties of `Ψ` are hypotheses.** The plaquettes of `Γ`
exclude a region with a hole: a closed path around it is not a sum of plaquettes. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r Ψ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_fermions_sorted hT hTh bm μ₀ b₀ d d' (M₁ := M₁)
    ha₀ ha₁ hB hΔ ε
  refine ⟨C, hC, ?_⟩
  intro V E Pq P F Q iV _ _ _ _ _ iP _ _ _ _
    Λ pl Λ' pos φ Γ plaq ctr matter a β t M τ q Ψ E₀ hconn hΛ hΓ h
    hF r hΨ hε A
  -- the positions with those of `A` first, and an order of the vertices by their positions
  set A₀ : Finset P := Finset.univ.filter fun x ↦ φ x ∈ A with hA₀
  have hmem : ∀ x, x ∈ A₀ ↔ φ x ∈ A := fun x ↦ by simp [hA₀]
  let ρ₀ : P ↪ ℕ := ⟨fun x ↦ Fintype.equivFin P x,
    fun x y h ↦ (Fintype.equivFin P).injective (Fin.ext h)⟩
  let ρ : P ↪ ℕ := firstRank ρ₀ A₀
  let pos' : E ⊕ V → P := φ.symm ∘ pos
  have hpos' : φ ∘ pos' = pos := funext fun s ↦ φ.apply_symm_apply _
  obtain ⟨r', hr'⟩ := exists_sorted_rank (fun v ↦ pos' (.inr v)) ρ
  have hρ := firstRank_lt ρ₀ A₀
  have h1 := isGappedGroundStateOn_reorder_of_isFermionMatter hF hf hl hr r r' hΨ
  set Ψ' := reorderL2 b bm Λ matter τ r r' Ψ with hΨ'
  have hcut : ∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ'‖ ^ 2 ≤ 1 / 4 := by
    intro e
    rw [hΨ', cut_reorderL2 hF.string_apply hF.mul_self hF.isAdjoint_string,
      MatterLattice.norm_reorderL2 hF]
    exact hε e
  have hA := @H V E Pq P F Q (rankOrder r') _ _ _ _ _ (rankOrder ρ) _ _ _ _ Λ pl Λ'
    φ pos' Γ plaq ctr matter a β t M τ q Ψ' E₀ hconn (hpos'.symm ▸ hΛ) hΓ h hF
    (fun v w hvw ↦ hr' v w hvw) h1 hcut A A₀ hmem fun x hx y hy ↦ hρ x hx y hy
  rw [hpos'] at hA
  set A' := Finset.univ.filter fun v : V ↦ pos (.inr v) ∈ A with hA'
  have hreg : regionSites Λ A' = sitesOver pos A := by
    ext s
    rcases s with e | v
    · rw [inl_mem_regionSites, mem_sitesOver, hΛ.pos_link, hA', Finset.mem_filter]
      simp
    · rw [inr_mem_regionSites, mem_sitesOver, hA', Finset.mem_filter]
      simp
  have hA2 : fermionEntropy Λ q r Ψ A' = configEntropy Ψ' (sitesOver pos A) := by
    have h2 : ∀ v ∈ A', ∀ w ∉ A', r' v < r' w := fun v hv w hw ↦ hr' v w
      (hρ _ ((hmem _).2 (by
          rw [show φ (pos' (.inr v)) = pos (.inr v) from congrFun hpos' _]
          exact (Finset.mem_filter.1 hv).2)) _ fun h0 ↦
        hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have h3 := (hmem _).1 h0
          rwa [show φ (pos' (.inr w)) = pos (.inr w) from congrFun hpos' _] at h3⟩))
    rw [fermionEntropy_eq (string_value_mul_self hF.string_apply hF.mul_self) h2 hΨ.norm_eq_one,
      hreg]
    congr 1
    exact funext fun k ↦ (reorderL2_apply hF.string_apply hF.mul_self
      hF.isAdjoint_string r r' Ψ k).symm
  rw [hA2]
  exact hA

end MatterLattice

end YangMills

end LGT

end
