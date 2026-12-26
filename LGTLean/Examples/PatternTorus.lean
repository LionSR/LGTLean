/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternWallsUniform
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.StaggeredMassGap

/-!
# The model of massless quarks for `SU(N)` on the torus

The hypotheses of `LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le` for `SU(N)`,
`N ≥ 3`, on the hypercubic torus `(ℤ/L)^D`, `L ≥ 2`, with the plaquettes `(x, μ, ν)`, `μ < ν`:

* the support of a term has at most `12 D` sites and a site is in at most `12 D²` supports
  (`LGT.YangMills.MatterSites.card_quarkSites_torus_le`,
  `LGT.YangMills.MatterSites.card_filter_quarkSites_torus_le`);
* different plaquettes have different sets of links
  (`LGT.YangMills.MatterSites.links_hypercubicSquares_injective`); this needs `μ < ν`, since the
  plaquettes `(x, μ, ν)` and `(x, ν, μ)` have the same links;
* a link basis with labels, for which the model satisfies
  `LGT.YangMills.MatterSites.IsQuarkModel` with the energy `C_F = (N² - 1)/(2N)` of a flux quantum
  (`LGT.YangMills.MatterSites.exists_isQuarkModel_torus`).

The constants do not depend on `L`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The supports on the torus -/

section Torus

variable {L D : ℕ}

local notation "Λₜ" => hypercubicTorus L D

/-- **Different plaquettes of the torus have different sets of links**, for `L ≥ 2`. -/
theorem links_hypercubicSquares_injective [Fact (1 < L)]
    {p p' : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}}
    (h : (hypercubicSquares L D p).2.links = (hypercubicSquares L D p').2.links) : p = p' := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  obtain ⟨y, ⟨⟨μ', ν'⟩, hμν'⟩⟩ := p'
  change μ < ν at hμν
  change μ' < ν' at hμν'
  change (hypercubicPlaquette x μ ν).links = (hypercubicPlaquette y μ' ν').links at h
  rw [links_hypercubicPlaquette, links_hypercubicPlaquette] at h
  have h1 := h ▸ (by simp : (x, μ) ∈ ({(x, μ), (x + Pi.single μ 1, ν), (x + Pi.single ν 1, μ),
    (x, ν)} : Finset ((Fin D → ZMod L) × Fin D)))
  have h2 := h ▸ (by simp : (x, ν) ∈ ({(x, μ), (x + Pi.single μ 1, ν), (x + Pi.single ν 1, μ),
    (x, ν)} : Finset ((Fin D → ZMod L) × Fin D)))
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  have hd1 : μ = μ' ∨ μ = ν' := by tauto
  have hd2 : ν = μ' ∨ ν = ν' := by tauto
  obtain ⟨rfl, rfl⟩ : μ = μ' ∧ ν = ν' := by
    rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
    · exact absurd hμν (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd hμν (lt_asymm hμν')
    · exact absurd hμν (lt_irrefl _)
  have hne := hμν.ne
  have e1 : x = y ∨ x = y + Pi.single ν 1 := by
    rcases h1 with h1 | h1 | h1 | h1
    exacts [.inl h1.1, absurd h1.2 hne, .inr h1.1, absurd h1.2 hne]
  have e2 : x = y ∨ x = y + Pi.single μ 1 := by
    rcases h2 with h2 | h2 | h2 | h2
    exacts [absurd h2.2 hne.symm, .inr h2.1, absurd h2.2 hne.symm, .inl h2.1]
  rcases e1 with rfl | e1
  · rfl
  rcases e2 with rfl | e2
  · rfl
  have h3 := congrFun (add_left_cancel (e1.symm.trans e2)) μ
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h3
  exact absurd h3.symm one_ne_zero

/-- The links of a plaquette of the torus are different, and it has four steps. -/
theorem hypercubicSquares_nodup [Fact (1 < L)]
    (p : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}) :
    (hypercubicSquares L D p).2.linkList.Nodup ∧
      (hypercubicSquares L D p).2.steps.length = 4 := by
  have h1 : (hypercubicSquares L D p).2.length = 4 := by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  refine ⟨Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicSquares p).trans h1.symm), ?_⟩
  rw [← h1]
  simp

variable [NeZero L]

/-- At most `4 D` links have an end in common with a given link. -/
theorem card_quarkLinks_inr_torus_le (e : (Fin D → ZMod L) × Fin D) :
    (quarkLinks Λₜ (hypercubicSquares L D) (.inr e)).card ≤ 4 * D := by
  have h1 : quarkLinks Λₜ (hypercubicSquares L D) (.inr e) ⊆
      (Finset.univ.filter fun e' ↦ (Λₜ).src e = (Λₜ).src e' ∨ (Λₜ).src e = (Λₜ).dst e') ∪
        Finset.univ.filter fun e' ↦ (Λₜ).dst e = (Λₜ).src e' ∨ (Λₜ).dst e = (Λₜ).dst e' :=
    fun e' he' ↦ by
      simp only [quarkLinks, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he' with (h | h) | h | h
      exacts [.inl (.inl h.symm), .inr (.inl h.symm), .inl (.inr h.symm), .inr (.inr h.symm)]
  have h2 := card_filter_incident_hypercubicTorus_le ((Λₜ).src e)
  have h3 := card_filter_incident_hypercubicTorus_le ((Λₜ).dst e)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **The support of a term has at most `12 D` sites.** -/
theorem card_quarkSites_torus_le [Fact (1 < L)]
    (i : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} ⊕
      (Fin D → ZMod L) × Fin D) : (quarkSites Λₜ (hypercubicSquares L D) i).card ≤ 12 * D := by
  have h1 : (quarkLinks Λₜ (hypercubicSquares L D) i).card ≤ 4 * D := by
    rcases i with p | e
    · have hD : 0 < D := (Fin.pos p.2.val.1)
      exact (card_links_hypercubicSquares p).le.trans (by omega)
    · exact card_quarkLinks_inr_torus_le e
  calc _ ≤ (quarkLinks Λₜ (hypercubicSquares L D) i).card * 3 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun _ _ ↦ Finset.card_le_three
    _ ≤ _ := by omega

/-- **A site is in at most `12 D²` supports.** -/
theorem card_filter_quarkSites_torus_le [Fact (1 < L)]
    (s : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) :
    (Finset.univ.filter fun i ↦ s ∈ quarkSites Λₜ (hypercubicSquares L D) i).card ≤
      12 * D ^ 2 := by
  classical
  -- the links at the site
  let F : Finset ((Fin D → ZMod L) × Fin D) := Finset.univ.filter fun e ↦ s ∈ hopSites Λₜ e
  have hF : F.card ≤ 2 * D := by
    rcases s with e | v
    · have h1 : F ⊆ {e} := fun e' he' ↦ by
        have := inl_mem_hopSites.1 (Finset.mem_filter.1 he').2
        simp [this]
      refine (Finset.card_le_card h1).trans ?_
      have := Fin.pos e.2
      simp
      omega
    · refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)))
        (card_filter_incident_hypercubicTorus_le v)
      exact inr_mem_hopSites
  -- the terms at a link
  have hT : ∀ e, (Finset.univ.filter fun i ↦ e ∈ quarkLinks Λₜ (hypercubicSquares L D) i).card ≤
      6 * D := fun e ↦ by
    have h1 : (Finset.univ.filter fun i ↦ e ∈ quarkLinks Λₜ (hypercubicSquares L D) i) ⊆
        (Finset.univ.filter fun p ↦ e ∈ (hypercubicSquares L D p).2.links).map
            Function.Embedding.inl ∪
          (quarkLinks Λₜ (hypercubicSquares L D) (.inr e)).map Function.Embedding.inr := by
      rintro (p | e') hi
      · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩))
      · refine Finset.mem_union_right _ (Finset.mem_map_of_mem _ ?_)
        have h2 := (Finset.mem_filter.1 hi).2
        simp only [quarkLinks, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
        rcases h2 with (h | h) | h | h
        exacts [.inl (.inl h.symm), .inr (.inl h.symm), .inl (.inr h.symm), .inr (.inr h.symm)]
    have h2 := card_filter_mem_links_hypercubicSquares_le e
    have h3 := card_quarkLinks_inr_torus_le e
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_map]
    omega
  have h4 : (Finset.univ.filter fun i ↦ s ∈ quarkSites Λₜ (hypercubicSquares L D) i) ⊆
      F.biUnion fun e ↦ Finset.univ.filter fun i ↦
        e ∈ quarkLinks Λₜ (hypercubicSquares L D) i := fun i hi ↦ by
    obtain ⟨e, he, hs⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hi).2
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  calc _ ≤ F.card * (6 * D) :=
        (Finset.card_le_card h4).trans (Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hT e)
    _ ≤ 2 * D * (6 * D) := Nat.mul_le_mul_right _ hF
    _ = _ := by ring

end Torus

/-! ### The electric energies -/

/-- The two parts `a u₀` and `a (E² - u₀)` of the electric energy of a link with the labels `u₀`. -/
def splitEnergy {E κ : Type*} (a : E → ℝ) (ev u₀ : κ → ℝ) (f : Bool) (e : E) (k : κ) : ℝ :=
  if f then a e * u₀ k else a e * (ev k - u₀ k)

section Split

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c C : ℝ} {M : ℕ}
  {u₀ : κ → ℝ}

omit [DecidableEq ι] in
/-- **The conditions on the energies follow from those on the labels**, on every lattice with
different plaquettes. -/
theorem isQuarkModel_splitEnergy {V E P : Type*} [DecidableEq E] {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    (hu : IsFluxLabel b ev o c M u₀)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • (1 : Matrix n n ℂ)) (hC0 : 0 < C) {a₀ : ℝ}
    (ha : 0 < a₀) (hnd : ∀ p, (plaq p).2.linkList.Nodup) (h2 : ∀ p, 2 ≤ (plaq p).2.links.card)
    (hinj : ∀ p p', (plaq p).2.links = (plaq p').2.links → p = p') :
    IsQuarkModel n T plaq o ev (fun _ ↦ a₀) (splitEnergy (fun _ ↦ a₀) ev u₀) C (a₀ * c / 4) where
  vacuum f _ := by
    cases f <;> simp [splitEnergy, hu.vacuum, hb.ev_vacuum]
  pos := by positivity
  le_electric f _ k hk := by
    have h1 := hu.le k hk
    have h3 := hu.le_half k
    have h4 := hb.le_ev k hk
    cases f
    · change _ ≤ a₀ * (ev k - u₀ k)
      nlinarith
    · change _ ≤ a₀ * u₀ k
      nlinarith
  add_eq _ k := by
    change a₀ * (ev k - u₀ k) + a₀ * u₀ k = a₀ * ev k
    ring
  casimir := hC
  flux_pos := hC0
  coupling_pos _ := ha
  nodup := hnd
  two_le := h2
  injective := hinj

/-- The two parts commute with the translations. -/
theorem commute_splitEnergy {E : Type*} (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T)
    (htr : ∀ g, Commute (leftHom D g) (b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k) ∧
      Commute (rightHom D g) (b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k)) (a : E → ℝ) (f : Bool) (e : E)
    (g : G) :
    Commute (diagonalEnd b fun k ↦ (splitEnergy a ev u₀ f e k : ℂ)) (leftHom D g) ∧
      Commute (diagonalEnd b fun k ↦ (splitEnergy a ev u₀ f e k : ℂ)) (rightHom D g) := by
  set A : Module.End ℂ (Space D) := b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k with hA
  have hAb : ∀ k, A (b k) = (u₀ k : ℂ) • b k := fun k ↦ b.constr_basis ℂ _ k
  have h1 : diagonalEnd b (fun k ↦ (splitEnergy a ev u₀ f e k : ℂ)) =
      if f then (a e : ℂ) • A else (a e : ℂ) • (casimir T - A) := b.ext fun k ↦ by
    rw [diagonalEnd_basis]
    cases f
    · change ((a e * (ev k - u₀ k) : ℝ) : ℂ) • b k = (a e : ℂ) • (casimir T (b k) - A (b k))
      rw [hb.casimir_eq, hAb, ← sub_smul, smul_smul]
      push_cast
      rfl
    · change ((a e * u₀ k : ℝ) : ℂ) • b k = (a e : ℂ) • A (b k)
      rw [hAb, smul_smul]
      push_cast
      rfl
  rw [h1]
  have h2 := commute_casimir_leftHom hT g
  have h3 := commute_casimir_rightHom T g
  cases f
  · exact ⟨((h2.sub_left (htr g).1.symm).smul_left _), ((h3.sub_left (htr g).2.symm).smul_left _)⟩
  · exact ⟨((htr g).1.symm.smul_left _), ((htr g).2.symm.smul_left _)⟩

end Split

/-! ### `SU(N)` on the torus -/

/-- **The model of massless quarks for `SU(N)`, `N ≥ 3`, on the torus** `(ℤ/L)^D`, `L ≥ 2`. There is
a link basis with labels, for which a link variable reaches at most `4 N²` labels; for equal
electric couplings `a₀ > 0` it gives the hypotheses of
`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le` on the electric energies and the
link variables. The basis does not depend on `L`, `D` and `a₀`. -/
theorem exists_isQuarkModel_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (u₀ : κ → ℝ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      (∃ f : κ → ℕ, IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
        (linkUrev (specialUnitaryHom (Fin N)))) ∧
      IsFluxLabel b ev o (fundamentalCasimir (Fin N)) (4 * N ^ 2) u₀ ∧
      Commute (dualLink isDualHom_specialUnitaryConj) (b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k) ∧
      (gaugeLink (specialUnitaryHom (Fin N))).IsFluxFree
        (constProj μ (continuous_specialUnitaryHom (n := Fin N))) ∧
      ∀ (L D : ℕ) [NeZero L] [Fact (1 < L)] (a₀ : ℝ), 0 < a₀ →
        IsQuarkModel (Fin N) T (hypercubicSquares L D) o ev (fun _ ↦ a₀)
          (splitEnergy (fun _ ↦ a₀) ev u₀) (fundamentalCasimir (Fin N))
          (a₀ * fundamentalCasimir (Fin N) / 4) ∧
        ∀ f (e : (Fin D → ZMod L) × Fin D) g,
          Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a₀) ev u₀ f e k : ℂ))
              (leftHom (specialUnitaryHom (Fin N)) g) ∧
            Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a₀) ev u₀ f e k : ℂ))
              (rightHom (specialUnitaryHom (Fin N)) g) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hgap := hasLinkGap_specialUnitary hT
  obtain ⟨κ, b, ev, o, u₀, hb, hu, hdual, htr⟩ := exists_isLinkBasis_isFluxLabel μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective hT
    hgap isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
  rw [Fintype.card_fin] at hu
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  refine ⟨κ, b, ev, o, u₀, hb, ⟨_, isUnitaryLink_linkU continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT hb.haarInner_eq hgap.pos hb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hC i j, coeffInv_mem_casimirCutoff hC i j⟩⟩, hu,
    hdual, isFluxFree_constProj μ hN,
    fun L D _ _ a₀ ha ↦ ⟨isQuarkModel_splitEnergy hb hgap.pos hu hC hgap.pos ha
      (fun p ↦ (hypercubicSquares_nodup p).1)
      (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
      (fun p p' ↦ links_hypercubicSquares_injective),
      fun f e g ↦ commute_splitEnergy hb hT htr _ f e g⟩⟩

end MatterSites

end YangMills

end LGT

end
