/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterSymmetry
import LGTLean.Models.YangMills.PlaquetteVariance

/-!
# Smallness of Wilson loops in the vacuum of a finite lattice

The vacuum of the untruncated Kogut–Susskind Hamiltonian without matter at strong coupling. Let the
plaquettes be sorted into cells `j ∈ J`, with some plaquettes in no cell, and let for every cell be
given a translation of the links by elements of the gauge group with scalar matrices `θ_j`
(`LGTLean.Models.YangMills.CenterSymmetry`) such that the plaquettes outside the cell `j` have the
phase one. If the line `l` has for every cell a phase different from one, then

`|⟨W(l)⟩| ≤ 2 N (√2 e^{1/k})^{|l|} ρ^{|J|}`

(`LGT.YangMills.IsLinkBasis.norm_vacuumState_loopOperator_le`), where `ρ < 1` is the ratio of the
coupling to the bound of the condition of strong coupling: the expectation value, as a function of
one complex coupling for each cell, vanishes if one of these couplings does, and the Schwarz lemma
gives a factor `ρ` for each cell. The dimension and the size of the lattice do not enter.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}
  {𝔼 : Type*} {η : E ↪ 𝔼}

/-- **A Wilson loop is exponentially small in the number of cells it encloses.** Every plaquette
lies in at most one of the cells `j ∈ J`, and for every cell there are group elements `γ_j e` on the
links with scalar matrices `θ_j e` such that the plaquettes outside the cell have the phase one and
the line `l` has a phase different from one. If the condition of strong coupling holds for the
couplings `β_p / ρ`, `ρ < 1`, the Wilson loop of `l` in the vacuum satisfies

`|⟨W(l)⟩| ≤ 2 (2^{|l|/2} N e^{|l|/k}) ρ^{|J|}`. -/
theorem IsLinkBasis.norm_vacuumState_loopOperator_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    {J : Type*} [Fintype J] (cell : P → Option J) {γ : J → E → G} {θ : J → E → ℂˣ}
    (hθ : ∀ j e, D (γ j e) = (θ j e : ℂ) • 1)
    (hplaq : ∀ j p, cell p ≠ some j → linePhase (θ j) (plaq p).2.steps = 1)
    {l : List (E × Bool)} (hl : ∀ j, linePhase (θ j) l ≠ 1) :
    ‖vacuumState o η Ω (hb.loopOperator (l.map (Prod.map η id)))‖ ≤
      2 * (√2 ^ l.length * Fintype.card n * Real.exp (l.length / k)) * ρ ^ Fintype.card J := by
  classical
  -- the cutoffs of the electric energy
  let s : ℕ → LinkCutoff o := fun r ↦ ⟨(hb.finite r).toFinset, by simp [hb.ev_vacuum]⟩
  have hsat : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun t ↦ ?_
    obtain ⟨R, hR⟩ := (t.val.finite_toSet.image ev).bddAbove
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with r hr j hj
    refine (Set.Finite.mem_toFinset _).2 ?_
    exact (hR ⟨j, hj, rfl⟩).trans ((Nat.le_ceil R).trans (Nat.cast_le.2 hr))
  refine le_of_tendsto ((hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ (η := η) _).comp hsat).norm
    (Eventually.of_forall fun r ↦ ?_)
  have hcρ : ‖fun _ : P ↦ (ρ : ℂ)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  set A : Finset 𝔼 := (l.map fun t ↦ η t.1).toFinset
  have hA : A.card ≤ l.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
  have hO : hb.loopOperator (l.map (Prod.map η id)) ∈ (configNet 𝔼 κ).region A := by
    refine hb.loopOperator_mem fun t ht ↦ ?_
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact List.mem_toFinset.2 (List.mem_map_of_mem (f := fun t ↦ η t.1) ht')
  refine ((hb.isWeakPerturbationL2 hs hc (s r).val (s r).property).isWeakPerturbationIn
    |>.norm_vacuumExpectation_le_pow_of_cells cell hρ0 hρ hcρ
      (compressMatrix_mem_supportedOperators η (s r).val _ hO)
      (blockOpNorm_compressMatrix_le η (s r).val _ hO) fun j c' hc' hj ↦ ?_).trans ?_
  · refine hb.vacuumExpectation_loopOperator_eq_zero (hθ j) hT hc hs (fun k k' h hk ↦ ?_)
      (s r).property hc' (fun p hp ↦ hplaq j p fun h ↦ hp (hj p h)) (hl j)
    exact (Set.Finite.mem_toFinset _).2 (h.symm.trans_le ((Set.Finite.mem_toFinset _).1 hk))
  · have h1 := (card_preimage_le η A).trans hA
    have h2 := hb.norm_loopOperator_le (l.map (Prod.map η id))
    have h3 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
    gcongr

end YangMills

end LGT

end
