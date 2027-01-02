/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallLaw

/-!
# The spectrum of the closed Hamiltonian from low states of different quark numbers

Consider `SU(N)` gauge theory with staggered quarks on the ring `ℤ/L`, with Hamiltonian
`H - μ' 𝒩`, where `𝒩` is the quark number. In the representation by functions of the
configurations, let `Ψ_i`, `i ∈ I`, be `k ≥ 1` orthonormal physical eigenvectors with quark
numbers `Q_i` and energies `E_i ∈ [e, e + δ]`, and let the energies on their orthogonal complement
be at least `e + Δ` (`LGT.FluxTail.IsGappedGroundSpaceOn`). The numbers `Q_i` may be different.
Then:

* the closure of `H - μ' 𝒩` on the Hilbert space of the gauge-invariant states is self-adjoint,
  has `k` eigenvalues, with multiplicity, in `[e, e + δ]`, and its remaining spectrum is in
  `[e + Δ, ∞)` (`ManyBody.HasLowEigenspace`);
* the lowest energy `F(n)` among the states with `n` quarks satisfies `e ≤ F(Q_i) ≤ E_i`, and
  `F(n) ≥ e + Δ` if `n` is none of the `Q_i` and there are physical states with `n` quarks.

Each `Ψ_i` is a trial state for its quark number. A subspace with another quark number is
orthogonal to all `Ψ_i`.

## Main results

* `LGT.FluxTail.IsGappedGroundSpaceOn.trial_in`, `LGT.FluxTail.IsGappedGroundSpaceOn.bound_in`:
  the two general facts on subspaces.
* `LGT.YangMills.IsQuarkLinkBasis.mixed_band`: the theorem.
-/

open LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.FluxTail

variable {X I : Type*} {K S : Submodule ℂ ℓ²(X, ℂ)} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {d : X → ℝ} {ψ : I → ℓ²(X, ℂ)} {E : I → ℝ} {e δ Δ : ℝ} {B : ℕ → Set X}

/-- If one of the low eigenvectors `ψ_i` of `d + T` in `K` lies in the subspace `S`, then `K ∩ S`
contains a normalized state with mean energy at most `E_i`. -/
theorem IsGappedGroundSpaceOn.trial_in (h : IsGappedGroundSpaceOn K d T ψ E e δ Δ)
    {i : I} (hi : ψ i ∈ S) : HasTrialState (K ⊓ S) d T (E i) := by
  refine ⟨ψ i, ⟨h.mem i, hi⟩, h.orthonormal.1 i, (E i : ℂ) • ψ i - T (ψ i), fun x ↦ ?_, ?_⟩
  · change E i * ψ i x - T (ψ i) x = _
    rw [← h.eigen i x, add_sub_cancel_right]
  · rw [sub_add_cancel, inner_smul_right, inner_self_eq_norm_sq_to_K, h.orthonormal.1 i]
    simp

/-- Let all low eigenvectors `ψ_i` be orthogonal to the subspace `S`, and let `K` be preserved by
the restriction to an increasing sequence of finite sets of configurations that exhausts them.
Then all normalized states of `K ∩ S` with finite energy have mean energy at least `e + Δ`. -/
theorem IsGappedGroundSpaceOn.bound_in [Finite I] (h : IsGappedGroundSpaceOn K d T ψ E e δ Δ)
    (hB : ∀ n, (B n).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ n, x ∈ B n)
    (hBK : ∀ n, ∀ z ∈ K, cut (B n) z ∈ K) (hS : ∀ i, ∀ z ∈ S, ⟪ψ i, z⟫_ℂ = 0) :
    HasEnergyBound (K ⊓ S) d T (e + Δ) := by
  intro z hz hn y hy
  have hh := h.gap_of_forall_eq (x := z) (y := y + T z) hB hmono hex hBK
    (fun x ↦ by change y x + T z x = _; rw [hy]) hz.1 (fun i ↦ hS i z hz.2)
  simpa [hn] using hh

end LGT.FluxTail

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT.YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  (hT : IsColourBasis T) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

attribute [local instance high] LinearOrder.toDecidableEq

/-- Let `k ≥ 1` orthonormal physical eigenvectors `Ψ_i` with quark numbers `Q_i` have energies in
`[e, e + δ]`, and let the energies on their orthogonal complement be at least `e + Δ`, `Δ ≥ 0`.
Then the closed Hamiltonian at the chemical potential `μ'` has exactly `k` eigenvalues, with
multiplicity, in `[e, e + δ]`, and no other spectrum below `e + Δ`. For each `i` the states with
`Q_i` quarks are nonzero and their lowest energy lies in `[e, E_i]`; for every other quark number
that occurs it is at least `e + Δ`. -/
theorem IsQuarkLinkBasis.mixed_band
    [μ.IsOpenPosMeasure] [Nontrivial (Fin N)]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {L : ℕ} [NeZero L] [Fact (1 < L)]
    (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
    {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
    {t : (Fin 1 → ZMod L) × Fin 1 → ℂ} (ha₀ : 0 < a₀)
    {I : Type} [Fintype I] {k : ℕ} (hk : 0 < k) (hcard : Fintype.card I = k)
    {Ψ : I → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))}
    {E : I → ℝ} {Q : I → ℕ} {μ' e δ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hQ : ∀ i, Ψ i ∈ numberSubspace κ (Fin 1 → ZMod L) ((Fin 1 → ZMod L) × Fin 1)
      (Finset.card : Finset (Fin N) → ℕ) (Q i))
    (hΨ : letI : DecidableEq (Fin 1 → ZMod L) := Fintype.decidablePiFintype
      IsGappedGroundSpaceOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
        (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - μ') * S.card)
        (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) Ψ E e δ Δ) :
    letI := rankOrder r
    HasLowEigenspace (closedOperator (fun _ : Fin 1 → ZMod L ↦ basis (Fin N)) μ
        continuous_specialUnitaryHom
        (massiveHamiltonian (Λ := hypercubicTorus L 1) hT β (hypercubicSquares L 1) t
          (fun _ ↦ a₀) fun x ↦ m x - μ')
        (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L 1) hT β
          (hypercubicSquares L 1) t (fun _ ↦ a₀) fun x ↦ m x - μ')) k e δ Δ ∧
      (∀ i, numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m (Q i) ≠ ⊥ ∧
        e ≤ quarkEnergy hT μ a₀ m β t (Q i) - μ' * Q i ∧
        quarkEnergy hT μ a₀ m β t (Q i) - μ' * Q i ≤ E i) ∧
      ∀ n : ℕ, (∀ i, n ≠ Q i) →
        numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m n ≠ ⊥ →
        e + Δ ≤ quarkEnergy hT μ a₀ m β t n - μ' * n := by
  let _ := rankOrder r
  let p := (Fintype.equivFinOfCardEq hcard).symm
  have he := hΨ.relabel p
  have hE := quarkEnergy_eq_sInf hT μ (a₀ := a₀) (m := m) (β := β) (t := t) hq r
  obtain ⟨_, hb, ⟨f, hUl⟩, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hdet : ∀ g, (specialUnitaryHom (Fin N) g).det = 1 := fun g ↦
    (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev : ∀ x, 0 ≤ ev x := fun x ↦ by
    by_cases hx : x = o
    · rw [hx, hb.ev_vacuum]
    · exact hC.le.trans (hb.le_ev x hx)
  refine ⟨hasLowEigenspace_of_isGappedGroundSpaceOn μ hC.le hb ha₀ hT hdet hUl r hk hΔ he,
    fun i ↦ ?_, fun n hn hne ↦ ?_⟩
  · have hlow : ∀ a ∈ quarkEnergies b ev o (hypercubicTorus L 1)
        (hypercubicSquares L 1) β t a₀ m r (Q i), e + μ' * Q i ≤ a := fun _ ha ↦
      (le_of_mem_quarkEnergies_of_groundSpace (Q := Q i) he hΔ hT hl hr hU hUl
        hb.casimir_eq hev hb.finite ha).1
    obtain ⟨a, ha, hle⟩ := (hΨ.trial_in (hQ i)).mem_quarkEnergies
    refine ⟨(hE (Q i)).2.2 ⟨a, ha⟩, ?_⟩
    rw [(hE (Q i)).1]
    constructor
    · exact le_sub_iff_add_le.mpr (le_csInf ⟨a, ha⟩ hlow)
    · exact sub_le_iff_le_add.mpr ((csInf_le ⟨_, hlow⟩ ha).trans hle)
  · have hgap := hΨ.bound_in
      (MatterLattice.finite_energyBox (E := (Fin 1 → ZMod L) × Fin 1) (V := Fin 1 → ZMod L)
        (m := Finset (Fin N)) hb.finite) MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev)
      (fun j _ hz ↦ MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
        (MatterLattice.isFermionMatter_fock_lattice (V := Fin 1 → ZMod L) hU).unitary
        hT hb.casimir_eq j hz)
      (S := numberSubspace κ (Fin 1 → ZMod L) ((Fin 1 → ZMod L) × Fin 1) Finset.card n)
      (fun i z hz ↦ by
        rw [lp.inner_eq_tsum]
        refine (tsum_congr fun x ↦ ?_).trans tsum_zero
        by_cases hx : MatterSites.totalNumber Finset.card x = Q i
        · rw [hz x fun h ↦ hn i (h.symm.trans hx), inner_zero_right]
        · rw [hQ i x hx, inner_zero_left])
    rw [(hE n).1]
    exact le_sub_iff_add_le.mpr (le_csInf ((hE n).2.1 hne)
      fun _ ha ↦ hgap.le_of_mem_quarkEnergies ha)

end LGT.YangMills
