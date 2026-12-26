/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FillingGapTorus
import LGTLean.Examples.PatternVacua

/-!
# The gap of `SU(N)` gauge theory with massless staggered quarks on a ring

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, on a ring of even length `L`,

`a Σ_e E_e² + t Σ_e (ψ†_x U_e ψ_y + h.c.)`, `t` real,

without a mass, commutes with a charge conjugation that exchanges `Q` quarks and `N L - Q` quarks.
So a ground state with a gap on **all** gauge-invariant states is half filled
(`LGT.YangMills.IsLinkBasis.two_mul_eq_of_isGappedGroundStateOn`, on every lattice with two
colours), and by the bound at half filling its gap is at most `4 π² |t| / (N L)`
(`LGT.YangMills.exists_gap_le_ring`), for every `N`, `a` and `t`.

The gap is the distance to the next energy, which may be that of a second vacuum: at strong
coupling and `N ≥ 3` there are two (`LGT.YangMills.exists_hasTwoVacua_torus`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites MatterLattice

/-- **A ground state with a gap is half filled**, on every lattice with two colours, for massless
quarks with real couplings and a group of matrices of determinant one with a charge conjugation:
the number `Q` of the quarks satisfies `2 Q = N |V|`. -/
theorem IsLinkBasis.two_mul_eq_of_isGappedGroundStateOn {G : Type*} [Group G] {n : Type*}
    [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ} {κ V E P ι : Type*} [DecidableEq V]
    [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {f : κ → ℕ}
    (hL : IsUnitaryLink b f (linkU D) (linkUrev D)) (hdet : ∀ g, (D g).det = 1) {Λ : Lattice V E}
    (r : V ↪ ℕ) {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
    (hβ : ∀ p, star (β p) = β p) (ht : ∀ e, star (t e) = t e) {θ : G →* G} (h : IsDualHom D θ)
    (hθ : Continuous θ) (hs : Function.Surjective θ) {s : V → Bool}
    (hcol : ∀ e, s (Λ.dst e) = !s (Λ.src e)) {a : E → ℝ}
    {Ω : ConfigL2 (E ⊕ V) (κ × Finset n)} {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundStateOn
      (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (latticeEnergy ev a fun _ _ ↦ 0) (∑ i, quarkTerm b Λ plaq β t r i) Ω E₀ Δ) {Q : ℕ}
    (hQ : Ω ∈ numberSubspace κ V E Finset.card Q) : 2 * Q = Fintype.card n * Fintype.card V := by
  obtain ⟨Cj, hCj, hCjF, hCp, hCe⟩ := hb.exists_isConjugationOp hT hL hdet Λ r plaq hβ ht h hθ hs
    (η := fun v ↦ if s v then 1 else -1) (fun v ↦ by split_ifs <;> norm_num)
    (u := fun _ _ ↦ ev) fun _ _ ↦ by
      have h1 : diagonalEnd b (fun k ↦ (ev k : ℂ)) = casimir T :=
        b.ext fun k ↦ by rw [diagonalEnd_basis, hb.casimir_eq]
      rw [h1]
      exact commute_dualLink_casimir _ hT
  have hcomm : Commute Cj (∑ i, quarkTerm b Λ plaq β t r i) :=
    Commute.sum_right _ _ _ fun i _ ↦ by
      rcases i with p | e
      · exact hCp p
      · have h1 := hcol e
        refine hCe e (fun h0 ↦ ?_) ?_
        · rw [h0] at h1
          cases h2 : s (Λ.dst e) <;> simp [h2] at h1
        · rw [h1]
          cases s (Λ.src e) <;> simp
  have hd : PreservesEnergy (latticeEnergy ev a fun _ _ ↦ 0) Cj := fun ψ φ hφ x ↦
    (apply_eq_mul_of_forall_ne_zero (U := Cj)
      (f := fun x ↦ ((latticeEnergy ev a (fun _ _ ↦ 0) x : ℝ) : ℂ))
      (g := fun x ↦ ((latticeEnergy ev a (fun _ _ ↦ 0) x : ℝ) : ℂ)) (fun x y hxy ↦ by
        simp only [latticeEnergy]
        congr 2
        exact Finset.sum_congr rfl fun e _ ↦ by rw [hCj.electric x y hxy false e]) hφ x)
  have hr := fun g ↦ hb.isAdjoint_translations g
  have hF := isFermionMatter_fock_lattice (V := V) hU
  obtain ⟨z, hz, hz1⟩ := hΩ.exists_eigenvalue (B := energyBox E V (Finset n) ev)
    (finite_energyBox hb.finite) monotone_energyBox (exists_mem_energyBox (hb.ev_nonneg hc))
    (fun j ψ hψ ↦ cut_energyBox_mem_physicalSubspace (fun g ↦ (hr g).1) (fun g ↦ (hr g).2)
      hF.unitary hT hb.casimir_eq j hψ) hΔ (Unitary.mem_iff.1 hCj.mem_unitary).1 hd hcomm
    (hCjF Ω hΩ.mem)
  obtain ⟨k, hk⟩ : ∃ k, Ω k ≠ 0 := by
    by_contra h0
    push Not at h0
    have h3 := hΩ.norm_eq_one
    rw [show Ω = 0 from lp.ext (funext h0), norm_zero] at h3
    exact zero_ne_one h3
  have hkQ : totalNumber Finset.card k = Q := by_contra fun h0 ↦ hk (hQ k h0)
  have hCk : Cj Ω k ≠ 0 := by
    rw [hz, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (fun h0 ↦ by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1) hk
  have h2 := apply_eq_mul_of_forall_ne_zero (U := Cj) (ψ := Ω) (φ := (Q : ℂ) • Ω)
    (f := fun x ↦ (Fintype.card n * Fintype.card V : ℂ) - totalNumber Finset.card x)
    (g := fun x ↦ (totalNumber Finset.card x : ℂ)) (fun x y hxy ↦ by
      have h3 : totalNumber Finset.card x + totalNumber Finset.card y =
          Fintype.card V * Fintype.card n := by
        rw [totalNumber, totalNumber, ← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun v _ ↦ hCj.card_add x y hxy v, Finset.sum_const, smul_eq_mul,
          Finset.card_univ]
      have h4 : (totalNumber Finset.card x : ℂ) + totalNumber Finset.card y =
          Fintype.card V * Fintype.card n := by exact_mod_cast h3
      linear_combination -h4) (fun y ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : totalNumber Finset.card y = Q
      · rw [hy]
      · rw [hQ y hy, mul_zero, mul_zero]) k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hkQ] at h2
  have h3 := mul_right_cancel₀ hCk h2
  have h4 : (2 : ℂ) * Q = Fintype.card n * Fintype.card V := by linear_combination h3
  exact_mod_cast h4

/-- **`SU(N)` with massless staggered quarks on a ring has no unique vacuum with a gap that is
uniform in the length.** For every `N ≥ 2`, every even `L`, every electric coupling `a` and every
real hopping amplitude `t`, a ground state on the gauge-invariant states of any number of quarks
with the gap `Δ > 0` has `Δ ≤ 4 π² |t| / (N L)`. -/
theorem exists_gap_le_ring {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (L : ℕ) [NeZero L] (_ : Even L) (r : (Fin 1 → ZMod L) ↪ ℕ) (a t : ℝ)
        {Ω : ConfigL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))}
        {E₀ Δ : ℝ}, 0 < Δ →
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L 1)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
          (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) 0 (fun _ ↦ (t : ℂ)) r i)
          Ω E₀ Δ →
        Δ ≤ 4 * Real.pi ^ 2 * |t| / (N * L) := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hgap := hasLinkGap_specialUnitary hT
  obtain ⟨κ, b, ev, o, hb, h⟩ := exists_gap_le_torus_of_not_dvd hN μ hT
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  have hU := isUnitaryLink_linkU continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT hb.haarInner_eq hgap.pos hb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hC i j, coeffInv_mem_casimirCutoff hC i j⟩
  refine ⟨κ, b, ev, o, hb, ?_⟩
  intro L _ hLe r a t Ω E₀ Δ hΔ hΩ
  obtain ⟨s, hs⟩ := exists_twoColouring (D := 1) hLe
  obtain ⟨Q, hQ, h1⟩ := h L 1 0 r (t₀ := |t|) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (abs_nonneg t) (fun _ ↦ (Complex.norm_real t).le) hΔ hΩ
  have h2 := hb.two_mul_eq_of_isGappedGroundStateOn hT hgap.pos hU (fun g ↦ g.property.2) r
    (fun p ↦ star_zero _) (fun _ ↦ Complex.conj_ofReal t) isDualHom_specialUnitaryConj
    continuous_specialUnitaryConj surjective_specialUnitaryConj hs hΔ hΩ hQ
  have h3 : Fintype.card (Fin 1 → ZMod L) = L := by simp [ZMod.card]
  rw [h3, Fintype.card_fin] at h2
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNL : 0 < N * L := Nat.mul_pos (by omega) hL
  refine (h1 fun h0 ↦ ?_).trans (le_of_eq ?_)
  · have h4 := Nat.le_of_dvd (by omega) h0
    omega
  · have h5 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have h6 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp

end YangMills

end LGT

end
