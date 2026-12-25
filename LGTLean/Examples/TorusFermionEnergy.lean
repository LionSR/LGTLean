/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusUnitCell
import LGTLean.Models.YangMills.FermionTranslation

/-!
# The electric energy of a link on the torus in a gauge theory with fermions

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with **fermions** on the `L × L` torus, on the untruncated
link spaces, with canonical fermions with finitely many modes at a vertex. The couplings, the
hopping amplitudes, the mass and the fermions have a period `ℓ` that divides `L`
(`LGT.YangMills.MatterLattice.IsPeriodic`): the staggered masses and the signs of the hopping terms
of staggered fermions have the period 2. There is no condition on the gauge group, so `SU(3)` is
covered, or on the size of the couplings or of the mass, which may be zero or negative.

**The theorem** (`LGT.YangMills.IsLinkBasis.mean_electric_energy_fermions_torus_le`). Let `Ω` be a
ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let every vertex have a
gauge-invariant vector `χ_v ≠ 0`, for example the empty state. Then the mean electric energy of
every link is at most `2 ℓ² (M₁ + 6 N B) / a₀`, for every `L`, every `Δ` and every order `r` of the
vertices in the Jordan–Wigner strings. So the electric energy of every link is bounded with
probability `3/4` (`LGT.YangMills.IsLinkBasis.norm_cut_electric_fermions_torus_sq_le`), which is the
second hypothesis of the area laws from a gap on the gauge-invariant states.

**The gap is a hypothesis.** This file contains no statement on the entropy.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {bm : Module.Basis m ℂ Mm} {μ₀ : m} {a₀ a₁ B M₁ Δ : ℝ} {L ℓ : ℕ} [NeZero L]
  {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)} {τ : ZMod L × ZMod L → Module.End ℂ Mm}
  {par : ZMod L × ZMod L → m → ℂ} {a : (ZMod L × ZMod L) × Bool → ℝ}
  {β : ZMod L × ZMod L → ℂ} {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
  {χ : ZMod L × ZMod L → Mm}
  {Ω : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ}

/-- **The mean electric energy of a link on the torus in a gauge theory with fermions** with
couplings of period `ℓ`, for a ground state with a gap on the gauge-invariant states: at most
`2 ℓ² (M₁ + 6 N B) / a₀`, for every `L ≥ 2` that is a multiple of `ℓ`, every gap `Δ > 0` and every
order `r` of the vertices. -/
theorem _root_.LGT.YangMills.IsLinkBasis.mean_electric_energy_fermions_torus_le [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hL : 2 ≤ L)
    (hℓ : ℓ ∣ L) (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hper : IsPeriodic ℓ matter a β t M) (hF : IsFermionMatter bm matter τ par)
    (hτ : ∀ w v, τ (v + ℓ • w) = τ v) (r : ZMod L × ZMod L ↪ ℕ)
    (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
      (latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm (squareTorus L) matter τ r (squareTorusPlaquettes L) β t p)
      Ω E₀ Δ) (e : (ZMod L × ZMod L) × Bool) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤
        2 * (ℓ : ℝ) ^ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ := by
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_dvd_of_pos hℓ (by omega)
  exact h.mean_electric_energy_fermions_le hF r
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2) hT
    hb.casimir_eq hf hb.vacuum hb.ev_vacuum hev hb.finite ha₀ hB hΔ hχ0 hχ
    (fun w ↦ isLatticeSymmetry_squareTorus (cellVector ℓ w)) (fun w v ↦ hper.matter _ v)
    (fun w v ↦ hτ _ v) (fun w e ↦ hper.electric _ e.1 e.2) (fun w p ↦ hper.plaquette _ p)
    (fun w e ↦ hper.hopping _ e.1 e.2) (fun w v ↦ hper.mass _ v)
    (card_torus_eq_mul_card_cells hℓ).le card_torus_loops_eq.le hΩ e
    fun w w' h0 ↦ injective_cellVector hℓ1 (add_left_cancel (congrArg Prod.fst h0))

/-- **The electric energy of every link is bounded with probability `3/4`**, by a number that
depends on the bounds of the couplings and on the period only. -/
theorem _root_.LGT.YangMills.IsLinkBasis.norm_cut_electric_fermions_torus_sq_le [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hL : 2 ≤ L)
    (hℓ : ℓ ∣ L) (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hper : IsPeriodic ℓ matter a β t M) (hF : IsFermionMatter bm matter τ par)
    (hτ : ∀ w v, τ (v + ℓ • w) = τ v) (r : ZMod L × ZMod L ↪ ℕ)
    (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
      (latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm (squareTorus L) matter τ r (squareTorusPlaquettes L) β t p)
      Ω E₀ Δ) (e : (ZMod L × ZMod L) × Bool) :
    ‖cut {k : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × m |
      4 * (2 * (ℓ : ℝ) ^ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ + 1) <
        ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4 := by
  obtain ⟨h2, h3⟩ := hb.mean_electric_energy_fermions_torus_le hT hTh ha₀ hB hΔ hL hℓ h hper hF hτ r
    hχ0 hχ hΩ e
  exact hb.norm_cut_electric_sq_le hTh h2 h3

end MatterLattice

end YangMills

end LGT

end
