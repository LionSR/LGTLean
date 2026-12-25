/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatterPEPS
import LGTLean.Examples.CompactGroupMatterPhysicalGap

/-!
# Projected entangled pair states for matter, from a gap on the gauge-invariant states

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`
be the Hamiltonian of a compact matrix group with matter on the `(L + 1) × (L + 1)` square of
vertices, on the untruncated link spaces, as in
`LGTLean/Examples/CompactGroupMatterPhysicalGap.lean`: finitely many states of the matter at a
vertex, matter that commutes at different vertices, a diagonal gauge-invariant mass, and **no
condition on the size of the couplings or of the mass** other than `0 < a₀ ≤ a_e ≤ a₁` and bounds of
the others.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap`). Let `Ω` be a
gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let the
electric energy of every link be larger than `ε` with probability at most `1/4`. Then a
**gauge-invariant** unit vector within `3/(2 (L + 1))` of `Ω` is a multiple of a projected entangled
pair state on the vertices, with bond dimensions at most `A (L + 1)^w`, where `A` and `w` are
functions of the bounds, of `Δ` and of `ε`.

**Both properties of `Ω` are hypotheses, and the second is not a part of the first**, see
`LGTLean/Examples/CompactGroupMatterPhysicalGap.lean`. The exponent `w` is very large.

*Proof.* `LGT.YangMills.IsLinkBasis.exists_planar_of_placed` gives the hypotheses of
`LGT.LocalCutoff.exists_hasNearbySitePEPS_of_height_le`, and
`LGT.YangMills.MatterSites.hasGaussPEPS_of_nearby` makes the network gauge invariant.

**Not covered**: fermions; symmetric tensors, since only the vector of the network is shown to be
gauge invariant.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks LGT.PEPS
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED MatterLattice

namespace MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **Gauge-invariant projected entangled pair states for gauge-invariant close terms, from a gap on
the gauge-invariant states.** This is
`LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap` for any terms that are gauge
invariant and close (`LGT.YangMills.MatterSites.IsGaugeCloseTerms`), with a height of the states of
a link that does not depend on the bounds. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_closeTerms_of_physical_gap [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C : ℝ, 0 < C ∧ IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
      ∀ (N' k d R : ℕ), 2 ≤ d → 2 ≤ R →
      ∀ {a₀ a₁ B M₁ Δ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → 0 < Δ → ∀ ε : ℝ,
      ∃ (K h₀ : ℕ) (A w : ℝ), 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ} {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
      {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)}
      {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      1 ≤ L → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGaugeCloseTerms b bm (squareLinks L) matter o μ₀ sitePos (fun k ↦ casimirHeight C (ev k))
        S X X'
        (Fintype.card n) N' k d R →
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
          ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K))) ↪
          Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K)) ^ 3),
        HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  classical
  have _ := Fintype.ofFinite m
  have _ : Nonempty m := ⟨μ₀⟩
  obtain ⟨C, hC, hf, H₁⟩ := hb.exists_planar_of_placed hT hTh bm μ₀
  refine ⟨C, hC, hf, fun N' k d' R hd hR {a₀ a₁ B M₁ Δ} ha₀ ha₁ hB hΔ ε ↦ ?_⟩
  obtain ⟨𝔅, m₀, hR', H₁⟩ := H₁ 3 N' k d' R hd hR (M₁ := M₁) ha₀ ha₁ hB ε
  obtain ⟨K₀, d, hKs⟩ := hb.exists_card_states_fst_le (m := m) hT hC
  obtain ⟨K, h₀, A, w, hA, hw, H⟩ := exists_hasNearbySitePEPS_of_height_le 𝔅 (by omega) (max B M₁)
    (2 * max N' 1) hΔ m₀ 3 K₀ d
  set K₁ : ℝ := K₀ * Real.exp (d * K) with hK₁
  set W : ℝ := max K₁ 1 * (Real.exp 1 * (1 + h₀)) ^ (d * (K + 1)) with hW
  have hW0 : 0 < W := by positivity
  refine ⟨K, h₀, W ^ 6 * A, 6 * (d * (K + 1) : ℕ) + w, by positivity, by positivity, ?_⟩
  intro L matter a β t M S X X' Ω E₀ hL h hX hΩ hε j
  obtain ⟨hP, hprod, hU, hΩ', h0⟩ := H₁ isPlacedLattice_squareLinks.toIsPlacement h hX hΩ hε
  have hinv : ∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω := hΩ.mem.1
  have hidle : ∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0 := hΩ.mem.2
  have hnear := H (L := L + 1) (vtx := siteVertex) (by omega) card_siteVertex_le hP hprod hKs hU hΩ'
    h0 (IsIdle o μ₀) (isIdle_of_ne_zero hidle) j
  refine hasGaussPEPS_of_nearby hb hT h.unitary hL hA.le
    (card_le_of_card_states_le (by omega) ((hKs _).trans (le_of_eq ?_))) hΩ.norm_eq_one hinv hidle
    hnear
  rw [hK₁, mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- **Gauge-invariant projected entangled pair states for a compact gauge group with matter, from a
gap on the gauge-invariant states.** Let `b` be an eigenbasis of the electric energy of a link of a
compact matrix group. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε` there
are `C > 0`, `K`, `h₀`, `A` and `w` with the following property. Let `L ≥ 1`, let the couplings and
the matter satisfy the bounds (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), and let `Ω` be
a normalized eigenvector of the Hamiltonian in the space of the physical states, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then `Ω` is within `3/(2 (L + 1))` of a vector as in `LGT.YangMills.MatterSites.HasGaussPEPS`: a
gauge-invariant unit vector that is a multiple of a projected entangled pair state on the vertices,
with bond dimensions at most `A (L + 1)^w` and with
`E² ≤ C ((K + 1) ⌈log (L + 1 + h₀)⌉ + K)²` on every link.

The couplings are arbitrary within the bounds, and the constants do not depend on `L`. **Both
properties of `Ω` are hypotheses**, and the second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ (C : ℝ) (K h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ} {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      1 ≤ L → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M) (∑ p, matterTerm b bm matter β t p) Ω E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
          ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K))) ↪
          Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K)) ^ 3),
        HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  obtain ⟨C, hC, hf, H⟩ := hb.exists_hasGaussPEPS_closeTerms_of_physical_gap hT hTh bm μ₀
  obtain ⟨K, h₀, A, w, hA, hw, H⟩ := H (loopProducts (Fintype.card n)) 4 5 2 (by norm_num) le_rfl
    (M₁ := M₁) ha₀ ha₁ hB hΔ ε
  exact ⟨C, K, h₀, A, w, hC, hA, hw, fun hL h hΩ hε ↦
    H hL h (isPlacedLattice_squareLinks.isGaugeCloseTerms h.unitary hf o μ₀) hΩ hε⟩

end MatterSites

end YangMills

end LGT

end
