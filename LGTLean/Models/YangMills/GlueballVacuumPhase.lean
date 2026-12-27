/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Models.YangMills.GlueballParticle
import LGTLean.Reduction.CouplingPhase

/-!
# The ground state is invariant under the symmetries at strong coupling

Let the Kogut–Susskind Hamiltonian of a compact group on the torus have a band of one glueball
(`LGT.YangMills.IsLinkBasis.IsCovariantBand`) for all couplings `s β`, `0 ≤ s ≤ 1`, with the same
constants. If an isometry multiplies the ground state by a phase for each of these couplings, and
fixes the state without flux, then it fixes the ground state for the coupling `β`
(`LGT.YangMills.IsLinkBasis.IsCovariantBand.phase_eq_one`). In particular the ground state is
invariant under the translations: the phases `λ_v` of the covariant band are one
(`LGT.YangMills.IsLinkBasis.IsCovariantBand.shift_phase_eq_one`).
-/

open ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : Directions D → ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The ground state of a covariant band has a gap of at least `2 a c`. -/
theorem IsLinkBasis.IsCovariantBand.isPhaseState
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (hc : 0 < c) (hg : 0 < g) (ha : 0 < a)
    (h1 : K * (θ / a) ≤ 1 / 2) (h2 : K * θ ≤ 2 * a * c)
    {V : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {z : ℂ}
    (hz : V (Ψ 0) = z • Ψ 0) :
    IsPhaseState (invariantLinks b (hypercubicTorus L D)) (fun x ↦ ∑ e, a * ev (x e))
      (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) V
      (2 * a * c) (Ψ 0) (E 0) z where
  mem := h.mem_invariantLinks 0
  norm_eq_one := h.orthonormal.norm_eq_one 0
  eigen := h.eigen 0
  phase := hz
  gap w hw hw0 y hy := by
    refine le_inner_of_orthogonal_zero (isSelfAdjoint_sum _ fun p _ ↦
      hb.isSelfAdjoint_magneticOperator _ _) h.mem_invariantLinks h.orthonormal h.eigen
      (fun k hk ↦ ?_) (fun w hw y hy hw0 ↦ ?_) hw hw0 hy
    · have h3 := (abs_le.1 (h.energy k hk)).1
      linarith
    · refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (h.gap w hw y hy hw0)
      have h4 : 1 / 2 * (a * (4 * c + g)) ≤ (1 - K * (θ / a)) * (a * (4 * c + g)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : 0 < a * g := mul_pos ha hg
      linarith

/-- **The ground state is invariant under the symmetries.** Let there be a covariant band for all
couplings `s β`, `0 ≤ s ≤ 1`, with the same constants, and let the isometry `V` fix the state
without flux and multiply the ground state by a number for each of these couplings. Then `V` fixes
the ground state for the coupling `β`. -/
theorem IsLinkBasis.IsCovariantBand.phase_eq_one [μ.IsMulLeftInvariant]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (hc : 0 < c) (hg : 0 < g) (ha : 0 < a)
    (h1 : K * (θ / a) ≤ 1 / 2) (h2 : K * θ ≤ 2 * a * c)
    {V : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hV : ∀ u v, ⟪V u, V v⟫_ℂ = ⟪u, v⟫_ℂ) (hV0 : V (ketL2 fun _ ↦ o) = ketL2 fun _ ↦ o)
    (H : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (E : Fin (m + 1) → ℝ) (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun q ↦ s * β q) a θ K g Ψ E Φ t lam ∧
        ∃ z : ℂ, V (Ψ 0) = z • Ψ 0) {z : ℂ} (hz : V (Ψ 0) = z • Ψ 0) : z = 1 := by
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  refine eq_one_of_uniform_gap (F := invariantLinks b (hypercubicTorus L D))
    (d := fun x ↦ ∑ e, a * ev (x e))
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg ha.le (hev _)) hV
    (by positivity : 0 < 2 * a * c) (fun s hs0 hs1 ↦ ?_)
    (ketL2_vacuum_mem_invariantLinks hb) (LocalCutoff.norm_ketL2_eq_one _) (fun x ↦ ?_) hV0
    (h.isPhaseState hc hg ha h1 h2 hz)
  · obtain ⟨Ψ', E', Φ', t', lam', h', z', hz'⟩ := H s hs0 hs1
    have h3 := h'.isPhaseState hc hg ha h1 h2 hz'
    simp only [hb.magneticOperator_ofReal_mul, ← Finset.smul_sum] at h3
    exact ⟨_, _, _, h3⟩
  · rw [ketL2_apply]
    split_ifs with hx
    · simp [hx, hb.ev_vacuum]
    · rw [mul_zero]

/-- **The ground state is invariant under the translations.** -/
theorem IsLinkBasis.IsCovariantBand.shift_phase_eq_one [μ.IsMulLeftInvariant]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (hc : 0 < c) (hg : 0 < g) (ha : 0 < a)
    (h1 : K * (θ / a) ≤ 1 / 2) (h2 : K * θ ≤ 2 * a * c)
    (H : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (E : Fin (m + 1) → ℝ) (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun q ↦ s * β q) a θ K g Ψ E Φ t lam) (v : Fin D → ZMod L) :
    lam v = 1 :=
  h.phase_eq_one hc hg ha h1 h2 (V := relabelL2 (torusLinkShift v)) (inner_relabelL2 _)
    (relabelL2_ketL2 _ _) (fun s hs0 hs1 ↦ by
      obtain ⟨Ψ', E', Φ', t', lam', h'⟩ := H s hs0 hs1
      exact ⟨Ψ', E', Φ', t', lam', h', _, h'.shift_vacuum v⟩) (h.shift_vacuum v)

end YangMills

end LGT

end
