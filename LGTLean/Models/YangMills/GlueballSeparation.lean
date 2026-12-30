/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballRestLevels
import LGTLean.Models.YangMills.TorusExcitationBounds
import LGTLean.Reduction.BandTorusSeparation

/-!
# An eigenstate one unit of momentum above the rest state

The signed comparison gives a variational lower bound on the complement
of two states. A character on a single axis gives a matching upper bound,
up to the ratio of the two comparison constants.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]
  {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

theorem IsLinkBasis.IsCovariantBand.exists_first_momentum_level [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (μ₀ : Fin D) {s : Q → ℝ} (hs : ∀ i, s i * s i = 1)
    {e δ A : ℝ} (hδ : 0 ≤ δ)
    (hform : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
        (e + δ * momentumWeight k) (e + A * momentumWeight k) δ) :
    ∃ (j : Fin m) (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℝ),
      (∀ i, χ (Pi.single i 1) = Complex.exp (Complex.I * k i)) ∧
      momentumWeight k = firstMomentumWeight L ∧
      e + δ * firstMomentumWeight L ≤ E j.succ ∧ E j.succ ≤ e + A * firstMomentumWeight L ∧
      hb.HasMomentumLevel (fun _ ↦ β) a Ψ lam χ (E j.succ) := by
  classical
  obtain ⟨χ, k, hk, hwt⟩ := exists_firstMomentumWeight (L := L) μ₀
  have H := hform k ⟨χ, hk⟩
  have hM := isHermitian_blochMatrix h.isHermitian h.shift_matrix
    (k := fun i ↦ (k i : ℂ)) fun _ ↦ Complex.ofReal_im _
  obtain ⟨r, hr, htop⟩ := H.exists_le (isHermitian_signedMatrix s hM)
  have hlo := H.le_re hδ hr
  rw [Complex.ofReal_re, hwt] at hlo
  rw [hwt] at htop
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_signedMatrix hs,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hr
  obtain ⟨i, hi⟩ := (h.mem_spectrum_iff_orderedLevels k (r - E 0)).1
    (by rw [sub_add_cancel]; exact hr)
  obtain ⟨j, hj, hj'⟩ := h.exists_momentum_orderedLevels hk i
  have he : E j.succ = r := by linarith only [hj, hi]
  exact ⟨j, χ, k, hk, hwt, hlo.trans_eq he.symm, he.trans_le htop, hj'⟩

/-- Variational bounds on the physical space with one energy scale for a
nonzero momentum and a second one for the opposite symmetry eigenvalue.
The bounds `b₁,b₂` must also fit below the complementary threshold. -/
theorem IsLinkBasis.IsCovariantBand.torus_excitation_bounds [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (μ₀ : Fin D) {U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hu : IsEnergySymmetry (fun x ↦ ∑ i, a * ev (x i)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) U)
    (ρ : Equiv.Perm Q) (hρ : Function.Involutive ρ) (hΦ : ∀ x i, U (Φ (x, i)) = Φ (x, ρ i))
    {s : Q → ℝ} (hs : ∀ i, s i * s i = 1) {r : ℝ} (hr : r * r = 1)
    (hsr : ∀ i, s i * r = s (ρ i))
    {e δ A : ℝ} (hδ : 0 ≤ δ)
    (hform : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
        (e + δ * momentumWeight k) (e + A * momentumWeight k) δ)
    {z : ℂ} (hz : z ≠ 0) {φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hφ : φ = z • restVector Φ (fun i ↦ (s i : ℂ))) (he : E 0 < e)
    (hp : hb.IsTorusMassPair L D a β (e - E 0) (E 0) (Ψ 0) φ)
    {b₁ b₂ u : ℝ} (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂)
    (h₁ : b₁ ≤ δ * firstMomentumWeight L) (h₂ : b₂ ≤ 2 * Fintype.card Q * δ)
    (h₃ : e + b₂ ≤ E 0 + (1 - K * (θ / a)) * (a * (4 * c + g)))
    (h₄ : A * firstMomentumWeight L ≤ u) :
    hb.HasTorusExcitationBounds L D a β e (Ψ 0) φ U r b₁ b₂ u := by
  obtain ⟨-, hmem, -, hn, ho, -, heφ, -⟩ := hp
  rw [add_sub_cancel] at heφ
  have hT : IsSelfAdjoint (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) :=
    isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hsep := h.isolatedOnLinks.torus_separation hT hu h.shift_matrix ρ hρ hΦ hs hr hsr
    hδ (u := fun k ↦ e + A * momentumWeight k) hform hz hφ hn heφ
  have hboth := hsep.mono (le_min ((add_le_add_right hb₂ e).trans h₃)
    (add_le_add_right h₁ e)) (le_min h₃ (add_le_add_right h₂ e))
  refine ⟨hboth, fun w hw h₀ y hy hw' ↦ hboth.eq_smul hT (lt_add_of_pos_right e hb₁)
    hmem hn ho heφ hw h₀ hy hw', ?_⟩
  obtain ⟨j, χ, k, hk, hwt, hlo, hhi, w, hw, hwm, -, -, hw'⟩ :=
    h.exists_first_momentum_level μ₀ hs hδ hform
  have hlow := (add_le_add_right h₁ e).trans hlo
  have he' : e < E j.succ := (lt_add_of_pos_right e hb₁).trans_le hlow
  exact ⟨E j.succ, w, hlow, hhi.trans (add_le_add_right h₄ e), hwm, hw,
    inner_eq_zero_of_energy_ne hT (he.trans he').ne (h.eigen 0) hw',
    inner_eq_zero_of_energy_ne hT he'.ne heφ hw', hw'⟩

/-- The window estimates leave a fixed margin between the mass level and
the threshold used on the orthogonal complement of the band. -/
theorem IsLinkBasis.IsCovariantBand.mass_margin [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g)
    {e : ℝ} {φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hp : hb.IsTorusMassPair L D a β (e - E 0) (E 0) (Ψ 0) φ) :
    e + a * g / 4 ≤ E 0 + (1 - K * (θ / a)) * (a * (4 * c + g)) := by
  obtain ⟨i, hi, -, -, hm⟩ := h.exists_mass ha hc hg hsm hsmall
  obtain ⟨-, -, -, -, -, -, -, hmin⟩ := hp
  have he : E i = e := by linarith only [hm.unique hmin]
  have htop := (abs_le.mp (h.energy i hi)).2
  rw [bandGap, mul_min_of_nonneg _ _ ha.le, le_min_iff] at hsmall
  have h₁ := mul_le_mul_of_nonneg_left hsm ha.le
  have h₂ : (1 - K * (θ / a)) * (a * (4 * c + g)) =
      a * (4 * c + g) - a * (K * (θ / a) * (4 * c + g)) := by ring
  rw [h₂]
  linarith only [htop, he, h₁, hsmall.2, mul_pos ha hg]

end LGT.YangMills
