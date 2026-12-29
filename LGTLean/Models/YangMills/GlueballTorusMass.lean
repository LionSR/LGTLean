/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballProjections
import LGTLean.Reduction.BandComparison

/-!
# The variational mass of a translation-covariant band

The gap from the vacuum is attained in any nonempty covariant band
under the same smallness estimates used in the construction of the
infinite-volume spectrum. This gives a common variational description
of the mass even when the choices of basis in the band differ.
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
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The band in the original coordinates of the links. -/
theorem IsLinkBasis.IsCovariantBand.isolatedOnLinks
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    PatternGap.IsIsolatedBand (invariantLinks b (hypercubicTorus L D))
      (fun x ↦ ∑ e, a * ev (x e))
      (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      Ψ E Φ t (E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))) := by
  refine ⟨h.mem_invariantLinks, h.orthonormal, h.eigen, fun w hw hp z hz ↦ h.gap w hw z hz hp,
    ?_, h.basis_orthonormal, h.span_eq, h.basis_eigen, h.isHermitian⟩
  have hs : Submodule.span ℂ (Set.range Φ) ≤ invariantLinks b (hypercubicTorus L D) := by
    rw [h.span_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h.mem_invariantLinks j.succ)
  exact fun i ↦ hs (Submodule.subset_span (Set.mem_range_self i))

/-- The gap estimate used for the infinite-volume spectrum already
separates the vacuum, the excited levels and the remaining spectrum. -/
theorem IsLinkBasis.IsCovariantBand.window
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g)
    {k : Fin (m + 1)} (hk : k ≠ 0) :
    E 0 < E k ∧ E k ≤ E 0 + (1 - K * (θ / a)) * (a * (4 * c + g)) := by
  rw [bandGap, mul_min_of_nonneg _ _ ha.le, le_min_iff] at hsmall
  obtain ⟨h1, h2⟩ := hsmall
  obtain ⟨h3, h4⟩ := abs_le.1 (h.energy k hk)
  have h5 := mul_le_mul_of_nonneg_left hsm ha.le
  have h6 : a * (K * (θ / a) * (4 * c + g)) = K * θ * (4 * c + g) := by field_simp
  have h7 : (1 - K * (θ / a)) * (a * (4 * c + g)) =
      a * (4 * c + g) - K * θ * (4 * c + g) := by field_simp
  rw [h6] at h5
  rw [h7]
  constructor <;> nlinarith [mul_pos ha hc, mul_pos ha hg]

/-- A nonempty set of internal labels forces a nonempty first band. -/
theorem IsLinkBasis.IsCovariantBand.pos_dim [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) : 0 < m := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  by_contra! h0
  have h1 := Nat.eq_zero_of_le_zero h0
  subst m
  have hh : Φ (0, q) ∈ Submodule.span ℂ (Set.range Φ) :=
    Submodule.subset_span (Set.mem_range_self _)
  rw [h.span_eq, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hh
  exact h.basis_orthonormal.ne_zero _ hh

/-- An eigenvector attaining the variational gap in the physical
subspace, with the corresponding least energy in the band. -/
theorem IsLinkBasis.IsCovariantBand.exists_mass [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g) :
    ∃ k : Fin (m + 1), k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      IsLeast (Set.range fun j : Fin m ↦ E j.succ - E 0) (E k - E 0) ∧
      IsLeast (PatternGap.IsIsolatedBand.excitationEnergies
        (invariantLinks b (hypercubicTorus L D)) (fun y ↦ ∑ e, a * ev (y e))
        (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
        (Ψ 0) (E 0)) (E k - E 0) := by
  let i : Fin m := ⟨0, h.pos_dim⟩
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase (0 : Fin (m + 1))) E
    ⟨i.succ, by simp⟩
  have hk0 := (Finset.mem_erase.1 hk).1
  have hle : ∀ j, j ≠ 0 → E k ≤ E j := fun j hj ↦ hk' j (by simp [hj])
  refine ⟨k, hk0, hle, ⟨?_, ?_⟩, h.isolatedOnLinks.isLeast_excitationEnergies
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hk0 hle
    (h.window ha hc hg hsm hsmall hk0).2⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk0
    exact ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    simpa only [sub_le_sub_iff_right] using hle _ (Fin.succ_ne_zero j)

variable (hb) in
/-- The gap on a finite torus. An orthogonal pair of normalized
physical eigenstates realizes the difference, which is positive and
is the least expectation relative to the vacuum among all normalized
physical vectors perpendicular to it in the operator domain. -/
def IsLinkBasis.IsTorusMass (L D : ℕ) [NeZero L] (a : ℝ) (β : ℂ) (r : ℝ) : Prop :=
  let V := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps
  let d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ e, a * ev (y e)
  let F := invariantLinks b (hypercubicTorus L D)
  0 < r ∧ ∃ (e : ℝ) (Ω φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
    Ω ∈ F ∧ φ ∈ F ∧ ‖Ω‖ = 1 ∧ ‖φ‖ = 1 ∧ ⟪Ω, φ⟫_ℂ = 0 ∧
    (∀ y, (d y : ℂ) * Ω y + V Ω y = e * Ω y) ∧
    (∀ y, (d y : ℂ) * φ y + V φ y = ((e + r : ℝ) : ℂ) * φ y) ∧
    IsLeast (PatternGap.IsIsolatedBand.excitationEnergies F d V Ω e) r

theorem IsLinkBasis.IsCovariantBand.exists_isTorusMass [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g) :
    ∃ k : Fin (m + 1), k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      IsLeast (Set.range fun j : Fin m ↦ E j.succ - E 0) (E k - E 0) ∧
      E k - E 0 ≤ (1 - K * (θ / a)) * (a * (4 * c + g)) ∧
      hb.IsTorusMass L D a β (E k - E 0) := by
  obtain ⟨k, hk, hle, hm, hv⟩ := h.exists_mass ha hc hg hsm hsmall
  obtain ⟨h0, h1⟩ := h.window ha hc hg hsm hsmall hk
  refine ⟨k, hk, hle, hm, by linarith, sub_pos.2 h0, E 0, Ψ 0, Ψ k,
    h.mem_invariantLinks 0, h.mem_invariantLinks k, h.orthonormal.norm_eq_one 0,
    h.orthonormal.norm_eq_one k, h.orthonormal.2 hk.symm, h.eigen 0, ?_, hv⟩
  rw [add_sub_cancel]
  exact h.eigen k

end LGT.YangMills
