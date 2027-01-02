/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupGap
import LGTLean.Examples.LargeAbelianOrder

/-!
# The small gap near the end of topological order is in the zero-flux sector

For large abelian groups the two levels obtained from the corner lie in the same sector,
`fluxSector L L 1`. The usual small splitting between sectors on the topologically ordered
side cannot account for this pair.
-/

open Filter Topology

noncomputable section

namespace LGT.AbelianPotts

open GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- Invariance under flat central fields includes both winding loops. -/
theorem mem_trivialSector_of_centerInvariant {φ : TorusState G L L}
    (hφ : φ ∈ torusPhysical G L) (hf : IsCenterInvariant φ) :
    groupFun G _ _ φ ∈ fluxSector L L 1 := by
  refine ⟨mem_torusPhysical_iff.mp hφ, fun a b g ↦ ?_⟩
  have hw : ∀ p, HistoryCells.Flat p (windingLoop (M := L) (N := L) 0 0 a b) := fun p ↦ by
    have h := congrFun (flux_windingLoop (M := L) (N := L) 0 0 a b) p
    rw [flux_apply] at h
    exact h
  simp only [Prod.fst_one, Prod.snd_one, one_chr, one_mul]
  exact hf _ (fun _ _ ↦ Commute.all _ _) hw g

/-- Both eigenvalues, in the notation of the flux-sector decomposition. -/
theorem exists_trivialSector_pair {a b r : ℝ} (h : HasLowExcitation G L a b r) :
    ∃ (E₀ E₁ : ℝ) (φ ψ : TorusState G L L), IsGroundState a b E₀ φ ∧ ψ ≠ 0 ∧
      groupFun G _ _ φ ∈ fluxSector L L 1 ∧ groupFun G _ _ ψ ∈ fluxSector L L 1 ∧
      projectionHamiltonian G (rectangularTorus L L) (AbelianDuality.torusPlaquettes L L) a b ψ =
        (E₁ : ℂ) • ψ ∧ E₀ < E₁ ∧ (E₁ - E₀) ^ 2 < r := by
  obtain ⟨E₀, E₁, φ, ψ, hφ, hφ', hψ, hψ0, hψ', hE, hlt, hr⟩ := h
  exact ⟨E₀, E₁, φ, ψ, hφ, hψ0, mem_trivialSector_of_centerInvariant hφ.mem hφ',
    mem_trivialSector_of_centerInvariant hψ hψ', hE, hlt, hr⟩

/-- **A collision within the trivial winding sector near the end of topological order.**
The threshold is the very same one as in `exists_corner_eq_end`. There is no assertion
about which side of the threshold contains the finite-volume pair. -/
theorem exists_trivialSector_pair_near_end : ∃ q₀ : ℕ,
    ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasLevels G a b ∧ ¬HasTopologicalOrder G a b)) ∧
      ∀ a : ℝ, 0 < a → ∀ (L : ℕ) [NeZero L], 32 < L →
        ∃ b, |b - a / lam| < 32 * (a / lam) / L ∧
        ∃ (E₀ E₁ : ℝ) (φ ψ : TorusState G L L), IsGroundState a b E₀ φ ∧ ψ ≠ 0 ∧
          groupFun G _ _ φ ∈ fluxSector L L 1 ∧ groupFun G _ _ ψ ∈ fluxSector L L 1 ∧
          projectionHamiltonian G (rectangularTorus L L)
            (AbelianDuality.torusPlaquettes L L) a b ψ = (E₁ : ℂ) • ψ ∧
          E₀ < E₁ ∧ (E₁ - E₀) ^ 2 < 2048 * a * (a / lam) / L := by
  obtain ⟨C, q₀, -, hε, H⟩ := exists_corner_eq_end
  obtain ⟨q₁, K⟩ := exists_lowExcitation_large_group
  refine ⟨max q₀ q₁, fun G _ _ _ hG ↦ ?_⟩
  have hq := (le_max_left _ _).trans hG
  obtain ⟨lam, hlam, hdist, hord, hcorner⟩ := H G hq _ rfl
  refine ⟨lam, hlam, hdist, hord, fun a ha L _ hL ↦ ?_⟩
  obtain ⟨e, he, hl, hr, -⟩ := hcorner a ha
  obtain ⟨f, c, hac, -, hf, hl', hr', -, hgap⟩ := K G ((le_max_right _ _).trans hG) a ha
  -- Two different thresholds would give incompatible slopes on the intervening interval.
  obtain ⟨E, hE⟩ := exists_groundEnergies G a
  have heq : ∀ b, 0 ≤ b → e b = f b := fun b hb ↦
    tendsto_nhds_unique (he b hb (E b) fun M _ _ ↦ hE b M)
      (hf b hb (E b) fun M _ _ ↦ hE b M)
  have hc : c = a / lam := by
    have hc0 := ha.trans hac
    have hl0 := div_pos ha hlam
    rcases lt_trichotomy c (a / lam) with h | h | h
    · obtain ⟨x, hx, hx'⟩ := exists_between h
      obtain ⟨y, hy, hy'⟩ := exists_between hx'
      have h1 := hl x y (hc0.trans hx).le hy hy'
      rw [heq x (hc0.trans hx).le, heq y ((hc0.trans hx).trans hy).le] at h1
      linarith only [h1, hr' x y hx hy, hy,
        mul_le_mul_of_nonneg_right (hε _ hq) (sub_nonneg.mpr hy.le)]
    · exact h
    · obtain ⟨x, hx, hx'⟩ := exists_between h
      obtain ⟨y, hy, hy'⟩ := exists_between hx'
      have h1 := hr x y hx hy
      rw [heq x (hl0.trans hx).le, heq y ((hl0.trans hx).trans hy).le] at h1
      linarith only [h1, hl' x y (hl0.trans hx).le hy hy', hy,
        mul_le_mul_of_nonneg_right (hε _ hq) (sub_nonneg.mpr hy.le)]
  rw [← hc]
  obtain ⟨b, hb, h⟩ := hgap L hL
  exact ⟨b, hb, exists_trivialSector_pair h⟩

end LGT.AbelianPotts

end
