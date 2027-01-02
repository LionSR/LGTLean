/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDChargeClasses
import LGTLean.Examples.CompactQEDStaticPotential
import LGTLean.Gauge.CoulombCost

/-!
# The excess over Coulomb energy in compact QED

Let `V(q)` be the static potential for the Hamiltonian of
arXiv:1503.02312v2, line 726, with the charge convention of lines
749–752, and let `C(q)` be the Coulomb energy at the same coupling.
For any finite lattice and any family of closed plaquette paths,

* `V(q) - C(q)` depends only on the class of `q` modulo the image of
  the integer Laplacian.
* It is nonnegative and at most `g²/8` times the size of a cut.
* If the integer dual optimizer divided by two also solves the real
  Poisson problem, the upper bound is attained up to `|P|/g²`.

These deductions combine the translation of the Hamiltonian, the
diamagnetic bound in `CompactQEDStaticPotential.lean` and the signed
flow theorem of Frank and Murota, arXiv:2007.03507v3, Theorem 5.2,
(5.12). They concern arbitrary static charges satisfying Gauss's law.
There is no flux cutoff.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype P] {Λ : Lattice V E} {pl : P → Σ v, Λ.Path v v} {g : ℝ} {q : V → ℤ}

/-- The static potential less the classical electrostatic energy. -/
def coulombCorrection (Λ : Lattice V E) (pl : P → Σ v, Λ.Path v v) (g : ℝ) (q : V → ℤ) : ℝ :=
  staticPotential Λ pl g q - g ^ 2 / 2 * Λ.coulombCost q

/-- Adding an integer Laplacian to the charge leaves the correction unchanged. -/
theorem coulombCorrection_add_gradient (u : E → ℤ) (φ : V → ℤ) :
    coulombCorrection Λ pl g (Λ.divergence (u + Λ.intGradient φ)) =
      coulombCorrection Λ pl g (Λ.divergence u) := by
  rw [coulombCorrection, coulombCorrection,
    staticPotential_add_gradient (w := Λ.intGradient φ) (φ := φ) (fun _ ↦ rfl)]
  simp only [hopData]
  linarith only [congrArg (g ^ 2 / 2 * ·) (Λ.sum_sq_sub_coulombCost_add_gradient u φ)]

/-- A table indexed by binary fields suffices to recover the exact static
potential for every charge. The remaining term is the Coulomb energy. -/
theorem exists_binary_correction (hq : ∃ u : E → ℤ, Λ.divergence u = q) :
    ∃ z : E → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧
      staticPotential Λ pl g q =
        g ^ 2 / 2 * Λ.coulombCost q + coulombCorrection Λ pl g (Λ.divergence z) := by
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨z, φ, hz, hd⟩ := Λ.exists_binary_flux u
  refine ⟨z, hz, ?_⟩
  rw [funext hd, ← coulombCorrection_add_gradient z φ, coulombCorrection]
  ring

/-- The diamagnetic inequality, taking the supremum over all potentials. -/
theorem coulombCorrection_nonneg (hg : g ≠ 0) (hq : ∃ u : E → ℤ, Λ.divergence u = q) :
    0 ≤ coulombCorrection Λ pl g q := by
  rw [coulombCorrection, sub_nonneg, mul_comm, ← le_div_iff₀ (by positivity)]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨u, rfl⟩ := hq
  rw [le_div_iff₀ (by positivity), staticPotential, Lattice.coulombTest]
  linarith only [add_le_groundEnergy_charges (Λ := Λ) (plaq := pl) hg
    (q := Λ.divergence u) ⟨u, fun _ ↦ rfl⟩ p]

private theorem correction_le_of_flux (hg : g ≠ 0) (u : E → ℤ) :
    coulombCorrection Λ pl g (Λ.divergence u) ≤
      g ^ 2 / 2 * ((∑ e, (u e : ℝ) ^ 2) - Λ.coulombCost (Λ.divergence u)) := by
  rw [coulombCorrection, staticPotential, mul_sub]
  linarith only [groundEnergy_charges_le (Λ := Λ) (plaq := pl) (l₀ := u) hg
    (q := Λ.divergence u) (fun _ ↦ rfl)]

/-- A cut bound independent of the magnitudes of the charges. Only links
joining vertices of different potential parity contribute. -/
theorem exists_cut_bound (hg : g ≠ 0) (hq : ∃ u : E → ℤ, Λ.divergence u = q) :
    ∃ φ : V → ℤ, coulombCorrection Λ pl g q ∈
      Set.Icc (0 : ℝ) (g ^ 2 / 8 * (Λ.parityCut φ).card) := by
  obtain ⟨z, φ, hz, _, h⟩ := Λ.exists_minimizer_le_cut hq
  refine ⟨φ, coulombCorrection_nonneg hg hq, ?_⟩
  rw [← hz] at h ⊢
  refine (correction_le_of_flux hg z).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.2 (sq_nonneg g)]

omit [Fintype V] in
private theorem electric_lower (z : E → ℤ)
    (hz : ∀ y : E → ℤ, Λ.divergence y = Λ.divergence z → ∑ e, z e ^ 2 ≤ ∑ e, y e ^ 2) :
    (hopData Λ pl g).diag z - Fintype.card P / g ^ 2 ≤
      staticPotential Λ pl g (Λ.divergence z) := by
  let H := hopData Λ pl g
  have h₀ : H.groundEnergy Set.univ ≤ 0 :=
    (isFluxSystem (Λ := Λ) (plaq := pl) (g := g)).groundEnergy_nonpos
      (by positivity) (fun b ↦ by positivity) (by simp)
  have hn : ‖hoppingPart H‖ ≤ Fintype.card P / g ^ 2 := by
    refine (norm_hoppingPart_le H).trans ?_
    simp only [H, hopData, abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity),
      sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine le_sub_iff_add_le.mpr ((add_le_of_nonpos_right h₀).trans ?_)
  refine le_groundEnergy ⟨z, fun _ ↦ rfl⟩ fun y hy ↦ ?_
  let d := fun l ↦ max (H.diag z) (H.diag l)
  have h := sub_norm_mul_le_energy (d := d) (fun _ ↦ le_max_left _ _)
    (hoppingPart H) hy
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hn (H.diag z)) (sq_nonneg ‖y‖)).trans
    (h.trans_eq ?_)
  rw [energy, energy]
  refine congrArg (· + _) (tsum_congr fun l ↦ ?_)
  by_cases hl : y l = 0
  · simp [hl]
  have he : H.diag z ≤ H.diag l := by
    simp only [H, hopData]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz l (funext (hy.2 hl))) (by positivity)
  rw [show d l = H.diag l from max_eq_right he]

/-- At a half-integral Coulomb field a simultaneous optimizer of the
integer and real dual problems gives matching bounds up to the norm
of the magnetic term. -/
theorem coulombCorrection_half (hg : g ≠ 0) {z : E → ℤ} {φ : V → ℤ}
    (h : ∀ i, |2 * z i - Λ.intGradient φ i| ≤ 1)
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * Λ.divergence z v) :
    coulombCorrection Λ pl g (Λ.divergence z) ∈
      Set.Icc (g ^ 2 / 8 * (Λ.parityCut φ).card - Fintype.card P / g ^ 2)
        (g ^ 2 / 8 * (Λ.parityCut φ).card) := by
  have he := Λ.sum_sq_sub_coulombCost_eq_quarter h hd
  refine ⟨?_, ?_⟩
  · have hm := electric_lower (Λ := Λ) (pl := pl) (g := g) z fun y hy ↦ by
      rw [← Λ.fluxDual_eq_of_nearest h, ← hy]
      exact Λ.fluxDual_le y φ
    rw [coulombCorrection]
    change g ^ 2 / 2 * (∑ e, (z e : ℝ) ^ 2) - _ ≤ _ at hm
    linarith only [hm, congrArg (g ^ 2 * ·) he]
  · refine (correction_le_of_flux hg z).trans ?_
    rw [he]
    exact le_of_eq (by ring)

end LGT.CompactQED
