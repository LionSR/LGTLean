/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballLinear
import LGTLean.Examples.GlueballLocalResolvent

/-!
# Reversal of one oriented square

For the second-order problem of `mission.yaml`, the off-diagonal entry
between the two orientations of a square involves a neutral intermediate
state. At four colours there is a second possibility, from two equal
orientations on the left and two equal, reversed orientations on the right.
The two terms have conjugate dependence on the complex magnetic coefficient.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {N : ℕ} [m : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  {L D : ℕ} [NeZero L]

variable [DecidableEq ι'] (hT : IsColourBasis T) (hc : 0 < c)

include hb hT hc


/-- The extra pairing permitted by fourth roots of unity is absent for
all higher numbers of colours. -/
theorem IsLinkBasis.match_oriented_pairs (hN : 3 ≤ N) (hL : 3 ≤ L)
    {a : ℝ} (ha : 0 < a) (y : ℝ) {i r j u : PlaquetteIndex L D × Bool}
    (hn : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
      (hb.twoSquares i r) (hb.twoSquares j u) ≠ 0) :
    (i = j ∧ r = u) ∨ (i = u ∧ r = j) ∨ (r = flipLoop i ∧ u = flipLoop j) ∨
      (N = 4 ∧ r = i ∧ j = flipLoop i ∧ u = j) := by
  have : NeZero N := ⟨by omega⟩
  by_cases h4 : N = 4
  · obtain ⟨g, w, hg, hw⟩ := exists_central_scalar (N := N) (k := 2) (by rw [h4]; decide)
    simp only [h4, true_and]
    exact hb.match_twoSquares_sq hc hT hg hw hL ha y hn
  obtain ⟨g, w, hg, hw⟩ := exists_central_scalar (N := N) (k := 4) (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    rw [show N = 3 by omega] at h
    exact absurd h (by decide))
  rcases hb.match_twoSquares hc hT hg hw hL ha y hn with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

private theorem IsLinkBasis.resolventForm_pairs_flipLoop (hN : 3 ≤ N) (hL : 3 ≤ L)
    {a : ℝ} (ha : 0 < a) (i r u : PlaquetteIndex L D × Bool) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (hb.twoSquares i r) (hb.twoSquares (flipLoop i) u) =
      (if r = flipLoop i ∧ u = i then ((neutralReturn N * a⁻¹ : ℝ) : ℂ) else 0) +
      (if r = i ∧ u = flipLoop i then
        (((if N = 4 then 2 / 5 else 0) * a⁻¹ : ℝ) : ℂ) else 0) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hf := flipLoop_ne i
  by_cases hn : r = flipLoop i ∧ u = i
  · obtain ⟨hr, hu⟩ := hn
    subst r u
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hf h.1), add_zero,
      hb.twoSquares_comm (flipLoop i) i]
    exact hb.resolventForm_neutral hT (by omega) i a
  rw [ite_eq_right hn, zero_add]
  by_cases hd : N = 4 ∧ r = i ∧ u = flipLoop i
  · obtain ⟨h4, hr, hu⟩ := hd
    subst r u
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left h4]
    simpa only [flipLoop_flipLoop] using hb.resolventForm_reversal hT h4 (flipLoop i) a
  have hz : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (hb.twoSquares i r) (hb.twoSquares (flipLoop i) u) = 0 := by
    by_contra h
    rcases hb.match_oriented_pairs hT hc hN hL ha _ h with h | h | h | h
    · exact hf h.1.symm
    · exact hn ⟨h.2, h.1.symm⟩
    · exact hn ⟨h.1, h.2.trans (flipLoop_flipLoop _)⟩
    · exact hd ⟨h.1, h.2.1, h.2.2.2⟩
  rw [hz]
  split_ifs with hr h4
  · exact (hd ⟨h4, hr⟩).elim
  · simp
  · rfl

/-- Reversal on a single square. In SU(4) the two contributions carry
opposite phases for a complex magnetic coefficient. -/
theorem IsLinkBasis.magnetic_reversal (hN : 3 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ) (i : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (B (hb.orientedSquare i)) (B (hb.orientedSquare (flipLoop i))) =
      loopCoefficient β i ^ 2 * ((neutralReturn N * a⁻¹ : ℝ) : ℂ) +
        star (loopCoefficient β i) ^ 2 * (((if N = 4 then 2 / 5 else 0) * a⁻¹ : ℝ) : ℂ) := by
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := (Fin D → ZMod L) × Fin D) hc ha
    (4 * fundamentalCasimir (Fin N))
  dsimp only
  rw [hb.magnetic_sum_orientedSquare, hb.magnetic_sum_orientedSquare,
    resolventForm_sum_complex hδ hd]
  simp only [hb.resolventForm_pairs_flipLoop hT hc hN hL ha, mul_add, Finset.sum_add_distrib]
  have hs (k l : PlaquetteIndex L D × Bool) (z : ℂ) :
      (∑ r, ∑ u, star (loopCoefficient β r) * loopCoefficient β u *
        (if r = k ∧ u = l then z else 0)) =
        star (loopCoefficient β k) * loopCoefficient β l * z := by
    simp [ite_and, mul_ite, Finset.sum_ite_irrel]
  rw [hs, hs, loopCoefficient_flipLoop, star_star, sq, sq]

/-- Numerator of the reversal amplitude at second order. The parameter
is the coefficient of the loop with the orientation on the left. -/
def orientationAmplitude (N : ℕ) (z : ℂ) : ℂ :=
  -(z ^ 2 * neutralReturn N + star z ^ 2 * (if N = 4 then 2 / 5 else 0))

omit hb hT hc in
theorem orientationAmplitude_real (N : ℕ) (x : ℝ) :
    orientationAmplitude N x = ((x ^ 2 * orientationShift N : ℝ) : ℂ) := by
  rw [orientationAmplitude, orientationShift]
  split_ifs <;> simp only [Complex.star_def, Complex.conj_ofReal] <;> push_cast <;> ring

/-- Complete second-order matrix element between one circuit and its
reverse for N ≥ 4. All terms with intermediate squares elsewhere vanish. -/
theorem IsLinkBasis.secondForm_reversal (hN : 4 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ) (i : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
      (hb.orientedSquare i) (hb.orientedSquare (flipLoop i)) =
        orientationAmplitude N (loopCoefficient β i) * (a⁻¹ : ℝ) := by
  have h := hb.firstForm_eq_zero hN hL β i (flipLoop i)
  rw [firstForm] at h
  rw [secondForm, h, zero_add, hb.inner_orientedSquare hT (by omega) hL,
    ite_eq_right (Ne.symm (flipLoop_ne i)), mul_zero, add_zero,
    hb.magnetic_reversal hT hc (by omega) hL β i ha, orientationAmplitude]
  split_ifs <;> push_cast <;> ring

end LGT.YangMills
