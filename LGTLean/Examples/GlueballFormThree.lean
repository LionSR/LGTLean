/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballResolventThree
import LGTLean.Examples.GlueballForm
import LGTLean.Models.YangMills.PlaquetteExchange

/-!
# The second order of the SU(3) glueball matrix

Let a square and its reverse carry complex conjugate coefficients in the
magnetic interaction. The matrix of energies relative to the vacuum has
a second order term supported on pairs of squares with a common edge.
This includes the diagonal and the two orientations of a single square.
The theorem evaluates `LGT.PatternGap.secondForm` in the SU(3) problem
of `mission.yaml`. It allows unrelated couplings on different squares.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  {L D : ℕ} [NeZero L]

include hb

variable [DecidableEq ι'] (hT : IsColourBasis T)

include hT

omit [NeZero L] in
/-- The oriented square states of SU(3) form an orthonormal family. -/
theorem IsLinkBasis.inner_orientedSquare_three (hL : 3 ≤ L) (i j : PlaquetteIndex L D × Bool) :
    ⟪hb.orientedSquare i, hb.orientedSquare j⟫_ℂ = if i = j then 1 else 0 := by
  exact hb.inner_orientedSquare hT (by decide) hL i j

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.energy_orientedSquare_three [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.orientedSquare i x ≠ 0) (a : ℝ) :
    ∑ e, a * ev (x e) = a * (16 / 3) := by
  have h := hb.energy_orientedSquare hT (by decide) hx a
  norm_num [fundamentalCasimir] at h
  exact h

variable (hc : 0 < c)
include hc

/-- The diagonal element at the vacuum prior to subtraction. -/
theorem IsLinkBasis.vacuum_resolvent_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) 0 (B (ketL2 fun _ ↦ o)) (B (ketL2 fun _ ↦ o)) =
      ∑ i : PlaquetteIndex L D × Bool, ((‖β i.1‖ ^ 2 * (3 / 16 * a⁻¹) : ℝ) : ℂ) := by
  have h := hb.vacuum_resolvent hT hc (by decide) hL β ha
  norm_num [fundamentalCasimir, _root_.mul_inv_rev] at h ⊢
  exact h

omit hb hT hc [μ.IsMulLeftInvariant] [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] [NeZero L] in
theorem squarePairWeight_three (i j : PlaquetteIndex L D × Bool) :
    squarePairWeight 3 i j = pairWeightThree i j := by
  norm_num [squarePairWeight, pairWeightThree, sharedCorrection, parallelReturn,
    neutralReturn, fundamentalCasimir, antisymmetricCasimir]

/-- For equal external labels only diagonal pairs in the intermediate
resolvent occur. -/
theorem IsLinkBasis.diagonal_resolvent_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3))
      (B (hb.orientedSquare i)) (B (hb.orientedSquare i)) =
      ∑ r : PlaquetteIndex L D × Bool, ((‖β r.1‖ ^ 2 * (pairWeightThree i r * a⁻¹) : ℝ) : ℂ) := by
  have h := hb.diagonal_resolvent hT hc (by decide) hL β i ha
  norm_num [fundamentalCasimir, squarePairWeight_three] at h ⊢
  exact h

/-- For unequal external labels there is an exchange term and, if the
underlying squares differ, a vacuum term. -/
theorem IsLinkBasis.exchange_resolvent_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    {i j : PlaquetteIndex L D × Bool} (h : i ≠ j) {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3))
      (B (hb.orientedSquare i)) (B (hb.orientedSquare j)) =
      loopCoefficient β i * star (loopCoefficient β j) *
        (((pairWeightThree i j - if i.1 = j.1 then 0 else 3 / 16) * a⁻¹ : ℝ) : ℂ) := by
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := (Fin D → ZMod L) × Fin D) hc ha (16 / 3)
  dsimp only
  rw [hb.magnetic_sum_orientedSquare, hb.magnetic_sum_orientedSquare,
    resolventForm_sum_complex hδ hd]
  simp only [hb.resolventForm_pairs_three hT hc hL _ _ _ _ ha, ite_eq_right h,
    add_mul, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  have hs : ∀ (k l : PlaquetteIndex L D × Bool) (x : ℝ),
      (∑ r, ∑ u, star (loopCoefficient β r) * loopCoefficient β u *
        (((if r = k ∧ u = l then x else 0) * a⁻¹ : ℝ) : ℂ)) =
        star (loopCoefficient β k) * loopCoefficient β l * ((x * a⁻¹ : ℝ) : ℂ) := by
    intro k l x
    rw [Finset.sum_eq_single k]
    · simp [ite_mul, apply_ite]
    · intro r _ hr
      simp [hr]
    · simp
  rw [hs]
  by_cases hp : i.1 = j.1
  · simp only [hp, ne_eq, not_true_eq_false, false_and, ite_false, ite_true, zero_mul,
      Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    ring
  simp only [hp, ne_eq, not_false_eq_true, true_and, ite_false]
  rw [hs, loopCoefficient_flipLoop, loopCoefficient_flipLoop, star_star]
  push_cast
  ring

section Matrix

/-- Diagonal correction in units of inverse electric coupling. Each
neighbor occurs once, with the squared modulus of its own coefficient. -/
def diagonalThree (β : PlaquetteIndex L D → ℂ) (p : PlaquetteIndex L D) : ℝ :=
  23 / 80 * ‖β p‖ ^ 2 - 11 / 612 * ∑ q ∈ Finset.univ.erase p,
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card * ‖β q‖ ^ 2

omit hb hT hc [μ.IsMulLeftInvariant] [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] in
private theorem diagonalThree_eq [Fact (1 < L)] (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) (a : ℝ) :
    (∑ r : PlaquetteIndex L D × Bool, (‖β r.1‖ ^ 2 * (3 / 16 * a⁻¹) -
       ‖β r.1‖ ^ 2 * (pairWeightThree i r * a⁻¹))) = diagonalThree β i.1 * a⁻¹ := by
  have h := diagonalShift_eq 3 β i a
  norm_num [diagonalShift, singleSquareShift, parallelReturn, neutralReturn,
    fundamentalCasimir, antisymmetricCasimir, parallelExchange, oppositeExchange,
    squarePairWeight_three, _root_.mul_inv_rev, diagonalThree] at h ⊢
  exact h

/-- Linear and quadratic coefficients of the glueball band above the
vacuum, in the basis of oriented square traces. -/
def glueballFormThree (a : ℝ) (β : PlaquetteIndex L D → ℂ)
    (i j : PlaquetteIndex L D × Bool) : ℂ :=
  if i = j then ((diagonalThree β i.1 * a⁻¹ : ℝ) : ℂ)
  else if i.1 = j.1 then
    star (loopCoefficient β i) + loopCoefficient β i ^ 2 * ((3 / 80 * a⁻¹ : ℝ) : ℂ)
  else -(loopCoefficient β i * star (loopCoefficient β j)) *
    ((sharedCorrection i j * a⁻¹ : ℝ) : ℂ)

end Matrix

/-- **The second order of the SU(3) glueball matrix on a torus.**
The electric energy is `16 a / 3`. Relative to the vacuum only equal,
reversed, or neighboring squares interact to second order. -/
theorem IsLinkBasis.secondForm_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    (i j : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3))
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
      (hb.orientedSquare i) (hb.orientedSquare j) = glueballFormThree a β i j := by
  have : Fact (1 < L) := ⟨by omega⟩
  let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
  have h1 : firstForm B (fun _ ↦ o) (hb.orientedSquare i) (hb.orientedSquare j) =
      if i.1 = j.1 ∧ i.2 ≠ j.2 then star (loopCoefficient β i) else 0 := by
    dsimp only [B, orientedSquare]
    rw [hb.firstForm_three hL, loopCoefficient]
    cases h : i.2 <;> simp
  rw [firstForm] at h1
  rw [secondForm, h1, hb.inner_orientedSquare_three hT hL, glueballFormThree]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by simp), zero_add, mul_one,
      hb.diagonal_resolvent_three hT hc hL β i ha, hb.vacuum_resolvent_three hT hc hL β ha,
      neg_add_eq_sub, ← Finset.sum_sub_distrib, ← diagonalThree_eq β i a]
    push_cast
    rfl
  rw [ite_eq_right h, ite_eq_right h, mul_zero, add_zero,
    hb.exchange_resolvent_three hT hc hL β h ha, pairWeightThree]
  by_cases hp : i.1 = j.1
  · have hs : i.2 ≠ j.2 := fun hs ↦ h (Prod.ext hp hs)
    have hj := (eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm h)
    rw [ite_eq_left (And.intro hp hs), ite_eq_left hp, ite_eq_right h, ite_eq_left hp,
      ite_eq_left hp, hj, loopCoefficient_flipLoop, star_star]
    push_cast
    ring
  rw [ite_eq_right (fun h' ↦ hp h'.1), ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
  push_cast
  ring

end LGT.YangMills
