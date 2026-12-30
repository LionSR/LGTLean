/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballOrientation

/-!
# The oriented square matrix for SU(N) with N at least four

We calculate the second variation relative to the vacuum in the problem
of `mission.yaml`. It is local even when the magnetic coefficient varies
from plaquette to plaquette. On the diagonal the terms from disjoint
squares cancel. For unequal squares only a common link contributes. On
one square the two orientations couple through the vacuum and adjoint
characters and, at N = 4, through the alternating square.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites


section Coefficients

variable {N L D : ℕ}

/-- Diagonal matrix element of the reduced resolvent on two circuits,
in units of inverse electric coupling. -/
def squarePairWeight (N : ℕ) (i j : PlaquetteIndex L D × Bool) : ℝ :=
  if i.1 = j.1 then (if i = j then parallelReturn N else neutralReturn N)
  else (4 * fundamentalCasimir (Fin N))⁻¹ + squareExchange N i j

private theorem squarePairWeight_sum [Fact (1 < L)] (N : ℕ) (i : PlaquetteIndex L D × Bool)
    (p : PlaquetteIndex L D) :
    let E := (4 * fundamentalCasimir (Fin N))⁻¹
    (E - squarePairWeight N i (p, true)) + (E - squarePairWeight N i (p, false)) =
      if p = i.1 then singleSquareShift N else
       -(((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D p).2.links).card *
         (parallelExchange N + oppositeExchange N)) := by
  by_cases hp : p = i.1
  · subst p
    obtain ⟨q, s⟩ := i
    cases s <;> simp [squarePairWeight, singleSquareShift] <;> ring
  have h := squareExchange_add_flipLoop N i (p, false)
  simp only [flipLoop, Bool.not_false] at h
  simp only [squarePairWeight, ite_eq_right hp, ite_eq_right (Ne.symm hp)]
  linear_combination -h

/-- Diagonal energy after subtraction of the vacuum term. The first
summand comes from the same square, the second from its neighbours. -/
def diagonalShift [NeZero L] (N : ℕ) (β : PlaquetteIndex L D → ℂ) (p : PlaquetteIndex L D) : ℝ :=
  singleSquareShift N * ‖β p‖ ^ 2 -
    (parallelExchange N + oppositeExchange N) * ∑ q ∈ Finset.univ.erase p,
      ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card * ‖β q‖ ^ 2

theorem diagonalShift_eq [NeZero L] [Fact (1 < L)] (N : ℕ) (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) (a : ℝ) :
    let E := a * (4 * fundamentalCasimir (Fin N))
    (∑ r : PlaquetteIndex L D × Bool, (‖β r.1‖ ^ 2 * E⁻¹ -
       ‖β r.1‖ ^ 2 * (squarePairWeight N i r * a⁻¹))) = diagonalShift N β i.1 * a⁻¹ := by
  intro E
  rw [Fintype.sum_prod_type (α₂ := Bool)]
  have hs : ∀ p : PlaquetteIndex L D,
      (∑ s : Bool, (‖β p‖ ^ 2 * E⁻¹ -
        ‖β p‖ ^ 2 * (squarePairWeight N i (p, s) * a⁻¹))) =
      (if p = i.1 then singleSquareShift N else
        -(((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D p).2.links).card *
         (parallelExchange N + oppositeExchange N))) * ‖β p‖ ^ 2 * a⁻¹ := fun p ↦ by
    rw [Fintype.sum_bool, ← squarePairWeight_sum]
    simp only [E, _root_.mul_inv_rev]
    ring
  simp_rw [hs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1), ite_eq_left rfl,
    diagonalShift, sub_mul, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [ite_eq_right (Finset.mem_erase.1 hp).1]
  ring

/-- The matrix of order two for N ≥ 4. -/
def glueballForm [NeZero L] (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ)
    (i j : PlaquetteIndex L D × Bool) : ℂ :=
  if i = j then ((diagonalShift N β i.1 * a⁻¹ : ℝ) : ℂ)
  else if i.1 = j.1 then orientationAmplitude N (loopCoefficient β i) * (a⁻¹ : ℝ)
  else -(loopCoefficient β i * star (loopCoefficient β j)) *
    ((a⁻¹ * squareExchange N i j : ℝ) : ℂ)


variable [NeZero L]

/-- The order-two matrix relative to the vacuum and the bare electric
energy, on the full space of oriented squares. -/
def glueballMatrix (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ :=
  .of (glueballForm N a β)

theorem isHermitian_glueballMatrix (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    (glueballMatrix N a β).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, glueballMatrix, Matrix.of_apply, glueballForm]
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  by_cases hp : i.1 = j.1
  · rw [ite_eq_left hp, ite_eq_left hp.symm,
      (eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm h), loopCoefficient_flipLoop]
    by_cases h4 : N = 4 <;> simp [orientationAmplitude, mul_comm, h4]
  rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), squareExchange_comm N j i]
  simp [mul_comm]

/-- A real rescaling of all coefficients factors out of the entire
matrix as its square. -/
theorem glueballMatrix_scale (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) (x : ℝ) :
    glueballMatrix N a (fun p ↦ (x : ℂ) * β p) =
      ((x ^ 2 / a : ℝ) : ℂ) • glueballMatrix N 1 β := by
  have hc (i : PlaquetteIndex L D × Bool) :
      loopCoefficient (fun p ↦ (x : ℂ) * β p) i = (x : ℂ) * loopCoefficient β i := by
    simp [loopCoefficient, mul_ite, mul_comm]
  have hd (p : PlaquetteIndex L D) :
      diagonalShift N (fun p ↦ (x : ℂ) * β p) p = x ^ 2 * diagonalShift N β p := by
    simp only [diagonalShift, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [mul_sub, Finset.mul_sum, mul_left_comm (x ^ 2)]
  ext i j
  simp only [glueballMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, glueballForm,
    hd, hc, orientationAmplitude, star_mul, Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv]
  split_ifs <;> push_cast <;> ring

/-- All shifts with their multiplicities. -/
def glueballShifts (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    PlaquetteIndex L D × Bool → ℝ :=
  (isHermitian_glueballMatrix N a β).eigenvalues


end Coefficients

variable {N : ℕ} [m : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  {L D : ℕ} [NeZero L]

variable [DecidableEq ι'] (hT : IsColourBasis T) (hc : 0 < c)

include hb hT hc

omit hc in
theorem IsLinkBasis.resolventForm_diagonal (hN : 3 ≤ N) (hL : 3 ≤ L)
    (i j : PlaquetteIndex L D × Bool) (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (hb.twoSquares i j) (hb.twoSquares i j) = ((squarePairWeight N i j * a⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [squarePairWeight]
  split_ifs with hp hij
  · subst j
    exact hb.resolventForm_self hT (by omega) i a
  · rw [(eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm hij)]
    exact hb.resolventForm_neutral hT (by omega) i a
  rw [hb.resolventForm_distinct hT hN hL hp]
  simp only [_root_.mul_inv_rev]
  push_cast
  ring

/-- Only diagonal pairs contribute when the external labels agree.
This remains true for SU(4). -/
theorem IsLinkBasis.diagonal_resolvent (hN : 3 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ) (i : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (B (hb.orientedSquare i)) (B (hb.orientedSquare i)) =
      ∑ r : PlaquetteIndex L D × Bool, ((‖β r.1‖ ^ 2 *
        (squarePairWeight N i r * a⁻¹) : ℝ) : ℂ) := by
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := (Fin D → ZMod L) × Fin D) hc ha
    (4 * fundamentalCasimir (Fin N))
  dsimp only
  rw [hb.magnetic_sum_orientedSquare, resolventForm_sum_complex hδ hd]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · rw [hb.resolventForm_diagonal hT hN hL, loopCoefficient_norm]
    push_cast
    rfl
  · intro u _ hu
    apply mul_eq_zero_of_right
    by_contra hn
    rcases hb.match_oriented_pairs hT hc hN hL ha _ hn with h | h | h | h
    · exact hu h.2.symm
    · exact hu (h.1.symm.trans h.2.symm)
    · exact hu (h.2.trans h.1.symm)
    · exact (flipLoop_ne i) h.2.2.1.symm
  · simp

/-- **Locality and coefficients of the complete oriented square
matrix.** The formula holds for all complex plaquette coefficients,
at positive electric coupling and on every torus of side at least three. -/
theorem IsLinkBasis.secondForm_eq_glueballForm (hN : 4 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ) (i j : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
      (hb.orientedSquare i) (hb.orientedSquare j) = glueballForm N a β i j := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [glueballForm]
  split_ifs with hij hp
  · subst j
    have h := hb.firstForm_eq_zero hN hL β i i
    rw [firstForm] at h
    rw [secondForm, h, zero_add, hb.inner_orientedSquare hT (by omega) hL, ite_eq_left rfl,
      mul_one, hb.diagonal_resolvent hT hc (by omega) hL β i ha,
      hb.vacuum_resolvent hT hc (by omega) hL β ha, neg_add_eq_sub,
      ← Finset.sum_sub_distrib, ← diagonalShift_eq N β i a]
    push_cast
    rfl
  · rw [(eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm hij)]
    exact hb.secondForm_reversal hT hc hN hL β i ha
  · exact hb.secondForm_exchange hT hc (by omega) hL β hp ha

end LGT.YangMills
