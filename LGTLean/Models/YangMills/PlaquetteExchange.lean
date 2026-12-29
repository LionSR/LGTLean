/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteContractions

/-!
# Exchange of two distinct circuits in the one-particle band

In second order, a pair of different squares can be joined in two ways.
Exchanging the circuits tests an electric resolvent at the two-square
state. Returning each square to its opposite orientation tests only the
vacuum. A central scalar distinct from its inverse suffices, including
the defining representation of SU(4). This is the part of the dispersion
problem of `mission.yaml` that does not involve the spectrum at a single square.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Coefficients

variable {P : Type*}

/-- The coefficient of an oriented Wilson loop. -/
def loopCoefficient (β : P → ℂ) (i : P × Bool) : ℂ :=
  if i.2 then star (β i.1) else β i.1

@[simp] theorem loopCoefficient_flipLoop (β : P → ℂ) (i : P × Bool) :
    loopCoefficient β (flipLoop i) = star (loopCoefficient β i) := by
  cases h : i.2 <;> simp [flipLoop, loopCoefficient, h]

theorem loopCoefficient_norm (β : P → ℂ) (i : P × Bool) :
    star (loopCoefficient β i) * loopCoefficient β i = ((‖β i.1‖ ^ 2 : ℝ) : ℂ) := by
  cases h : i.2 <;>
    simp [loopCoefficient, h, Complex.conj_mul', Complex.mul_conj']

end Coefficients

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable {L D : ℕ}

include hb

/-- One oriented circuit of a square on the electric vacuum. -/
def IsLinkBasis.orientedSquare (i : PlaquetteIndex L D × Bool) :
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
  hb.loopOperator (orientedSteps i.1 i.2) (ketL2 fun _ ↦ o)

variable [NeZero L]

theorem IsLinkBasis.magnetic_sum_apply (β : PlaquetteIndex L D → ℂ)
    (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) ψ =
      ∑ i : PlaquetteIndex L D × Bool,
        loopCoefficient β i • hb.loopOperator (orientedSteps i.1 i.2) ψ := by
  rw [_root_.sum_apply, Fintype.sum_prod_type (α₂ := Bool)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, magneticOperator, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply]
  rfl

theorem IsLinkBasis.magnetic_sum_orientedSquare (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) :
    (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (hb.orientedSquare i) =
      ∑ r, loopCoefficient β r • hb.twoSquares i r := by
  rw [hb.magnetic_sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hb.twoSquares_comm i r]
  rfl

variable [μ.IsMulLeftInvariant] [Nonempty n] [DecidableEq ι'] (hc : 0 < c)
    (hT : IsColourBasis T) (hD0 : ∀ X, X ∈ lieAlgebra D₀ ↔ X.trace = 0)
    {g : G} {w : ℂˣ} (hg : D₀ g = (w : ℂ) • 1) (hw : w ^ 2 ≠ 1)

include hc hT hD0 hg hw

/-- Only the exchanged pair and the product of two neutral pairs contribute
to the resolvent between distinct squares. The second term comes from the
shared vacuum and has the opposite sign for positive energy. -/
theorem IsLinkBasis.resolventForm_exchange (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1)
    (r u : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    let R := resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
    R (hb.twoSquares i r) (hb.twoSquares j u) =
      (if r = j ∧ u = i then R (hb.twoSquares i j) (hb.twoSquares i j) else 0) +
      (if r = flipLoop i ∧ u = flipLoop j then ((-(a * y)⁻¹ : ℝ) : ℂ) else 0) := by
  dsimp only
  by_cases h : r = j ∧ u = i
  · have hn : ¬(r = flipLoop i ∧ u = flipLoop j) :=
      fun h' ↦ hij (show (flipLoop i).1 = j.1 from congrArg Prod.fst (h'.1.symm.trans h.1))
    rw [ite_eq_left h, ite_eq_right hn, add_zero, h.1, h.2, hb.twoSquares_comm j i]
  rw [ite_eq_right h, zero_add]
  split_ifs with h'
  · rw [h'.1, h'.2, hb.resolventForm_neutral_distinct hT hD0 hL hij]
  by_contra hn
  exact (hb.match_twoSquares_of_ne hc hT hg hw hL ha y hij hn).elim h h'

/-- The two magnetic insertions at distinct squares have a common coefficient
for exchange and for the vacuum channel, also for complex couplings. -/
theorem IsLinkBasis.magnetic_exchange (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    let R := resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
    R (B (hb.orientedSquare i)) (B (hb.orientedSquare j)) =
      loopCoefficient β i * star (loopCoefficient β j) *
        (R (hb.twoSquares i j) (hb.twoSquares i j) - (((a * y)⁻¹ : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := (Fin D → ZMod L) × Fin D) hc ha y
  dsimp only
  rw [hb.magnetic_sum_orientedSquare, hb.magnetic_sum_orientedSquare,
    resolventForm_sum_complex hδ hd]
  have hs : ∀ (k l : PlaquetteIndex L D × Bool) (x : ℂ),
      (∑ r, ∑ u, star (loopCoefficient β r) * loopCoefficient β u *
        (if r = k ∧ u = l then x else 0)) =
        star (loopCoefficient β k) * loopCoefficient β l * x := by
    intro k l x
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  simp only [hb.resolventForm_exchange hc hT hD0 hg hw hL hij _ _ ha y, mul_add,
    Finset.sum_add_distrib, hs, loopCoefficient_flipLoop, star_star, Complex.ofReal_neg]
  ring

end LGT.YangMills
