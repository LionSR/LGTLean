/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballResolventThree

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

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  {L D : ℕ} [NeZero L]

include hb

/-- One oriented circuit of a square on the electric vacuum. -/
def IsLinkBasis.orientedSquare (i : PlaquetteIndex L D × Bool) :
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
  hb.loopOperator (orientedSteps i.1 i.2) (ketL2 fun _ ↦ o)

omit [μ.IsMulLeftInvariant] in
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

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.magnetic_sum_orientedSquare (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) :
    (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (hb.orientedSquare i) =
      ∑ r, loopCoefficient β r • hb.twoSquares i r := by
  rw [hb.magnetic_sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hb.twoSquares_comm i r]
  rfl

variable [DecidableEq ι'] (hT : IsColourBasis T)

include hT

/-- Orthogonality of the oriented square states follows from the value
of a pair at the vacuum. -/
theorem IsLinkBasis.inner_orientedSquare_three (hL : 3 ≤ L) (i j : PlaquetteIndex L D × Bool) :
    ⟪hb.orientedSquare i, hb.orientedSquare j⟫_ℂ = if i = j then 1 else 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  by_cases h : i = j
  · rw [ite_eq_left h, h, inner_self_eq_norm_sq_to_K, orientedSquare,
      hb.norm_oriented_square (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) j]
    simp
  rw [ite_eq_right h, orientedSquare, orientedSquare, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hb.star_loopOperator, ← orientedSteps_flipLoop,
    inner_ketL2]
  change hb.twoSquares (flipLoop i) j (fun _ ↦ o) = 0
  by_contra hn
  by_cases hp : i.1 = j.1
  · have hj : j = flipLoop i := (eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm h)
    rw [← hj] at hn
    obtain ⟨e, he⟩ : (hypercubicSquares L D j.1).2.links.Nonempty := by
      rw [← Finset.card_pos, card_links_hypercubicSquares]
      norm_num
    have hz := hb.energy_twoSquares_self hT he hn 1
    norm_num [hb.ev_vacuum] at hz
  obtain ⟨e, hi, hj⟩ := exists_edge_outside hL hp
  have hz := hb.twoSquares_private hT.sum_mul_self_three hn hi hj
  norm_num [hb.ev_vacuum] at hz

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.energy_orientedSquare_three [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.orientedSquare i x ≠ 0) (a : ℝ) :
    ∑ e, a * ev (x e) = a * (16 / 3) := by
  obtain ⟨h, h'⟩ := hb.loopOperator_vacuum_apply_ne_zero hT.sum_mul_self_three
    (nodup_orientedSteps i.1 i.2) hx
  rw [← Finset.sum_subset (Finset.subset_univ (hypercubicSquares L D i.1).2.links)
      (fun e _ he ↦ by
        rw [h' e (mt (mem_map_fst_orientedSteps _ _ e).1 he), hb.ev_vacuum, mul_zero]),
    Finset.sum_congr rfl (fun e he ↦ by rw [h e ((mem_map_fst_orientedSteps _ _ e).2 he)]),
    Finset.sum_const, card_links_hypercubicSquares, nsmul_eq_mul]
  push_cast
  ring

variable (hc : 0 < c)
include hc

/-- The diagonal element at the vacuum prior to subtraction. -/
theorem IsLinkBasis.vacuum_resolvent_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) 0 (B (ketL2 fun _ ↦ o)) (B (ketL2 fun _ ↦ o)) =
      ∑ i : PlaquetteIndex L D × Bool, ((‖β i.1‖ ^ 2 * (3 / 16 * a⁻¹) : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := (Fin D → ZMod L) × Fin D) hc ha 0
  rw [mul_zero] at hd
  dsimp only
  rw [hb.magnetic_sum_apply]
  change resolventForm _ _ (∑ i, loopCoefficient β i • hb.orientedSquare i)
    (∑ j, loopCoefficient β j • hb.orientedSquare j) = _
  rw [resolventForm_sum_complex hδ hd (loopCoefficient β) (loopCoefficient β)
    hb.orientedSquare hb.orientedSquare]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [resolventForm_one_level (r := a * (16 / 3)) _ fun _ hx ↦
      by rw [zero_add, hb.energy_orientedSquare_three hT hx],
      hb.inner_orientedSquare_three hT hL, ite_eq_left rfl, loopCoefficient_norm,
      _root_.mul_inv_rev, _root_.inv_div]
    push_cast
    ring
  · intro j _ hj
    rw [resolventForm_one_level (r := a * (16 / 3)) _ fun _ hx ↦
      by rw [zero_add, hb.energy_orientedSquare_three hT hx],
      hb.inner_orientedSquare_three hT hL, ite_eq_right (Ne.symm hj), mul_zero, mul_zero]
  · simp

/-- For equal external labels only diagonal pairs in the intermediate
resolvent occur. -/
theorem IsLinkBasis.diagonal_resolvent_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3))
      (B (hb.orientedSquare i)) (B (hb.orientedSquare i)) =
      ∑ r : PlaquetteIndex L D × Bool, ((‖β r.1‖ ^ 2 * (pairWeightThree i r * a⁻¹) : ℝ) : ℂ) := by
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := (Fin D → ZMod L) × Fin D) hc ha (16 / 3)
  dsimp only
  rw [hb.magnetic_sum_orientedSquare, resolventForm_sum_complex hδ hd]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · rw [hb.resolventForm_pairs_three hT hc hL _ _ _ _ ha, ite_eq_left rfl, ite_eq_left rfl,
      loopCoefficient_norm]
    push_cast
    rfl
  · intro u _ hu
    rw [hb.resolventForm_pairs_three hT hc hL _ _ _ _ ha, ite_eq_left rfl,
      ite_eq_right (Ne.symm hu), zero_mul, Complex.ofReal_zero, mul_zero]
  · simp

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

omit hb hT hc [μ.IsMulLeftInvariant] [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] [NeZero L] in
private theorem pairWeightThree_sum [Fact (1 < L)] (i : PlaquetteIndex L D × Bool)
    (p : PlaquetteIndex L D) :
    (3 / 16 - pairWeightThree i (p, true)) + (3 / 16 - pairWeightThree i (p, false)) =
      if p = i.1 then (23 / 80 : ℝ) else
       -(((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D p).2.links).card *
         (11 / 612 : ℝ)) := by
  by_cases hp : p = i.1
  · subst p
    obtain ⟨q, s⟩ := i
    cases s <;> norm_num [pairWeightThree]
  have h := sharedCorrection_add_flipLoop i (p, false)
  simp only [flipLoop, Bool.not_false] at h
  simp only [pairWeightThree, ite_eq_right hp, ite_eq_right (Ne.symm hp)]
  linear_combination -h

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
  rw [Fintype.sum_prod_type (α₂ := Bool)]
  have hs : ∀ p : PlaquetteIndex L D,
      (∑ s : Bool, (‖β p‖ ^ 2 * (3 / 16 * a⁻¹) -
        ‖β p‖ ^ 2 * (pairWeightThree i (p, s) * a⁻¹))) =
      (if p = i.1 then (23 / 80 : ℝ) else
        -(((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D p).2.links).card *
         (11 / 612 : ℝ))) * ‖β p‖ ^ 2 * a⁻¹ := fun p ↦ by
    rw [Fintype.sum_bool, ← pairWeightThree_sum]
    ring
  simp_rw [hs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1), ite_eq_left rfl,
    diagonalThree, sub_mul, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [ite_eq_right (Finset.mem_erase.1 hp).1]
  ring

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
