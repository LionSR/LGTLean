/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.AxisPermutation
import LGTLean.Models.YangMills.PlaquettePairsSU2
import LGTLean.Models.YangMills.PlaquetteSquareSU2
import LGTLean.Models.YangMills.WaveConjugation

/-!
# The hopping of the glueball of `SU(2)`

`LGT.YangMills.exists_glueball_hopping`: for `SU(2)`, at strong coupling and for couplings that
depend on the directions of the plaquettes only, the band of one glueball has an orthonormal basis
`Φ_p`, one state for each plaquette, in which the matrix `t` of the Hamiltonian is, for `p ≠ q`,

* `t_{pq} = -(2 Re β_p) (2 Re β_q) / (21 a)` if the plaquettes `p` and `q` have a common link,
* `t_{pq} = 0` otherwise,

up to an error `K (θ³ / a²) e^{-dist(p, q) / 4}` with a constant `K` that depends on the dimension
only. So the glueball moves from a plaquette to the plaquettes that have a link in common with it.

The value is that of the second order of perturbation theory. The glueball at `q` can disappear and
one appear at `p`, in either order: by way of the state without flux with the denominator `-3 a`, or
by way of the state of both plaquettes, with the denominator `3 a` if they have no common link. The
two terms then cancel. If there is a common link, its two fluxes combine to spin `0` or spin `1`,
the denominators are `3 a / 2` and `7 a / 2`, and
`(1/4) / (3 a / 2) + (3/4) / (7 a / 2) - 1 / (3 a) = 1 / (21 a)` remains
(`LGTLean/Models/YangMills/PlaquettePairsSU2.lean`).

In two dimensions the matrix gives the dispersion relation
(`LGTLean/Examples/GlueballSquareLattice.lean`).
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The quadratic Casimir operator of spin `1/2` is `3/4`. -/
theorem fundamentalCasimir_two : fundamentalCasimir (Fin 2) = 3 / 4 := by
  rw [fundamentalCasimir, Fintype.card_fin]
  norm_num

section Pairs

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  (hT : IsColourBasis T) {L D : ℕ} [NeZero L]

include hb hT

/-- **The complex conjugation for `SU(2)`** commutes with the Hamiltonian and with every plaquette
`tr U_p`, since `tr U_p` is real. -/
private theorem exists_conjugation_two (β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ) (a : ℝ) :
    ∃ J : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →ₗ⋆[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
      (∀ u w, ⟪J u, J w⟫_ℂ = ⟪w, u⟫_ℂ) ∧ (∀ w, J (J w) = w) ∧
      (∀ w ∈ invariantLinks b (hypercubicTorus L D),
        J w ∈ invariantLinks b (hypercubicTorus L D)) ∧
      (∀ w z : ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
        (∀ x, z x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * w x + (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x) →
        ∀ x, J z x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * J w x + (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (J w) x) ∧
      ∀ (p : PlaquetteIndex L D) w, J (hb.loopOperator (orientedSteps p false) w) =
        hb.loopOperator (orientedSteps p false) (J w) := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := hb.exists_conjugation hT specialUnitaryHom_injective
    (hypercubicTorus L D)
  refine ⟨J, h1, h2, h3, fun w z hz x ↦ ?_, fun p w ↦ ?_⟩
  · have h6 := h4 (fun _ ↦ a) w (z - (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w) (fun x ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) x
    rw [map_sub, h5 (fun p : PlaquetteIndex L D ↦ β p.2) (hypercubicSquares L D) w, lp.coeFn_sub,
      Pi.sub_apply] at h6
    exact sub_eq_iff_eq_add.1 h6
  · have h6 := h5 (P := Unit) (fun _ ↦ 1) (fun _ ↦ hypercubicSquares L D p) w
    have h7 : ∀ w, (∑ _p : Unit, hb.magneticOperator 1 (hypercubicSquares L D p).2.steps) w =
        (2 : ℂ) • hb.loopOperator (orientedSteps p false) w := fun w ↦ by
      rw [Finset.univ_unique, Finset.sum_singleton, hb.magneticOperator_two, Complex.one_re,
        mul_one]
      norm_num
    rw [h7, h7, map_smulₛₗ] at h6
    have h8 : starRingEnd ℂ 2 = 2 := Complex.conj_ofNat 2
    rw [h8] at h6
    exact smul_right_injective _ (two_ne_zero' ℂ) h6

omit [μ.IsMulLeftInvariant] in
/-- The first order vanishes for `SU(2)`, so a statement that assumes this holds. -/
private theorem of_first_order (hL : 5 ≤ L)
    {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {P : Prop}
    (h : (∀ i j : PlaquetteIndex L D,
        ⟪hb.loopOperator (orientedSteps i false) (ketL2 fun _ ↦ o),
          (∑ p : PlaquetteIndex L D,
            hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
              (hb.loopOperator (orientedSteps j false) (ketL2 fun _ ↦ o))⟫_ℂ = 0) →
      ⟪(ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
        (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (ketL2 fun _ ↦ o)⟫_ℂ = 0 →
      P) : P := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine h (fun i j ↦ ?_) (hb.inner_magnetic_vacuum hT fun p ↦ β p.2)
  have h1 := hb.inner_magnetic_squareState hT (by omega) (fun p ↦ β p.2) i j
  rwa [IsLinkBasis.squareState, IsLinkBasis.squareState] at h1

open Classical in
/-- The value of the second order in the estimate of the hopping matrix. -/
private theorem hopping_le (hc : 0 < c) (hc3 : 4 * c = 3) (hL : 5 ≤ L)
    {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a K y : ℝ} (ha : 0 < a)
    {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {e : ℂ}
    (h : ∀ i j, ‖t i j - (if i = j then e else 0) -
      secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * c))
        (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (fun _ ↦ o) (hb.loopOperator (orientedSteps i false) (ketL2 fun _ ↦ o))
          (hb.loopOperator (orientedSteps j false) (ketL2 fun _ ↦ o))‖ ≤ K * y *
            Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)))
    (p q : PlaquetteIndex L D) (hpq : p ≠ q) :
    ‖t p q - (if Disjoint (hypercubicSquares L D p).2.links
        (hypercubicSquares L D q).2.links then 0
      else ((-(2 * (β p.2).re * (2 * (β q.2).re) / (21 * a)) : ℝ) : ℂ))‖ ≤ K * y *
        Real.exp (-((hypercubicNeighbours L D).dist p.1 q.1 / 4)) := by
  have h1 := hb.secondForm_two hT hc (by omega) (fun p ↦ β p.2) hpq ha
  rw [IsLinkBasis.squareState, IsLinkBasis.squareState] at h1
  have h2 := h p q
  rw [ite_eq_right hpq, sub_zero, hc3, mul_comm a 3, h1] at h2
  exact h2

open Classical in
/-- **The second order of the energy of one plaquette**: `7 b_p² / (15 a) - Σ_r b_r² / (21 a)`,
`b_r = 2 Re β_r`, where `r` ranges over the plaquettes `r ≠ p` with a link in common with `p`. -/
def glueballSecondOrder {L D : ℕ} [NeZero L] (β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ) (a : ℝ)
    (p : PlaquetteIndex L D) : ℝ :=
  7 / (15 * a) * (2 * (β p.2).re) ^ 2 - ∑ r : PlaquetteIndex L D, if r ≠ p ∧
    ¬Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D r).2.links
      then (2 * (β r.2).re) ^ 2 / (21 * a) else 0

open Classical in
/-- The value of the second order in the estimate of the diagonal of the hopping matrix. -/
private theorem diagonal_second_le (hc : 0 < c) (hc3 : 4 * c = 3) (hL : 5 ≤ L)
    {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a K y E₀ : ℝ} (ha : 0 < a)
    {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ}
    (h : ∀ i j, ‖t i j - (if i = j then ((E₀ + 3 * a : ℝ) : ℂ) else 0) -
      secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * c))
        (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (fun _ ↦ o) (hb.loopOperator (orientedSteps i false) (ketL2 fun _ ↦ o))
          (hb.loopOperator (orientedSteps j false) (ketL2 fun _ ↦ o))‖ ≤ K * y *
            Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)))
    (p : PlaquetteIndex L D) :
    ‖t p p - ((E₀ + 3 * a + glueballSecondOrder β a p : ℝ) : ℂ)‖ ≤ K * y := by
  have h1 := hb.secondForm_self_two hT hc (by omega) (fun p ↦ β p.2) p ha
  rw [IsLinkBasis.squareState] at h1
  have h2 := h p p
  rw [ite_eq_left rfl, hc3, mul_comm a 3, h1, SimpleGraph.dist_self, Nat.cast_zero, zero_div,
    neg_zero, Real.exp_zero, mul_one] at h2
  refine (le_of_eq (congrArg norm ?_)).trans (h2)
  rw [glueballSecondOrder, Complex.ofReal_add, sub_sub]

/-- **The band of one glueball of `SU(2)`** on the torus of period `L`, for the Hamiltonian
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` with couplings that depend on the directions of a
plaquette only: a band as in `LGT.YangMills.IsLinkBasis.IsCovariantBand` with one state for each
plaquette, since `tr U_p` is real, and with the additional properties for `SU(2)`. -/
structure IsLinkBasis.IsGlueballBand (β : Directions D → ℂ) (a θ K g : ℝ)
    {m : ℕ} (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E : Fin (m + 1) → ℝ)
    (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ) : Prop
    extends hb.IsCovariantBand id (fun _ ↦ false) β a θ K g Ψ E Φ t lam where
  /-- The electric energy of a link in the defining representation is `3 / 4`. -/
  four_mul_casimir : 4 * c = 3
  /-- The matrix `t` is real. -/
  im_eq_zero : ∀ p q, (t p q).im = 0
  /-- The matrix `t` is invariant under the permutations of the axes, if the couplings of all
  plaquettes are equal. -/
  axis_matrix : (∀ q q', β q = β q') → ∀ σ p q,
    t (axisPlaquettes L σ p) (axisPlaquettes L σ q) = t p q
  /-- **The diagonal of `t` up to the third order.** -/
  diagonal_second : ∀ p, ‖t p p - ((E 0 + 3 * a + glueballSecondOrder β a p : ℝ) : ℂ)‖ ≤
    K * (θ ^ 3 / a ^ 2)
  /-- **The hopping**: between different plaquettes `t` is `-(2 Re β_p) (2 Re β_q) / (21 a)` if they
  have a common link and zero otherwise, up to the third order. -/
  hopping : ∀ p q, p ≠ q → ‖t p q - (open Classical in if Disjoint (hypercubicSquares L D p).2.links
      (hypercubicSquares L D q).2.links then 0
      else ((-(2 * (β p.2).re * (2 * (β q.2).re) / (21 * a)) : ℝ) : ℂ))‖ ≤
    K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist p.1 q.1 / 4))

end Pairs

section Constants

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {L D : ℕ} [NeZero L] {β : Directions D → ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)

include h

/-- The energy of a plaquette of `SU(2)` without the magnetic energy is `3 a`. -/
theorem IsLinkBasis.IsGlueballBand.energy_eq : 4 * a * c = 3 * a := by
  rw [mul_right_comm, h.four_mul_casimir]

/-- The energies of one glueball are `E_0 + 3 a` up to the first order. -/
theorem IsLinkBasis.IsGlueballBand.energy_three (k : Fin (m + 1)) (hk : k ≠ 0) :
    |E k - E 0 - 3 * a| ≤ K * θ := by
  rw [← h.energy_eq]
  exact h.energy k hk

/-- The diagonal of `t` is `E_0 + 3 a` up to the first order. -/
theorem IsLinkBasis.IsGlueballBand.diagonal (p : PlaquetteIndex L D) :
    ‖t p p - ((E 0 + 3 * a : ℝ) : ℂ)‖ ≤ K * θ := by
  have h1 := h.norm_sub_le p p
  rwa [ite_eq_left rfl, h.energy_eq, SimpleGraph.dist_self, Nat.cast_zero, zero_div, neg_zero,
    Real.exp_zero, mul_one] at h1

end Constants

section Covariant

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ}
  {L D : ℕ} [NeZero L]

/-- The second order of the matrix `t` for `SU(2)`, where the first order vanishes. -/
private theorem IsLinkBasis.IsCovariantBand.second_order_two {hb : IsLinkBasis μ
      continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin 2))} (hT : IsColourBasis T) (hL : 5 ≤ L)
    {β : Directions D → ℂ} {a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand id (fun _ ↦ false) β a θ K g Ψ E Φ t lam) (i j : PlaquetteIndex L D) :
    ‖t i j - (if i = j then ((E 0 + 4 * a * fundamentalCasimir (Fin 2) : ℝ) : ℂ) else 0) -
      secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin 2)))
        (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (fun _ ↦ o) (hb.loopOperator (orientedSteps i false) (ketL2 fun _ ↦ o))
          (hb.loopOperator (orientedSteps j false) (ketL2 fun _ ↦ o))‖ ≤ K * (θ ^ 3 / a ^ 2) *
            Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  have h1 := of_first_order (β := β) hb hT hL h.second_order i j
  convert h1 <;> rfl

/-- The matrix `t` is invariant under the permutations of the axes, if the couplings of all
plaquettes are equal. -/
private theorem IsLinkBasis.IsCovariantBand.axis_matrix {hb : IsLinkBasis μ
      continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin 2))}
    {β : Directions D → ℂ} {a θ K g : ℝ}
    {m : ℕ} {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand id (fun _ ↦ false) β a θ K g Ψ E Φ t lam) (hβ : ∀ q q', β q = β q')
    (σ : Equiv.Perm (Fin D)) (p q : PlaquetteIndex L D) :
    t (axisPlaquettes L σ p) (axisPlaquettes L σ q) = t p q := by
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = fun _ ↦ β₀ := by
    rcases isEmpty_or_nonempty (Directions D) with h0 | ⟨⟨q₀⟩⟩
    · exact ⟨0, funext fun q ↦ (h0.false q).elim⟩
    · exact ⟨β q₀, funext fun q ↦ hβ q q₀⟩
  have h1 : IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β₀ (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) (relabelL2 (axisLinks L σ)) :=
    ⟨inner_relabelL2 _, fun w hw ↦ relabelL2_mem_invariantLinks hb (axisLinks L σ)
        (σ := axisSites L σ) (src_axisLinks σ) (dst_axisLinks σ) hw,
      fun w z hz ↦ hb.relabelL2_axisLinks_energy (β := β₀) (a := a) σ w z hz⟩
  obtain ⟨-, -, -, -, h2⟩ := h.symmetry (relabelL2 (axisLinks L σ)) (axisPlaquettes L σ) h1
    fun i w ↦ hb.relabelL2_axisLinks_loopOperator σ i w
  exact h2 p q

/-- The band of `LGT.YangMills.exists_covariant_glueball_basis` for `SU(2)`. -/
private theorem IsLinkBasis.IsCovariantBand.isGlueballBand {hb : IsLinkBasis μ
      continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin 2))} (hT : IsColourBasis T) (hL : 5 ≤ L)
    {β : Directions D → ℂ} {a θ K g : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    {m : ℕ} {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand id (fun _ ↦ false) β a θ K g Ψ E Φ t lam) :
    hb.IsGlueballBand β a θ K g Ψ E Φ t lam := by
  classical
  have hgapT := hasLinkGap_specialUnitary hT
  have hc3' : 4 * fundamentalCasimir (Fin 2) = 3 := by
    rw [fundamentalCasimir_two]; norm_num
  have h16 := h.second_order_two hT hL
  have h15' := hopping_le (β := β) (a := a) (K := K) (y := θ ^ 3 / a ^ 2) (t := t)
    (e := ((E 0 + 4 * a * fundamentalCasimir (Fin 2) : ℝ) : ℂ)) hb hT hgapT.pos hc3' hL ha
    (fun i j ↦ by convert h16 i j)
  have h15'' := diagonal_second_le (β := β) (a := a) (K := K) (y := θ ^ 3 / a ^ 2)
    (t := t) (E₀ := E 0) hb hT hgapT.pos hc3' hL ha
    (fun i j ↦ by
      have h17 := h16 i j
      rw [show E 0 + 4 * a * fundamentalCasimir (Fin 2) = E 0 + 3 * a by
        rw [mul_right_comm, hc3']] at h17
      convert h17)
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := exists_conjugation_two (L := L) hb hT β a
  exact
    { toIsCovariantBand := h
      four_mul_casimir := hc3'
      im_eq_zero := h.im_eq_zero_of_conj J j1 j2 j3 j4 fun x q ↦ j5 (x, q)
      axis_matrix := h.axis_matrix
      diagonal_second := h15''
      hopping := h15' }

end Covariant

section Family

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))}

/-- The band of one glueball in a given basis of the functions of a link. -/
private theorem exists_isGlueballBand (hT : IsColourBasis T) {M : ℕ}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C l : ι → ℝ}
    {o : Σ J, d J × d J} (hR : IsIrrepBasis R b) (hb : IsLinkBasis μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2)))
    (hl : IsIrrepLabel b C l o.1 (fundamentalCasimir (Fin 2)) M) (D : ℕ) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, ‖β q‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
          hb.IsGlueballBand β a θ K g Ψ E Φ t lam := by
  classical
  have hgapT := hasLinkGap_specialUnitary hT
  obtain ⟨A, A', g, hconj, hCA, hCA', hg0, hgc, hgap, hcard⟩ :=
    exists_fundamental_pair le_rfl μ hT hb hR
  obtain ⟨x₀, K, hx₀, hK, H⟩ := exists_covariant_glueball_basis hgapT.pos hR hb hl
    (isTrivialIrrep_of_eq_algebraMap hR hb.vacuum) hb.finite hconj hg0 hgc hgap hCA hCA'
    hT.sum_mul_self_eq_fundamentalCasimir D (Q := Directions D) (dir := id) (ori := fun _ ↦ false)
    (by rw [hcard, ite_eq_left rfl, mul_one])
    (fun L _ hL x q ↦ by
      have : Fact (1 < L) := ⟨by omega⟩
      exact norm_loopOperator_specialUnitary hb (x, q) _)
    (fun L _ hL x q q' hqq hdir ↦ absurd hdir hqq)
  refine ⟨x₀, K, g, hx₀, hK, hg0, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H hL ha hθ hθx hβ (m := m) hm
  exact ⟨Ψ, E, Φ, t, lam, h.isGlueballBand hT hL ha hθ⟩

end Family

/-- **The hopping of the glueball of `SU(2)`.** There are an orthonormal basis `b` of the functions
of a link, the matrix elements of the irreducible representations `J` with the electric energies
`C(J)`, and constants `x₀, K, g > 0` that depend on the dimension `D` only, with the following
property. On the hypercubic torus of period `L ≥ 5` let the coupling `β_{μν}` of a plaquette depend
on its directions only, and let `0 < a`, `0 < θ ≤ x₀ a` and `|β_{μν}| ≤ θ`. Then the band of one
glueball has the properties listed in `LGT.YangMills.IsLinkBasis.IsGlueballBand`. In particular the
Hamiltonian has in an orthonormal basis of the band, one state for each plaquette, the matrix
elements `-(2 Re β_p) (2 Re β_q) / (21 a)` between plaquettes with a common link and `0` between the
other ones, up to `K (θ³ / a²) e^{-dist(p, q) / 4}`. -/
theorem exists_glueball_hopping
    [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, ‖β q‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
          hb.IsGlueballBand β a θ K g Ψ E Φ t lam := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  exact ⟨b, C, o, hb, hR, exists_isGlueballBand hT hR hb hl D⟩

end YangMills

end LGT

end
