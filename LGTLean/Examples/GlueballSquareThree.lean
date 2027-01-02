/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSplitting
import LGTLean.Models.YangMills.LoopContractions

/-!
# Two loops around one plaquette in `SU(3)`

For `g ∈ SU(3)` the exterior square of the defining representation is its dual, that is

    (tr g)² - tr g² = 2 tr g⁻¹.

Hence, for the Wilson loop operator `W_p` of a closed path `p`, the antisymmetric combination of
two loops, `(W_p W_p - W_{p p}) / 2`, is `W_p†`. Moreover `∫ |tr g|⁴ dg = 2`, so the state of two
loops around one plaquette of the torus `(ℤ/L)^D` on the electric vacuum has the squared norm `2`,
for all four choices of the two orientations. These facts are used in the second-order calculation
of the energy of an `SU(3)` glueball.

## Main results

* `LGT.YangMills.trace_square_three`, `LGT.YangMills.integral_trace_four_three`: the two
  identities for the trace.
* `LGT.YangMills.IsLinkBasis.loopOperator_twice_three`: the identity for loop operators.
* `LGT.YangMills.IsLinkBasis.inner_pair_self_three`: the squared norm of two loops.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

open Finset
open scoped Kronecker

/-- The sum of the squares of the dimensions of the irreducible representations of the symmetric
group on two letters is `2` (`OneLink.coeffQ 3 2 0`). -/
theorem coeffQ_three_two : OneLink.coeffQ 3 2 0 = 2 := by
  classical
  have h1 : (Finset.piAntidiag (univ : Finset (Fin 3)) 2).filter Antitone =
      ({![2, 0, 0], ![1, 1, 0]} : Finset (Fin 3 → ℕ)) := by
    ext f
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true, mem_insert,
      mem_singleton, Fin.sum_univ_three]
    constructor
    · rintro ⟨h, ha⟩
      have h01 := ha (show (0 : Fin 3) ≤ 1 by decide)
      have h12 := ha (show (1 : Fin 3) ≤ 2 by decide)
      by_cases h0 : f 0 = 2
      · left
        funext i
        fin_cases i <;> simp <;> omega
      · right
        funext i
        fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl) <;> constructor
      · decide
      · intro i j
        fin_cases i <;> fin_cases j <;> decide
      · decide
      · intro i j
        fin_cases i <;> fin_cases j <;> decide
  have h2 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h3 : Ioi (1 : Fin 3) = {2} := by decide
  have h4 : Ioi (2 : Fin 3) = ∅ := by decide
  have hn : (![2, 0, 0] : Fin 3 → ℕ) ≠ ![1, 1, 0] := fun h ↦ by
    have := congrFun h 0
    norm_num at this
  rw [OneLink.coeffQ, h1, Finset.sum_pair hn]
  norm_num [OneLink.dimSym, Fin.sum_univ_three, Fin.prod_univ_three, h2, h3, h4, Nat.factorial]

/-- For `g ∈ SU(3)`, `(tr g)² - tr g² = 2 tr g⁻¹`. -/
theorem trace_square_three (g : specialUnitaryGroup (Fin 3) ℂ) :
    (specialUnitaryHom (Fin 3) g).trace ^ 2 -
      (specialUnitaryHom (Fin 3) (g * g)).trace =
        2 * (specialUnitaryHom (Fin 3) g⁻¹).trace := by
  let U := specialUnitaryHom (Fin 3) g
  let V := specialUnitaryHom (Fin 3) g⁻¹
  have huv : U * V = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hdet : U.det = 1 := g.property.2
  have hadj : U.adjugate = V := by
    calc U.adjugate = U.adjugate * (U * V) := by rw [huv, mul_one]
      _ = V := by rw [← mul_assoc, Matrix.adjugate_mul, hdet, one_smul, one_mul]
  rw [map_mul]
  change U.trace ^ 2 - (U * U).trace = 2 * V.trace
  rw [← hadj, Matrix.adjugate_fin_three]
  simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- For the Haar probability measure of `SU(3)`, `∫ |tr g|⁴ dg = 2`. -/
theorem integral_trace_four_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ g, (specialUnitaryHom (Fin 3) g).trace ^ 2 *
      star ((specialUnitaryHom (Fin 3) g).trace ^ 2) ∂μ = 2 := by
  have h := OneLink.integral_trace_pow (N := 3) μ (by norm_num) 2 0
  rw [coeffQ_three_two, zero_mul, add_zero] at h
  push_cast at h
  exact h

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c)
  {L D : ℕ} [NeZero L]

include hb

omit hb in
/-- For independent Haar distributed links of the torus `(ℤ/L)^D`, `L ≥ 2`, the trace of the
holonomy of a plaquette has the absolute fourth moment `2`. -/
theorem integral_plaquette_four_three [Fact (1 < L)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (p : PlaquetteIndex L D) :
    ∫ u, plaquetteTrace (specialUnitaryHom (Fin 3)) p false u ^ 2 *
      star (plaquetteTrace (specialUnitaryHom (Fin 3)) p false u ^ 2)
        ∂(Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) = 2 := by
  let F := specialUnitaryHom (Fin 3)
  let A := kroneckerHom F F
  let R := kroneckerHom A ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp A)
  have hc : Continuous A := continuous_matrix fun i j ↦
    ((continuous_specialUnitaryHom (n := Fin 3)).matrix_elem _ _).mul
      ((continuous_specialUnitaryHom (n := Fin 3)).matrix_elem _ _)
  have hR : Continuous R := continuous_matrix fun i j ↦
    (hc.matrix_elem _ _).mul (hc.matrix_elem _ _).star
  have hh : ∀ g, (R g).trace = (F g).trace ^ 2 * star ((F g).trace ^ 2) := fun g ↦ by
    change (A g ⊗ₖ (A g).map (starRingEnd ℂ)).trace = _
    have h1 : (A g).trace = (F g).trace ^ 2 := by
      change (F g ⊗ₖ F g).trace = _
      rw [trace_kronecker, sq]
    have h2 : ((A g).map (starRingEnd ℂ)).trace = star (A g).trace := by simp [Matrix.trace]
    rw [trace_kronecker, h2, h1]
  obtain ⟨e, he⟩ : (hypercubicSquares L D p).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have hne : (hypercubicSquares L D p).2.linkList.count e = 1 :=
    List.count_eq_one_of_mem (nodup_orientedSteps p false)
      ((mem_map_fst_orientedSteps p false e).2 he)
  have hi := integral_trace_holonomy μ hR (hypercubicSquares L D p).2 hne
  simp only [hh] at hi
  exact hi.trans (integral_trace_four_three μ)

/-- For a closed path `p` and every state `ψ` of `SU(3)` links,
`(W_p W_p ψ - W_{p p} ψ) / 2 = W_p† ψ`, where `p p` goes around the path twice. -/
theorem IsLinkBasis.loopOperator_twice_three {V E : Type*} [Fintype V] [Fintype E]
    (Λ : Lattice V E) {v : V} (p : Λ.Path v v)
    (ψ : ConfigL2 E κ) :
    (2 : ℂ)⁻¹ • (hb.loopOperator p.steps (hb.loopOperator p.steps ψ) -
      hb.loopOperator (p.steps ++ p.steps) ψ) =
        star (hb.loopOperator p.steps) ψ := by
  classical
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) specialUnitaryHom_injective Λ
  apply J.injective
  rw [map_smul, map_sub, hb.star_loopOperator, reverseSteps,
    ← Lattice.Path.steps_reverse, ← Lattice.Path.steps_append]
  apply MeasureTheory.Lp.ext
  let a := J (hb.loopOperator p.steps (hb.loopOperator p.steps ψ))
  let a' := J (hb.loopOperator (p.append p).steps ψ)
  filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (a - a'), Lp.coeFn_sub a a',
    hb.coeFn_loopOperator hJ p (hb.loopOperator p.steps ψ), hb.coeFn_loopOperator hJ p ψ,
    hb.coeFn_loopOperator hJ (p.append p) ψ, hb.coeFn_loopOperator hJ p.reverse ψ]
      with u hu hv h1 h2 h3 h4
  rw [hu, Pi.smul_apply, smul_eq_mul, hv, Pi.sub_apply]
  dsimp only [a, a']
  rw [h1, h2, h3, h4,
    Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse]
  linear_combination J ψ u / 2 * trace_square_three (p.holonomy u)

/-- The state of two loops around a plaquette `p`, with orientations `s` and `t`, on the electric
vacuum has the squared norm `2`. -/
theorem IsLinkBasis.inner_pair_self_three [Fact (1 < L)] (p : PlaquetteIndex L D) (s t : Bool) :
    let ψ := hb.loopOperator (orientedSteps p s)
      (hb.loopOperator (orientedSteps p t) (ketL2 fun _ ↦ o))
    ⟪ψ, ψ⟫_ℂ = 2 := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
    specialUnitaryHom_injective (hypercubicTorus L D)
  obtain ⟨ω, hω, h1⟩ := hb.exists_vacuum_wave hJ
  intro ψ
  rw [← J.inner_map_map ψ ψ, L2.inner_def, ← integral_plaquette_four_three μ p]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_loopOperator_orientedSteps hJ p s
      (hb.loopOperator (orientedSteps p t) (ketL2 fun _ ↦ o)),
    hb.coeFn_loopOperator_orientedSteps hJ p t (ketL2 fun _ ↦ o), h1] with u hu hv hw
  change ⟪J ψ u, J ψ u⟫_ℂ = _
  dsimp only [ψ]
  rw [hu, hv, hw, RCLike.inner_apply]
  have h2 : ω * star ω = 1 := by rw [Complex.star_def, Complex.mul_conj', hω]; norm_num
  have h3 : plaquetteTrace (specialUnitaryHom (Fin 3)) p true u =
      star (plaquetteTrace (specialUnitaryHom (Fin 3)) p false u) :=
    (star_orientedTrace specialUnitaryHom_mem false _).symm
  cases s <;> cases t <;>
    simp only [h3, ← Complex.star_def, star_mul, star_star, star_pow] <;>
    linear_combination (plaquetteTrace (specialUnitaryHom (Fin 3)) p false u) ^ 2 *
      star (plaquetteTrace (specialUnitaryHom (Fin 3)) p false u) ^ 2 * h2

end LGT.YangMills
