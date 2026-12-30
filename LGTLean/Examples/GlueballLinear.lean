/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballExchange
import LGTLean.Examples.OneLink.HaarMoment
import LGTLean.Models.YangMills.PlaquetteReturn

/-!
# Absence of the linear splitting for SU(N) with N at least four

In the second-order glueball problem in `mission.yaml`, the first
variation on the oriented square states is a third moment of traces.
No choice of the three orientations is neutral when N is at least four.
The same central selection rule gives orthogonality at one square once
N is at least three. We also evaluate the vacuum term to be subtracted
at second order.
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

theorem integral_three_orientedTrace_eq_zero (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hN : 4 ≤ N) (s t u : Bool) :
    let F := specialUnitaryHom (Fin N)
    (∫ g, orientedTrace F s g * orientedTrace F t g * orientedTrace F u g ∂μ) = 0 := by
  intro F
  have hv (a b : ℕ) (ha : a < N) (hb : b < N) (hne : a ≠ b) :
      ∫ g, (F g).trace ^ a * star (F g).trace ^ b ∂μ = 0 := by
    have h := OneLink.integral_trace_pow_eq_zero μ (by omega) (a := a) (b := b) (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hne)
    simp only [star_pow] at h
    exact h
  have hs : ∀ g, orientedTrace F true g = star (F g).trace := fun g ↦
    (star_orientedTrace specialUnitaryHom_mem_unitaryGroup false g).symm
  have hf : ∀ g, orientedTrace F false g = (F g).trace := fun g ↦ rfl
  have key (a : ℕ) (ha : a ≤ 3) := hv a (3 - a) (by omega) (by omega) (by omega)
  cases s <;> cases t <;> cases u <;> simp only [hs, hf]
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 3 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 2 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 2 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 1 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 2 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 1 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 1 (by decide))
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans (key 0 (by decide))

include hb

/-- On the oriented circuit space the entire first-order matrix
vanishes, even for complex coefficients depending on the square. -/
theorem IsLinkBasis.firstForm_eq_zero (hN : 4 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ) (i j : PlaquetteIndex L D × Bool) :
    firstForm (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
      (fun _ ↦ o) (hb.orientedSquare i) (hb.orientedSquare j) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
    specialUnitaryHom_injective (hypercubicTorus L D)
  have h0 := no_vector_fixed_specialUnitary (N := N) (by omega)
  simp only [orientedSquare, firstForm, hb.inner_magnetic_bare h0, zero_mul, sub_zero,
    hb.inner_magnetic_plaquettes hJ hL h0, integral_three_orientedTrace_eq_zero μ hN,
    mul_zero, add_zero, ite_self]

variable [DecidableEq ι'] (hT : IsColourBasis T)

include hT

omit [NeZero L] in
/-- Orthogonality of the oriented square states follows from the value
of a pair at the vacuum. -/
theorem IsLinkBasis.inner_orientedSquare (hN : 3 ≤ N) (hL : 3 ≤ L)
    (i j : PlaquetteIndex L D × Bool) :
    ⟪hb.orientedSquare i, hb.orientedSquare j⟫_ℂ = if i = j then 1 else 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  by_cases h : i = j
  · rw [ite_eq_left h, h, inner_self_eq_norm_sq_to_K, orientedSquare,
      hb.norm_oriented_square (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) j]
    simp
  rw [ite_eq_right h]
  by_cases hp : i.1 = j.1
  · rw [orientedSquare, orientedSquare, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hb.star_loopOperator, ← orientedSteps_flipLoop,
      inner_ketL2]
    change hb.twoSquares (flipLoop i) j (fun _ ↦ o) = 0
    by_contra hn
    have hj : j = flipLoop i := (eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm h)
    rw [← hj] at hn
    obtain ⟨e, he⟩ : (hypercubicSquares L D j.1).2.links.Nonempty := by
      rw [← Finset.card_pos, card_links_hypercubicSquares]
      norm_num
    have hz := hb.energy_twoSquares_repeated hT mem_lieAlgebra_specialUnitary he hn 1
    have hc : 0 < antisymmetricCasimir N := by
      have hn' : 2 < (N : ℝ) := by exact_mod_cast hN
      unfold antisymmetricCasimir
      have := sub_pos.mpr hn'
      positivity
    simp only [Fintype.card_fin, hb.ev_vacuum, mul_zero, Finset.sum_const_zero, one_mul] at hz
    split_ifs at hz <;> linarith
  exact hb.inner_orientedSquare_of_ne hT hN hL hp

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.energy_orientedSquare [Fact (1 < L)] (hN : 2 ≤ N)
    {i : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.orientedSquare i x ≠ 0) (a : ℝ) :
    ∑ e, a * ev (x e) = a * (4 * fundamentalCasimir (Fin N)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨h, h'⟩ := hb.loopOperator_vacuum_apply_ne_zero hT.sum_mul_self_eq_fundamentalCasimir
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
theorem IsLinkBasis.vacuum_resolvent (hN : 3 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ)
    {a : ℝ} (ha : 0 < a) :
    let B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) 0 (B (ketL2 fun _ ↦ o)) (B (ketL2 fun _ ↦ o)) =
      ∑ i : PlaquetteIndex L D × Bool, ((‖β i.1‖ ^ 2 *
        (a * (4 * fundamentalCasimir (Fin N)))⁻¹ : ℝ) : ℂ) := by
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
  · rw [resolventForm_one_level (r := a * (4 * fundamentalCasimir (Fin N))) _ fun _ hx ↦
      by rw [zero_add, hb.energy_orientedSquare hT (by omega) hx],
      hb.inner_orientedSquare hT hN hL, ite_eq_left rfl, loopCoefficient_norm]
    push_cast
    ring
  · intro j _ hj
    rw [resolventForm_one_level (r := a * (4 * fundamentalCasimir (Fin N))) _ fun _ hx ↦
      by rw [zero_add, hb.energy_orientedSquare hT (by omega) hx],
      hb.inner_orientedSquare hT hN hL, ite_eq_right (Ne.symm hj), mul_zero, mul_zero]
  · simp

end LGT.YangMills
