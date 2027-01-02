/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.CompactLimit
import LGTLean.Net.NearlyLowestStates

/-!
# Ground states of the gauge theory of a compact group on `ℤ^d`

Let `G` be a compact group with a countable base, `μ` its Haar measure, `B ⊆ G` a measurable set,
`w : G → [0, 1]` measurable (`LGT.FluxTail.IsWeight`) and `a, c, J, h ≥ 0`. Consider the energy

`a Σ_e (1 - P_e) + c Σ_p (1 - w(g_p)) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on tori and on `ℤ^d`. The magnetic energy `1 - w(g_p)` of a plaquette may be a continuous function
of its holonomy `g_p`.

* `LGT.GroupLattice.exists_weighted_limitState`: **let `c_n → c₀`, `h_n → h₀` and `L_n → ∞`, and
  let `f_n` be unit vectors on the tori `(ℤ/L_n)^d` with energies of at most `E_n + η_n`, where
  `E_n` is the infimum of the energy and `η_n L_n^d → 0`. Then the means of the states `f_n` over the
  translations have a limit along an ultrafilter, and this limit is a translation invariant ground
  state of the theory on `ℤ^d` with the couplings `c₀`, `h₀`.**
* `LGT.GroupLattice.mean_outside_bounds`: the probability that a link is outside of `B` in such a
  mean is at most `d ε`, or at least `1 - d ε`, if the density of these links in `f_n` is at most
  `ε`, or at least `1 - ε`. `LGT.GroupLattice.mean_magnetic_bounds` is the same for the magnetic
  energy of the plaquettes, with the number of the coordinate planes in place of `d`.
* `LGT.GroupLattice.exists_two_field_states`: **if the density of the links outside of `B` jumps at
  the field `h₀`, from at least `1 - ε` in nearly lowest vectors for `h < h₀` to at most `ε` for
  `h > h₀`, then there are two different translation invariant ground states on `ℤ^d` at `h₀`.**
* `LGT.GroupLattice.exists_two_magnetic_states`: **the same for the pure gauge theory, if the mean
  magnetic energy of the plaquettes jumps at a coupling `c₀`**, with gauge invariant states.

If `w` is the indicator of `B`, the condition is that the holonomies are in `B`. The last two
statements for this case, in terms of the energy of
`LGTLean/Models/PureGauge/CompactTwoField.lean`, are `LGT.GroupLattice.exists_two_compact_states`
and `LGT.GroupLattice.exists_two_pure_states`.

Vectors `f_n` as in the first statement exist for every field. No torus needs to have a ground
state.

**What is not proved.** That the limits are given by density matrices on the finite sets of links.
They are states of the C*-algebra. Nothing is said about a gap or about the purity of the states.
-/

open Finset Filter Topology Function MeasureTheory ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.GroupLattice

open CompactGroup FluxTail PlacedL2 TwoFieldSymmetry
open Z2 (isNearShift_addRight isNearShift_torusShift torusShift)

variable {d : ℕ} {G κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  {w : G → ℝ} {B : Set G}

/-! ### One torus -/

section Torus

variable {L : ℕ} [NeZero L] (hd : 0 < d) (o : κ)

/-- A state of the torus, placed on the lattice, as a vector of a closed subspace. -/
def torusSpace (L : ℕ) [NeZero L] : Submodule ℂ (ConfigL2 ((Fin d → ℤ) × Fin d) κ) :=
  LinearMap.range (placeState o (torusPlacement G hd L).link).toLinearMap

instance : CompleteSpace (torusSpace (G := G) hd o L) :=
  (placeState o (torusPlacement G hd L).link).isometry.isUniformInducing.isComplete_range
    |>.completeSpace_coe

/-- The energy of the torus on the placed states. -/
theorem totalOn_torus (hw : IsWeight w) (hB : MeasurableSet B) (a c J h : ℝ)
    (φ : ConfigL2 ((Fin d → ZMod L) × Fin d) κ) :
    Potential.totalOn (univ.map (torusPlacement G hd L).link)
      (weightedPotential b w B (shiftSystem d (torusShift L)) a c J h)
        (placeState o (torusPlacement G hd L).link φ) =
      placeState o (torusPlacement G hd L).link (coordOp b _
        (weightedOp μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h) φ) := by
  rw [totalOn_weightedPotential b (torusPlacement G hd L) hw hB
    (fun v ↦ ⟨(v, ⟨0, hd⟩), mem_shiftStar.2 (.inl rfl)⟩) (fun p ↦ by
      rw [links_plaq]
      exact insert_nonempty _ _), placeOp_placeState]

/-- The energy is bounded from below on the placed states. -/
theorem lowestEnergy_le_torus (hw : IsWeight w) (hB : MeasurableSet B) {a c J h : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hJ : 0 ≤ J) (hh : 0 ≤ h) {x : ConfigL2 ((Fin d → ℤ) × Fin d) κ}
    (hx : x ∈ torusSpace (G := G) hd o L) :
    weightedLowest μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h * ‖x‖ ^ 2 ≤
      (⟪x, Potential.totalOn (univ.map (torusPlacement G hd L).link)
        (weightedPotential b w B (shiftSystem d (torusShift L)) a c J h) x⟫_ℂ).re := by
  obtain ⟨g, rfl⟩ : ∃ g, placeState o (torusPlacement G hd L).link (coords b _ g) = x := by
    obtain ⟨φ, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := (coords b _).surjective φ
    exact ⟨g, rfl⟩
  rw [totalOn_torus b hd o hw hB, LinearIsometry.inner_map_map, LinearIsometry.norm_map,
    coordOp_coords, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
    re_inner_weightedOp]
  exact lowestValue_mul_le (W := ⊤) (weightedForm_nonneg ha hc hJ hh) trivial

/-- **The translates of a nearly lowest state are nearly eigenvectors.** -/
theorem norm_totalOn_translates_sub_le (hw : IsWeight w) (hB : MeasurableSet B) {a c J h C η : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hC0 : 0 < C)
    (hC : a * Fintype.card ((Fin d → ZMod L) × Fin d) +
      c * Fintype.card ((Fin d → ZMod L) × Plane d) + (J * Fintype.card (Fin d → ZMod L) +
        h * Fintype.card ((Fin d → ZMod L) × Fin d)) ≤ C)
    {f : Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ)} (hf : ‖f‖ = 1)
    (hη : weightedForm μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h f ≤
      weightedLowest μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h + η)
    (z : Fin d → ZMod L) :
    ‖Potential.totalOn (univ.map (torusPlacement G hd L).link)
      (weightedPotential b w B (shiftSystem d (torusShift L)) a c J h)
        (translates G hd o (coords b _ f) z) -
      (weightedLowest μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h : ℂ) •
        translates G hd o (coords b _ f) z‖ ≤ √(C * η) := by
  have h1 := placeOp_weightedOp b (torusTranslation G L z) hw hB a c J h
  have h2 : coordOp b _ (weightedOp μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h)
      (placeState o (torusShiftLinks z).toEmbedding (coords b _ f)) =
        placeState o (torusShiftLinks z).toEmbedding (coords b _
          (weightedOp μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h f)) := by
    conv_lhs => rw [← h1]
    exact (placeOp_placeState o _ _ _).trans (congrArg _ (coordOp_coords b _ f))
  rw [translates, totalOn_torus b hd o hw hB, h2, ← map_smul, ← map_sub, LinearIsometry.norm_map,
    ← map_smul, ← map_sub, LinearIsometry.norm_map, ← map_smul, ← map_sub,
    LinearIsometryEquiv.norm_map]
  exact Real.le_sqrt_of_sq_le (norm_weightedOp_sub_sq_le ha hc hJ hh hC0 hC hf hη)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] in
/-- **The means over the translations and the densities**, for operators `T_p` on the cells of the
torus with expectations between zero and one. -/
theorem mean_bounds {K : Type*} [Fintype K] (T : (Fin d → ZMod L) × K →
      Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ) →L[ℂ]
        Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ))
    (hT : ∀ z p, placeOp (torusShiftLinks z).toEmbedding
      (coordOp b _ (T p)) = coordOp b _ (T (p.1 + z, p.2)))
    {f : Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ)}
    {y : (Fin d → ZMod L) × K → ℝ} (hy : ∀ p, y p = (⟪f, (1 - T p) f⟫_ℂ).re) (hy0 : ∀ p, 0 ≤ y p)
    (hy1 : ∀ p, y p ≤ 1)
    (p : (Fin d → ZMod L) × K) {X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ}
    (hX : X.val = 1 - placeOp (torusPlacement G hd L).link (coordOp b _ (T p))) :
    (meanState (translates G hd o (coords b _ f)) X).re ≤
        Fintype.card K * ((∑ p, y p) / Fintype.card ((Fin d → ZMod L) × K)) ∧
      1 - Fintype.card K * (1 - (∑ p, y p) / Fintype.card ((Fin d → ZMod L) × K)) ≤
        (meanState (translates G hd o (coords b _ f)) X).re := by
  have hT0 : (0 : ℝ) < Fintype.card (Fin d → ZMod L) := Nat.cast_pos.2 Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p.2⟩)
  -- one translate
  have h1 : ∀ z, (⟪translates G hd o (coords b _ f) z,
      X.val (translates G hd o (coords b _ f) z)⟫_ℂ).re = y (p.1 - z, p.2) := fun z ↦ by
    have h2 : X.val = placeOp (torusPlacement G hd L).link (placeOp (torusShiftLinks z).toEmbedding
        (coordOp b _ (1 - T (p.1 - z, p.2)))) := by
      have e1 : coordOp b _ (1 - T (p.1 - z, p.2)) = 1 - coordOp b _ (T (p.1 - z, p.2)) := by
        have e2 := map_sub (StarAlgHom.ofClass (coordOp b ((Fin d → ZMod L) × Fin d))) 1
          (T (p.1 - z, p.2))
        rw [map_one] at e2
        exact e2
      rw [hX, e1, map_sub, map_sub, map_one, map_one, hT, sub_add_cancel]
    rw [h2, translates, inner_placeOp_placeState, inner_placeOp_placeState, coordOp_coords,
      LinearIsometryEquiv.inner_map_map, hy]
  have h2 : (meanState (translates G hd o (coords b _ f)) X).re =
      (∑ t, y (t, p.2)) / Fintype.card (Fin d → ZMod L) := by
    rw [meanState_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, sum_congr rfl fun z _ ↦ h1 z, inv_mul_eq_div]
    congr 1
    exact Equiv.sum_comp (Equiv.subLeft p.1) fun t ↦ y (t, p.2)
  have h3 : (∑ p, y p) / Fintype.card ((Fin d → ZMod L) × K) =
      (∑ k, (∑ t, y (t, k)) / Fintype.card (Fin d → ZMod L)) / Fintype.card K := by
    rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]
  set m : K → ℝ := fun k ↦ (∑ t, y (t, k)) / Fintype.card (Fin d → ZMod L) with hm
  have h4 : Fintype.card K * ((∑ p, y p) / Fintype.card ((Fin d → ZMod L) × K)) = ∑ k, m k := by
    rw [h3, mul_div_cancel₀ _ hK.ne']
  have h5 : ∀ k, m k ≤ 1 := fun k ↦ by
    rw [div_le_one hT0]
    refine (sum_le_sum fun t _ ↦ hy1 (t, k)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [h2]
  constructor
  · rw [h4]
    exact single_le_sum (f := m) (fun k _ ↦ div_nonneg (sum_nonneg fun t _ ↦ hy0 _) hT0.le)
      (mem_univ p.2)
  · have h6 : 1 - m p.2 ≤ ∑ k, (1 - m k) :=
      single_le_sum (f := fun k ↦ 1 - m k) (fun k _ ↦ sub_nonneg.2 (h5 k)) (mem_univ p.2)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← h4] at h6
    change _ ≤ m p.2
    linarith

end Torus

/-! ### The limits -/

section Limits

variable (hd : 0 < d) (o : κ) {a J : ℝ} {c h η : ℕ → ℝ} {c₀ h₀ : ℝ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]
  {f : ∀ n, Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod (L n)) × Fin d ↦ μ)}

/-- **Nearly lowest vectors on large tori give nearly ground states.** -/
theorem isApproximateGroundState_translates (hw : IsWeight w) (hB : MeasurableSet B) (ha : 0 ≤ a)
    (hJ : 0 ≤ J) (hc0 : ∀ n, 0 ≤ c n) (hc : Tendsto c atTop (𝓝 c₀)) (hh0 : ∀ n, 0 ≤ h n)
    (hh : Tendsto h atTop (𝓝 h₀)) (hL : Tendsto L atTop atTop)
    (hn : ∀ n, ‖f n‖ = 1)
    (hf : ∀ n, weightedForm μ (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) w B a (c n) J
      (h n) (f n) ≤ weightedLowest μ (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) w B a
        (c n) J (h n) + η n) (hη : Tendsto (fun n ↦ η n * L n ^ d) atTop (𝓝 0)) :
    IsApproximateGroundState (weightedDynamics d b w B a c₀ J h₀)
      fun n ↦ meanState (translates G hd o (coords b _ (f n))) := by
  obtain ⟨M, hM⟩ := hh.abs.bddAbove_range
  have hM' : ∀ n, |h n| ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  obtain ⟨N, hN⟩ := hc.abs.bddAbove_range
  have hN' : ∀ n, |c n| ≤ N := fun n ↦ hN ⟨n, rfl⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN' 0)
  have hconv := convergesTermwise_weighted b w B hd a J hc hN' hh hM' hL
  set C₀ : ℝ := a * d + N * Fintype.card (Plane d) + (J + M * d) + 1 with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  have hLd : ∀ n, (0 : ℝ) < (L n : ℝ) ^ d := fun n ↦
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))) _
  refine hconv.isApproximateGroundState (F := fun n ↦ torusSpace (G := G) hd o (L n))
    (e := fun n ↦ weightedLowest μ (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) w B a
      (c n) J (h n)) (δ := fun n ↦ √(C₀ * L n ^ d * η n)) (fun n k ↦ ?_) (fun n x hx ↦ ?_)
    (fun n x hx ↦ lowestEnergy_le_torus b hd o hw hB ha (hc0 n) hJ (hh0 n) hx)
    (fun n z ↦ norm_totalOn_translates_sub_le b hd o hw hB ha (hc0 n) hJ (hh0 n)
      (mul_pos hC₀0 (hLd n)) ?_ (hn n) (hf n) z) ?_ fun S₀ ↦ ?_
  · rw [translates, LinearIsometry.norm_map, LinearIsometry.norm_map,
      LinearIsometryEquiv.norm_map, hn]
  · obtain ⟨φ, rfl⟩ := hx
    exact ⟨_, (totalOn_torus b hd o hw hB a (c n) J (h n) φ).symm⟩
  · have h1 : (Fintype.card (Fin d → ZMod (L n)) : ℝ) = (L n : ℝ) ^ d := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, h1, hC₀]
    have h2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM' n))
      (mul_nonneg (hLd n).le d.cast_nonneg)
    have h3 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hN' n))
      (mul_nonneg (hLd n).le (Nat.cast_nonneg (Fintype.card (Plane d))))
    nlinarith [hLd n]
  · have h1 := (hη.const_mul C₀).sqrt
    rw [mul_zero, Real.sqrt_zero] at h1
    exact h1.congr fun n ↦ by rw [mul_assoc, mul_comm (η n)]
  · filter_upwards [hconv.ball_subset (S₀.sup fun e ↦ size e.1)] with n hn' X hX z
    have : Nonempty κ := ⟨o⟩
    obtain ⟨T, rfl⟩ := exists_torusOp (G := G) hd hX fun e he ↦
      hn' e (Finset.le_sup (f := fun e ↦ size e.1) he)
    rw [translates, placeOp_placeState]
    exact ⟨_, rfl⟩

/-- **Limits of nearly lowest vectors on the tori are translation invariant ground states of the
theory on `ℤ^d`.** See the module docstring. -/
theorem exists_weighted_limitState (hw : IsWeight w) (hB : MeasurableSet B) (ha : 0 ≤ a)
    (hJ : 0 ≤ J) (hc0 : ∀ n, 0 ≤ c n) (hc : Tendsto c atTop (𝓝 c₀)) (hh0 : ∀ n, 0 ≤ h n)
    (hh : Tendsto h atTop (𝓝 h₀)) (hL : Tendsto L atTop atTop)
    (hn : ∀ n, ‖f n‖ = 1)
    (hf : ∀ n, weightedForm μ (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) w B a (c n) J
      (h n) (f n) ≤ weightedLowest μ (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) w B a
        (c n) J (h n) + η n) (hη : Tendsto (fun n ↦ η n * L n ^ d) atTop (𝓝 0)) :
    ∃ (U : Ultrafilter ℕ) (ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ →L[ℂ] ℂ),
      (U : Filter ℕ) ≤ atTop ∧
      (∀ X, Tendsto (fun n ↦ meanState (translates G hd o (coords b _ (f n))) X) U (𝓝 (ω X))) ∧
      IsGroundState (weightedDynamics d b w B a c₀ J h₀) ω ∧ ∀ z X, ω (translate κ z X) = ω X := by
  have hκ : Nonempty κ := ⟨o⟩
  have hdec := isDecayingPotential_weighted (d := d) b w B a c₀ J h₀
  obtain ⟨U, ω, hU, hω, hgs⟩ := (isApproximateGroundState_translates b hd o hw hB ha hJ hc0 hc hh0
    hh hL hn hf hη).exists_isGroundState 
      (fun X ↦ (isFiniteRange_weighted b w B a c₀ J h₀).continuous_starDynamics X) fun t X ↦
      (hdec.norm_dynamics (fun _ _ ↦ 0) t ⟨X.val, X.property⟩).le
  refine ⟨U, ω, hU, hω, hgs, fun z ↦ ?_⟩
  -- the translations: first the local operators
  have hloc : ∀ S₀, ∀ Y : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ,
      Y.val ∈ (configNet _ κ).region S₀ → ω (translate κ z Y) = ω Y := fun S₀ Y hY ↦ by
    refine tendsto_nhds_unique (hω (translate κ z Y)) ((hω Y).congr' (hU ?_))
    filter_upwards [hL.eventually_gt_atTop (2 * ((S₀.sup fun e ↦ size e.1) + size z))] with n hn'
    rw [meanState_apply, meanState_apply]
    refine congrArg _ (sum_translates hd o hY (fun e he ↦ ?_) _).symm
    have h1 := Finset.le_sup (f := fun e : (Fin d → ℤ) × Fin d ↦ size e.1) he
    omega
  have hclosed : IsClosed {X | ω (translate κ z X) = ω X} :=
    isClosed_eq (ω.continuous.comp (continuous_translate z)) ω.continuous
  refine fun X ↦ hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
  exact ⟨Y, hloc S₀ Y hY, by rwa [dist_eq_norm]⟩

/-! ### The densities in the limits -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] in
/-- **The links outside of `B`** in the means over the translations of a large torus. -/
theorem mean_outside_bounds (hB : MeasurableSet B) (hL : Tendsto L atTop atTop)
    (hn : ∀ n, ‖f n‖ = 1) (e : (Fin d → ℤ) × Fin d) : ∀ᶠ n in atTop,
      (meanState (translates G hd o (coords b _ (f n))) (outside b B e)).re ≤
        d * excitedMean (nearlyAligned μ B) (f n) ∧
      1 - d * (1 - excitedMean (nearlyAligned μ B) (f n)) ≤
        (meanState (translates G hd o (coords b _ (f n))) (outside b B e)).re := by
  filter_upwards [hL.eventually_gt_atTop (2 * size e.1)] with n hnL
  obtain ⟨e', -, he'⟩ := mem_map.1 (mem_torusLinks (G := G) hd (L := L n) hnL)
  set N := nearlyAligned (E := (Fin d → ZMod (L n)) × Fin d) μ B with hN
  have h1 := mean_bounds b hd o (fun e ↦ (N e).starProjection)
    (fun z ↦ placeOp_nearlyAligned b (torusTranslation G (L n) z) hB)
    (y := fun e ↦ ‖f n - (N e).starProjection (f n)‖ ^ 2) (fun e ↦ by
      have h3 := re_inner_excitedOp (K := fun _ : Unit ↦ N e) (f n)
      simpa only [excitedOp, excitedForm, univ_unique, sum_singleton] using h3.symm)
    (fun e ↦ sq_nonneg _) (fun e ↦ by
      have h1 := sq_norm_sub_projection (N e) (f n)
      have h2 := sq_nonneg ‖(N e).starProjection (f n)‖
      rw [hn, one_pow] at h1
      linarith) e' (X := outside b B e) (by
      change 1 - latticeAligned b B e = _
      rw [← he', latticeAligned_link b _ hB])
  rw [Fintype.card_fin] at h1
  rwa [excitedMean, excitedForm, hn, one_pow, mul_one]

/-- **The mean magnetic energy** `1 - w(g_p)` of a plaquette. -/
def magneticMean (μ : Measure G) (w : G → ℝ) (L : ℕ) [NeZero L]
    (f : Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ)) : ℝ :=
  (∑ p, holonomyEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) w p f) /
    Fintype.card ((Fin d → ZMod L) × Plane d)

omit [CompactSpace G] [μ.IsMulLeftInvariant] in
/-- **The magnetic energy of the plaquettes**, in the same way. -/
theorem mean_magnetic_bounds (hw : IsWeight w) (hL : Tendsto L atTop atTop)
    (hn : ∀ n, ‖f n‖ = 1) (p : (Fin d → ℤ) × Plane d) : ∀ᶠ n in atTop,
      (meanState (translates G hd o (coords b _ (f n))) (magnetic b w p)).re ≤
        Fintype.card (Plane d) * magneticMean μ w (L n) (f n) ∧
      1 - Fintype.card (Plane d) * (1 - magneticMean μ w (L n) (f n)) ≤
        (meanState (translates G hd o (coords b _ (f n))) (magnetic b w p)).re := by
  filter_upwards [hL.eventually_gt_atTop (2 * size p.1 + 4)] with n hnL
  obtain ⟨e', -, he'⟩ := mem_map.1 (mem_torusLinks (G := G) hd (L := L n)
    (e := (p.1, ⟨0, hd⟩)) (by dsimp only; omega))
  have hp : (torusPlacement G hd (L n)).square (e'.1, p.2) = p :=
    Prod.ext (Prod.ext_iff.1 he').1 rfl
  refine mean_bounds b hd o (holonomyWeight μ (hypercubicTorus (L n) d)
    (hypercubicSquares (L n) d) w)
    (fun z ↦ placeOp_holonomyWeight b (torusTranslation G (L n) z) hw)
    (y := fun p ↦ holonomyEnergy μ (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) w p (f n))
    (fun p ↦ ?_) (fun p ↦ weightEnergy_nonneg _ _) (fun p ↦ ?_) (e'.1, p.2)
    (X := magnetic b w p) ?_
  · change _ = (⟪f n, f n - holonomyWeight μ _ _ w p (f n)⟫_ℂ).re
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    exact congrArg (· - _) (by norm_cast)
  · have h1 := weightEnergy_le (fun U ↦ w ((hypercubicSquares (L n) d p).2.holonomy U)) (f n)
    rwa [hn, one_pow] at h1
  · change 1 - latticeWeight b w (shiftSystem d (Equiv.addRight 1)) p = _
    rw [latticeWeight_congr b w (s' := torusShift (L n)) (R₀ := size p.1)
      (fun x hx ↦ (Z2.torusShift_eq _ (by omega)).symm) (Nat.le_succ _)]
    conv_lhs => rw [← hp]
    rw [latticeWeight_square b _ hw]

omit [SecondCountableTopology G] in
/-- **Gauge-invariant vectors** have no charges at a vertex of a large torus, and neither have their
translates. -/
theorem mean_charged_eq_zero (hL : Tendsto L atTop atTop)
    (hf : ∀ n v, f n ∈ chargeFree μ (hypercubicTorus (L n) d) v) (v : Fin d → ℤ) : ∀ᶠ n in atTop,
      meanState (translates G hd o (coords b _ (f n))) (charged b v) = 0 := by
  filter_upwards [hL.eventually_gt_atTop (2 * size v + 4)] with n hnL
  obtain ⟨e', -, he'⟩ := mem_map.1 (mem_torusLinks (G := G) hd (L := L n)
    (e := (v, ⟨0, hd⟩)) (by dsimp only; omega))
  have hv : (torusPlacement G hd (L n)).vertex e'.1 = v := (Prod.ext_iff.1 he').1
  have h1 : latticeChargeFree b (shiftSystem d (Equiv.addRight 1)) v =
      placeOp (torusPlacement G hd (L n)).link (coordOp b _
        (chargeFree μ (hypercubicTorus (L n) d) e'.1).starProjection) := by
    rw [latticeChargeFree_congr b (s' := torusShift (L n)) (R₀ := size v)
      (fun x hx ↦ (Z2.torusShift_symm_eq _ (by omega)).symm) (Nat.le_succ _)]
    conv_lhs => rw [← hv]
    rw [latticeChargeFree_vertex]
  rw [meanState_apply, sum_eq_zero fun z _ ↦ ?_, mul_zero]
  have h2 := placeOp_chargeFree b (torusTranslation G (L n) z) (e'.1 - z)
  have h3 : (torusTranslation G (L n) z).vertex (e'.1 - z) = e'.1 := sub_add_cancel _ _
  rw [h3] at h2
  have h4 : (charged b v).val (translates G hd o (coords b _ (f n)) z) = 0 := by
    change translates G hd o _ z - latticeChargeFree b _ v (translates G hd o _ z) = 0
    rw [h1, ← h2, translates, placeOp_placeState, sub_eq_zero]
    refine congrArg _ (Eq.trans ?_ (placeOp_placeState o _ _ _).symm)
    rw [coordOp_coords, Submodule.starProjection_eq_self_iff.2 (hf n _)]
    rfl
  rw [h4, inner_zero_right]

end Limits

/-- Bounds of the means pass to the limits. -/
theorem limit_le {𝒬 : Type*} [TopologicalSpace 𝒬] [AddCommMonoid 𝒬] [Module ℂ 𝒬]
    {ρ : ℕ → 𝒬 →L[ℂ] ℂ} {ω : 𝒬 →L[ℂ] ℂ} {X : 𝒬} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hω : Tendsto (fun n ↦ ρ n X) U (𝓝 (ω X))) {m : ℕ → ℝ} {k ε : ℝ} (hk : 0 ≤ k)
    (h : ∀ᶠ n in atTop, (ρ n X).re ≤ k * m n ∧ 1 - k * (1 - m n) ≤ (ρ n X).re) :
    ((∀ᶠ n in atTop, m n ≤ ε) → (ω X).re ≤ k * ε) ∧
      ((∀ᶠ n in atTop, 1 - ε ≤ m n) → 1 - k * ε ≤ (ω X).re) := by
  have hre := (Complex.continuous_re.tendsto _).comp hω
  refine ⟨fun H ↦ le_of_tendsto hre (hU ?_), fun H ↦ ge_of_tendsto hre (hU ?_)⟩
  · filter_upwards [h, H] with n h1 h2
    exact h1.1.trans (mul_le_mul_of_nonneg_left h2 hk)
  · filter_upwards [h, H] with n h1 h2
    have h3 := mul_le_mul_of_nonneg_left (sub_le_comm.1 h2) hk
    exact le_trans (by linarith) h1.2

/-! ### Two states -/

variable (μ w B) in
/-- **On every large torus there are vectors with the property `Q` and energies arbitrarily close to
the infimum.** -/
def HasNearlyLowestWeighted (a c J h : ℝ) (Q : ∀ (L : ℕ) [NeZero L],
    Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ) → Prop) : Prop :=
  ∀ᶠ L in atTop, ∀ [NeZero L], ∀ η : ℝ, 0 < η → ∃ f, ‖f‖ = 1 ∧
    weightedForm μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h f ≤
      weightedLowest μ (hypercubicTorus L d) (hypercubicSquares L d) w B a c J h + η ∧ Q L f

/-- **States for couplings at the boundary of a region.** If vectors with nearly the lowest energy
have a property `Q` for couplings `(c, h)` in a set, then for the couplings in its closure there is
a translation invariant ground state on `ℤ^d` that is a limit of means of such vectors. -/
theorem exists_state_of_mem_closure (hd : 0 < d) (o : κ) (hw : IsWeight w)
    (hB : MeasurableSet B) {a J : ℝ}
    (ha : 0 ≤ a) (hJ : 0 ≤ J) {S : Set (ℝ × ℝ)} (hS : ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2) {c₀ h₀ : ℝ}
    (h0 : (c₀, h₀) ∈ closure S) {Q : ∀ (L : ℕ) [NeZero L],
      Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ) → Prop}
    (H : ∀ x ∈ S, HasNearlyLowestWeighted μ w B a x.1 J x.2 Q) :
    ∃ (U : Ultrafilter ℕ) (ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ →L[ℂ] ℂ)
      (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n))
      (f : ∀ n, Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod (L n)) × Fin d ↦ μ)),
      (U : Filter ℕ) ≤ atTop ∧ Tendsto L atTop atTop ∧ (∀ n, ‖f n‖ = 1) ∧ (∀ n, Q (L n) (f n)) ∧
      (∀ X, Tendsto (fun n ↦ meanState (translates G hd o (coords b _ (f n))) X) U (𝓝 (ω X))) ∧
      IsGroundState (weightedDynamics d b w B a c₀ J h₀) ω ∧ ∀ z X, ω (translate κ z X) = ω X := by
  obtain ⟨x, hxS, hx⟩ := mem_closure_iff_seq_limit.1 h0
  have h1 : ∀ n, ∃ L : ℕ, n + 1 ≤ L ∧ ∀ [NeZero L], ∀ η : ℝ, 0 < η → ∃ f, ‖f‖ = 1 ∧
      weightedForm μ (hypercubicTorus L d) (hypercubicSquares L d) w B a (x n).1 J (x n).2 f ≤
        weightedLowest μ (hypercubicTorus L d) (hypercubicSquares L d) w B a (x n).1 J (x n).2 + η ∧
          Q L f := fun n ↦ ((eventually_ge_atTop (n + 1)).and (H (x n) (hxS n))).exists
  choose L hL hQ using h1
  have hL0 : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  have hLd : ∀ n, (0 : ℝ) < (L n : ℝ) ^ d := fun n ↦
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))) _
  choose f hf using fun n ↦ hQ n (1 / (n + 1) / (L n : ℝ) ^ d) (div_pos (by positivity) (hLd n))
  have hLt : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hL n)) tendsto_id
  obtain ⟨U, ω, hU, hω, hgs, htr⟩ := exists_weighted_limitState b hd o hw hB ha hJ
    (fun n ↦ (hS _ (hxS n)).1) ((continuous_fst.tendsto _).comp hx) (fun n ↦ (hS _ (hxS n)).2)
    ((continuous_snd.tendsto _).comp hx) hLt (fun n ↦ (hf n).1) (fun n ↦ (hf n).2.1) (by
      refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ ?_
      rw [div_mul_cancel₀ _ (hLd n).ne'])
  exact ⟨U, ω, L, hL0, f, hU, hLt, fun n ↦ (hf n).1, fun n ↦ (hf n).2.2, hω, hgs, htr⟩

/-- **Coexistence at a jump of the density of the links outside of `B`.** Let vectors with nearly
the lowest energy on large tori have a density of at least `1 - ε` for the fields below `h₀` and of
at most `ε` for the fields above `h₀`. Then the theory on `ℤ^d` has at `h₀` two different
translation invariant ground states: in the one every link is outside of `B` with a probability
of at least `1 - d ε`, in the other one with at most `d ε`. -/
theorem exists_two_field_states (hd : 0 < d) (o : κ) (hw : IsWeight w)
    (hB : MeasurableSet B) {a c J h₀ ε : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J) (hh₀ : 0 < h₀) (hε : 2 * d * ε < 1)
    (Hlow : ∀ h, 0 ≤ h → h < h₀ → HasNearlyLowestWeighted (d := d) μ w B a c J h
      fun _ _ f ↦ 1 - ε ≤ excitedMean (nearlyAligned μ B) f)
    (Hhigh : ∀ h, h₀ < h → HasNearlyLowestWeighted (d := d) μ w B a c J h
      fun _ _ f ↦ excitedMean (nearlyAligned μ B) f ≤ ε) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ →L[ℂ] ℂ,
      IsGroundState (weightedDynamics d b w B a c J h₀) ω₁ ∧
      IsGroundState (weightedDynamics d b w B a c J h₀) ω₂ ∧
      (∀ z X, ω₁ (translate κ z X) = ω₁ X) ∧ (∀ z X, ω₂ (translate κ z X) = ω₂ X) ∧
      (∀ e, 1 - d * ε ≤ (ω₁ (outside b B e)).re) ∧ (∀ e, (ω₂ (outside b B e)).re ≤ d * ε) ∧
      ω₁ ≠ ω₂ := by
  have h1 : (c, h₀) ∈ closure ({c} ×ˢ Set.Ico 0 h₀) := by
    rw [closure_prod_eq, closure_singleton, closure_Ico hh₀.ne]
    exact ⟨rfl, hh₀.le, le_rfl⟩
  have h2 : (c, h₀) ∈ closure ({c} ×ˢ Set.Ioi h₀) := by
    rw [closure_prod_eq, closure_singleton, closure_Ioi]
    exact ⟨rfl, Set.self_mem_Ici⟩
  obtain ⟨U, ω₁, L, _, f, hU, hL, hn, hQ, hω, hg1, ht1⟩ := exists_state_of_mem_closure b hd o hw hB
    ha hJ (by rintro ⟨_, h⟩ ⟨rfl, hh⟩; exact ⟨hc, hh.1⟩) h1
      (Q := fun _ _ f ↦ 1 - ε ≤ excitedMean (nearlyAligned μ B) f) (by
        rintro ⟨_, h⟩ ⟨rfl, hh⟩
        exact Hlow h hh.1 hh.2)
  obtain ⟨U', ω₂, L', _, f', hU', hL', hn', hQ', hω', hg2, ht2⟩ := exists_state_of_mem_closure b hd
    o hw hB ha hJ (by rintro ⟨_, h⟩ ⟨rfl, hh⟩; exact ⟨hc, (hh₀.trans hh).le⟩) h2
      (Q := fun _ _ f ↦ excitedMean (nearlyAligned μ B) f ≤ ε) (by
        rintro ⟨_, h⟩ ⟨rfl, hh⟩
        exact Hhigh h hh)
  have b1 : ∀ e, 1 - d * ε ≤ (ω₁ (outside b B e)).re := fun e ↦
    (limit_le hU (hω _) d.cast_nonneg (mean_outside_bounds b hd o hB hL hn e)).2 (.of_forall hQ)
  have b2 : ∀ e, (ω₂ (outside b B e)).re ≤ d * ε := fun e ↦
    (limit_le hU' (hω' _) d.cast_nonneg (mean_outside_bounds b hd o hB hL' hn' e)).1
      (.of_forall hQ')
  refine ⟨ω₁, ω₂, hg1, hg2, ht1, ht2, b1, b2, fun h ↦ ?_⟩
  have h3 := b1 (0, ⟨0, hd⟩)
  have h4 := b2 (0, ⟨0, hd⟩)
  rw [h] at h3
  linarith

/-- **Coexistence in the pure gauge theory**, at a jump of the mean magnetic energy `1 - w(g_p)` of
the plaquettes. The energy is `a Σ_e (1 - P_e) + c Σ_p (1 - w(g_p))`, with a cost
`J ≥ 0` of the charges, and the vectors on the tori are gauge invariant, with energies close to the
infimum over all functions. Both states on `ℤ^d` are gauge invariant: there is no charge at any
vertex. -/
theorem exists_two_magnetic_states (hd : 0 < d) (o : κ) (hw : IsWeight w)
    (hB : MeasurableSet B) {a J c₀ ε : ℝ}
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hc₀ : 0 < c₀) (p₀ : Plane d)
    (hε : 2 * Fintype.card (Plane d) * ε < 1)
    (Hlow : ∀ c, 0 ≤ c → c < c₀ → HasNearlyLowestWeighted (d := d) μ w B a c J 0 fun L _ f ↦
      (∀ v, f ∈ chargeFree μ (hypercubicTorus L d) v) ∧
        1 - ε ≤ magneticMean μ w L f)
    (Hhigh : ∀ c, c₀ < c → HasNearlyLowestWeighted (d := d) μ w B a c J 0 fun L _ f ↦
      (∀ v, f ∈ chargeFree μ (hypercubicTorus L d) v) ∧
        magneticMean μ w L f ≤ ε) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ →L[ℂ] ℂ,
      IsGroundState (weightedDynamics d b w B a c₀ J 0) ω₁ ∧
      IsGroundState (weightedDynamics d b w B a c₀ J 0) ω₂ ∧
      (∀ z X, ω₁ (translate κ z X) = ω₁ X) ∧ (∀ z X, ω₂ (translate κ z X) = ω₂ X) ∧
      (∀ v, ω₁ (charged b v) = 0) ∧ (∀ v, ω₂ (charged b v) = 0) ∧
      (∀ p, 1 - Fintype.card (Plane d) * ε ≤ (ω₁ (magnetic b w p)).re) ∧
      (∀ p, (ω₂ (magnetic b w p)).re ≤ Fintype.card (Plane d) * ε) ∧ ω₁ ≠ ω₂ := by
  have h1 : (c₀, (0 : ℝ)) ∈ closure (Set.Ico 0 c₀ ×ˢ {0}) := by
    rw [closure_prod_eq, closure_singleton, closure_Ico hc₀.ne]
    exact ⟨⟨hc₀.le, le_rfl⟩, rfl⟩
  have h2 : (c₀, (0 : ℝ)) ∈ closure (Set.Ioi c₀ ×ˢ {0}) := by
    rw [closure_prod_eq, closure_singleton, closure_Ioi]
    exact ⟨Set.self_mem_Ici, rfl⟩
  obtain ⟨U, ω₁, L, _, f, hU, hL, hn, hQ, hω, hg1, ht1⟩ := exists_state_of_mem_closure b hd o hw hB
    ha hJ (by rintro ⟨c, _⟩ ⟨hh, rfl⟩; exact ⟨hh.1, le_rfl⟩) h1
      (Q := fun L _ f ↦ (∀ v, f ∈ chargeFree μ (hypercubicTorus L d) v) ∧
        1 - ε ≤ magneticMean μ w L f) (by
        rintro ⟨c, _⟩ ⟨hh, rfl⟩
        exact Hlow c hh.1 hh.2)
  obtain ⟨U', ω₂, L', _, f', hU', hL', hn', hQ', hω', hg2, ht2⟩ := exists_state_of_mem_closure b hd
    o hw hB ha hJ (by rintro ⟨c, _⟩ ⟨hh, rfl⟩; exact ⟨(hc₀.trans hh).le, le_rfl⟩) h2
      (Q := fun L _ f ↦ (∀ v, f ∈ chargeFree μ (hypercubicTorus L d) v) ∧
        magneticMean μ w L f ≤ ε) (by
        rintro ⟨c, _⟩ ⟨hh, rfl⟩
        exact Hhigh c hh)
  have b1 : ∀ p, 1 - Fintype.card (Plane d) * ε ≤ (ω₁ (magnetic b w p)).re := fun p ↦
    (limit_le hU (hω _) (Nat.cast_nonneg _) (mean_magnetic_bounds b hd o hw hL hn p)).2
      (.of_forall fun n ↦ (hQ n).2)
  have b2 : ∀ p, (ω₂ (magnetic b w p)).re ≤ Fintype.card (Plane d) * ε := fun p ↦
    (limit_le hU' (hω' _) (Nat.cast_nonneg _) (mean_magnetic_bounds b hd o hw hL' hn' p)).1
      (.of_forall fun n ↦ (hQ' n).2)
  refine ⟨ω₁, ω₂, hg1, hg2, ht1, ht2, fun v ↦ ?_, fun v ↦ ?_, b1, b2, fun h ↦ ?_⟩
  · exact tendsto_nhds_unique (hω _) (tendsto_const_nhds.congr' (hU
      ((mean_charged_eq_zero b hd o hL (fun n ↦ (hQ n).1) v).mono fun n hn ↦ hn.symm)))
  · exact tendsto_nhds_unique (hω' _) (tendsto_const_nhds.congr' (hU'
      ((mean_charged_eq_zero b hd o hL' (fun n ↦ (hQ' n).1) v).mono fun n hn ↦ hn.symm)))
  · have h3 := b1 (0, p₀)
    have h4 := b2 (0, p₀)
    rw [h] at h3
    linarith

/-! ### Holonomies in a set -/

omit [SecondCountableTopology G] in
/-- **Vectors with nearly the lowest energy exist**, for the condition that the holonomies are in
`B`. -/
theorem exists_nearlyLowest {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x, Λ.Path x x} {a c J h η : ℝ} (hη : 0 < η)
    {W : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))} (hW : ∃ f ∈ W, f ≠ 0) :
    ∃ f ∈ W, ‖f‖ = 1 ∧
      twoFieldForm μ Λ plaq B a c J h f ≤ lowestEnergy μ Λ plaq B W a c J h + η :=
  exists_unit_le_lowestValue_add re_inner_twoFieldOp hW hη

variable (μ B) in
/-- **On every large torus there are vectors with the property `Q` and energies arbitrarily close to
the infimum.** -/
def HasNearlyLowest (a c J h : ℝ) (Q : ∀ (L : ℕ) [NeZero L],
    Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ) → Prop) : Prop :=
  ∀ᶠ L in atTop, ∀ [NeZero L], ∀ η : ℝ, 0 < η → ∃ f, ‖f‖ = 1 ∧
    twoFieldForm μ (hypercubicTorus L d) (hypercubicSquares L d) B a c J h f ≤
      lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a c J h + η ∧ Q L f

/-- The two notions agree if `w` is the indicator of `B`. -/
theorem HasNearlyLowest.weighted (hB : MeasurableSet B) {a c J h : ℝ} {Q Q' : ∀ (L : ℕ) [NeZero L],
      Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ) → Prop}
    (H : HasNearlyLowest μ B a c J h Q) (hQ : ∀ (L : ℕ) [NeZero L] f, ‖f‖ = 1 → Q L f → Q' L f) :
    HasNearlyLowestWeighted μ (B.indicator fun _ ↦ 1) B a c J h Q' := by
  refine H.mono fun L hL _ η hη ↦ ?_
  obtain ⟨f, h1, h2, h3⟩ := hL η hη
  refine ⟨f, h1, ?_, hQ L f h1 h3⟩
  rwa [weightedForm_indicator hB, weightedLowest_indicator hB]

/-- **Coexistence at a jump of the density of the links outside of `B`.** Let vectors with nearly
the lowest energy on large tori have a density of at least `1 - ε` for the fields below `h₀` and of
at most `ε` for the fields above `h₀`. Then the theory on `ℤ^d` has at `h₀` two different
translation invariant ground states: in the one every link is outside of `B` with a probability
of at least `1 - d ε`, in the other one with at most `d ε`. -/
theorem exists_two_compact_states (hd : 0 < d) (o : κ) (hB : MeasurableSet B) {a c J h₀ ε : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J) (hh₀ : 0 < h₀) (hε : 2 * d * ε < 1)
    (Hlow : ∀ h, 0 ≤ h → h < h₀ → HasNearlyLowest (d := d) μ B a c J h
      fun _ _ f ↦ 1 - ε ≤ excitedMean (nearlyAligned μ B) f)
    (Hhigh : ∀ h, h₀ < h → HasNearlyLowest (d := d) μ B a c J h
      fun _ _ f ↦ excitedMean (nearlyAligned μ B) f ≤ ε) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ →L[ℂ] ℂ,
      IsGroundState (compactDynamics d b B a c J h₀) ω₁ ∧
      IsGroundState (compactDynamics d b B a c J h₀) ω₂ ∧
      (∀ z X, ω₁ (translate κ z X) = ω₁ X) ∧ (∀ z X, ω₂ (translate κ z X) = ω₂ X) ∧
      (∀ e, 1 - d * ε ≤ (ω₁ (outside b B e)).re) ∧ (∀ e, (ω₂ (outside b B e)).re ≤ d * ε) ∧
      ω₁ ≠ ω₂ :=
  exists_two_field_states b hd o (isWeight_indicator hB) hB ha hc hJ hh₀ hε
    (fun h h0 h1 ↦ (Hlow h h0 h1).weighted hB fun _ _ _ _ ↦ id)
    fun h h0 ↦ (Hhigh h h0).weighted hB fun _ _ _ _ ↦ id

/-- **Coexistence in the pure gauge theory**, at a jump of the density of the plaquettes with a
holonomy outside of `B`. The energy is `a Σ_e (1 - P_e) + c Σ_p (1 - Q_p)`, with a cost `J ≥ 0` of
the charges, and the vectors on the tori are gauge invariant, with energies close to the infimum
over all functions. Both states on `ℤ^d` are gauge invariant: there is no charge at any vertex. -/
theorem exists_two_pure_states (hd : 0 < d) (o : κ) (hB : MeasurableSet B) {a J c₀ ε : ℝ}
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hc₀ : 0 < c₀) (p₀ : Plane d)
    (hε : 2 * Fintype.card (Plane d) * ε < 1)
    (Hlow : ∀ c, 0 ≤ c → c < c₀ → HasNearlyLowest (d := d) μ B a c J 0 fun L _ f ↦
      (∀ v, f ∈ chargeFree μ (hypercubicTorus L d) v) ∧
        1 - ε ≤ excitedMean (nearlyFlat μ (hypercubicTorus L d) (hypercubicSquares L d) B) f)
    (Hhigh : ∀ c, c₀ < c → HasNearlyLowest (d := d) μ B a c J 0 fun L _ f ↦
      (∀ v, f ∈ chargeFree μ (hypercubicTorus L d) v) ∧
        excitedMean (nearlyFlat μ (hypercubicTorus L d) (hypercubicSquares L d) B) f ≤ ε) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ →L[ℂ] ℂ,
      IsGroundState (compactDynamics d b B a c₀ J 0) ω₁ ∧
      IsGroundState (compactDynamics d b B a c₀ J 0) ω₂ ∧
      (∀ z X, ω₁ (translate κ z X) = ω₁ X) ∧ (∀ z X, ω₂ (translate κ z X) = ω₂ X) ∧
      (∀ v, ω₁ (charged b v) = 0) ∧ (∀ v, ω₂ (charged b v) = 0) ∧
      (∀ p, 1 - Fintype.card (Plane d) * ε ≤ (ω₁ (outsidePlaq b B p)).re) ∧
      (∀ p, (ω₂ (outsidePlaq b B p)).re ≤ Fintype.card (Plane d) * ε) ∧ ω₁ ≠ ω₂ := by
  have h1 : ∀ (L : ℕ) [NeZero L] (f : Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ)),
      ‖f‖ = 1 → excitedMean (nearlyFlat μ (hypercubicTorus L d) (hypercubicSquares L d) B) f =
        magneticMean μ (B.indicator fun _ ↦ 1) L f := fun L _ f hf ↦ by
    rw [excitedMean, magneticMean, excitedForm, hf, one_pow, mul_one]
    simp only [holonomyEnergy_indicator hB]
  exact exists_two_magnetic_states b hd o (isWeight_indicator hB) hB ha hJ hc₀ p₀ hε
    (fun c h0 h2 ↦ (Hlow c h0 h2).weighted hB fun L _ f hf hQ ↦ ⟨hQ.1, h1 L f hf ▸ hQ.2⟩)
    fun c h0 ↦ (Hhigh c h0).weighted hB fun L _ f hf hQ ↦ ⟨hQ.1, h1 L f hf ▸ hQ.2⟩

end LGT.GroupLattice

end
