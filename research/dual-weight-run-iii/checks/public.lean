import LGTLean.DualWeights.ContractedSign
import LGTLean.DualWeights.ResolvedSign
import LGTLean.DualWeights.CubicalExamples
import LGTLean.DualWeights.CubicalUpperBound

open LGT.DualWeights
open scoped ComplexOrder

#print axioms LGT.DualWeights.Pinch.exists_negative
#print axioms LGT.DualWeights.Pinch.weight_occupation
#print axioms LGT.DualWeights.Pinch.unitary_eq
#print axioms LGT.DualWeights.Pinch.sum_norm_resolved
#print axioms LGT.DualWeights.resolvedWeight_real
#print axioms LGT.DualWeights.resolvedAverageSign_le_exp
#print axioms LGT.DualWeights.averageSign_le_exp
#print axioms LGT.DualWeights.exp_le_resolvedAverageSign
#print axioms LGT.DualWeights.exp_le_averageSign
#print axioms LGT.DualWeights.Cubical.weight_boundary_pos
#print axioms LGT.DualWeights.Cubical.weight_boundary_two_pos
#print axioms LGT.DualWeights.Cubical.weight_upper_singular
#print axioms LGT.DualWeights.Cubical.weight_lower_area
#print axioms LGT.DualWeights.Cubical.weight_isolatedCubes
#print axioms LGT.DualWeights.Cubical.weight_hexagons

#print axioms LGT.DualWeights.unitaryResolvedAverageSign_le_exp
#print axioms LGT.DualWeights.exp_le_unitaryResolvedAverageSign
#print axioms LGT.DualWeights.exists_resolvedAverageSign_rate
#print axioms LGT.DualWeights.unitaryResolved_eq
#print axioms LGT.DualWeights.hasSum_unitaryResolved
#print axioms LGT.DualWeights.summable_norm_unitaryResolved
#print axioms LGT.DualWeights.one_le_unitaryPartition
#print axioms LGT.DualWeights.Pinch.five_cubes
#print axioms LGT.DualWeights.sum_norm_resolvedWeight_le
#print axioms LGT.DualWeights.Cubical.boundary_formula
#print axioms LGT.DualWeights.Cubical.weight_lower_cubes
#print axioms LGT.DualWeights.Cubical.weight_upper_area
#print axioms LGT.DualWeights.weight_real
#print axioms LGT.DualWeights.hasSum_weight
#print axioms LGT.DualWeights.exists_averageSign_rate

#print axioms LGT.DualWeights.integral_double_trace
#print axioms LGT.DualWeights.DoubleDisc.weight_faces
#print axioms LGT.DualWeights.DoubleDisc.balanced
#print axioms LGT.DualWeights.DoubleDisc.exists_negative
#print axioms LGT.DualWeights.hasSum_unitaryWeight
#print axioms LGT.DualWeights.sum_unitaryResolved
#print axioms LGT.DualWeights.exp_le_unitaryAverageSign
#print axioms LGT.DualWeights.unitaryAverageSign_le_exp
#print axioms LGT.DualWeights.weight_occupation
#print axioms LGT.DualWeights.resolvedWeight_cubes

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) (t : ℝ) (ht : 0 < t) :
    unitaryAverageSign 3 4 L t ≤ Real.exp
      (-(signRate 3 4 53 t (discActivity 3 t) * (L : ℝ) ^ 4)) :=
  unitaryAverageSign_le_exp (by decide) (by decide) hL ht

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette 4 L → ℕ), (∀ p, n p + nbar p ≤ 1) ∧
        unitaryWeight 19 n nbar < 0 ∧ weight 19 n nbar < 0 := by
  obtain ⟨n, b, h, eq, _, hn⟩ :=
    DoubleDisc.exists_negative (N := 19) (d := 4) (by decide) (by decide) hL
  exact ⟨n, b, h, eq.symm ▸ hn, hn⟩

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) (t : ℝ) (ht : 0 < t) :
    resolvedAverageSign 3 3 L t ≤ Real.exp
      (-(signRate 3 3 43 t (pinchActivity 3 t) * (L : ℝ) ^ 3)) :=
  resolvedAverageSign_le_exp (by decide) (by decide) hL ht
example {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette 3 L → ℕ) (r : Labels n nbar),
        (∀ p, n p + nbar p ≤ 1) ∧ unitaryResolvedWeight 7 n nbar r < 0 := by
  obtain ⟨n, b, r, hn, h, _, hr⟩ := Pinch.exists_negative (N := 7) (d := 3)
    (by decide) (by decide) hL
  exact ⟨n, b, r, hn, h.symm ▸ hr⟩
example {L : ℕ} [NeZero L] (hL : 2 ≤ L) (h : Cubical.Region L) :
    (3 : ℝ) ^ (2 * Cubical.area h) *
      (weight 3 (Cubical.boundary h true) (Cubical.boundary h false)).re ^ 3 ≤
        2 ^ Cubical.singularLinks h :=
  Cubical.weight_upper_singular (by decide) hL h
