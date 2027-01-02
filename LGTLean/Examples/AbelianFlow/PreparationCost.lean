/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BandPreparation
import LGTLean.Examples.AbelianFlow.Fidelity

/-!
# The resources for preparing a state of a band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. `HasDressedCode W a b J h g M` means that `W` is the span of `|G| ^ 2` orthonormal
low-energy states of `twoFieldMatrix G L a b J h`, that along the whole ray `(t a, b, J, t h)`,
`0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval `[e, e + g / 4]` and all others
at least `e + g` (`HasRayGap` with `s = g / 4`), and that `|a| + |b| + |J| + |h| ≤ M`.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). `PreparedWithin x t d n ε` says that there is a vector `y` with `‖y‖ = ‖x‖` and
`‖x - y‖ ≤ ε ‖x‖`, obtained from a product vector by a unitary circuit with gates of diameter at
most `t`, of depth at most `d` with at most `n` gates.

* Let `HasDressedCode W a b J h g M`, `x ∈ W`, `ε > 0` and `r ≥ dressingRadius (g / 4) M ε L`. With
  `t = min L (44 r)` the vector `x` can be prepared with `d t ≤ 17 L` and `n t ^ 2 ≤ 53 L ^ 2`. So
  the depth is of order `L / t`, and the number of gates of order `(L / t) ^ 2`.
* Let `HasUniformCodeBounds W g M`, `L ≥ 2`, `ε ^ 2 < 2`, and let the unit vector `x ∈ W` be
  prepared with the parameters `t`, `d`, `n`, `ε`. Then
  `L ≤ 80 log (|G| ^ 2 / (1 - ε ^ 2 / 2) ^ 2) (2 d t + depthOffset (g / 4) M L)`.

## Main results

* `LGT.AbelianFields.HasDressedCode.preparation_cost`: the upper bounds.
* `LGT.AbelianFields.PreparedWithin.depth_lower`: the lower bound on the depth.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality QuantumDouble.TreeRegisters FourierTree
open QuantumCircuit.UnitaryCircuit

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M ε e : ℝ} {r t d n : ℕ}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)
local notation "𝓘" => EuclideanSpace ℂ (RegionConfig (fun _ : TorusLink L L ↦ G) (controls L))

omit [NeZero L] in
/-- If `r ≥ 1` and `44 r ≤ L`, then `8 (44 r) · passes L r ≤ 25 L`. -/
theorem passes_le (hr : 1 ≤ r) (hL : 44 * r ≤ L) :
    8 * (44 * r) * passes L r ≤ 25 * L := by
  let q := (L - 1) / (22 * r - 1)
  have hq : 21 * r * q ≤ L - 1 := le_trans (Nat.mul_le_mul_right _ (by omega :
    21 * r ≤ 22 * r - 1)) (Nat.mul_div_le ..)
  change 8 * (44 * r) * (q + 1) ≤ _
  linarith only [hq, hL, Nat.sub_le L 1]

omit [NeZero L] in
/-- If `r ≥ 1` and `44 r < L`, then the depth `4 · passes L r + 4` and the number of gates
`encoderGates L r + 1`, multiplied by `44 r` and `(44 r) ^ 2`, are at most `17 L` and `53 L ^ 2`,
respectively. -/
theorem preparation_resources (hr : 1 ≤ r) (hL : 44 * r < L) :
    (4 * passes L r + 4) * (44 * r) ≤ 17 * L ∧
    (encoderGates L r + 1) * (44 * r) ^ 2 ≤ 53 * L ^ 2 := by
  have h1 := passes_le hr hL.le
  have h2 : 4 * (44 * r) * (L / (16 * r)) ≤ 11 * L := by
    linarith only [Nat.mul_div_le L (16 * r)]
  refine ⟨by linarith, ?_⟩
  rw [encoderGates, dressingGates, ite_eq_right (not_le.2 hL)]
  linarith only [Nat.pow_le_pow_left h1 2, Nat.mul_le_mul h1 hL.le, Nat.pow_le_pow_left hL.le 2,
    Nat.pow_le_pow_left h2 2, sq_nonneg L]

/-- Every vector is prepared exactly by one gate on the whole torus, which has diameter at most
`L`. -/
theorem prepared_global (x : 𝓚) (hε : 0 ≤ ε) : PreparedWithin x L 1 1 ε := by
  have hsmall : Small (linkGeometry L) L univ := by
    intro u _ v _
    change cycleDist _ _ + cycleDist _ _ ≤ _
    have := ZMod.natAbs_valMinAbs_le (u.1.1 - v.1.1)
    have := ZMod.natAbs_valMinAbs_le (u.1.2 - v.1.2)
    unfold cycleDist
    omega
  have hw : x.ofLp ∈ LinearMap.range
      (Registers.attach (X := fun _ : TorusLink L L ↦ G) univ (fun _ _ ↦ 1)) := by
    refine ⟨fun y ↦ x (fun i ↦ y ⟨i, mem_univ i⟩), ?_⟩
    funext u
    simp [Registers.attach_apply]
  obtain ⟨c, -, hd, hg, p, hp⟩ := Registers.prepare (hasBlocks _ _) hsmall univ_nonempty hw
  refine ⟨c, hd, hg, p, ?_⟩
  rw [← hp]
  simp [mul_nonneg hε (norm_nonneg x)]

/-- **Upper bounds for the preparation.** Let `HasDressedCode W a b J h g M`, `x ∈ W`, `ε > 0`,
`r ≥ dressingRadius (g / 4) M ε L` and `t = min L (44 r)`. Then `x` is prepared within `ε` by a
unitary circuit with gates of diameter at most `t`, whose depth `d` and number of gates `n` satisfy
`d t ≤ 17 L` and `n t ^ 2 ≤ 53 L ^ 2`. -/
theorem HasDressedCode.preparation_cost (hW : HasDressedCode W a b J h g M)
    {x : 𝓚} (hx : x ∈ W) (hε : 0 < ε) (hr : dressingRadius (g / 4) M ε L ≤ r) :
    ∃ d n, PreparedWithin x (min L (44 * r)) d n ε ∧
      d * min L (44 * r) ≤ 17 * L ∧ n * min L (44 * r) ^ 2 ≤ 53 * L ^ 2 := by
  rcases le_or_gt L (44 * r) with hL | hL
  · rw [min_eq_left hL]
    exact ⟨1, 1, prepared_global x hε.le, by omega, by omega⟩
  · rw [min_eq_right hL.le]
    exact ⟨_, _, hW.prepare hx hε hr, preparation_resources ((dressingRadius_pos ..).trans hr) hL⟩

omit [CommGroup G] in
/-- If a unit vector `x` is prepared within `ε`, the circuit gives a unit vector `y` with
`|⟨y, x⟩| ^ 2 ≥ (max 0 (1 - ε ^ 2 / 2)) ^ 2`. -/
theorem PreparedWithin.overlap {x : 𝓚} (hp : PreparedWithin x t d n ε) (hx : ‖x‖ = 1) :
    ∃ y : 𝓚, ‖y‖ = 1 ∧ max 0 (1 - ε ^ 2 / 2) ^ 2 ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 ∧
      ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L t) (fun _ ↦ G),
        c.depth ≤ d ∧ c.gateCount ≤ n ∧
          ∃ p : TorusLink L L → G → ℂ, y.ofLp = c.op *ᵥ fun u ↦ ∏ i, p i (u i) := by
  obtain ⟨y, hy, he, hc⟩ := hp.state
  rw [hx, mul_one] at he
  rw [norm_sub_rev] at he
  have h := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hy, hx] at h
  refine ⟨y, hy.trans hx, pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) ?_) _, hc⟩
  linarith [Complex.re_le_norm ⟪y, x⟫_ℂ]

omit [CommGroup G] in
/-- **A lower bound for the depth.** Let `HasUniformCodeBounds W g M`, `L ≥ 2` and `ε ^ 2 < 2`. If a
unit vector of `W` is prepared within `ε` by a circuit of depth at most `d` with gates of diameter
at most `t`, then `L ≤ 80 log (|G| ^ 2 / (1 - ε ^ 2 / 2) ^ 2) (2 d t + depthOffset (g / 4) M L)`. -/
theorem PreparedWithin.depth_lower (hW : HasUniformCodeBounds W g M)
    {x : 𝓚} (hp : PreparedWithin x t d n ε) (hx : x ∈ W) (hx' : ‖x‖ = 1)
    (hL : 2 ≤ L) (hε : ε ^ 2 < 2) :
    (L : ℝ) ≤ 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / (1 - ε ^ 2 / 2) ^ 2) *
      (2 * (d : ℝ) * t + depthOffset (g / 4) M L) := by
  obtain ⟨y, hy, he, c, hd, -, p, hp⟩ := hp.overlap hx'
  have h : 0 < 1 - ε ^ 2 / 2 := by linarith
  rw [max_eq_right h.le] at he
  exact hW.circuit_depth hL (fun _ ↦ by rw [blocks_cost]; norm_num)
    (blocks_diameter _ _) ⟨_, ⟨c, hd, rfl⟩, p, hp⟩ hy hx hx' (by positivity) he

end LGT.AbelianFields

end
