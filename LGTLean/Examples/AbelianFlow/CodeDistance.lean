/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CutAverage
import LGTLean.Examples.AbelianFlow.Preparation
import LGTLean.Net.SpectralFlow.Distance

/-!
# The number of links that distinguish the states of a band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main result. `HasRayGap w a b J h s` means that
`twoFieldMatrix G L a b J h` has the low-energy band spanned by the `|G| ^ 2` orthonormal vectors
`w i`, and that for `0 < t < 1` the Hamiltonian with the couplings `(t a, b, J, t h)` has some band
of `|G| ^ 2` levels. Each band is contained in an interval `[e, e + s]`, and the energies on its
orthogonal complement are at least `e + 4 s`. Nothing is assumed about a gap at `t = 0`. Assume this
with `s > 0` and `|a| + |b| + |J| + |h| ≤ M`, let `p ≥ 1`, and let `W` be the span of the `w i`.

`ScalarCompression W O ε` means that there is a number `z` with `|⟨x, O y⟩ - z ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖`
for all `x, y ∈ W`. The detection distance `d(ε)` is the smallest number of links that support an
operator `O`, `‖O‖ ≤ 1`, for which `ScalarCompression W O ε` fails. For `0 < ε < 1 / 2` we show

    (ε / A) L < d(ε) ≤ 2 L (2 r - 1),    r = ⌈(max 0 (log (A L / ε)) / c) ^ (1 / α)⌉,

with `A = codePrefactor p s M`, `c = rate p s 8 2 M / 2`, `α = p / (p + 1)`. So for fixed `ε` the
distance is linear in `L` up to a power of `log L`. The lower bound is the estimate `A |R| / L` for
operators on a set `R` of links, and the upper bound comes from an operator on a strip of width
`2 r - 1` which nearly maps a state of `W` to an orthogonal one.

The structure `HasCodeBounds W A c α` collects these facts with the bounds on the preparation of
states of `W`, all with the same constants.

## Main definitions

* `LGT.AbelianFields.HasCodeBounds`: the collection of the estimates.
* `LGT.AbelianFields.codePrefactor`: the constant `A`.

## Main results

* `LGT.AbelianFields.HasRayGap.codeBounds`: the estimates for a band with a gap along the ray.
* `LGT.AbelianFields.HasCodeBounds.distance`: the bounds on the detection distance.
-/

open Finset ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {A c α ε : ℝ}

/-- Estimates for a subspace `W` of the link space with common constants `A`, `c`, `α`: local
operators are nearly scalar on `W`, operators on strips connect orthogonal states of `W`, and states
with short-range correlations have small overlap with `W`. -/
structure HasCodeBounds (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop where
  /-- The prefactor `A` is positive. -/
  prefactor_pos : 0 < A
  /-- The rate `c` is positive. -/
  rate_pos : 0 < c
  /-- The exponent `α` is positive. -/
  exponent_pos : 0 < α
  /-- Operators at clearance `r` from a cross are scalar on `W` up to `A L exp (-c r ^ α) ‖O‖`. -/
  buffered : HasBufferedOrder W A c α
  /-- Operators on a set `R` of links with `4 |R| (2 r - 1) ≤ L` are scalar on `W` up to
  `A (|R| / L) exp (-c r ^ α) ‖O‖`. -/
  sparse : HasSparseOrder W A c α
  /-- On every strip of radius `r` about a column there is a contraction that maps a unit vector of
  `W` to an orthogonal unit vector of `W`, up to the error `A L exp (-c r ^ α)`. -/
  strip : HasStripTransition W A c α
  /-- The overlap bound for short-range correlated states with equally spaced strips. -/
  preparation : HasPreparationBound W A c α
  /-- The overlap bound for short-range correlated states with a hierarchy of separations. -/
  dyadic : HasDyadicPreparation W A c α

/-- The constant `orderPrefactor s M + 40 · localizationCost p s 8 2 M`, which is large enough for
all estimates in `HasCodeBounds`. -/
def codePrefactor (p : ℕ) (s M : ℝ) : ℝ := orderPrefactor s M + 40 * localizationCost p s 8 2 M

/-- **All estimates from a gap along the ray.** Let `G` be nontrivial, `HasRayGap w a b J h s` with
`s > 0`, `|a| + |b| + |J| + |h| ≤ M` and `p ≥ 1`. The span of the `w i` satisfies `HasCodeBounds`
with the prefactor `codePrefactor p s M`, the rate `rate p s 8 2 M / 2` and the exponent
`p / (p + 1)`. -/
theorem HasRayGap.codeBounds [CommGroup G] [Nontrivial G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasCodeBounds (Submodule.span ℂ (Set.range w)) (codePrefactor p s M)
      (rate p s 8 2 M / 2) (kernelExponent p) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hc := rate_pos hp hs 8 2 hM0
  have hα := kernelExponent_pos hp
  have ho := orderPrefactor_pos s M
  have hl : 0 < localizationCost p s 8 2 M := mul_pos (by positivity)
    (weightMass_pos (by norm_num) _ (half_pos hc) hα)
  have hA : 0 < codePrefactor p s M := by unfold codePrefactor; positivity
  obtain ⟨hprep, hdy⟩ := hgap.preparation hp hs hM
  refine ⟨hA, half_pos hc, hα, ?_, ?_, ?_, ?_, ?_⟩
  · intro z r R hR O hO
    refine (hgap.bufferedOrder hp hs hM z r R hR O hO).mono ?_
    have h1 : orderPrefactor s M ≤ codePrefactor p s M := by unfold codePrefactor; linarith
    have h2 := half_le_self hc.le
    gcongr
  · intro R r hR O hO
    refine (hgap.sparseOrder hp hs hM R r hR O hO).mono ?_
    have h1 : 4 * localizationCost p s 8 2 M ≤ codePrefactor p s M := by
      unfold codePrefactor
      linarith
    gcongr
  · intro x r
    obtain ⟨O, hO, hn, v, hv, y, hy, hv1, hy1, horth, he⟩ := hgap.stripTransition hp hs hM x r
    refine ⟨O, hO, hn, v, hv, y, hy, hv1, hy1, horth, he.trans ?_⟩
    have h1 : localizationCost p s 8 2 M ≤ codePrefactor p s M := by unfold codePrefactor; linarith
    gcongr
  · exact hprep.mono (le_add_of_nonneg_left ho.le)
  · exact hdy.mono (by unfold codePrefactor; linarith)

namespace HasCodeBounds

/-- Every operator `O` with `‖O‖ ≤ 1` supported on a set `R` of links is scalar on `W` up to the
error `A |R| / L`. -/
theorem linear (h : HasCodeBounds W A c α) (R : Finset (TorusLink L L))
    (O : LinkMatrix G L) (hO : O ∈ (linkNet G L).region R) (hn : ‖O‖ ≤ 1) :
    ScalarCompression W O (A / L * R.card) := by
  have h1 := h.sparse R 0 (by simp) O hO
  rw [Nat.cast_zero, Real.zero_rpow h.exponent_pos.ne', mul_zero, neg_zero,
    Real.exp_zero, mul_one] at h1
  have := h.prefactor_pos
  exact h1.mono ((mul_le_of_le_one_right (by positivity) hn).trans_eq (by ring))

/-- **Two-sided bound on the detection distance.** Let `HasCodeBounds W A c α` and `0 < ε < 1 / 2`.
The smallest number `d` of links supporting a contraction that is not scalar on `W` up to `ε`
satisfies `(ε / A) L < d ≤ 2 L (2 r - 1)` with `r = requiredBuffer A c α ε L`. -/
theorem distance (h : HasCodeBounds W A c α) (hε : 0 < ε) (hε' : 2 * ε < 1) :
    let d := detectionDistance (fun _ : TorusLink L L ↦ G) W ε
    ε / A * L < d ∧ d ≤ (2 * requiredBuffer A c α ε L - 1) * L * 2 := by
  let r := requiredBuffer A c α ε L
  obtain ⟨O, hO, hn, v, hv, w, hw, hv1, hw1, horth, he⟩ := h.strip 0 r
  have h1 := (requiredBuffer_le_iff h.prefactor_pos h.rate_pos h.exponent_pos hε L r).1 le_rfl
  have h2 : (windingStrip (0 : ZMod L) r).card ∈ failureSizes (fun _ : TorusLink L L ↦ G) W ε :=
    ⟨_, rfl, O, hO, hn, not_scalarCompression_of_transition hv hw hv1 hw1 horth
      (he.trans h1) (by linarith)⟩
  have h3 := detectionDistance_bounds (C := A / L) h.linear h2
  refine ⟨?_, h3.2.trans (card_windingStrip_le ..)⟩
  have hA := h.prefactor_pos
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have h4 := h3.1
  rw [div_mul_eq_mul_div, lt_div_iff₀ hL] at h4
  rw [div_mul_eq_mul_div, div_lt_iff₀ hA, mul_comm _ A]
  exact h4

end HasCodeBounds

end LGT.AbelianFields

end
