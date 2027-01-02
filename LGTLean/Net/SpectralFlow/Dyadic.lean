/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correlations
import LGTLean.Net.SpectralFlow.OrbitPair

/-!
# Symmetries arranged in a hierarchy of separations

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Let `W` be a subspace and `U i`, `i ∈ ℕ`,
unitaries supported in regions `R i` and mapping `W` into itself. Regions `R i` and `R j` with
`i ≤ j < N` have distance at least `j - i`, as for parallel lines. Let `x` be a unit vector with
`|⟨x, U i x⟩| ≤ 4 / 5` for all `i`.

`ClustersAt g x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all contractions `A`, `B`
supported in regions at distance more than `d`. Let `D n` be a sequence of separations. The width of
the hierarchy is given by `w(0) = 1`, `w(n + 1) = 2 w(n) + D n` (`dyadicWidth D n`): two copies of
level `n` are placed with a gap `D n` between them. If the correlations of `x` beyond distance `D n`
are at most `exp (-2 ^ (n + 1) / 20) / 25` (`dyadicError n`) for every `n < l`, and `w(l) ≤ N`, then

    |⟨x, y⟩| ^ 2 ≤ dim W · (19 / 20) exp (-2 ^ l / 20)    for every unit vector `y ∈ W`.

Level `l` contains `2 ^ l` of the symmetries. High accuracy of the correlation bound is only needed
at the few large separations, which is the advantage over equal spacing. The induction step is
`ManyBody.SpectralFlow.HasOrbitBound.pair`.

## Main definitions

* `ManyBody.SpectralFlow.dyadicWidth`, `ManyBody.SpectralFlow.dyadicError`,
  `ManyBody.SpectralFlow.dyadicLoss`: the width, the allowed correlation error and the final bound.

## Main results

* `ManyBody.SpectralFlow.dyadic_overlap`: the bound on the overlap.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

/-- The number of positions used by the hierarchy of level `n`: `w(0) = 1` and
`w(n + 1) = 2 w(n) + D n`. -/
def dyadicWidth (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * dyadicWidth D n + D n

/-- The correlation error `exp (-2 ^ (n + 1) / 20) / 25` allowed between the two halves of level
`n + 1`. -/
def dyadicError (n : ℕ) : ℝ := (1 / 25) * Real.exp (-((2 : ℝ) ^ (n + 1) / 20))

/-- The bound `(19 / 20) exp (-2 ^ n / 20)` of the squared overlap at level `n`, without the factor
`dim W`. -/
def dyadicLoss (n : ℕ) : ℝ := (19 / 20) * Real.exp (-((2 : ℝ) ^ n / 20))

private theorem loss_zero : 1 + (4 : ℝ) / 5 ≤ 2 * dyadicLoss 0 := by
  unfold dyadicLoss
  norm_num
  linarith [Real.add_one_le_exp (-(1 / 20))]

private theorem loss_succ (n : ℕ) :
    dyadicLoss n * dyadicLoss n + dyadicError n ≤ dyadicLoss (n + 1) := by
  unfold dyadicLoss dyadicError
  rw [mul_mul_mul_comm, ← Real.exp_add, show -((2 : ℝ) ^ n / 20) + -((2 : ℝ) ^ n / 20) =
    -((2 : ℝ) ^ (n + 1) / 20) by rw [pow_succ]; ring]
  linarith [Real.exp_pos (-((2 : ℝ) ^ (n + 1) / 20))]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {x y : EuclideanSpace ℂ (Config X)} {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {m N l : ℕ} {B : ℝ} {g : Geometry V B m} {D : ℕ → ℕ}

private theorem dyadic_orbit (R : ℕ → Finset V) (U : ℕ → Matrix (Config X) (Config X) ℂ)
    (hu : ∀ i, U i ∈ unitary _) (hw : ∀ i, W ≤ W.comap (toEuclideanLin (U i)))
    (hs : ∀ i, U i ∈ supportedOperators X (R i)) (he : ∀ i, ‖expect x (U i)‖ ≤ 4 / 5)
    (hd : ∀ i j : ℕ, i ≤ j → j < N → ∀ u ∈ R i, ∀ v ∈ R j, j - i ≤ g.dist u v)
    (hx : ‖x‖ = 1) (hc : ∀ n < l, ClustersAt g x (D n) (dyadicError n))
    (a : ℕ) (ha : a + dyadicWidth D l ≤ N) :
    ∃ S, HasOrbitBound x W S (dyadicLoss l) ∧
      ∀ u ∈ S, ∃ i : ℕ, a ≤ i ∧ i < a + dyadicWidth D l ∧ u ∈ R i := by
  induction l generalizing a with
  | zero =>
    refine ⟨R a, .of_unitary hx (hu a) (hw a) (hs a)
      ((add_le_add le_rfl (he a)).trans loss_zero), fun u hu ↦ ?_⟩
    exact ⟨a, le_rfl, Nat.lt_succ_self _, hu⟩
  | succ l ih =>
    let b := a + dyadicWidth D l + D l
    have hc' (n : ℕ) (hn : n < l) := hc n (Nat.lt_succ_of_lt hn)
    rw [dyadicWidth] at ha
    obtain ⟨S, hS, hs⟩ := ih hc' a (by omega)
    obtain ⟨T, hT, ht⟩ := ih hc' b (by unfold b; omega)
    have hsep (u) (hu : u ∈ S) (v) (hv : v ∈ T) : D l < g.dist u v := by
      obtain ⟨i, h1, h2, h3⟩ := hs u hu
      obtain ⟨j, h4, h5, h6⟩ := ht v hv
      unfold b at h4 h5
      exact Nat.lt_of_lt_of_le (by omega : D l < j - i) (hd i j (by omega) (by omega) u h3 v h6)
    have hdis : Disjoint S T := disjoint_left.2 fun u hu hv ↦
      (Nat.not_lt_zero _) ((hsep u hu u hv).trans_eq (g.refl _))
    refine ⟨S ∪ T, hS.pair hT hdis (hc l (by omega) S T hsep) (loss_succ l), fun u hu ↦ ?_⟩
    rw [dyadicWidth]
    rcases mem_union.1 hu with h | h
    · obtain ⟨i, h1, h2, h3⟩ := hs u h
      exact ⟨i, h1, by omega, h3⟩
    obtain ⟨j, h1, h2, h3⟩ := ht u h
    unfold b at h1 h2
    exact ⟨j, by omega, by omega, h3⟩

/-- **Overlap bound for a hierarchy of symmetries.** Let the unitaries `U i`, supported in `R i`,
map `W` into itself, with `|⟨x, U i x⟩| ≤ 4 / 5`, and let `R i` and `R j` have distance at least
`j - i` for `i ≤ j < N`. If the correlations of the unit vector `x` beyond distance `D n` are at
most `dyadicError n` for every `n < l`, and `dyadicWidth D l ≤ N`, then
`|⟨x, y⟩| ^ 2 ≤ dim W · dyadicLoss l` for every unit vector `y ∈ W`. -/
theorem dyadic_overlap (R : ℕ → Finset V) (U : ℕ → Matrix (Config X) (Config X) ℂ)
    (hu : ∀ i, U i ∈ unitary _) (hw : ∀ i, W ≤ W.comap (toEuclideanLin (U i)))
    (hs : ∀ i, U i ∈ supportedOperators X (R i)) (he : ∀ i, ‖expect x (U i)‖ ≤ 4 / 5)
    (hd : ∀ i j : ℕ, i ≤ j → j < N → ∀ u ∈ R i, ∀ v ∈ R j, j - i ≤ g.dist u v)
    (hx : ‖x‖ = 1) (hc : ∀ n < l, ClustersAt g x (D n) (dyadicError n))
    (hN : dyadicWidth D l ≤ N) (hy : y ∈ W) (hy' : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * dyadicLoss l := by
  obtain ⟨_, h, -⟩ := dyadic_orbit R U hu hw hs he hd hx hc 0 (by simpa)
  exact h.overlap hy hy'

end ManyBody.SpectralFlow

end
