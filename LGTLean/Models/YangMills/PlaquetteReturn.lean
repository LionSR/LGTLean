/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteContractions

/-!
# The electric energy of a square traversed twice

*Setting.* A compact gauge group acts through its defining representation `D₀`, by unitary `N × N`
matrices. On the torus `(ℤ/L)^D` the states are the square-summable functions of the labels of the
links, for an eigenbasis `b` of the electric energy `E²` of one link with the eigenvalues `ev` and
the constant function `b o` (`IsLinkBasis`). For an oriented square `i = (p, s)`, a plaquette `p`
with an orientation `s`, `W_i = hb.loopOperator (orientedSteps p s)` is the trace of the link
variables around it, and `twoSquares i r = W_i W_r 1`, where `1` is the state without flux.

Let the group have the Lie algebra of `SU(N)`, and let the colour matrices be normalized by
`tr (T_a T_b) = δ_ab / 2`. For the same square twice, every configuration in the support of
`W_i W_i 1` has the same electric energy on all four links of the square: either the value
`A = (N + 1) (N - 2) / N` of the antisymmetric or the value `A + 2` of the symmetric tensors of rank
two. The total energy `a ∑_e E_e²` is therefore `4 a A` or `4 a (A + 2)`, and is determined by the
value on any one link of the square.

## Main results

* `LGT.YangMills.IsLinkBasis.inner_twoSquares_flipDir`: `‖W_i W_i† 1‖ = ‖W_i W_i 1‖`.
* `LGT.YangMills.IsLinkBasis.energy_twoSquares_repeated`: the electric energy.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable {L D : ℕ}

include hb

/-- The states `W_i W_i† 1` and `W_i W_i 1` have the same norm, since `W_i` is a normal operator. -/
theorem IsLinkBasis.inner_twoSquares_flipDir (i : PlaquetteIndex L D × Bool) :
    ⟪hb.twoSquares i (flipDir i), hb.twoSquares i (flipDir i)⟫_ℂ =
      ⟪hb.twoSquares i i, hb.twoSquares i i⟫_ℂ := by
  let A := hb.loopOperator (orientedSteps i.1 i.2)
  have hc : Commute A (star A) := by
    dsimp only [A]
    rw [hb.star_loopOperator]
    exact hb.commute_loopOperator _ _
  rw [hb.twoSquares_comm, twoSquares, orientedSteps_flipDir, ← hb.star_loopOperator, twoSquares]
  let u := A (ketL2 fun _ ↦ o)
  change ⟪star A u, star A u⟫_ℂ = ⟪A u, A u⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, show A (star A u) = star A (A u) from
      DFunLike.congr_fun hc.eq u, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

variable [Nonempty n] [DecidableEq ι'] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D₀ ↔ X.trace = 0)

include hT hD0

/-- On the support of `W_i W_i 1` the electric energy `a ∑_f E_f²` is `4 a A` if the link `e` of the
square has the energy `A = (N + 1) (N - 2) / N`, and `4 a (A + 2)` otherwise. -/
theorem IsLinkBasis.energy_twoSquares_repeated [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links)
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i i x ≠ 0) (a : ℝ) :
    let A := antisymmetricCasimir (Fintype.card n)
    ∑ f, a * ev (x f) = if ev (x e) = A then a * (4 * A) else a * (4 * (A + 2)) := by
  intro A
  let S := (hypercubicSquares L D i.1).2.links
  have h : ∀ f ∈ S, ev (x f) = if ev (x e) = A then A else A + 2 := by
    intro f hf
    have hc : cut {y | ev (y f) = A} (hb.twoSquares i i) =
        cut {y | ev (y e) = A} (hb.twoSquares i i) := by
      rw [twoSquares, hb.cut_loopOperator_twice hT hD0
        (nodup_orientedSteps i.1 i.2) ((mem_map_fst_orientedSteps i.1 i.2 f).2 hf),
        hb.cut_loopOperator_twice hT hD0 (nodup_orientedSteps i.1 i.2)
          ((mem_map_fst_orientedSteps i.1 i.2 e).2 he)]
    have h1 := congrArg (fun ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ ↦ ψ x) hc
    change cut _ _ x = cut _ _ x at h1
    split_ifs with h2
    · by_contra hn
      rw [cut_apply_of_mem (x := x) (B := {y | ev (y e) = A}) h2,
        cut_apply_of_notMem (x := x) (B := {y | ev (y f) = A}) hn] at h1
      exact hx h1.symm
    have h3 : ev (x f) ≠ A := by
      intro hn
      rw [cut_apply_of_mem (x := x) (B := {y | ev (y f) = A}) hn,
        cut_apply_of_notMem (x := x) (B := {y | ev (y e) = A}) h2] at h1
      exact hx h1
    obtain ⟨l, hl, -, hlm⟩ := hb.exists_square_tail (i := i) hf
    have h4 : f ∉ l.map Prod.fst := fun hn ↦ ((hlm _).1 hn).2 rfl
    rw [twoSquares, hl] at hx
    have h5 := hb.support_parallel_loops hT hD0 h4 h4 hx
    exact h5.resolve_left h3
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun f _ hf ↦ by rw [hb.twoSquares_outside hx hf hf, hb.ev_vacuum, mul_zero]),
    Finset.sum_congr rfl fun f hf ↦ by rw [h f hf], Finset.sum_const,
    show S.card = 4 from card_links_hypercubicSquares _]
  rw [nsmul_eq_mul]
  push_cast
  split_ifs <;> ring

end LGT.YangMills
