/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.DoubleCircuit
import LGTLean.Examples.GlueballLocal
import LGTLean.Models.YangMills.PlaquetteReturn
import LGTLean.Reduction.ResolventForms
import LGTLean.Reduction.GroundStateSectorOn

/-!
# The resolvent of two loops around the same plaquette of `SU(N)`

On the torus `(ℤ/L)^D` with gauge group `SU(N)`, `N ≥ 2`, let `|i, j⟩ = tr U_i tr U_j |0⟩` be the
state of two oriented plaquette loops (`hb.twoSquares i j`) on the vacuum `|0⟩` of the electric
energy `H₀ = a ∑_e E_e²`, and let `ε₀ = 4 a C_F` be the energy of one loop. Second-order
perturbation theory for one glueball needs the matrix elements `⟨φ, (H₀ - ε₀)⁻¹ ψ⟩`
(`resolventForm`, which omits the states with energy `ε₀`). This file computes them if both loops
go around the same plaquette `i`. Let `ī` be the reversed loop.

* `⟨i, i| (H₀ - ε₀)⁻¹ |i, i⟩ = parallelReturn N / a`. On each link there are the antisymmetric and
  the symmetric tensors of rank two, each of weight one.
* `⟨i, ī| (H₀ - ε₀)⁻¹ |i, ī⟩ = neutralReturn N / a`, with the trivial representation, of energy
  `0 < ε₀`, and the adjoint one.
* For `N = 4`, `⟨ī, ī| (H₀ - ε₀)⁻¹ |i, i⟩ = 2 / (5 a)`: the antisymmetric tensors of rank two are
  self-dual.

## Main results

* `LGT.YangMills.IsLinkBasis.resolventForm_self`,
  `LGT.YangMills.IsLinkBasis.resolventForm_neutral`,
  `LGT.YangMills.IsLinkBasis.resolventForm_reversal`.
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
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c)
  {L D : ℕ} [NeZero L] [Fact (1 < L)]

include hb

private theorem IsLinkBasis.inner_square_twice (hN : 2 ≤ N)
    (i : PlaquetteIndex L D × Bool) (s : Bool) (h4 : s = false → N = 4) :
    let j := if s then i else flipDir i
    let l := orientedSteps i.1 i.2
    ⟪hb.twoSquares j j, hb.twoSquares i i⟫_ℂ = (if s then 2 else 1) ∧
    ⟪hb.twoSquares j j, hb.loopOperator (l ++ l) (ketL2 fun _ ↦ o)⟫_ℂ =
      (if s then 0 else -1) := by
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have h := hb.inner_loop_twice hN (orientedPath i.1 i.2)
    (count_orientedPath i.1 i.2 he) s h4
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Lattice.Path.steps_reverse,
      steps_orientedPath] at h
    simp only [twoSquares, Bool.false_eq_true, ↓reduceIte, orientedSteps_flipDir]
    exact h
  · simp only [↓reduceIte, steps_orientedPath] at h
    exact h

/-- For `N ≥ 2` the states `|i, i⟩` and `|i, ī⟩` have the squared norm `2`. -/
theorem IsLinkBasis.inner_twoSquares_repeated (hN : 2 ≤ N)
    (i : PlaquetteIndex L D × Bool) :
    ⟪hb.twoSquares i i, hb.twoSquares i i⟫_ℂ = 2 ∧
    ⟪hb.twoSquares i (flipDir i), hb.twoSquares i (flipDir i)⟫_ℂ = 2 := by
  rw [hb.inner_twoSquares_flipDir]
  exact and_self_iff.mpr (hb.inner_square_twice hN i true (by simp)).1

variable [DecidableEq ι'] (hT : IsColourBasis T)

include hT

/-- The part of `|i, i⟩` in which a link `e` of the plaquette is in the antisymmetric representation
of rank two has the scalar product `1` with `|i, i⟩`, and for `N = 4` also with `|ī, ī⟩`. -/
theorem IsLinkBasis.inner_cut_twice (hN : 2 ≤ N) (i : PlaquetteIndex L D × Bool)
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links)
    (s : Bool) (h4 : s = false → N = 4) :
    let j := if s then i else flipDir i
    ⟪hb.twoSquares j j, cut {x | ev (x e) = antisymmetricCasimir N} (hb.twoSquares i i)⟫_ℂ =
      1 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨h, h'⟩ := hb.inner_square_twice hN i s h4
  dsimp only
  have hc := hb.cut_loopOperator_twice hT mem_lieAlgebra_specialUnitary
    (nodup_orientedSteps i.1 i.2) ((mem_map_fst_orientedSteps i.1 i.2 e).2 he)
  rw [Fintype.card_fin] at hc
  change cut _ (hb.twoSquares i i) = (2 : ℂ)⁻¹ • (hb.twoSquares i i - _) at hc
  rw [hc, inner_smul_right, inner_sub_right, h, h']
  cases s <;> norm_num

private theorem IsLinkBasis.resolventForm_twice (hN : 2 ≤ N)
    (i : PlaquetteIndex L D × Bool) (a : ℝ) (s : Bool) (h4 : s = false → N = 4) :
    let j := if s then i else flipDir i
    let C := fundamentalCasimir (Fin N)
    let A := antisymmetricCasimir N
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * C))
      (hb.twoSquares j j) (hb.twoSquares i i) =
        (((if s then parallelReturn N else (4 * (A - C))⁻¹) * a⁻¹ : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have hn := (hb.inner_square_twice hN i s h4).1
  let C := fundamentalCasimir (Fin N)
  let A := antisymmetricCasimir N
  dsimp only
  rw [resolventForm_split (r := a * (4 * (A - C))) (s := a * (4 * (A + 2 - C)))
    _ {x | ev (x e) = A} (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_),
    hb.inner_cut_twice hT hN i he s h4, hn]
  · cases s <;> simp only [parallelReturn, C, A, Bool.false_eq_true, ↓reduceIte,
      _root_.mul_inv_rev] <;> push_cast <;> ring
  · have hh := hb.energy_twoSquares_repeated hT mem_lieAlgebra_specialUnitary he hz a
    rw [Fintype.card_fin] at hh
    rw [hh, ite_eq_left (show ev (x e) = A from hx)]
    dsimp only [A, C]
    ring
  · have hh := hb.energy_twoSquares_repeated hT mem_lieAlgebra_specialUnitary he hz a
    rw [Fintype.card_fin] at hh
    rw [hh, ite_eq_right (show ev (x e) ≠ A from hx)]
    dsimp only [A, C]
    ring

/-- For `N ≥ 2`, `⟨i, i| (H₀ - ε₀)⁻¹ |i, i⟩ = parallelReturn N / a`, where a representation of
energy `ε₀` contributes `0`. -/
theorem IsLinkBasis.resolventForm_self (hN : 2 ≤ N)
    (i : PlaquetteIndex L D × Bool) (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (hb.twoSquares i i) (hb.twoSquares i i) = ((parallelReturn N * a⁻¹ : ℝ) : ℂ) :=
  hb.resolventForm_twice hT hN i a true (by simp)

/-- For `N = 4`, `⟨ī, ī| (H₀ - ε₀)⁻¹ |i, i⟩ = 2 / (5 a)`. Only the six-dimensional representation
contributes, with the energy `ε₀ + 5 a / 2`. -/
theorem IsLinkBasis.resolventForm_reversal (h4 : N = 4)
    (i : PlaquetteIndex L D × Bool) (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (hb.twoSquares (flipDir i) (flipDir i)) (hb.twoSquares i i) =
        ((2 / 5 * a⁻¹ : ℝ) : ℂ) := by
  have h := hb.resolventForm_twice hT (by omega) i a false (fun _ ↦ h4)
  norm_num [h4, antisymmetricCasimir, fundamentalCasimir] at h ⊢
  exact h

/-- For `N ≥ 2`, `⟨i, ī| (H₀ - ε₀)⁻¹ |i, ī⟩ = neutralReturn N / a`. The trivial representation
contributes `-1 / ε₀`, and the adjoint one the other term. -/
theorem IsLinkBasis.resolventForm_neutral (hN : 2 ≤ N)
    (i : PlaquetteIndex L D × Bool) (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (hb.twoSquares i (flipDir i)) (hb.twoSquares i (flipDir i)) =
        ((neutralReturn N * a⁻¹ : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have h := hb.twoSquares_neutral hT mem_lieAlgebra_specialUnitary i he
  let C := fundamentalCasimir (Fin N)
  rw [resolventForm_split (r := a * (-(4 * C))) (s := a * (4 * (N - C))) _ {x | x e = o}
    (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), inner_self_cut, h.1,
    LocalCutoff.norm_ketL2_eq_one, (hb.inner_twoSquares_repeated hN i).2]
  · simp only [neutralReturn, C, _root_.mul_inv_rev, _root_.inv_neg]
    push_cast
    ring
  · have hx' := (h.2 x hz).resolve_right (by
      rw [show x e = o from hx, hb.ev_vacuum, Fintype.card_fin]
      exact (Nat.cast_ne_zero.mpr (NeZero.ne N)).symm)
    rw [hx', Finset.sum_eq_zero fun _ _ ↦ by rw [hb.ev_vacuum, mul_zero]]
    dsimp only [C]
    ring
  · rw [hb.energy_twoSquares_neutral hT mem_lieAlgebra_specialUnitary hz
      (fun he' ↦ hx (show x e = o from congrFun he' e)), Fintype.card_fin]
    dsimp only [C]
    ring

end LGT.YangMills
