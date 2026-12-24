/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SplittingOrders

/-!
# Subspaces preserved by the Schrieffer–Wolff transformation

Let `J` be a subspace of the algebra that is closed under commutators and mapped to itself by the
block-diagonal part `𝒟` and the primitive `L` of a splitting (`ManyBody.BlockSplitting`). If all
terms of the perturbation belong to `J`, so do all terms of the generator and of the transformed
perturbation; if `J` is closed, so do their sums. Examples are the commutant of a symmetry, the
algebra of the operators on a region, and the generators of trace-preserving evolutions.

The file states no gauge theory and belongs in QICLean. The statement is not in the sources of
`LGTLean.Net.SchriefferWolff.Splitting`.

## Main results

* `ManyBody.nestedLie_mem` — nested commutators of elements of `J` belong to `J`.
* `ManyBody.BlockSplitting.coeff_mem`, `ManyBody.BlockSplitting.series_mem`.
-/

open Finset

namespace ManyBody

theorem nestedLie_mem {R : Type*} [Ring R] {J : AddSubgroup R}
    (hJ : ∀ X ∈ J, ∀ Y ∈ J, ⁅X, Y⁆ ∈ J) {S X : ℕ → R} (hS : ∀ n, S n ∈ J) (hX : ∀ n, X n ∈ J)
    (k n : ℕ) : nestedLie S X k n ∈ J := by
  induction k generalizing n with
  | zero => exact hX n
  | succ k ih => exact J.sum_mem fun _ _ ↦ hJ _ (hS _) _ (ih _)

namespace BlockSplitting

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {δ : A →ₗ.[ℂ] A} {P : BlockSplitting δ}
  {J : Submodule ℂ A} (hJ : ∀ X ∈ J, ∀ Y ∈ J, ⁅X, Y⁆ ∈ J) (hd : ∀ X ∈ J, P.diag X ∈ J)
  (hp : ∀ X ∈ J, P.prim X ∈ J) {V : ℕ → A} (hV : ∀ n, V n ∈ J)
include hJ hd hp hV

theorem coeff_mem (n : ℕ) : P.coeff V n ∈ J := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hS : ∀ i, (if _h : i < n then P.prim (P.coeff V i) else 0) ∈ J := fun i ↦ by
      split_ifs with h
      exacts [hp _ (ih i h), J.zero_mem]
    have hY : ∀ i, (if _h : i < n then P.coeff V i - P.diag (P.coeff V i) else 0) ∈ J := fun i ↦ by
      split_ifs with h
      exacts [J.sub_mem (ih i h) (hd _ (ih i h)), J.zero_mem]
    rw [coeff]
    exact J.sub_mem
      (J.sum_mem fun k _ ↦ J.smul_mem _ (nestedLie_mem (J := J.toAddSubgroup) hJ hS hV k n))
      (J.sum_mem fun k _ ↦ J.smul_mem _ (nestedLie_mem (J := J.toAddSubgroup) hJ hS hY k n))

/-- The terms `S_n` of the generator belong to `J`. -/
theorem prim_coeff_mem (n : ℕ) : P.prim (P.coeff V n) ∈ J := hp _ (coeff_mem hJ hd hp hV n)

/-- The terms `K_n` of the block-diagonal perturbation belong to `J`. -/
theorem diag_coeff_mem (n : ℕ) : P.diag (P.coeff V n) ∈ J := hd _ (coeff_mem hJ hd hp hV n)

theorem series_mem (hc : IsClosed (J : Set A)) (ε : ℂ) : P.series V ε ∈ J :=
  tsum_mem hc fun n ↦ J.smul_mem _ (coeff_mem hJ hd hp hV n)

theorem generator_mem (hc : IsClosed (J : Set A)) (ε : ℂ) : P.generator V ε ∈ J :=
  hp _ (series_mem hJ hd hp hV hc ε)

theorem effective_mem (hc : IsClosed (J : Set A)) (ε : ℂ) : P.effective V ε ∈ J :=
  hd _ (series_mem hJ hd hp hV hc ε)

end BlockSplitting

end ManyBody
