/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SplittingOrders

/-!
# Subspaces preserved by the Schrieffer–Wolff transformation

Let `δ` be a derivation of a normed algebra `A`, in the applications the commutator with an
unperturbed Hamiltonian. A splitting of `δ` (`ManyBody.BlockSplitting`) consists of bounded linear
maps `𝒟`, the block-diagonal part, and `L`, with `δ(L X) = X - 𝒟(X)`. For a perturbation `∑ εⁿ V_n`
it defines recursively elements `Z_n` (`P.coeff V n`), their sum `Z(ε)` (`P.series V ε`), the
generator `S(ε) = L Z(ε)` of a transformation that removes the part that is not block-diagonal, and
the transformed perturbation `K(ε) = 𝒟 Z(ε)` (`P.effective V ε`).

Let `J` be a subspace of `A` that is closed under commutators and mapped to itself by `𝒟` and `L`.
If all `V_n` belong to `J`, so do all `Z_n`; if `J` is moreover topologically closed, so do `Z(ε)`,
`S(ε)` and `K(ε)`. Examples are the commutant of a symmetry, the algebra of the operators on a
region, and the generators of trace-preserving evolutions.

The statement is not in the sources of `LGTLean.Net.SchriefferWolff.Splitting`.

## Main results

* `ManyBody.nestedLie_mem`: nested commutators of elements of `J` belong to `J`.
* `ManyBody.BlockSplitting.coeff_mem`, `ManyBody.BlockSplitting.series_mem`,
  `ManyBody.BlockSplitting.generator_mem`, `ManyBody.BlockSplitting.effective_mem`.
-/

open Finset

namespace ManyBody

/-- If an additive subgroup `J` of a ring is closed under commutators and contains all `S n` and
`X n`, it contains the coefficients `nestedLie S X k n` of the `k`-fold commutator
`(ad S(ε))^k X(ε)` of the two power series. -/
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

/-- If `J` is closed under commutators, mapped to itself by `𝒟` and `L`, and contains all `V n`,
then it contains all the coefficients `Z_n`. -/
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

/-- If `J` is in addition topologically closed, it contains the sum `Z(ε) = ∑ εⁿ Z_n`. -/
theorem series_mem (hc : IsClosed (J : Set A)) (ε : ℂ) : P.series V ε ∈ J :=
  tsum_mem hc fun n ↦ J.smul_mem _ (coeff_mem hJ hd hp hV n)

/-- If `J` is in addition topologically closed, it contains the generator `S(ε) = L Z(ε)`. -/
theorem generator_mem (hc : IsClosed (J : Set A)) (ε : ℂ) : P.generator V ε ∈ J :=
  hp _ (series_mem hJ hd hp hV hc ε)

/-- If `J` is in addition topologically closed, it contains the block-diagonal part `K(ε) = 𝒟 Z(ε)`.
-/
theorem effective_mem (hc : IsClosed (J : Set A)) (ε : ℂ) : P.effective V ε ∈ J :=
  hd _ (series_mem hJ hd hp hV hc ε)

end BlockSplitting

end ManyBody
