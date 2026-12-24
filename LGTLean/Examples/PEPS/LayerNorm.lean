/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The norm of a state with several layers

Emonts, Bañuls, Cirac and Zohar enlarge a variational state `Ψ_1` of a pure gauge theory by layers:
the wave function is the product `Ψ(G) = ∏_i Ψ_i(G)` of the wave functions of the layers, at the
same configuration `G` of the gauge field.

**Corrected (false-source, norm of a layered state):** the source states
`⟨Ψ|Ψ⟩ = ∏_i ⟨Ψ_i|Ψ_i⟩`. The norm is `Σ_G ∏_i |Ψ_i(G)|²`, and the product of the norms is
`∏_i Σ_G |Ψ_i(G)|²`. The factorization holds for each configuration,
`|Ψ(G)|² = ∏_i |Ψ_i(G)|²`. For two or more layers which are gauge-invariant states and not zero, on
a lattice with a link between distinct vertices and for a nontrivial group, the norm of `Ψ` is
strictly smaller than the product of the norms: the printed identity holds for none of the states of
the source. See `docs/paper-gaps/ebcz20_layer_norm.tex`.

Source: arXiv:2008.00882 (`main.tex`), lines 725–730 (Appendix "Formalism with multiple layers").

## Main results

* `LGT.LayerNorm.norm_prod_sq` — the factorization for each configuration.
* `LGT.LayerNorm.sum_prod_lt_prod_sum` — for nonnegative weights `a_i(x)`,
  `Σ_x ∏_i a_i(x) < ∏_i Σ_x a_i(x)` if some family `(x_i)` that is not constant has positive weight.
* `LGT.LayerNorm.norm_layers_lt` — **the norm of a layered gauge-invariant state is strictly smaller
  than the product of the norms of the layers.**
-/

open Finset

namespace LGT

namespace LayerNorm

/-- For each configuration the weight of a layered state is the product of the weights of the
layers. Source, corrected: arXiv:2008.00882, lines 726–730. -/
theorem norm_prod_sq {ι X : Type*} [Fintype ι] (Ψ : ι → X → ℂ) (x : X) :
    ‖∏ i, Ψ i x‖ ^ 2 = ∏ i, ‖Ψ i x‖ ^ 2 := by
  rw [norm_prod, prod_pow]

/-- For nonnegative weights `a_i(x)`, `Σ_x ∏_i a_i(x) < ∏_i Σ_x a_i(x)` if some family `(x_i)` that
is not constant has positive weight `∏_i a_i(x_i)`. -/
theorem sum_prod_lt_prod_sum {ι X : Type*} [Fintype ι] [Fintype X] (a : ι → X → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (y : ι → X) {i j : ι} (hy : y i ≠ y j) (hpos : ∀ k, 0 < a k (y k)) :
    ∑ x, ∏ k, a k x < ∏ k, ∑ x, a k x := by
  classical
  have hinj : Function.Injective fun (x : X) (_ : ι) ↦ x := fun x x' h ↦ congrFun h i
  rw [prod_univ_sum, Fintype.piFinset_univ]
  calc ∑ x, ∏ k, a k x = ∑ z ∈ univ.image fun (x : X) (_ : ι) ↦ x, ∏ k, a k (z k) := by
        rw [sum_image fun x _ x' _ h ↦ hinj h]
    _ < ∑ z : ι → X, ∏ k, a k (z k) := by
        refine sum_lt_sum_of_subset (subset_univ _) (mem_univ y) ?_
          (prod_pos fun k _ ↦ hpos k) fun z _ _ ↦ prod_nonneg fun k _ ↦ ha k _
        simp only [mem_image, mem_univ, true_and, not_exists]
        exact fun x hx ↦ hy ((congrFun hx i).symm.trans (congrFun hx j))

variable {G V E : Type*} [Group G] [Nontrivial G] [Fintype G] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E}

open GroupElement in
/-- **The norm of a layered state is strictly smaller than the product of the norms of its layers**,
for two or more layers that are gauge invariant and not zero, on a lattice with a link `e` between
distinct vertices. Gauge invariance is stated for the wave functions, as in
`LGT.GroupElement.gauge_invariant_iff`. Source, refuted: arXiv:2008.00882, lines 726–730. -/
theorem norm_layers_lt {ι : Type*} [Fintype ι] [Nontrivial ι] (Ψ : ι → (E → G) → ℂ)
    (hΨ : ∀ i (k : V → G) g, Ψ i (gaugeAct (Λ := Λ) k g) = Ψ i g) (h0 : ∀ i, Ψ i ≠ 0) {e : E}
    (he : Λ.src e ≠ Λ.dst e) :
    ∑ g, ‖∏ i, Ψ i g‖ ^ 2 < ∏ i, ∑ g, ‖Ψ i g‖ ^ 2 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨s, hs⟩ := exists_ne (1 : G)
  choose y hy using fun i ↦ Function.ne_iff.mp (h0 i)
  simp only [norm_prod_sq]
  -- a family of configurations with positive weight that differs at `i` and `j`
  obtain ⟨z, hzij, hz⟩ : ∃ z : ι → E → G, z i ≠ z j ∧ ∀ k, Ψ k (z k) ≠ 0 := by
    by_cases h : y i = y j
    · refine ⟨Function.update y j (gaugeAct (Λ := Λ) (Pi.mulSingle (Λ.src e) s) (y j)), ?_, ?_⟩
      · rw [Function.update_of_ne hij, Function.update_self, h]
        intro h'
        have := congrFun h' e
        simp only [gaugeAct, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne he.symm, inv_one,
          mul_one] at this
        exact hs (by simpa using this)
      · intro k
        by_cases hk : k = j
        · subst hk
          rw [Function.update_self, hΨ]
          exact hy k
        · rw [Function.update_of_ne hk]
          exact hy k
    · exact ⟨y, h, hy⟩
  exact sum_prod_lt_prod_sum (fun k g ↦ ‖Ψ k g‖ ^ 2) (fun _ _ ↦ sq_nonneg _) z hzij
    fun k ↦ pow_pos (norm_pos_iff.mpr (hz k)) 2

end LayerNorm

end LGT
