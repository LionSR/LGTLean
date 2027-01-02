/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sums of products over finitely many sites

For finitely many absolutely summable functions `f_e : κ → ℂ`, `e ∈ E`, the product
`x ↦ ∏_e f_e(x_e)` is absolutely summable over the configurations `x : E → κ`, and
`∑_{x : E → κ} ∏_e f_e(x_e) = ∏_e ∑_k f_e(k)`. The set `κ` may be infinite.

## Main results

* `LGT.summable_norm_prod_pi`: absolute summability.
* `LGT.hasSum_prod_pi`: the value of the sum.
-/

open Filter Topology

namespace LGT

variable {E κ : Type*} [Fintype E] {f : E → κ → ℂ}

/-- Every finite set of configurations `E → κ` is contained in `F^E` for all sufficiently large
finite sets `F ⊆ κ`: the map `F ↦ F^E` tends to infinity along the finite sets. -/
theorem tendsto_piFinset [DecidableEq E] : Tendsto
    (fun F : Finset κ ↦ Fintype.piFinset fun _ : E ↦ F) atTop atTop := by
  classical
  refine tendsto_atTop_finset_of_monotone (fun F F' h ↦ Fintype.piFinset_subset _ _ fun _ ↦ h)
    fun x ↦ ⟨Finset.univ.image x, ?_⟩
  exact Fintype.mem_piFinset.2 fun e ↦ Finset.mem_image_of_mem _ (Finset.mem_univ e)

/-- A product of absolutely summable functions of the sites is absolutely summable. -/
theorem summable_norm_prod_pi (hf : ∀ e, Summable fun k ↦ ‖f e k‖) :
    Summable fun x : E → κ ↦ ‖∏ e, f e (x e)‖ := by
  classical
  refine summable_of_sum_le (c := ∏ e, ∑' k, ‖f e k‖) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
  simp only [norm_prod]
  calc ∑ x ∈ F, ∏ e, ‖f e (x e)‖
      ≤ ∑ x ∈ Fintype.piFinset fun e ↦ F.image fun x ↦ x e, ∏ e, ‖f e (x e)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Fintype.mem_piFinset.2 fun e ↦
          Finset.mem_image_of_mem _ hx) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    _ = ∏ e, ∑ k ∈ F.image fun x ↦ x e, ‖f e k‖ := by rw [Finset.prod_univ_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        fun e _ ↦ (hf e).sum_le_tsum _ fun _ _ ↦ norm_nonneg _

/-- **The sum of a product over the sites is the product of the sums**:
`∑_{x : E → κ} ∏ e, f e (x e) = ∏ e, ∑ k, f e k` for absolutely summable functions `f e`. -/
theorem hasSum_prod_pi (hf : ∀ e, Summable fun k ↦ ‖f e k‖) :
    HasSum (fun x : E → κ ↦ ∏ e, f e (x e)) (∏ e, ∑' k, f e k) := by
  classical
  have h1 := (summable_norm_prod_pi hf).of_norm.hasSum
  have h2 : Tendsto (fun F : Finset κ ↦ ∑ x ∈ Fintype.piFinset fun _ : E ↦ F, ∏ e, f e (x e))
      atTop (𝓝 (∏ e, ∑' k, f e k)) := by
    simp only [← Finset.prod_univ_sum]
    exact tendsto_finsetProd _ fun e _ ↦ (hf e).of_norm.hasSum
  rwa [tendsto_nhds_unique h2 (h1.comp tendsto_piFinset)]

end LGT
