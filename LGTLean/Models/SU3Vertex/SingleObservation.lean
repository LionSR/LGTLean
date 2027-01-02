/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BandReversal
import LGTLean.Models.SU3Vertex.LoopShooting
import LGTLean.Models.SU3Vertex.TwoBoundaryValues

/-!
# A cyclic endpoint for all positive spectral values

In the signed shorter chain, the coordinate at the end with smaller
residual sum distinguishes the vectors of each eigenspace. The end
depends only on the counts. The very same coordinate works for every
positive level. In particular it is possible to prescribe that
coordinate to be one when computing individual eigenvectors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

variable {r : ℝ} {v : Fin (n + 1) → ℂ}

theorem level_bound (pf : PerronFor (Fin (n + 1))) (hv : v ≠ 0)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) :
    √r ≤ Q.stepScale n t ^ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, (le_abs_self _).trans ?_⟩
  obtain ⟨hu, hz⟩ := split_eigen he
  by_cases h : (fun i ↦ (v i).re) = 0
  · apply Q.product_bound n t pf _ hz
    intro h'
    exact hv (funext fun i ↦ Complex.ext (congrFun h i) (congrFun h' i))
  exact Q.product_bound n t pf h hu

theorem arranged_zero (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged) (hr : 0 < r)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v)
    (hb : v 0 = 0) : v = 0 := by
  by_contra hv
  have hs := Real.sqrt_pos_of_pos hr
  have hu := Q.level_bound n t pf hv he
  have hl : ColumnLimit (Q.mat false n t) (Q.mat true n t) (√r ^ 2) := by
    rw [Real.sq_sqrt hr.le]
    exact complex_column_limit hv he
  have h := (Q.shooting_pair n t pf).complex_endpoint hs hu
    (Q.stops false n t pf hq hs hu hl) (Q.stops true n t pf hq hs hu hl)
    (Q.start_endpoint n t pf hq hl) (u := v)
  rw [Real.sq_sqrt hr.le] at h
  exact hv (h he hb)

theorem forward_zero (pf : PerronFor (Fin (n + 1)))
    (hq : ∑ i, Q.x i ≤ ∑ i, Q.y i) (hr : 0 < r)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v)
    (hb : v 0 = 0) : v = 0 := by
  obtain ⟨R, hx, hy, h₁, h₂, hm⟩ := Q.sorted_version
  refine R.arranged_zero n t pf ⟨hx, hy, by rwa [h₁, h₂]⟩ hr ?_ ?_
  · rw [product, hm, hm]
    exact he
  · exact hb

/-- The sampling end depends only on the two sums of counts. -/
def sampleEnd : Fin (n + 1) := if ∑ i, Q.x i ≤ ∑ i, Q.y i then 0 else Fin.last n

theorem sample_zero (pf : PerronFor (Fin (n + 1))) (hr : 0 < r)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v)
    (hb : v (Q.sampleEnd n) = 0) : v = 0 := by
  unfold sampleEnd at hb
  split_ifs at hb with h
  · exact Q.forward_zero n t pf h hr he hb
  · have hh := Q.reverse.forward_zero n t pf (le_of_not_ge h) hr
      (Q.reverse_eigen n t he) (by rwa [Function.comp_apply, Fin.rev_zero])
    funext i
    simpa using congrFun hh i.rev

def observation : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Q.sampleEnd n)

theorem observation_injective (pf : PerronFor (Fin (n + 1))) (hr : 0 < r) :
    Function.Injective ((Q.observation n).comp (Q.realLevel n t r).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  exact Subtype.ext (Q.sample_zero n t pf hr (Module.End.mem_eigenspace_iff.mp z.property)
    (LinearMap.mem_ker.mp hz))

theorem rank_realLevel_le_one (pf : PerronFor (Fin (n + 1))) (hr : 0 < r) :
    Module.finrank ℂ (Q.realLevel n t r) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (Q.observation_injective n t pf hr)

end LGT.SU3Vertex.LoopChart.LoopChain

end
