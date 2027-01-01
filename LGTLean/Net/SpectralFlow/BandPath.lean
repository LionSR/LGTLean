/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Transport

/-!
# Transport to a prescribed band

The gap on the open segment may be given by unrelated choices of bases and energy origins.
The initial point only needs a lower bound, and the final basis is specified independently.
This belongs with filtered transport in QICLean once the interface settles.
-/

open Matrix LGT
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty ι]
  {p : ℕ} {s e e' : ℝ} {H : ℝ → Matrix n n ℂ} {B U : Matrix n n ℂ}

/-- **Endpoint transport without a continuous choice of bases.** In particular, no assumption
is made about the splitting or crossings of levels inside the low-energy band. -/
theorem IsTransport.mapsTo_band (hU : IsTransport p s H B U)
    (hp : 1 ≤ p) (hs : 0 < s) (hH : ∀ t, (H t).IsHermitian)
    (hB : B.IsHermitian) (hpath : ∀ t d : ℝ, H (t + d) = H t + d • B)
    (hmin : ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (H 0) x⟫_ℂ).re)
    (hgap : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ (w : ι → EuclideanSpace ℂ n) (a : ℝ),
      IsGappedVacua (H t) w a s (4 * s))
    {v : ι → EuclideanSpace ℂ n} (hv : IsGappedVacua (H 1) v e' s (4 * s)) :
    groundSpace (H 0) e ≤ (Submodule.span ℂ (Set.range v)).comap (toEuclideanLin U) := by
  classical
  choose! w a ha using hgap
  let E := fun t : ℝ ↦ if t = 0 then e else if t = 1 then e' else a t
  let W := fun t : ℝ ↦ if t = 0 then groundSpace (H 0) e else
    Submodule.span ℂ (Set.range (if t = 1 then v else w t))
  have hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ u : ι → EuclideanSpace ℂ n,
      W t = Submodule.span ℂ (Set.range u) ∧ IsGappedVacua (H t) u (E t) s (4 * s) := by
    rintro t ⟨ht, ht'⟩
    rcases ht'.eq_or_lt with rfl | hlt
    · exact ⟨v, by simp [W], by simpa [E] using hv⟩
    · exact ⟨w t, by simp [W, ht.ne', hlt.ne], by simpa [E, ht.ne', hlt.ne] using ha t ⟨ht, hlt⟩⟩
  simpa [W] using hU.mapsTo hp hs hH hB hpath (E := E) (by simpa [E] using hmin)
    (W := W) (by simp [W, E]) hb

end ManyBody.SpectralFlow

end
