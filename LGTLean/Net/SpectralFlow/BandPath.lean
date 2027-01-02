/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Transport

/-!
# Spectral flow into the low-energy band at the end of a path

Let `H t = H 0 + t B` be an affine path of Hermitian matrices. For Hermitian matrices `H t`, a
direction `F`, a filter index `p` and a bandwidth `s`, `IsTransport p s H F U` says that the unitary
`U` is a limit, along uniform subdivisions of `[0, 1]` with mesh tending to zero, of the ordered
products of the exponentials `exp (i δ K_t)`. Here `K_t = generator p s (H t) F` is the filtered
generator of the spectral flow; here `F = B`, and we assume `p ≥ 1`, `s > 0`.

`LGT.IsGappedVacua H v E₀ s (4 s)` says that the orthonormal vectors `v i` span a subspace invariant
under `H`, with energies in `[E₀, E₀ + s]`, while all energies on its orthogonal complement are at
least `E₀ + 4 s`. Suppose that for every `0 < t < 1` the matrix `H t` has such a band for some
family of `|ι|` vectors and some `E₀`, both depending on `t` in an arbitrary way, and that `H 1` has
the band spanned by `v i`. Let `e` be a lower bound for the spectrum of `H 0`. Then the transport
`U` maps the eigenspace of `H 0` at `e` into the span of the `v i`.

No gap is assumed at `t = 0`, and levels inside the band may split and cross. The statement follows
from `ManyBody.SpectralFlow.IsTransport.mapsTo`, which requires a choice of the bands for all `t`.

## Main results

* `ManyBody.SpectralFlow.IsTransport.mapsTo_band`: the statement above.
-/

open Matrix LGT
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty ι]
  {p : ℕ} {s e e' : ℝ} {H : ℝ → Matrix n n ℂ} {B U : Matrix n n ℂ}

/-- **Transport into the band at the end point.** Let `H (t + d) = H t + d • B` be Hermitian
matrices, and let `U` be a transport of the spectral flow along this path with the filter index
`p ≥ 1` and the bandwidth `s > 0`. Let `e` be a lower bound for the spectrum of `H 0`. For every
`0 < t < 1` let `H t` have a band of `|ι| ≥ 1` levels with energies in some interval `[a, a + s]`,
the energies on the orthogonal complement being at least `a + 4 s`, and let the `v i` span such a
band of `H 1`. Then `U` maps the eigenspace of `H 0` at `e` into the span of the `v i`. -/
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
