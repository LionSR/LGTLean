/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterTensor
import LGTLean.Net.SpectralFlow.Correlations
import LGTLean.Net.SpectralFlow.Naturality

/-!
# Correlations under inverse spectral flow in the presence of additional registers

Let `V` be a finite set of sites, and let the site `v` carry the basis labels `Z v ≃ X v × Y v`: a
system with the labels `X v` and an additional register with the labels `Y v`. The homomorphism
`padHom e` sends an operator `A` of the system to `A ⊗ 1`, where `e` is the family of the
identifications.

For Hermitian matrices `H t`, a direction `F`, a filter index `p` and a bandwidth `s`,
`IsTransport p s H F U` says that the unitary `U` is a limit, along uniform subdivisions of `[0, 1]`
with mesh tending to zero, of the ordered products of the exponentials `exp (i δ K_t)`. Here
`K_t = generator p s (H t) F` is the filtered generator of the spectral flow. Assume that `H t` for
`0 ≤ t < 1` and `F` are sums of terms of range one and norm at most `M`, one for each site
(`HasTerms`), for the distance of a `Geometry V D m`, in which a ball of radius `r` has at most
`D (1 + r) ^ m` points, and let `p ≥ 1`, `s > 0`, where `H t` and `F` are operators of the system.
`ClustersAt g x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all contractions `A`, `B`
supported in regions at distance more than `d`. Let `z` be a unit vector of the system together with
the registers, with `ClustersAt g z d η` for operators on both. Then for every `r`

    ClustersAt g ((U ⊗ 1)* z) (d + 2 r) (η + 4 C |V| exp (-(κ / (2 p)) r ^ (p / (p + 1)))),

with `C = localizationCost p s D m M` and `κ = rateBase s D m M`, the same constants as without
registers. The vector `z` may be entangled between the system and the registers, whose dimensions do
not enter.

## Main results

* `ManyBody.SpectralFlow.HasTerms.pad`: local terms of the system are local terms of the larger
  system.
* `ManyBody.SpectralFlow.IsTransport.clustersAt_pad`: the statement above.
-/

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y Z : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
  [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  (e : ∀ v, Z v ≃ X v × Y v)

variable {p m d : ℕ} {D M s η : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}

/-- If `F` is a sum of terms of range one and norm at most `M` on the system, then `F ⊗ 1` is one on
the system with registers. -/
theorem HasTerms.pad (h : HasTerms (matrixNet X) g M F) :
    HasTerms (matrixNet Z) g M (padHom e F) :=
  h.map _ fun _ _ hA ↦ padOperator_mem_supportedOperators e hA

/-- **Correlations of a joint state under inverse transport.** Let `U` be a transport of the system
along Hermitian `H t` in the direction `F`, where `F` and the `H t`, `0 ≤ t < 1`, are sums of terms
of range one and norm at most `M`, and let `p ≥ 1`, `s > 0`. If the unit vector `z` of the system
with registers has correlations at most `η` beyond distance `d`, then `(U ⊗ 1)* z` has correlations
at most `η + 4 C |V| exp (-(κ / (2 p)) r ^ (p / (p + 1)))` beyond distance `d + 2 r`, where
`C = localizationCost p s D m M` and `κ = rateBase s D m M`. -/
theorem IsTransport.clustersAt_pad (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) {z : EuclideanSpace ℂ (Config Z)}
    (hz : ‖z‖ = 1) (hc : ClustersAt (X := Z) g z d η) (r : ℕ) :
    ClustersAt (X := Z) g (toEuclideanLin (star (padHom e U)) z) (d + 2 * r)
      (η + 4 * localizationCost p s D m M * Fintype.card V *
        Real.exp (-(rate p s D m M / 2 * (r : ℝ) ^ kernelExponent p))) := by
  apply (hU.map (padHom e) hp hs hH).clustersAt hp hs hD hM _ _ (hF.pad e) hz hc
  · exact fun t ↦ IsSelfAdjoint.map (padHom e) (hH t).isSelfAdjoint
  · exact fun t ht ↦ (hT t ht).pad e

end ManyBody.SpectralFlow

end
