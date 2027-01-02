/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterTensor
import LGTLean.Net.SpectralFlow.Correlations
import LGTLean.Net.SpectralFlow.Naturality

/-!
# Correlations after inverse transport with extra registers

Add an arbitrary finite system to each site and evolve only the original
system. A correlation bound for the joint state is carried backwards
through spectral flow with precisely the original propagation constants.
Tests at the end of the argument can use the registers as well.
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

theorem HasTerms.pad (h : HasTerms (matrixNet X) g M F) :
    HasTerms (matrixNet Z) g M (padHom e F) :=
  h.map _ fun _ _ hA ↦ padOperator_mem_supportedOperators e hA

/-- Adding the registers does not change the correlation error. The initial
state may be entangled between the system and the registers. -/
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
