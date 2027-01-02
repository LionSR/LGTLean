/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundConcavity
import LGTLean.Net.Krylov.ReflectedKernel
import LGTLean.Net.LogConcavity.OmittedWeight

/-!
# Equal legs and a converse concentration estimate

The empty residual triples give irreps (N+t,N) at each leg
in the first species convention. The magnitudes are symmetric
and their quotient by the cubed binomial is log-convex.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm ManyBody.LogConcavity

theorem amplitude_reverse {i : ℕ} (hi : i ≤ n + 1) :
    Q.reverse.amplitude n t (n + 1 - i) = Q.amplitude n t i := by
  unfold amplitude
  congr 1
  apply coefficient_flip (N := n + 1) _ hi
  intro j hj
  simp only [zeroRow, reverse, Row.flip, Nat.add_sub_cancel,
    Nat.sub_sub_self (show j ≤ n by omega), show n - j = 0 ↔ j = n by omega,
    show n - j = n ↔ j = 0 by omega]

/-- The residual triples are zero in both orientations. -/
def equalLegs : LoopChain := ⟨0, 0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

theorem volAt_zero_triple (i : ℕ) : volAt 0 i = (i : ℝ) ^ 3 := by
  simp [volAt, volume, counts, rise]; ring

theorem equalLegs_profile :
    Profile (n + 1) (equalLegs.amplitude n t) where
  pos _ := equalLegs.amplitude_pos n t
  symm _ := equalLegs.amplitude_reverse n t
  lc i hi := (equalLegs.amplitude_log_concave n t (by omega)).le
  grow i hi := by
    have h := ((equalLegs.ratios_regular n t).strict
      (equalLegs.amplitude_fits n t).solves i (by omega)).1
    rw [RatioData.raw_ratio _ _ (by omega), RatioData.raw_ratio _ _ (by omega)] at h
    simpa only [ratioData, show equalLegs.x = 0 by rfl, show equalLegs.y = 0 by rfl,
      volAt_zero_triple] using h.le

theorem equalLegs_omission (S : Finset (Fin (n + 2))) (hs : 4 * S.card ≤ n + 1) :
    Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) / 2 *
        ∑ i : Fin (n + 2), equalLegs.amplitude n t i ≤
      ∑ i ∈ Sᶜ, equalLegs.amplitude n t i := by
  simpa only [Nat.cast_add, Nat.cast_one] using (equalLegs_profile n t).omitted S hs

end LGT.SU3Vertex.LoopChart.LoopChain

end
