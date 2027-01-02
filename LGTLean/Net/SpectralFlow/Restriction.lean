/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CoherentFlow
import LGTLean.Net.SpectralFlow.Localization

/-!
# A local unitary that approximates the spectral flow on a region

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. For Hermitian matrices `H t`, a direction `F`, a
filter index `p` and a bandwidth `s`, `IsTransport p s H F U` says that the unitary `U` is a limit,
along uniform subdivisions of `[0, 1]` with mesh tending to zero, of the ordered products of the
exponentials `exp (i δ K_t)`. Here `K_t = generator p s (H t) F` is the filtered generator of the
spectral flow. Assume that `H t` for `0 ≤ t < 1` and `F` are sums of terms of range one and norm at
most `M`, one for each site (`HasTerms`), and let `p ≥ 1`, `s > 0`. Distances are those of a
`Geometry V D m`: a ball of radius `r` has at most `D (1 + r) ^ m` points.

For every region `K` there is a unitary `W` supported in `K` such that, for every region `S`, every
distance coordinate `ρ` (a 1-Lipschitz function on the sites) vanishing on `S`, and every operator
`O` supported in `S`,

    ‖W O W* - U O U*‖ ≤ 2 J e^{2 J} ‖O‖ ∑ x ∉ K, exp (-(κ / p) (ρ x) ^ (p / (p + 1))),

with `J = generatorStrength s D m M` and `κ = rateBase s D m M`. The unitary `W` does not depend on
`S`, `ρ` and `O`. It is the member with index `K` of the family constructed in
`ManyBody.SpectralFlow.IsTransport.exists_regionalFlow`.

## Main results

* `ManyBody.SpectralFlow.IsTransport.exists_restriction`: the statement above.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}

/-- **One local unitary for all observables.** Let `U` be a transport along Hermitian `H t` in the
direction `F`, where `F` and the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm at most
`M`, and let `p ≥ 1`, `s > 0`. For every region `K` there is a unitary `W` supported in `K` such
that for every distance coordinate `ρ` vanishing on `S` and every `O` supported in `S` the norm of
`W O W* - U O U*` is at most `2 J e^{2 J} ‖O‖` times the sum over `x ∉ K` of
`exp (-(κ / p) (ρ x) ^ (p / (p + 1)))`, with `J = generatorStrength s D m M` and
`κ = rateBase s D m M`. -/
theorem IsTransport.exists_restriction (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (K : Finset V) :
    ∃ W ∈ supportedOperators X K, W ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
      ∀ ρ, g.IsDistance ρ → ∀ S : Finset V, (∀ x ∈ S, ρ x = 0) →
        ∀ O ∈ supportedOperators X S,
          ‖W * O * star W - U * O * star U‖ ≤
            Real.exp (2 * generatorStrength s D m M) * (2 * ‖O‖) *
              (generatorStrength s D m M *
                ∑ x ∈ Kᶜ, weight ρ (rate p s D m M) (kernelExponent p) x) := by
  obtain ⟨W, he, hW⟩ := hU.exists_regionalFlow hp hs hD hM hH hT hF
  refine ⟨W K, hW.mem K, hW.isUnitary K, fun ρ hρ S hS O hO ↦ ?_⟩
  have hw := hρ.isShellWeight (Matrix (Config X) (Config X) ℂ) hp hs hD hM
  have ho := hasTail_of_mem hw.nonneg (fun x hx ↦ by
    simp [weight, hS x hx, Real.zero_rpow (kernelExponent_pos hp).ne']) (mem_matrixNet_region.2 hO)
  simpa only [univ_inter, he] using (hW.transfer hw univ K (by positivity) ho).2.2

end ManyBody.SpectralFlow

end
