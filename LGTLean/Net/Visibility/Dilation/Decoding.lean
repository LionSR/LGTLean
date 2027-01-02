/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Distortion
import LGTLean.Net.Visibility.Dilation.Residual
import LGTLean.Net.Visibility.Dilation.Privacy

/-!
# A decoder on a region hides the encoded state from the other sites

Let `V` be a finite set of sites with product basis `Config X`, let `Y` be a subspace and `K` a
set of sites. Assume `HasDecoder X ι Y K ε`: there are an orthonormal basis `b j`, `j ∈ ι`, of
`Y`, matrices `D i` supported on `K` with `∑ i, (D i)ᴴ D i = 1`, and a unit vector `z` with
`∑ i, ‖D i (∑ j, c j b j) - c i z‖ ^ 2 ≤ ε ^ 2 ∑ j, ‖c j‖ ^ 2` for all coefficients `c`.

For `ε ≥ 0` the conclusion is `Private X Y K (4 ε)`. In words: let `v` and `w` be joint vectors of
the system and an arbitrary finite environment, `‖v‖ = 1`, with components in `Y` and with the same
reduced state on the environment. Then no observable `O` of norm at most one that acts on the system
outside `K` and arbitrarily on the environment has an expectation in `w` exceeding that in `v` by
more than `4 ε`. The constant does not depend on the dimensions of `Y` or of the environment.

Proof: `O` commutes with the decoder, so its expectation in `v` can be computed after decoding.
There it is within `2 ε` of the expectation in the ideal output, which depends only on the reduced
state on the environment and is the same for `v` and `w`.

## Main results

* `ManyBody.Visibility.Dilation.approximate`: the expectation in one joint vector, up to `2 ε`.
* `ManyBody.Visibility.Dilation.Private.of_decoder`: the comparison of two joint vectors.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {T R Z : Type} [Fintype T] [Fintype R] [Fintype Z]
  {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {e : T × R ≃ Z} {v w : EuclideanSpace ℂ Z}

local notation "ℍ" => EuclideanSpace ℂ T
local notation "ℙ" => EuclideanSpace ℂ Z

variable [DecidableEq T] [DecidableEq Z] {ι : Type} [Fintype ι]
  {D : ι → Matrix T T ℂ} {b : ι → EuclideanSpace ℂ T} {z : EuclideanSpace ℂ T}
  {ε : ℝ} {O : Matrix Z Z ℂ}

/-- Let the matrices `D i` decode the orthonormal family `b` with error `ε ≥ 0` and residual
vector `z`, and let `O` have norm at most one and commute blockwise with every `D i`. For a joint
unit vector `v` with components in the span of `b`, the expectation of `O` in `v` differs by at
most `2 ε` from `reference e O v z`, its expectation in the product of the state `z` and the
reduced state of `v` on the environment. -/
theorem approximate (h : Decodes b D z ε) (hε : 0 ≤ ε) (ho : ‖O‖ ≤ 1)
    (hc : ∀ r s i, Commute (D i) (block e O r s))
    (hv : ∀ i, slice e v i ∈ Submodule.span ℂ (Set.range b)) (nv : ‖v‖ = 1) :
    ‖⟪v, toEuclideanLin O v⟫_ℂ - reference e O v z‖ ≤ 2 * ε := by
  choose c he using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hv i)
  have he' : ∀ i, slice e v i = ∑ j, c i j • b j := fun i ↦ (he i).symm
  rw [← actual_test h.complete hc, ← ideal_test h he']
  exact distortion ho (by rw [actual_norm _ h.complete, nv, one_pow])
    (by rw [ideal_norm h he', nv, one_pow]) hε (joint_error h nv he')

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K : Finset V}
  {Y : Submodule ℂ (EuclideanSpace ℂ (Config X))}

/-- **A decoder supported on `K` hides the encoded state from all other sites.** If the subspace
`Y` can be decoded from `K` with error `ε ≥ 0`, then joint vectors of the system and an arbitrary
environment, with components in `Y` and equal reduced states on the environment, have expectations
differing by at most `4 ε` for every observable of norm at most one that acts on the system only
outside `K`. There is no factor for a dimension. -/
theorem Private.of_decoder (h : HasDecoder X ι Y K ε) (hε : 0 ≤ ε) :
    Private X Y K (4 * ε) := by
  obtain ⟨b, D, z, rfl, hD, hd⟩ := h
  intro R Z _ _ _ e v w hp hv O ho S hs hO
  have hc (r s : R) (i : ι) : Commute (D i) (block e O r s) :=
    commute_of_mem_supportedOperators_of_disjoint (hD i) (hO r s) hs.symm
  have hl := (Complex.abs_re_le_norm _).trans (approximate hd hε ho hc hp.left hv)
  have hr := (Complex.abs_re_le_norm _).trans
    (approximate hd hε ho hc hp.right (hp.norm_eq.symm.trans hv))
  have he : reference e O v z = reference e O w z := by simp only [reference, hp.gram]
  rw [he, Complex.sub_re, abs_le] at hl
  rw [Complex.sub_re, abs_le] at hr
  linarith

end ManyBody.Visibility.Dilation

end
