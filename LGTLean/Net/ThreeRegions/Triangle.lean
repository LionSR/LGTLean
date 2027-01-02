/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Paths

/-!
# The three-region inequality

Let `a` be a configuration of a finite system and `Π_K = pin a K` the projection onto the
configurations agreeing with `a` on the region `K`. Let `U₁`, `U₂` be unitaries and `Q` an
orthogonal projection, each within operator-norm distance `ε` of an operator on the region `M`,
`N`, `K` respectively, where no site lies in all three regions: `M ∩ N ∩ K = ∅`. Suppose that
`‖z‖ ≤ s` and, up to errors of norm at most `ε s`,

    Q z = z,    U₂ z = U₁ z,    Q U₁ z = 0.

Then `‖Π_K z‖² ≤ (2/3 + 6ε) s²`. Pairwise intersections of the regions are unrestricted, and the
unitaries have to agree on `z` only.

Proof. Put `y = U₁ z` and let `p`, `q` be the squared norms of `Π_K z` and `Π_K y`, with `ε = 0`
and `s = 1`. The unitary `U₁` does not touch `K \ M`, so `p ≤ ‖Π_(K \ M) y‖²`; the unitary `U₂`
does not touch `K ∩ M` and gives `p ≤ ‖Π_(K ∩ M) y‖²`. By inclusion–exclusion the right sides sum
to at most `q + 1`. The projection `Q` separates `z` from `y`, so `p + q ≤ 1`. Adding gives
`3p ≤ 2`.

## Main definitions

* `ManyBody.ThreeRegions.Near`: an operator is within `ε` of an operator on a given region.

## Main results

* `ManyBody.ThreeRegions.triangle`: the three-region inequality.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

/-- The operator `A` is at operator-norm distance at most `ε` from some operator acting on the
sites of `S` only. -/
def Near (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset V) (A : Matrix (Config X) (Config X) ℂ) (ε : ℝ) : Prop :=
  ∃ C ∈ supportedOperators X S, ‖A - C‖ ≤ ε

/-- An operator on `S` is within `0` of an operator on `S`. -/
theorem Near.exact (h : A ∈ supportedOperators X S) : Near X S A 0 :=
  ⟨A, h, by rw [sub_self, norm_zero]⟩

/-- The region in `Near` may be enlarged. -/
theorem Near.mono (h : Near X S A ε) (hle : S ⊆ T) : Near X T A ε := by
  obtain ⟨C, hc, hd⟩ := h
  exact ⟨C, supportedOperators_mono hle hc, hd⟩

/-- **The three-region inequality.** Let `A`, `A'` be unitaries and `B` an orthogonal projection,
within `ε` of operators on `M`, `N` and `K`, where `(M ∩ N) ∩ K = ∅`. Suppose `‖z‖ ≤ s`,
`‖z - B z‖ ≤ ε s`, `‖A' z - A z‖ ≤ ε s` and `‖B A z‖ ≤ ε s`. Then the projection `Π_K` onto the
configurations agreeing with `a` on `K` satisfies `‖Π_K z‖² ≤ (2/3 + 6ε) s²`. -/
theorem triangle (a : 𝓧) (hd : Disjoint (M ∩ N) K)
    (hu : A ∈ unitary (Matrix 𝓧 𝓧 ℂ)) (hv : A' ∈ unitary (Matrix 𝓧 𝓧 ℂ))
    (hb : IsStarProjection B)
    (hM : Near X M A ε) (hN : Near X N A' ε) (hK : Near X K B ε)
    (hz : ‖z‖ ≤ s) (hf : ‖z - toEuclideanLin B z‖ ≤ ε * s)
    (he : ‖toEuclideanLin A' z - toEuclideanLin A z‖ ≤ ε * s)
    (hk : ‖toEuclideanLin B (toEuclideanLin A z)‖ ≤ ε * s) :
    ‖toEuclideanLin (pin a K) z‖ ^ 2 ≤ (2 / 3 + 6 * ε) * s ^ 2 := by
  obtain ⟨C, hc, hC⟩ := hM
  obtain ⟨D, he', hD⟩ := hN
  obtain ⟨P, hp, hP⟩ := hK
  let y := toEuclideanLin A z
  have hy : ‖y‖ ≤ s := (norm_toEuclideanLin_of_unitary hu z).trans_le hz
  have hm : Disjoint N (K ∩ M) := disjoint_left.2 fun _ hn hm ↦
    disjoint_left.1 hd (mem_inter.2 ⟨(mem_inter.1 hm).2, hn⟩) (mem_inter.1 hm).1
  have h1 := route a hu hc disjoint_sdiff (sdiff_subset (s := K)) hC
    (le_refl (0 : ℝ)) hz hy (by simp [y])
  have h2 := route a hv he' hm inter_subset_left hD ((norm_nonneg _).trans hD) hz hy he
  have h3 := exclusive a hb hp hP hz hy hf hk
  have h4 := pin_two a (K \ M) (K ∩ M) y
  rw [sdiff_union_inter] at h4
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  linarith only [h1, h2, h3, h4, h5]

end ManyBody.ThreeRegions

end
