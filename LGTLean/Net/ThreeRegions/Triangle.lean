/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Paths

/-!
# The three-region inequality

The two routes need only agree on the vector being tested. The
third region separates the two sectors. Empty triple intersection
is enough, with no requirement on any pairwise intersection.

These finite-register lemmas belong with site placement and channels in QICLean.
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

/-- Distance at most `ε` from some operator in the region. -/
def Near (X : V → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset V) (A : Matrix (Config X) (Config X) ℂ) (ε : ℝ) : Prop :=
  ∃ C ∈ supportedOperators X S, ‖A - C‖ ≤ ε

theorem Near.exact (h : A ∈ supportedOperators X S) : Near X S A 0 :=
  ⟨A, h, by rw [sub_self, norm_zero]⟩

theorem Near.mono (h : Near X S A ε) (hle : S ⊆ T) : Near X T A ε := by
  obtain ⟨C, hc, hd⟩ := h
  exact ⟨C, supportedOperators_mono hle hc, hd⟩

/-- **Single-patch contraction with errors.** The bounds concern
absolute vector errors at common scale `s`. In particular the result
remains usable after conditioning on other disjoint regions. -/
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
