/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterLinking
import LGTLean.Net.ShellComparison

/-!
# What the elements in a set see of the open elements outside

Random clusters of sets `S e` as in `LGTLean/Net/SpinClusters.lean`, a set `K` of elements, and a
set `L` that contains `S e` for all `e ∈ K`. For given open elements `η` outside `K` let `U η` be
the space of the vectors in the span of `η \ K` that vanish outside `L`.

* `LGT.SpinClusters.rank_union_add`: the rank of `A ∪ B`, for `A ⊆ K`, is `rk A + rk B` minus the
  dimension of `span A ⊓ U`.
* `LGT.SpinClusters.mean_outerValues_congr`: **the conditional mean, given `η`, of a function of the
  elements in `K` depends on `η` only through `U η`.**

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Linking

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {p : E → ℝ} {K : Finset E} {L : Set V}

variable (S K L) in
/-- The vectors on `L` that are spanned by the open elements outside `K`. -/
def outerChains (η : Finset E) : Submodule (ZMod 2) (V → ZMod 2) :=
  openSpan S (η \ K) ⊓ supportedOn (ZMod 2) L

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem openSpan_le_supportedOn (hL : ∀ e ∈ K, ∀ v ∈ S e, v ∈ L) {A : Finset E} (hA : A ⊆ K) :
    openSpan S A ≤ supportedOn (ZMod 2) L := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, he, rfl⟩ v hv
  exact ite_eq_right fun h ↦ hv (hL e (hA he) v h)

/-- **The rank of the open elements in `K` and outside.** -/
theorem rank_union_add (hL : ∀ e ∈ K, ∀ v ∈ S e, v ∈ L) {A : Finset E} (hA : A ⊆ K)
    (η : Finset E) : rank S (A ∪ η \ K) +
      Module.finrank (ZMod 2) ↥(openSpan S A ⊓ outerChains S K L η) =
        rank S A + rank S (η \ K) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (openSpan S A) (openSpan S (η \ K))
  have h2 : openSpan S A ⊓ outerChains S K L η = openSpan S A ⊓ openSpan S (η \ K) := by
    rw [outerChains, inf_comm (openSpan S (η \ K)), ← inf_assoc,
      inf_eq_left.2 (openSpan_le_supportedOn hL hA)]
  rw [h2, rank, openSpan_union]
  exact h1

/-- The sum over the open elements in `K`. -/
theorem sum_outerValues (G : Finset E → ℝ) (η : Finset E) :
    ∑ O, G O * weight S (outerValues K p η) O = ∑ A ∈ K.powerset,
      G (A ∪ η \ K) * ((∏ e ∈ K, if e ∈ A then p e else 1 - p e) *
        (1 / 2) ^ rank S (A ∪ η \ K)) := by
  have hη : outerValues K p η = outerValues K p (η \ K) := funext fun e ↦ by
    unfold outerValues
    split_ifs with h1 h2 h3 h3
    exacts [rfl, rfl, absurd (mem_sdiff.2 ⟨h2, h1⟩) h3, absurd (mem_sdiff.1 h3).1 h2, rfl]
  have hd : Disjoint (η \ K) K := sdiff_disjoint
  have hinj : Set.InjOn (fun A ↦ A ∪ η \ K) (K.powerset : Set (Finset E)) := fun A hA A' hA' h ↦ by
    have h1 : ∀ A ⊆ K, (A ∪ η \ K) ∩ K = A := fun A hA ↦ by
      rw [union_inter_distrib_right, inter_eq_left.2 hA, disjoint_iff_inter_eq_empty.1 hd,
        union_empty]
    rw [← h1 A (mem_powerset.1 hA), ← h1 A' (mem_powerset.1 hA')]
    exact congrArg (· ∩ K) h
  rw [hη, ← sum_subset (subset_univ (K.powerset.image fun A ↦ A ∪ η \ K)) fun O _ hO ↦ ?_,
    sum_image hinj]
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA := mem_powerset.1 hA
    rw [weight, bernoulli, ← prod_mul_prod_compl K]
    have h1 : ∏ e ∈ Kᶜ, (if e ∈ A ∪ η \ K then outerValues K p (η \ K) e else
        1 - outerValues K p (η \ K) e) = 1 := prod_eq_one fun e he ↦ by
      have he : e ∉ K := mem_compl.1 he
      have heA : e ∉ A := fun h ↦ he (hA h)
      by_cases h2 : e ∈ η <;> simp [outerValues, he, heA, h2]
    have h2 : ∏ e ∈ K, (if e ∈ A ∪ η \ K then outerValues K p (η \ K) e else
        1 - outerValues K p (η \ K) e) = ∏ e ∈ K, if e ∈ A then p e else 1 - p e :=
      prod_congr rfl fun e he ↦ by simp [outerValues, he]
    rw [h1, h2, mul_one]
  · rw [weight_outer_eq_zero K hd fun h ↦ hO (mem_image.2 ⟨O ∩ K,
      mem_powerset.2 inter_subset_right, ?_⟩), mul_zero]
    rw [← h, union_comm]
    exact sdiff_union_inter O K

/-- **The conditional mean depends on the outside only through the chains on `L` that it spans.** -/
theorem mean_outerValues_congr (hL : ∀ e ∈ K, ∀ v ∈ S e, v ∈ L) {F : Finset E → ℝ}
    (hF : ∀ O O', O ∩ K = O' ∩ K → F O = F O') {η η' : Finset E}
    (h : outerChains S K L η = outerChains S K L η') :
    mean S (outerValues K p η) F = mean S (outerValues K p η') F := by
  -- the factor of the elements outside, and what is left
  let ψ : Finset E → ℝ := fun A ↦ (1 / 2) ^ rank S A /
    (1 / 2) ^ Module.finrank (ZMod 2) ↥(openSpan S A ⊓ outerChains S K L η)
  have key : ∀ ζ : Finset E, outerChains S K L ζ = outerChains S K L η → ∀ G : Finset E → ℝ,
      (∀ O O', O ∩ K = O' ∩ K → G O = G O') → ∑ O, G O * weight S (outerValues K p ζ) O =
        (1 / 2) ^ rank S (ζ \ K) * ∑ A ∈ K.powerset,
          G A * ((∏ e ∈ K, if e ∈ A then p e else 1 - p e) * ψ A) := fun ζ hζ G hG ↦ by
    rw [sum_outerValues, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    have hA := mem_powerset.1 hA
    have h1 := rank_union_add hL hA ζ
    rw [hζ] at h1
    have h2 : (1 / 2 : ℝ) ^ rank S (A ∪ ζ \ K) = (1 / 2) ^ rank S (ζ \ K) * ψ A := by
      rw [mul_div_assoc', eq_div_iff (by positivity), ← pow_add, ← pow_add, h1, add_comm]
    have h3 : G (A ∪ ζ \ K) = G A := hG _ _ (by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 sdiff_disjoint, union_empty])
    rw [h2, h3]
    ring
  have h1 : ∀ ζ : Finset E, outerChains S K L ζ = outerChains S K L η →
      mean S (outerValues K p ζ) F = (∑ A ∈ K.powerset,
        F A * ((∏ e ∈ K, if e ∈ A then p e else 1 - p e) * ψ A)) /
          ∑ A ∈ K.powerset, 1 * ((∏ e ∈ K, if e ∈ A then p e else 1 - p e) * ψ A) :=
    fun ζ hζ ↦ by
      have h2 := key ζ hζ (fun _ ↦ 1) fun _ _ _ ↦ rfl
      have h3 : ∑ O, weight S (outerValues K p ζ) O = ∑ O, 1 * weight S (outerValues K p ζ) O := by
        simp only [one_mul]
      rw [mean, h3, h2, key ζ hζ F hF, mul_div_mul_left _ _ (by positivity)]
  rw [h1 η rfl, h1 η' h.symm]

/-- The same for the probability that an element of `K` is open. -/
theorem openProb_outerValues_congr (hL : ∀ e ∈ K, ∀ v ∈ S e, v ∈ L) {i : E} (hi : i ∈ K)
    {η η' : Finset E} (h : outerChains S K L η = outerChains S K L η') :
    openProb S (outerValues K p η) i = openProb S (outerValues K p η') i :=
  mean_outerValues_congr hL (fun _ _ hO ↦ if_congr
    ⟨fun h ↦ (mem_inter.1 (hO ▸ mem_inter.2 ⟨h, hi⟩)).1,
      fun h ↦ (mem_inter.1 (hO.symm ▸ mem_inter.2 ⟨h, hi⟩)).1⟩ rfl rfl) h

end LGT.SpinClusters
