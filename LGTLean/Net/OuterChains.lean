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

set_option linter.unusedFintypeInType false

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

/-- **The conditional mean depends on the outside only through the chains on `L` that it spans.** -/
theorem mean_outerValues_congr (hL : ∀ e ∈ K, ∀ v ∈ S e, v ∈ L) {F : Finset E → ℝ}
    (hF : ∀ O O', O ∩ K = O' ∩ K → F O = F O') {η η' : Finset E}
    (h : outerChains S K L η = outerChains S K L η') :
    mean S (outerValues K p η) F = mean S (outerValues K p η') F := by
  let r : Finset E → ℝ := fun ζ ↦ (1 / 2) ^ rank S (ζ \ K)
  refine FactorClusters.mean_outerValues_congr (f := rankFactor S) K hF (c := r η / r η')
    (by positivity) fun A hA ↦ ?_
  have h1 := rank_union_add hL hA η
  have h2 := rank_union_add hL hA η'
  rw [h] at h1
  have h3 : rank S (A ∪ η \ K) + rank S (η' \ K) = rank S (A ∪ η' \ K) + rank S (η \ K) := by omega
  change (1 / 2 : ℝ) ^ rank S (A ∪ η \ K) = r η / r η' * (1 / 2) ^ rank S (A ∪ η' \ K)
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← pow_add, ← pow_add, h3, add_comm]

/-- The same for the probability that an element of `K` is open. -/
theorem openProb_outerValues_congr (hL : ∀ e ∈ K, ∀ v ∈ S e, v ∈ L) {i : E} (hi : i ∈ K)
    {η η' : Finset E} (h : outerChains S K L η = outerChains S K L η') :
    openProb S (outerValues K p η) i = openProb S (outerValues K p η') i :=
  mean_outerValues_congr hL (fun _ _ hO ↦ if_congr
    ⟨fun h ↦ (mem_inter.1 (hO ▸ mem_inter.2 ⟨h, hi⟩)).1,
      fun h ↦ (mem_inter.1 (hO.symm ▸ mem_inter.2 ⟨h, hi⟩)).1⟩ rfl rfl) h

end LGT.SpinClusters
