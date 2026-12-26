/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerNetwork
import LGTLean.Net.ThermalCluster
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.ProductForm

/-!
# The truncated Gibbs operator is a tensor network

Let `H = ∑_s U_s + ∑_k h_k` on finitely many sites with finite sets of states, where `U_s` acts on
the site `s` and has **any norm**, and `h_k` acts on a nonempty set `T k` of sites. The truncated
Gibbs operator `ρ_l(t)` of `LGTLean/Net/ThermalCluster.lean`, with two terms adjacent if
their sets of sites meet, is a tensor network.

* `ClusterExpansion.truncatedGibbs_eq_sum_gibbsPart` — for all matrices, `ρ_l(t)` is the sum of `E_A
  = ∑_{D ⊆ A} (-1)^{|A \ D|} e^{-t(U + ∑_{k ∈ D} h_k)}` over the sets `A` without large clusters, `U
  = ∑_s U_s`. In QICLean this is known for `U = 0`. * `ManyBody.gibbsPart_biUnion_apply` — for local
  operators `E_A` is a product: one matrix for each cluster of `A`, on the sites of the cluster, and
  `e^{-t U_s}` on every other site. * `ManyBody.truncatedGibbs_eq_polymerMatrix` — so `ρ_l(t)` is a
  sum over sets of disjoint clusters (`ManyBody.polymerMatrix`). *
  `ManyBody.exists_hasOperatorNetwork_truncatedGibbs` — **the bond dimension**. If a term acts on at
  most `q` sites and overlaps with at most `Δ` others, and the bonds connect the sites of every
  term, then the bond dimensions of `ρ_l(t)` are at most `1 + (Δ + 1) l max(1, Δ²)^l D₀^{2 q l}`.
  Here `D₀` bounds the number of the states of a site **that are kept**: the theorem is for the
  matrix elements of `ρ_l(t)` between a part of the states of every site. The number of all states
  does not enter, so this is ready for a cutoff. * `ManyBody.exists_network_gibbs_of_commute` —
  **the Gibbs state on a subspace is near a tensor network** in trace norm, for a projection `P`
  that is a product of operators on connected sets of sites, and sites with at most `D₀` states.
  With `n = O(1 + β)` and `l = O(log(n N / ε))`, `N` the number of the terms, the logarithm of the
  bond dimension is `O(n l log D₀)`, uniformly in the norms of the `U_s`.

The network that carries the clusters on the bonds is the construction of Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1256–1279, there for bounded terms and in the form
of `ManyBody.ProductForm`. The statements of this file belong in QICLean.

Sites with infinitely many states: `LGTLean/Reduction/ThermalNetworkCutoff.lean`.
-/

open Finset Matrix SimpleGraph
open scoped Function Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace ClusterExpansion

section Algebra

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- The sum of the words in `e^{-t(U + ∑_k h_k)}`, as a series in the `h_k`, in which exactly the
terms of `A` occur: `E_A = ∑_{D ⊆ A} (-1)^{|A \ D|} e^{-t(U + ∑_{k ∈ D} h_k)}`. For `U = 0` this is
`ClusterExpansion.clusterOp` of QICLean. -/
def gibbsPart (U : Matrix ι ι ℂ) (h : κ → Matrix ι ι ℂ) (A : Finset κ) (t : ℝ) : Matrix ι ι ℂ :=
  ∑ D ∈ A.powerset, (-1 : ℂ) ^ #(A \ D) • NormedSpace.exp (-(t • (U + ∑ k ∈ D, h k)))

/-- **Inversion**: the exponential of `U + ∑_{k ∈ F} h_k` is the sum of the parts of the subsets
of `F`. -/
theorem sum_gibbsPart (U : Matrix ι ι ℂ) (h : κ → Matrix ι ι ℂ) (F : Finset κ) (t : ℝ) :
    ∑ A ∈ F.powerset, gibbsPart U h A t = NormedSpace.exp (-(t • (U + ∑ k ∈ F, h k))) := by
  set e : Finset κ → Matrix ι ι ℂ := fun D ↦ NormedSpace.exp (-(t • (U + ∑ k ∈ D, h k)))
  have h1 : ∀ D ∈ F.powerset, ∑ A ∈ F.powerset with D ⊆ A, (-1 : ℂ) ^ #(A \ D) =
      if D = F then 1 else 0 := by
    intro D hD
    have hD := mem_powerset.1 hD
    have h2 : ∑ A ∈ F.powerset with D ⊆ A, (-1 : ℂ) ^ #(A \ D) =
        ∑ E ∈ (F \ D).powerset, (-1 : ℂ) ^ #E := by
      refine sum_nbij' (· \ D) (· ∪ D) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · exact fun A hA ↦ mem_powerset.2
          (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hA).1) subset_rfl)
      · exact fun E hE ↦ mem_filter.2 ⟨mem_powerset.2
          (union_subset ((mem_powerset.1 hE).trans sdiff_subset) hD), subset_union_right⟩
      · exact fun A hA ↦ sdiff_union_of_subset (mem_filter.1 hA).2
      · exact fun E hE ↦ union_sdiff_cancel_right
          (disjoint_of_subset_left (mem_powerset.1 hE) sdiff_disjoint)
    have h3 := Finset.sum_powerset_neg_one_pow_card (x := F \ D)
    have h4 : (∑ E ∈ (F \ D).powerset, (-1 : ℂ) ^ #E) = if F \ D = ∅ then 1 else 0 := by
      exact_mod_cast h3
    rw [h2, h4]
    refine if_congr ?_ rfl rfl
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ hD.antisymm h, fun h ↦ h ▸ subset_rfl⟩
  calc ∑ A ∈ F.powerset, gibbsPart U h A t
      = ∑ A ∈ F.powerset, ∑ D ∈ F.powerset, if D ⊆ A then (-1 : ℂ) ^ #(A \ D) • e D else 0 := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [← sum_filter, gibbsPart]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext D
        simp only [mem_filter, mem_powerset]
        exact ⟨fun h ↦ ⟨h.trans (mem_powerset.1 hA), h⟩, fun h ↦ h.2⟩
    _ = ∑ D ∈ F.powerset, (if D = F then (1 : ℂ) else 0) • e D := by
        rw [sum_comm]
        refine sum_congr rfl fun D hD ↦ ?_
        rw [← h1 D hD, sum_smul, sum_filter]
    _ = e F := by
        simp [ite_smul]

variable [Fintype κ]

/-- The cluster part as a sum over the sets that contain `C` and avoid `B`. -/
theorem clusterPart_eq_sum_gibbsPart (U : Matrix ι ι ℂ) (h : κ → Matrix ι ι ℂ) {B C : Finset κ}
    (hBC : Disjoint B C) (t : ℝ) :
    clusterPart (U + ∑ k, h k) h B C t = ∑ A with C ⊆ A ∧ Disjoint A B, gibbsPart U h A t := by
  have h1 : ∀ D ∈ C.powerset, NormedSpace.exp (-(t • (U + ∑ k, h k - ∑ k ∈ B, h k - ∑ k ∈ D, h k)))
      = ∑ A, if Disjoint A D then (if Disjoint A B then gibbsPart U h A t else 0) else 0 := by
    intro D hD
    have hBD : Disjoint B D := disjoint_of_subset_right (mem_powerset.1 hD) hBC
    have h2 : U + ∑ k, h k - ∑ k ∈ B, h k - ∑ k ∈ D, h k = U + ∑ k ∈ (B ∪ D)ᶜ, h k := by
      rw [← sum_compl_add_sum (B ∪ D) h, sum_union hBD]
      abel
    rw [h2, ← sum_gibbsPart, ← sum_filter, ← sum_filter, filter_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [mem_powerset, mem_filter, mem_univ, true_and, subset_compl_iff_disjoint_right,
      disjoint_union_right]
    exact and_comm
  rw [clusterPart, sum_congr rfl fun D hD ↦ by rw [h1 D hD, smul_sum], sum_comm, sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  have h3 : (∑ D ∈ C.powerset, if Disjoint A D then (-1 : ℂ) ^ #D else 0) =
      if C ⊆ A then 1 else 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_disjoint A C
  calc _ = (∑ D ∈ C.powerset, if Disjoint A D then (-1 : ℂ) ^ #D else 0) •
        (if Disjoint A B then gibbsPart U h A t else 0) := by
        rw [sum_smul]
        refine sum_congr rfl fun D _ ↦ ?_
        split_ifs <;> simp
    _ = _ := by
        rw [h3]
        by_cases h4 : C ⊆ A <;> simp [h4]

open Classical in
/-- **The truncated Gibbs operator is the sum of the parts of the sets of terms without large
clusters.** The matrix `U` is arbitrary. -/
theorem truncatedGibbs_eq_sum_gibbsPart (G : SimpleGraph κ) [DecidableRel G.Adj]
    (large : Finset κ → Prop) (U : Matrix ι ι ℂ) (h : κ → Matrix ι ι ℂ) (t : ℝ) :
    truncatedGibbs G large (U + ∑ k, h k) h t =
      ∑ A with NoLargeCluster G large A, gibbsPart U h A t := by
  have h1 : ∀ A : Finset κ, (if NoLargeCluster G large A then (1 : ℂ) else 0) =
      ∑ V ∈ (largeConnected G large).powerset with IsAdmissible G V,
        if V.biUnion id ⊆ A ∧ Disjoint A (V.biUnion (boundary G)) then (-1) ^ #V else 0 := by
    intro A
    exact_mod_cast ite_noLargeCluster_eq_sum G large A
  calc truncatedGibbs G large (U + ∑ k, h k) h t
      = ∑ V ∈ (largeConnected G large).powerset with IsAdmissible G V, ∑ A,
          (if V.biUnion id ⊆ A ∧ Disjoint A (V.biUnion (boundary G)) then (-1 : ℂ) ^ #V else 0) •
            gibbsPart U h A t := by
        refine sum_congr rfl fun V hV ↦ ?_
        rw [clusterPart_eq_sum_gibbsPart U h (mem_filter.1 hV).2 t, smul_sum, sum_filter]
        refine sum_congr rfl fun A _ ↦ ?_
        split_ifs <;> simp
    _ = _ := by
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun A _ ↦ ?_
        rw [← sum_smul, ← h1 A]
        split_ifs <;> simp

end Algebra

/-- A sum over the subsets of a disjoint union, of a product over its parts. -/
theorem sum_powerset_biUnion_prod {κ Λ : Type*} [DecidableEq κ] (c : Λ → Finset κ)
    (g : Λ → Finset κ → ℂ) (𝒮 : Finset Λ) (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint c) :
    ∑ D ∈ (𝒮.biUnion c).powerset, ∏ C ∈ 𝒮, g C (D ∩ c C) =
      ∏ C ∈ 𝒮, ∑ D ∈ (c C).powerset, g C D := by
  classical
  induction 𝒮 using Finset.induction_on with
  | empty => simp
  | insert C 𝒮 hC ih =>
    have h1 : Disjoint (c C) (𝒮.biUnion c) := (disjoint_biUnion_right _ _ _).2 fun C' hC' ↦
      h𝒮 (by simp) (by simp [hC']) fun h ↦ hC (h ▸ hC')
    rw [prod_insert hC, ← ih (h𝒮.subset (by simp)), sum_mul_sum, ← sum_product', biUnion_insert]
    refine sum_nbij' (fun D ↦ (D ∩ c C, D ∩ 𝒮.biUnion c)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · exact fun D _ ↦ mem_product.2 ⟨mem_powerset.2 inter_subset_right,
        mem_powerset.2 inter_subset_right⟩
    · exact fun p hp ↦ mem_powerset.2 (union_subset_union (mem_powerset.1 (mem_product.1 hp).1)
        (mem_powerset.1 (mem_product.1 hp).2))
    · intro D hD
      dsimp only
      rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hD)]
    · intro p hp
      have h2 := mem_powerset.1 (mem_product.1 hp).1
      have h3 := mem_powerset.1 (mem_product.1 hp).2
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [union_inter_distrib_right, inter_eq_left.2 h2,
          disjoint_iff_inter_eq_empty.1 (h1.symm.mono_left h3), union_empty]
      · dsimp only
        rw [union_inter_distrib_right, inter_eq_left.2 h3,
          disjoint_iff_inter_eq_empty.1 (h1.mono_left h2), empty_union]
    · intro D _
      rw [prod_insert hC]
      congr 1
      refine prod_congr rfl fun C' hC' ↦ ?_
      rw [inter_assoc, inter_eq_right.2 (subset_biUnion_of_mem c hC')]

end ClusterExpansion

namespace ManyBody

open _root_.ClusterExpansion

universe u

variable {V κ Λ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ] {X : V → Type u}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- An operator of the site `s` as a matrix of that site. -/
def siteMatrix (A : Matrix (Config X) (Config X) ℂ) (s : V) : Matrix (X s) (X s) ℂ :=
  open Classical in
  Matrix.of fun x y ↦ if h : Nonempty (Config X) then
    A (Function.update h.some s x) (Function.update h.some s y) else 0

theorem apply_eq_siteMatrix {A : Matrix (Config X) (Config X) ℂ} {s : V}
    (hA : A ∈ supportedOperators X {s}) (u v : Config X) :
    A u (fun j ↦ if j ∈ ({s} : Finset V) then v j else u j) = siteMatrix A s (u s) (v s) := by
  classical
  have h : Nonempty (Config X) := ⟨u⟩
  rw [siteMatrix, Matrix.of_apply, dite_eq_left h]
  refine IsSupportedOn.apply_eq hA ?_ ?_ fun j hj ↦ ?_
  · intro j hj
    obtain rfl := mem_singleton.1 hj
    simp
  · intro j hj
    obtain rfl := mem_singleton.1 hj
    simp
  · have hj' : j ≠ s := fun h ↦ hj (mem_singleton.2 h)
    simp [hj']

variable {T : κ → Finset V} {U : V → Matrix (Config X) (Config X) ℂ}
  {h : κ → Matrix (Config X) (Config X) ℂ}

/-- **The exponential of a sum of energies of sites and of terms in separate groups.** The groups
`c C`, `C ∈ 𝒮`, act on pairwise disjoint regions. The matrix element is a product over the groups
and the sites outside. -/
theorem exp_apply_of_pairwiseDisjoint (hT : ∀ k, (T k).Nonempty)
    (hU : ∀ s, U s ∈ supportedOperators X {s}) (hh : ∀ k, h k ∈ supportedOperators X (T k))
    (c : Λ → Finset κ) {𝒮 : Finset Λ}
    (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint fun C ↦ (c C).biUnion T) {D : Finset κ}
    (hD : D ⊆ 𝒮.biUnion c) (t : ℝ) (u v : Config X) :
    NormedSpace.exp (-(t • (∑ s, U s + ∑ k ∈ D, h k))) u v =
      (∏ s ∈ (𝒮.biUnion fun C ↦ (c C).biUnion T)ᶜ,
        siteMatrix (NormedSpace.exp (-(t • U s))) s (u s) (v s)) *
        ∏ C ∈ 𝒮, NormedSpace.exp (-(t • (∑ s ∈ (c C).biUnion T, U s + ∑ k ∈ D ∩ c C, h k))) u
          fun j ↦ if j ∈ (c C).biUnion T then v j else u j := by
  classical
  set R : Λ → Finset V := fun C ↦ (c C).biUnion T with hR
  set f : Λ ⊕ V → Matrix (Config X) (Config X) ℂ := Sum.elim
    (fun C ↦ -(t • (∑ s ∈ R C, U s + ∑ k ∈ D ∩ c C, h k))) fun s ↦ -(t • U s) with hf
  set Y : Λ ⊕ V → Finset V := Sum.elim R fun s ↦ {s} with hY
  set I : Finset (Λ ⊕ V) := 𝒮.disjSum (𝒮.biUnion R)ᶜ with hI
  have hc : (𝒮 : Set Λ).PairwiseDisjoint c := fun C hC C' hC' hne ↦ by
    refine disjoint_left.2 fun k hk hk' ↦ ?_
    obtain ⟨x, hx⟩ := hT k
    exact disjoint_left.1 (h𝒮 hC hC' hne) (mem_biUnion.2 ⟨k, hk, hx⟩)
      (mem_biUnion.2 ⟨k, hk', hx⟩)
  have hsum : -(t • (∑ s, U s + ∑ k ∈ D, h k)) = ∑ i ∈ I, f i := by
    have h1 : ∑ k ∈ D, h k = ∑ C ∈ 𝒮, ∑ k ∈ D ∩ c C, h k := by
      rw [← sum_biUnion fun C hC C' hC' hne ↦ (hc hC hC' hne).mono inter_subset_right
        inter_subset_right, ← inter_biUnion, inter_eq_left.2 hD]
    have h2 : ∑ s, U s = ∑ C ∈ 𝒮, ∑ s ∈ R C, U s + ∑ s ∈ (𝒮.biUnion R)ᶜ, U s := by
      rw [← sum_biUnion h𝒮, sum_add_sum_compl]
    rw [hI, sum_disjSum]
    simp only [hf, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, ← smul_sum, ← neg_add, ← smul_add,
      sum_add_distrib]
    rw [h1, h2]
    congr 2
    abel
  have hmem : ∀ i, f i ∈ supportedOperators X (Y i) := by
    have hsmul : ∀ {E : Finset V} {A : Matrix (Config X) (Config X) ℂ},
        A ∈ supportedOperators X E → -(t • A) ∈ supportedOperators X E := fun hA ↦
      neg_mem (Submodule.smul_of_tower_mem
        (Subalgebra.toSubmodule (supportedOperators X _).toSubalgebra) t hA)
    rintro (C | s)
    · refine hsmul (add_mem (sum_mem fun s hs ↦ ?_) (sum_mem fun k hk ↦ ?_))
      · exact supportedOperators_mono (singleton_subset_iff.2 hs) (hU s)
      · exact supportedOperators_mono (subset_biUnion_of_mem T (mem_inter.1 hk).2) (hh k)
    · exact hsmul (hU s)
  have hdisj : (I : Set (Λ ⊕ V)).PairwiseDisjoint Y := by
    have h1 : ∀ C ∈ 𝒮, ∀ s ∈ (𝒮.biUnion R)ᶜ, Disjoint (R C) {s} := fun C hC s hs ↦
      disjoint_singleton_right.2 fun h ↦ mem_compl.1 hs (mem_biUnion.2 ⟨C, hC, h⟩)
    rintro (C | s) hi (C' | s') hj hne
    · exact h𝒮 (inl_mem_disjSum.1 hi) (inl_mem_disjSum.1 hj) fun h ↦ hne (by rw [h])
    · exact h1 C (inl_mem_disjSum.1 hi) s' (inr_mem_disjSum.1 hj)
    · exact (h1 C' (inl_mem_disjSum.1 hj) s (inr_mem_disjSum.1 hi)).symm
    · exact disjoint_singleton.2 fun h ↦ hne (by rw [h])
  have hcomm : (I : Set (Λ ⊕ V)).Pairwise (Commute on f) := fun i hi j hj hne ↦
    commute_of_mem_supportedOperators_of_disjoint (hmem i) (hmem j) (hdisj hi hj hne)
  have hcover : I.biUnion Y = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ 𝒮.biUnion R
    · obtain ⟨C, hC, hxC⟩ := mem_biUnion.1 hx
      exact mem_biUnion.2 ⟨.inl C, inl_mem_disjSum.2 hC, hxC⟩
    · exact mem_biUnion.2 ⟨.inr x, inr_mem_disjSum.2 (mem_compl.2 hx), mem_singleton_self x⟩
  have key := ClusterExpansion.noncommProd_apply_of_pairwiseDisjoint Y
    (fun i ↦ NormedSpace.exp (f i)) I (fun i _ ↦ exp_mem_supportedOperators (hmem i)) hdisj
    (fun i hi j hj hne ↦ (hcomm hi hj hne).exp) u v
  rw [hsum, Matrix.exp_sum_of_commute _ _ hcomm]
  refine key.trans ?_
  rw [hcover, compl_univ, prod_empty, one_mul, hI, prod_disjSum, mul_comm]
  congr 1
  exact prod_congr rfl fun s _ ↦
    apply_eq_siteMatrix (exp_mem_supportedOperators (hmem (.inr s))) u v

variable (T) in
/-- The matrix of a cluster `C`: the part `∑_{D ⊆ C} (-1)^{|C \ D|} e^{-t(U_C + ∑_{k ∈ D} h_k)}`,
with the energies `U_C` of the sites of `C`, as a function of the states of these sites. -/
def clusterMatrix (U : V → Matrix (Config X) (Config X) ℂ)
    (h : κ → Matrix (Config X) (Config X) ℂ) (t : ℝ) (C : Finset κ) :
    Matrix (Config X) (Config X) ℂ :=
  Matrix.of fun u v ↦ gibbsPart (∑ s ∈ C.biUnion T, U s) h C t u
    fun j ↦ if j ∈ C.biUnion T then v j else u j

/-- **The part of a union of clusters is a product over the clusters** and the sites outside. -/
theorem gibbsPart_biUnion_apply (hT : ∀ k, (T k).Nonempty)
    (hU : ∀ s, U s ∈ supportedOperators X {s}) (hh : ∀ k, h k ∈ supportedOperators X (T k))
    (c : Λ → Finset κ) {𝒮 : Finset Λ}
    (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint fun C ↦ (c C).biUnion T) (t : ℝ) (u v : Config X) :
    gibbsPart (∑ s, U s) h (𝒮.biUnion c) t u v =
      (∏ s ∈ (𝒮.biUnion fun C ↦ (c C).biUnion T)ᶜ,
        siteMatrix (NormedSpace.exp (-(t • U s))) s (u s) (v s)) *
        ∏ C ∈ 𝒮, clusterMatrix T U h t (c C) u v := by
  classical
  have hc : (𝒮 : Set Λ).PairwiseDisjoint c := fun C hC C' hC' hne ↦ by
    refine disjoint_left.2 fun k hk hk' ↦ ?_
    obtain ⟨x, hx⟩ := hT k
    exact disjoint_left.1 (h𝒮 hC hC' hne) (mem_biUnion.2 ⟨k, hk, hx⟩)
      (mem_biUnion.2 ⟨k, hk', hx⟩)
  simp only [clusterMatrix, gibbsPart, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← sum_powerset_biUnion_prod c _ 𝒮 hc, mul_sum]
  refine sum_congr rfl fun D hD ↦ ?_
  have hD := mem_powerset.1 hD
  rw [exp_apply_of_pairwiseDisjoint hT hU hh c h𝒮 hD, prod_mul_distrib, prod_pow_eq_pow_sum]
  have h1 : #(𝒮.biUnion c \ D) = ∑ C ∈ 𝒮, #(c C \ (D ∩ c C)) := by
    rw [← card_biUnion fun C hC C' hC' hne ↦ (hc hC hC' hne).mono sdiff_subset sdiff_subset]
    congr 1
    ext k
    simp only [mem_sdiff, mem_biUnion, mem_inter, not_and]
    constructor
    · rintro ⟨⟨C, hC, hk⟩, hkD⟩
      exact ⟨C, hC, hk, fun h ↦ (hkD h).elim⟩
    · rintro ⟨C, hC, hk, h⟩
      exact ⟨⟨C, hC, hk⟩, fun h' ↦ h h' hk⟩
  rw [h1]
  ring

variable (T) in
/-- The clusters of the expansion: connected sets of terms that are not large. -/
abbrev SmallCluster (large : Finset κ → Prop) :=
  {C : Finset κ // ((overlapGraph T).induce (C : Set κ)).Connected ∧ ¬ large C}

omit [Fintype V] in
theorem clusters_biUnion_smallCluster [Fintype κ] {large : Finset κ → Prop}
    {𝒮 : Finset (SmallCluster T large)}
    (h𝒮 : (𝒮 : Set (SmallCluster T large)).PairwiseDisjoint fun C ↦ C.val.biUnion T)
    {D : Finset κ} : D ∈ clusters (overlapGraph T) (𝒮.biUnion Subtype.val) ↔
      ∃ C ∈ 𝒮, C.val = D := by
  have h1 : ∀ C ∈ 𝒮, IsCluster (overlapGraph T) (𝒮.biUnion Subtype.val) C.val := by
    intro C hC
    refine ⟨subset_biUnion_of_mem _ hC, C.property.1, disjoint_left.2 fun j hjA hjB ↦ ?_⟩
    obtain ⟨C', hC', hjC'⟩ := mem_biUnion.1 hjA
    obtain ⟨hjC, x, hx⟩ := (mem_boundary_overlapGraph T).1 hjB
    by_cases hCC' : C' = C
    · exact hjC (hCC' ▸ hjC')
    exact disjoint_left.1 (h𝒮 hC' hC hCC') (mem_biUnion.2 ⟨j, hjC', (mem_inter.1 hx).1⟩)
      (mem_inter.1 hx).2
  rw [mem_clusters]
  constructor
  · intro hD
    obtain ⟨⟨k, hk⟩⟩ := hD.2.1.nonempty
    obtain ⟨C, hC, hkC⟩ := mem_biUnion.1 (hD.1 hk)
    exact ⟨C, hC, (eq_of_isCluster_of_inter_nonempty _ hD (h1 C hC)
      ⟨k, mem_inter.2 ⟨hk, hkC⟩⟩).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact h1 C hC

/-- **The truncated Gibbs operator as a sum over sets of disjoint clusters**, for
`H = ∑_s U_s + ∑_k h_k` with energies `U_s` of the sites and terms `h_k` that act on nonempty sets
`T k` of sites. -/
theorem truncatedGibbs_eq_polymerMatrix [Fintype κ] (hT : ∀ k, (T k).Nonempty)
    (hU : ∀ s, U s ∈ supportedOperators X {s}) (hh : ∀ k, h k ∈ supportedOperators X (T k))
    (large : Finset κ → Prop) [Fintype (SmallCluster T large)] (t : ℝ) :
    truncatedGibbs (overlapGraph T) large (∑ s, U s + ∑ k, h k) h t =
      polymerMatrix (fun C : SmallCluster T large ↦ C.val.biUnion T)
        (fun s ↦ siteMatrix (NormedSpace.exp (-(t • U s))) s)
        fun C ↦ clusterMatrix T U h t C.val := by
  classical
  ext u v
  rw [truncatedGibbs_eq_sum_gibbsPart, Matrix.sum_apply, polymerMatrix, Matrix.of_apply]
  symm
  refine sum_nbij' (fun 𝒮 ↦ 𝒮.biUnion Subtype.val)
    (fun A ↦ univ.filter fun C : SmallCluster T large ↦ C.val ∈ clusters (overlapGraph T) A)
    ?_ ?_ ?_ ?_ ?_
  · intro 𝒮 h𝒮
    refine mem_filter.2 ⟨mem_univ _, fun D hD ↦ ?_⟩
    obtain ⟨C, -, rfl⟩ := (clusters_biUnion_smallCluster (mem_filter.1 h𝒮).2).1
      ((mem_clusters _).2 hD)
    exact C.property.2
  · intro A _
    refine mem_filter.2 ⟨mem_univ _, fun C hC C' hC' hne ↦ ?_⟩
    exact ClusterExpansion.pairwiseDisjoint_clusters A (mem_filter.1 hC).2 (mem_filter.1 hC').2
      fun h ↦ hne (Subtype.ext h)
  · intro 𝒮 h𝒮
    ext C
    rw [mem_filter, clusters_biUnion_smallCluster (mem_filter.1 h𝒮).2]
    refine ⟨?_, fun h ↦ ⟨mem_univ _, C, h, rfl⟩⟩
    rintro ⟨-, C', hC', h⟩
    rwa [← Subtype.ext h]
  · intro A hA
    conv_rhs => rw [← biUnion_clusters (overlapGraph T) A]
    ext k
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, id]
    constructor
    · rintro ⟨C, hC, hk⟩
      exact ⟨C.val, hC, hk⟩
    · rintro ⟨C, hC, hk⟩
      have h1 := (mem_clusters _).1 hC
      exact ⟨⟨C, h1.2.1, (mem_filter.1 hA).2 C h1⟩, hC, hk⟩
  · intro 𝒮 h𝒮
    have h1 := gibbsPart_biUnion_apply hT hU hh Subtype.val (mem_filter.1 h𝒮).2 t u v
    exact h1.symm

theorem gibbsPart_mem_supportedOperators (hU : ∀ s, U s ∈ supportedOperators X {s})
    (hh : ∀ k, h k ∈ supportedOperators X (T k)) (C : Finset κ) (t : ℝ) :
    gibbsPart (∑ s ∈ C.biUnion T, U s) h C t ∈ supportedOperators X (C.biUnion T) := by
  refine sum_mem fun D hD ↦ SMulMemClass.smul_mem _ (exp_mem_supportedOperators ?_)
  refine neg_mem (Submodule.smul_of_tower_mem
    (Subalgebra.toSubmodule (supportedOperators X _).toSubalgebra) t (add_mem
      (sum_mem fun s hs ↦ ?_) (sum_mem fun k hk ↦ ?_)))
  · exact supportedOperators_mono (singleton_subset_iff.2 hs) (hU s)
  · exact supportedOperators_mono (subset_biUnion_of_mem T (mem_powerset.1 hD hk)) (hh k)

/-- The matrix of a cluster depends only on the states of its sites. -/
theorem clusterMatrix_congr (hU : ∀ s, U s ∈ supportedOperators X {s})
    (hh : ∀ k, h k ∈ supportedOperators X (T k)) (C : Finset κ) (t : ℝ) {u u' v v' : Config X}
    (hu : ∀ s ∈ C.biUnion T, u s = u' s) (hv : ∀ s ∈ C.biUnion T, v s = v' s) :
    clusterMatrix T U h t C u v = clusterMatrix T U h t C u' v' := by
  refine IsSupportedOn.apply_eq (gibbsPart_mem_supportedOperators hU hh C t) hu
    (fun j hj ↦ ?_) fun j hj ↦ ?_
  · rw [ite_eq_left hj, ite_eq_left hj, hv j hj]
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact iff_of_true rfl rfl

omit [Fintype V] [DecidableEq κ] in
/-- A connected set of terms acts on a set of sites that is connected by the bonds, if this holds
for the terms. -/
theorem isBondConnected_biUnion [Finite κ] {B : Type*} {inc : V → B → Prop}
    (hT : ∀ k, IsBondConnected inc (T k)) {C : Finset κ}
    (hC : ((overlapGraph T).induce (C : Set κ)).Connected) :
    IsBondConnected inc (C.biUnion T) := by
  classical
  have := Fintype.ofFinite κ
  intro W hW hne hproper
  by_cases h : ∃ k ∈ C, (T k ∩ W).Nonempty ∧ ¬ T k ⊆ W
  · obtain ⟨k, hk, h1, h2⟩ := h
    obtain ⟨b, hb, ⟨s, hs, hsb⟩, s', hs', hs'', hsb'⟩ := hT k (T k ∩ W) inter_subset_left h1
      fun h ↦ h2 (inter_eq_left.1 h)
    exact ⟨b, fun s hs ↦ mem_biUnion.2 ⟨k, hk, hb s hs⟩, ⟨s, (mem_inter.1 hs).2, hsb⟩, s',
      mem_biUnion.2 ⟨k, hk, hs'⟩, fun h ↦ hs'' (mem_inter.2 ⟨hs', h⟩), hsb'⟩
  push Not at h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk, hxk⟩ := mem_biUnion.1 (hW hx)
  refine absurd ?_ hproper
  refine hW.antisymm (biUnion_subset.2 fun j hj ↦ ?_)
  have h1 : C ⊆ {k ∈ C | T k ⊆ W} := by
    refine subset_of_connected_of_disjoint_boundary (overlapGraph T) hC
      ⟨k, mem_inter.2 ⟨hk, mem_filter.2 ⟨hk, h k hk ⟨x, mem_inter.2 ⟨hxk, hx⟩⟩⟩⟩⟩ ?_
    refine disjoint_left.2 fun i hi hiB ↦ ?_
    obtain ⟨hi1, y, hy⟩ := (mem_boundary_overlapGraph T).1 hiB
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    obtain ⟨m, hm, hym⟩ := mem_biUnion.1 hy2
    exact hi1 (mem_filter.2 ⟨hi, h i hi ⟨y, mem_inter.2 ⟨hy1, (mem_filter.1 hm).2 hym⟩⟩⟩)
  exact (mem_filter.1 (h1 hj)).2

/-- **The truncated Gibbs operator between restricted states of the sites is a tensor network.**
The states of the site `s` are restricted to the image of `f s : X' s → X s`. The bond dimension at
`b` is one plus the sum over the small clusters around `b` of the numbers of the pairs of states of
their sites. It depends on the *restricted* numbers `|X' s|` only. -/
theorem hasOperatorNetwork_truncatedGibbs [Fintype κ] {B : Type*} [Fintype B] [DecidableEq B]
    {inc : V → B → Prop} (hinc : ∀ b, ∃ s, inc s b) (hT : ∀ k, (T k).Nonempty)
    (hTc : ∀ k, IsBondConnected inc (T k))
    (hU : ∀ s, U s ∈ supportedOperators X {s}) (hh : ∀ k, h k ∈ supportedOperators X (T k))
    (large : Finset κ → Prop) (t : ℝ) {X' : V → Type*} [∀ v, Fintype (X' v)]
    (f : ∀ s, X' s → X s) :
    open Classical in
    HasOperatorNetwork inc (fun b ↦ 1 + ∑ C : SmallCluster T large with
        ∀ s, inc s b → s ∈ C.val.biUnion T,
          ∏ s ∈ C.val.biUnion T, Fintype.card (X' s) * Fintype.card (X' s))
      ((truncatedGibbs (overlapGraph T) large (∑ s, U s + ∑ k, h k) h t).submatrix
        (fun (u : ∀ s, X' s) s ↦ f s (u s)) fun u s ↦ f s (u s)) := by
  classical
  rw [truncatedGibbs_eq_polymerMatrix hT hU hh large t]
  refine hasOperatorNetwork_polymerMatrix hinc
    (R := fun C : SmallCluster T large ↦ C.val.biUnion T) (fun C ↦ ?_)
    (fun C ↦ isBondConnected_biUnion hTc C.property.1)
    (fun s ↦ (siteMatrix (NormedSpace.exp (-(t • U s))) s).submatrix (f s) (f s))
    (w := fun C ↦ (clusterMatrix T U h t C.val).submatrix (fun u s ↦ f s (u s))
      fun u s ↦ f s (u s)) fun C u u' v v' hu hv ↦ ?_
  · obtain ⟨⟨k, hk⟩⟩ := C.property.1.nonempty
    obtain ⟨x, hx⟩ := hT k
    exact ⟨x, mem_biUnion.2 ⟨k, hk, hx⟩⟩
  · exact clusterMatrix_congr hU hh C.val t (fun s hs ↦ congrArg (f s) (hu s hs))
      fun s hs ↦ congrArg (f s) (hv s hs)

omit [Fintype V] in
/-- **The number of the small clusters around a site.** -/
theorem card_smallCluster_le [Fintype κ] {Δ : ℕ} (hΔ : ∀ k, (overlapGraph T).degree k ≤ Δ)
    (l : ℕ) (s : V) : #{C : SmallCluster T (l < #·) | s ∈ C.val.biUnion T} ≤
      (Δ + 1) * (l * max 1 (Δ ^ 2) ^ l) := by
  classical
  have h1 : #{k | s ∈ T k} ≤ Δ + 1 := by
    rcases (filter (fun k ↦ s ∈ T k) univ).eq_empty_or_nonempty with h | ⟨k, hk⟩
    · rw [h]
      simp
    · refine (card_le_card (t := insert k ((overlapGraph T).neighborFinset k)) fun j hj ↦ ?_).trans
        ((card_insert_le _ _).trans (Nat.add_le_add_right (hΔ k) 1))
      by_cases hjk : j = k
      · exact mem_insert.2 (.inl hjk)
      · refine mem_insert.2 (.inr ((mem_neighborFinset _ _ _).2 ⟨fun h ↦ hjk h.symm, s, ?_⟩))
        exact mem_inter.2 ⟨(mem_filter.1 hk).2, (mem_filter.1 hj).2⟩
  have h2 : ∀ k : κ, ∀ m ∈ Icc 1 l, #{C : Finset κ | k ∈ C ∧ #C = m ∧
      ((overlapGraph T).induce (C : Set κ)).Connected} ≤ max 1 (Δ ^ 2) ^ l := by
    intro k m hm
    refine (card_connected_induce_mem_le _ hΔ k m).trans ?_
    rw [pow_mul]
    exact (pow_le_pow_left' (le_max_right 1 (Δ ^ 2)) (m - 1)).trans
      (pow_le_pow_right' (le_max_left 1 (Δ ^ 2)) ((Nat.sub_le m 1).trans (mem_Icc.1 hm).2))
  calc #{C : SmallCluster T (l < #·) | s ∈ C.val.biUnion T}
      ≤ #((univ.filter fun k ↦ s ∈ T k).biUnion fun k ↦ (Icc 1 l).biUnion fun m ↦
          univ.filter fun C : Finset κ ↦ k ∈ C ∧ #C = m ∧
            ((overlapGraph T).induce (C : Set κ)).Connected) := by
        refine card_le_card_of_injOn Subtype.val (fun C hC ↦ ?_) Subtype.val_injective.injOn
        obtain ⟨k, hk, hks⟩ := mem_biUnion.1 (mem_filter.1 (mem_coe.1 hC)).2
        refine mem_coe.2 (mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hks⟩, mem_biUnion.2
          ⟨#C.val, mem_Icc.2 ⟨card_pos.2 ⟨k, hk⟩, not_lt.1 C.property.2⟩,
            mem_filter.2 ⟨mem_univ _, hk, rfl, C.property.1⟩⟩⟩)
    _ ≤ #{k | s ∈ T k} * (l * max 1 (Δ ^ 2) ^ l) :=
        card_biUnion_le_card_mul _ _ _ fun k _ ↦ by
          simpa using card_biUnion_le_card_mul (Icc 1 l) _ _ (h2 k)
    _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- **The bond dimension.** Let every term act on at most `q` sites and overlap with at most `Δ`
others, and let at most `D₀ ≥ 1` states of every site be kept. Then the restriction of the truncated
Gibbs operator for clusters of at most `l` terms is a tensor network whose bond dimensions are at
most `1 + (Δ + 1) l max(1, Δ²)^l D₀^{2 q l}`. The number of the sites does not enter. -/
theorem exists_hasOperatorNetwork_truncatedGibbs [Fintype κ] {B : Type*} [Fintype B]
    [DecidableEq B] {inc : V → B → Prop} (hinc : ∀ b, ∃ s, inc s b) (hT : ∀ k, (T k).Nonempty)
    (hTc : ∀ k, IsBondConnected inc (T k))
    (hU : ∀ s, U s ∈ supportedOperators X {s}) (hh : ∀ k, h k ∈ supportedOperators X (T k))
    {Δ q D₀ : ℕ} (hΔ : ∀ k, (overlapGraph T).degree k ≤ Δ) (hq : ∀ k, #(T k) ≤ q) (hD₀ : 1 ≤ D₀)
    (l : ℕ) (t : ℝ) {X' : V → Type*} [∀ v, Fintype (X' v)] (hX' : ∀ v, Fintype.card (X' v) ≤ D₀)
    (f : ∀ s, X' s → X s) :
    ∃ d : B → ℕ, (∀ b, d b ≤ 1 + (Δ + 1) * (l * max 1 (Δ ^ 2) ^ l) * D₀ ^ (2 * (q * l))) ∧
      HasOperatorNetwork inc d
        ((truncatedGibbs (overlapGraph T) (l < #·) (∑ s, U s + ∑ k, h k) h t).submatrix
          (fun (u : ∀ s, X' s) s ↦ f s (u s)) fun u s ↦ f s (u s)) := by
  classical
  refine ⟨_, fun b ↦ ?_, hasOperatorNetwork_truncatedGibbs hinc hT hTc hU hh (l < #·) t f⟩
  obtain ⟨s, hs⟩ := hinc b
  refine Nat.add_le_add_left ?_ 1
  refine (sum_le_card_nsmul _ _ (D₀ ^ (2 * (q * l))) fun C _ ↦ ?_).trans ?_
  · have h1 : #(C.val.biUnion T) ≤ q * l :=
      (card_biUnion_le_card_mul _ _ _ fun k _ ↦ hq k).trans
        ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left q (not_lt.1 C.property.2)))
    calc ∏ s ∈ C.val.biUnion T, Fintype.card (X' s) * Fintype.card (X' s)
        ≤ ∏ _s ∈ C.val.biUnion T, D₀ ^ 2 := prod_le_prod fun s _ ↦ by
          rw [sq]
          exact Nat.mul_le_mul (hX' s) (hX' s)
      _ = D₀ ^ (2 * #(C.val.biUnion T)) := by rw [prod_const, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hD₀ (Nat.mul_le_mul_left 2 h1)
  · rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun C hC ↦ ?_)
      (card_smallCluster_le hΔ l s))
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hC).2 s hs⟩

/-! ### The Gibbs state on a subspace -/

/-- An operator on a connected set `R` of at most `q` sites with at most `D₀` states is a tensor
network whose bond dimension is one at the bonds that leave `R`. -/
theorem exists_hasOperatorNetwork_of_mem_supportedOperators {B : Type*} [Fintype B] [DecidableEq B]
    {inc : V → B → Prop} (hinc : ∀ b, ∃ s, inc s b) {R : Finset V} (hR : R.Nonempty)
    (hconn : IsBondConnected inc R) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X R) {q D₀ : ℕ} (hq : #R ≤ q) (hD₀ : 1 ≤ D₀)
    (hX : ∀ v, Fintype.card (X v) ≤ D₀) :
    open Classical in
    ∃ d : B → ℕ, (∀ b, d b ≤ if ∀ s, inc s b → s ∈ R then 1 + D₀ ^ (2 * q) else 1) ∧
      HasOperatorNetwork inc d O := by
  classical
  refine ⟨_, fun b ↦ ?_, hasOperatorNetwork_of_local hinc hR hconn
    (fun u v s hs hne ↦ apply_eq_zero_of_mem_supportedOperators hO (mem_coe.not.2 hs) hne)
    fun u u' v v' hu hv huv huv' ↦ IsSupportedOn.apply_eq hO hu hv fun s hs ↦
      iff_of_true (huv s hs) (huv' s hs)⟩
  split_ifs with hb
  · refine Nat.add_le_add_left ?_ 1
    calc ∏ s ∈ R, Fintype.card (X s) * Fintype.card (X s) ≤ ∏ _s ∈ R, D₀ ^ 2 :=
          prod_le_prod fun s _ ↦ by
            rw [sq]
            exact Nat.mul_le_mul (hX s) (hX s)
      _ = D₀ ^ (2 * #R) := by rw [prod_const, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hD₀ (Nat.mul_le_mul_left 2 hq)
  · exact le_rfl

/-- **A product of operators on connected sets of sites.** If at most `r` of the sets contain all
ends of a bond, its dimension is at most `(1 + D₀^{2q})^r`. -/
theorem exists_hasOperatorNetwork_list_prod {B : Type*} [Fintype B] [DecidableEq B]
    {inc : V → B → Prop} (hinc : ∀ b, ∃ s, inc s b) {ν : Type*} (L : List ν) {R : ν → Finset V}
    (hR : ∀ i, (R i).Nonempty) (hconn : ∀ i, IsBondConnected inc (R i))
    {O : ν → Matrix (Config X) (Config X) ℂ} (hO : ∀ i, O i ∈ supportedOperators X (R i))
    {q D₀ r : ℕ} (hq : ∀ i, #(R i) ≤ q) (hD₀ : 1 ≤ D₀) (hX : ∀ v, Fintype.card (X v) ≤ D₀)
    (hr : ∀ s, L.countP (fun i ↦ decide (s ∈ R i)) ≤ r) :
    ∃ d : B → ℕ, (∀ b, d b ≤ (1 + D₀ ^ (2 * q)) ^ r) ∧ HasOperatorNetwork inc d (L.map O).prod := by
  classical
  choose d hd hdO using fun i ↦ exists_hasOperatorNetwork_of_mem_supportedOperators hinc (hR i)
    (hconn i) (hO i) (hq i) hD₀ hX
  refine ⟨_, fun b ↦ ?_, hasOperatorNetwork_list_prod L d O fun i _ ↦ hdO i⟩
  obtain ⟨s, hs⟩ := hinc b
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.le_add_right 1 _) (hr s))
  clear hr
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons]
    by_cases h : s ∈ R i
    · simp only [h, decide_true, ite_true]
      rw [pow_succ, mul_comm]
      refine Nat.mul_le_mul ih ((hd i b).trans ?_)
      split_ifs <;> omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, add_zero]
      have h1 := hd i b
      rw [ite_eq_right fun h' ↦ h (h' s hs)] at h1
      simpa using Nat.mul_le_mul h1 ih

/-- **The Gibbs state on a subspace is near a tensor network**, for sites with at most `D₀` states
and energies of the sites of any norm. For every `J ≥ 0` and `Δ` there is `τ₀ > 0` with the
following property. Let `H = ∑_s U_s + ∑_k h_k`, with Hermitian `U_s` on the site `s` and `N`
Hermitian terms `h_k`, `‖h_k‖ ≤ J`, each on at most `q` sites and overlapping with at most `Δ`
others. Let the projection `P = ∏_i O_i` commute with `H` and all `h_k`, where each `O_i` acts on at
most `q` sites and a site belongs to at most `r` of them. The bonds connect the sites of every `h_k`
and of every `O_i`. Then for even `n > 0` with `β/n ≤ τ₀` and `4 n N 2^{-l} ≤ ε ≤ 1` there is a
positive semidefinite `σ` with `P σ = σ`, `‖P e^{-βH}/tr(P e^{-βH}) - σ/tr σ‖₁ ≤ ε`, that is a
tensor network with the bond dimensions at most

`(1 + D₀^{2q})^r (1 + (Δ + 1) l max(1, Δ²)^l D₀^{2 q l})^n`.

The estimate also holds on the range of a smaller projection `P`, `P P₀ = P` with `P₀ = ∏_i O_i`,
that commutes with `H` and all `h_k`. **`P` need not be local**: `σ` is a network with `P₀ σ = σ`,
it commutes with `P`, and `P σ/tr (P σ)` is close to `P e^{-βH}/tr (P e^{-βH})`. -/
theorem exists_network_gibbs_of_commute (J : ℝ) (hJ0 : 0 ≤ J) (Δ : ℕ) :
    ∃ τ₀ > 0, ∀ {V : Type*} {κ : Type*} {X : V → Type u} [Fintype V] [DecidableEq V] [Fintype κ]
      [DecidableEq κ] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {T : κ → Finset V}
      {U : V → Matrix (Config X) (Config X) ℂ} {h : κ → Matrix (Config X) (Config X) ℂ}
      {B : Type*} [Fintype B] [DecidableEq B] {inc : V → B → Prop} {ν : Type*} (L : List ν)
      {R : ν → Finset V} {O : ν → Matrix (Config X) (Config X) ℂ} {q D₀ r : ℕ},
      (∀ b, ∃ s, inc s b) → (∀ k, (T k).Nonempty) → (∀ k, IsBondConnected inc (T k)) →
      (∀ s, U s ∈ supportedOperators X {s}) → (∀ k, h k ∈ supportedOperators X (T k)) →
      (∀ k, (overlapGraph T).degree k ≤ Δ) → (∀ k, #(T k) ≤ q) →
      (∀ i, (R i).Nonempty) → (∀ i, IsBondConnected inc (R i)) →
      (∀ i, O i ∈ supportedOperators X (R i)) → (∀ i, #(R i) ≤ q) →
      (∀ s, L.countP (fun i ↦ decide (s ∈ R i)) ≤ r) →
      1 ≤ D₀ → (∀ v, Fintype.card (X v) ≤ D₀) →
      (∀ s, (U s).IsHermitian) → (∀ k, (h k).IsHermitian) → (∀ k, ‖h k‖ ≤ J) →
      let H := ∑ s, U s + ∑ k, h k
      let P₀ := (L.map O).prod
      P₀.IsHermitian → P₀ * P₀ = P₀ → Commute P₀ H → (∀ k, Commute P₀ (h k)) →
      ∀ {P : Matrix (Config X) (Config X) ℂ},
      P.IsHermitian → P * P = P → Commute P H → (∀ k, Commute P (h k)) → P * P₀ = P →
      ∀ {β ε : ℝ}, 0 ≤ β → 0 < ε → ε ≤ 1 → ∀ {n l : ℕ}, 0 < n → Even n → β / n ≤ τ₀ →
      4 * (n * (Fintype.card κ * (1 / 2) ^ l)) ≤ ε →
      0 < (P * NormedSpace.exp (-(β • H))).trace.re →
      let ρ := P * NormedSpace.exp (-(β • H))
      ∃ (σ : Matrix (Config X) (Config X) ℂ) (d : B → ℕ), σ.PosSemidef ∧ P₀ * σ = σ ∧
        Commute P σ ∧ 0 < (P * σ).trace.re ∧
        traceNorm (ρ.trace⁻¹ • ρ - (P * σ).trace⁻¹ • (P * σ)) ≤ ε ∧ HasOperatorNetwork inc d σ ∧
        ∀ b, d b ≤ (1 + D₀ ^ (2 * q)) ^ r *
          (1 + (Δ + 1) * (l * max 1 (Δ ^ 2) ^ l) * D₀ ^ (2 * (q * l))) ^ n := by
  obtain ⟨τ₀, hτ₀, key⟩ := exists_traceNorm_gibbs_sub_truncatedGibbs_le J hJ0 Δ
  refine ⟨τ₀, hτ₀, ?_⟩
  intro V κ X _ _ _ _ _ _ T U h B _ _ inc ν L R O q D₀ r hinc hT hTc hU hh hΔ hq hR hRc hO hRq hr
    hD₀ hX hUh hhh hJ H P₀ hP₀ hP₀2 hP₀H hP₀h P hP hP2 hPH hPh hPP β ε hβ hε hε1 n l hn heven hβn hl
    hZ ρ
  have hH : H.IsHermitian := ((isSelfAdjoint_sum _ fun s _ ↦ (hUh s).isSelfAdjoint).add
    (isSelfAdjoint_sum _ fun k _ ↦ (hhh k).isSelfAdjoint)).isHermitian
  obtain ⟨-, h2, h3⟩ := key (overlapGraph T) hΔ hH hP hP2 hhh hPH hPh hJ hβ hε hε1 hn heven hβn hl
    hZ
  obtain ⟨d₁, hd₁, hnet₁⟩ := exists_hasOperatorNetwork_list_prod hinc L hR hRc hO hRq hD₀ hX hr
  obtain ⟨d₂, hd₂, hnet₂⟩ := exists_hasOperatorNetwork_truncatedGibbs hinc hT hTc hU hh hΔ hq hD₀ l
    (β / n) hX fun _ ↦ id
  set K := truncatedGibbs (overlapGraph T) (l < #·) H h (β / n) with hK
  have hcomm : ∀ {Q : Matrix (Config X) (Config X) ℂ}, Commute Q H → (∀ k, Commute Q (h k)) →
      Commute Q (K ^ n) := fun {Q} hQ hQh ↦
    (show Commute Q K from mul_truncatedGibbs_of_mul_eq _ (l < #·) (W := Q) (H' := H) (h' := h)
      hQ.eq (fun k ↦ (hQh k).eq) (β / n)).pow_right n
  have hPK := hcomm hPH hPh
  have hP₀K := hcomm hP₀H hP₀h
  have hPP' : P₀ * P = P := by
    have h4 := congrArg conjTranspose hPP
    rwa [conjTranspose_mul, hP.eq, hP₀.eq] at h4
  have h4 : P * (P₀ * K ^ n) = P * K ^ n := by rw [← Matrix.mul_assoc, hPP]
  have h5 : (P₀ * K ^ n).PosSemidef := by
    have h6 := (posSemidef_pow_of_even
      (isHermitian_truncatedGibbs (overlapGraph T) (l < #·) hH hhh (β / n))
      heven).mul_mul_conjTranspose_same P₀
    rwa [hP₀.eq, Matrix.mul_assoc, ← hP₀K.eq, ← Matrix.mul_assoc, hP₀2] at h6
  refine ⟨P₀ * K ^ n, _, h5, by rw [← Matrix.mul_assoc, hP₀2], ?_, by rw [h4]; exact h2,
    by rw [h4]; exact h3, hnet₁.mul (hnet₂.pow n), fun b ↦ ?_⟩
  · rw [Commute, SemiconjBy, h4, Matrix.mul_assoc, ← hPK.eq, ← Matrix.mul_assoc, hPP']
  · exact Nat.mul_le_mul (hd₁ b) (Nat.pow_le_pow_left (hd₂ b) n)

end ManyBody

end
