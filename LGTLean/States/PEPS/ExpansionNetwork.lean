/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterCounting
import LGTLean.Reduction.ProductVacuum.PolymerExpansion
import LGTLean.States.PEPS.ClusterNetwork

/-!
# The tensor network of the truncated polymer expansion

Let the sites of a weakly perturbed product vacuum be the links of a finite lattice, each with the
finite set `α` of states, and let the terms act on connected sets of at most `k` links, at most `d`
of them at a link. The truncation of the polymer expansion to clusters of order at most `M`
(`LGT.ProductVacuum.truncatedVacuum`) is the state of a network with tensors on the vertices and the
links of the lattice. If the total height of the configurations in the order `n` of the dressing is
at most `r n`, and `Σ_a z^{f a} ≤ Z` for the heights `f a` of the states, `0 < z ≤ 1`, the bond
dimension is at most

`1 + 2 (e k d Z^k / z^r)^M`, `e = exp 1`

(`LGT.PEPS.exists_gpeps_eq_truncatedVacuum`). The number of the states of a link does not enter.
-/

open Finset ManyBody TNLean.Network.DependentBondNetwork LGT.ProductVacuum
open scoped ENNReal

noncomputable section

namespace LGT

namespace PEPS

/-! ### Paths are connected -/

section Paths

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-- The links of a path are connected through vertices, and the path starts at one of them. -/
theorem isConnectedFamily_links : ∀ {x y : V} (p : Λ.Path x y), p.links.Nonempty →
    IsConnectedFamily (linkEnds Λ) p.links ∧ x ∈ p.links.biUnion (linkEnds Λ)
  | _, _, .nil _, h => absurd h (by simp [Lattice.Path.links])
  | _, _, .forward e p, _ => by
    have hx : Λ.src e ∈ linkEnds Λ e := by simp [linkEnds]
    refine ⟨?_, mem_biUnion.2 ⟨e, mem_insert_self _ _, hx⟩⟩
    by_cases hp : p.links.Nonempty
    · obtain ⟨h1, h2⟩ := isConnectedFamily_links p hp
      exact h1.insert (not_disjoint_iff.2 ⟨Λ.dst e, by simp [linkEnds], h2⟩)
    · rw [Lattice.Path.links, not_nonempty_iff_eq_empty.1 hp, insert_empty_eq]
      exact isConnectedFamily_singleton _ e
  | _, _, .backward e p, _ => by
    have hx : Λ.dst e ∈ linkEnds Λ e := by simp [linkEnds]
    refine ⟨?_, mem_biUnion.2 ⟨e, mem_insert_self _ _, hx⟩⟩
    by_cases hp : p.links.Nonempty
    · obtain ⟨h1, h2⟩ := isConnectedFamily_links p hp
      exact h1.insert (not_disjoint_iff.2 ⟨Λ.src e, by simp [linkEnds], h2⟩)
    · rw [Lattice.Path.links, not_nonempty_iff_eq_empty.1 hp, insert_empty_eq]
      exact isConnectedFamily_singleton _ e

/-- The union of the supports of a connected set of terms is a connected set of links. -/
theorem isConnectedFamily_biUnion_links {ι : Type*} [DecidableEq ι] {S : ι → Finset E}
    (hS : ∀ i, IsConnectedFamily (linkEnds Λ) (S i)) {Q : Finset ι} (hQ : IsConnectedFamily S Q) :
    IsConnectedFamily (linkEnds Λ) (Q.biUnion S) := by
  refine isConnectedFamily_biUnion_coverSet (S := linkEnds Λ) ⟨hQ.1, fun U hU hne hUQ ↦ ?_⟩
    fun i _ ↦ hS i
  obtain ⟨i, hi, h1⟩ := hQ.2 U hU hne hUQ
  obtain ⟨e, he, h2⟩ := not_disjoint_iff.1 h1
  obtain ⟨j, hj, h3⟩ := mem_biUnion.1 h2
  have hx : Λ.src e ∈ linkEnds Λ e := by simp [linkEnds]
  exact ⟨i, hi, not_disjoint_iff.2 ⟨Λ.src e, mem_biUnion.2 ⟨e, he, hx⟩,
    mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨e, h3, hx⟩⟩⟩⟩

end Paths

/-! ### The number of labels -/

section Count

variable {E : Type*} [Fintype E] [DecidableEq E] {α : Type*} [Fintype α] [DecidableEq α] {o : α}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Finset E}

open Classical in
/-- **The number of the labels of a site**: of the pairs of a cluster `J ∋ e`, the union of the
supports of a connected set of at most `M` terms, and a configuration in `J` of total height at most
`r M`. Every term has at most `k` sites, and at most `d` terms act on a site. -/
theorem card_labels_le {k d M r : ℕ} (hk : 1 ≤ k) (hS : ∀ i, (S i).card ≤ k) (hd1 : 1 ≤ d)
    (hd : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ d) {f : α → ℕ} (hfo : f o = 0) {z Z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hZ : ∑ a, z ^ f a ≤ Z) (e : E) {𝓛e : Finset (ClusterLabel E α)}
    (h𝓛 : ∀ l ∈ 𝓛e, (∃ Q : Finset ι, IsConnectedFamily S Q ∧ Q.card ≤ M ∧ l.1 = Q.biUnion S) ∧
      e ∈ l.1 ∧ (∀ e' ∉ l.1, l.2 e' = o) ∧ ∑ e', f (l.2 e') ≤ r * M) :
    (𝓛e.card : ℝ) ≤ 2 * (Real.exp 1 * k * d * (Z ^ k / z ^ r)) ^ M := by
  have hZ1 : 1 ≤ Z := by
    refine le_trans ?_ ((single_le_sum (f := fun a ↦ z ^ f a) (fun _ _ ↦ by positivity)
      (mem_univ o)).trans hZ)
    simp [hfo]
  set 𝓙e := 𝓛e.image Prod.fst
  have hJe : ∀ J ∈ 𝓙e, ∃ Q : Finset ι, IsConnectedFamily S Q ∧ Q.card ≤ M ∧ J = Q.biUnion S ∧
      e ∈ J := fun J hJ ↦ by
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hJ
    obtain ⟨⟨Q, h1, h2, h3⟩, h4, -⟩ := h𝓛 l hl
    exact ⟨Q, h1, h2, h3, h4⟩
  choose! q hq1 hq2 hq3 hq4 using hJe
  -- The number of the clusters.
  have h1 : (𝓙e.card : ℝ) ≤ 2 * (Real.exp 1 * k * d) ^ M := by
    have h2 : (𝓙e.image q).card = 𝓙e.card := card_image_of_injOn fun J hJ J' hJ' hqq ↦ by
      rw [hq3 J hJ, hq3 J' hJ']
      exact congrArg (fun Q ↦ Q.biUnion S) hqq
    rw [← h2]
    refine card_connected_le hk hS hd1 hd M e fun Q hQ ↦ ?_
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hQ
    exact ⟨hq1 J hJ, hq3 J hJ ▸ hq4 J hJ, hq2 J hJ⟩
  -- The number of the configurations on a cluster.
  have h2 : ∀ J ∈ 𝓙e, (((𝓛e.filter fun l ↦ l.1 = J).card : ℕ) : ℝ) ≤ Z ^ (M * k) / z ^ (r * M) :=
    fun J hJ ↦ by
      have h3 : ((𝓛e.filter fun l ↦ l.1 = J).image Prod.snd).card =
          (𝓛e.filter fun l ↦ l.1 = J).card := card_image_of_injOn fun l hl l' hl' hll ↦
        Prod.ext ((mem_filter.1 hl).2.trans (mem_filter.1 hl').2.symm) hll
      rw [← h3]
      refine card_height_le (o := o) (J := J) hz hz1 hZ1 hZ hfo ?_ fun y hy ↦ ?_
      · rw [hq3 J hJ]
        exact (card_biUnion_le_card_mul _ _ _ fun i _ ↦ hS i).trans
          (Nat.mul_le_mul_right k (hq2 J hJ))
      · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
        obtain ⟨hl1, rfl⟩ := mem_filter.1 hl
        exact (h𝓛 l hl1).2.2
  calc ((𝓛e.card : ℕ) : ℝ) = ∑ J ∈ 𝓙e, ((𝓛e.filter fun l ↦ l.1 = J).card : ℝ) := by
        rw [card_eq_sum_card_image Prod.fst 𝓛e]
        push_cast
        rfl
    _ ≤ ∑ _J ∈ 𝓙e, Z ^ (M * k) / z ^ (r * M) := sum_le_sum h2
    _ = 𝓙e.card * (Z ^ (M * k) / z ^ (r * M)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (Real.exp 1 * k * d) ^ M * (Z ^ (M * k) / z ^ (r * M)) := by gcongr
    _ = _ := by
        rw [mul_pow (Real.exp 1 * k * d) (Z ^ k / z ^ r), div_pow, ← pow_mul, ← pow_mul,
          mul_comm M k, mul_assoc]

end Count

/-! ### The network -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {α : Type*}
  [Fintype α] [DecidableEq α] {o : α} {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Finset E}
  {ε : E → α → ℝ} {Φ : Interaction (fun _ : E ↦ α) S} {Δ v : ℝ} {k d : ℕ} {c : ι → ℂ} {ρ : ℝ}

/-- **The truncated polymer expansion is a tensor network** on the vertices and the links of the
lattice, with a bond dimension that does not depend on the number of the states of a link. -/
theorem exists_gpeps_eq_truncatedVacuum (Λ : Lattice V E)
    (h : IsWeakPerturbationIn (.trivial fun _ : E ↦ o) 2 ε S Φ.term Δ v k d) (hc : ‖c‖ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hd1 : 1 ≤ d)
    (hS : ∀ i, IsConnectedFamily (linkEnds Λ) (S i)) {f : α → ℕ} {r : ℕ} (hfo : f o = 0)
    (hr : ∀ n x, dressingCoeff (.trivial fun _ : E ↦ o) ε Φ.term c n x ≠ 0 →
      ∑ e, f (x e) ≤ r * n) {z Z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hZ : ∑ a, z ^ f a ≤ Z) (M : ℕ) :
    ∃ (𝓛 : Finset (ClusterLabel E α)) (K : Finset E → (E → α) → ℂ),
      (∀ x : E → α, gpeps Λ (ClusterBond 𝓛) (P := fun _ ↦ Unit) (clusterVertex Λ 𝓛)
        (clusterLink o 𝓛 K) (fun _ ↦ ()) x =
          truncatedVacuum S (.trivial fun _ : E ↦ o) ε Φ.term c ρ M x) ∧
      (∀ e, (Fintype.card (ClusterBond 𝓛 e) : ℝ) ≤
        1 + 2 * (Real.exp 1 * k * d * (Z ^ k / z ^ r)) ^ M) ∧
      ∀ x : E → α, truncatedVacuum S (.trivial fun _ : E ↦ o) ε Φ.term c ρ M x ≠ 0 →
        ∀ e, f (x e) ≤ r * M := by
  classical
  set oE : E → α := fun _ ↦ o with hoE
  have hkeep : ∀ (J : Finset E) (x : E → α), keep oE J x = restrictTo o J x := fun _ _ ↦ rfl
  set K : Finset E → (E → α) → ℂ := fun J x ↦
    clusterFun S (.trivial oE) ε Φ.term c ρ M J (keep oE J x) with hKdef
  have hKK : ∀ J x, K J (restrictTo o J x) = K J x := fun J x ↦ by
    rw [hKdef]
    dsimp only
    rw [← hkeep, CreationAlgebra.keep_keep_of_subset subset_rfl]
  set 𝓛 : Finset (ClusterLabel E α) := (clusterSets S M ×ˢ univ).filter fun l ↦
    K l.1 l.2 ≠ 0 ∧ ∀ e ∉ l.1, l.2 e = o with h𝓛def
  have hmem : ∀ l : ClusterLabel E α, l ∈ 𝓛 ↔
      l.1 ∈ clusterSets S M ∧ K l.1 l.2 ≠ 0 ∧ ∀ e ∉ l.1, l.2 e = o := fun l ↦ by
    rw [h𝓛def, mem_filter, mem_product]
    simp
  -- The properties of a label.
  have hspec : ∀ l ∈ 𝓛, (∃ Q : Finset ι, IsConnectedFamily S Q ∧ Q.card ≤ M ∧ l.1 = Q.biUnion S) ∧
      ∑ e, f (l.2 e) ≤ r * M := fun l hl ↦ by
    obtain ⟨-, h1, h2⟩ := (hmem l).1 hl
    have h3 : keep oE l.1 l.2 = l.2 := funext fun e ↦ by
      rw [keep]
      split_ifs with he
      · rfl
      · exact (h2 e he).symm
    have h4 : clusterFun S (.trivial oE) ε Φ.term c ρ M l.1 l.2 ≠ 0 := by
      have h5 := h1
      rw [hKdef] at h5
      dsimp only at h5
      rwa [h3] at h5
    obtain ⟨h5, -, h6⟩ := clusterFun_ne_zero h (isCentralCharge_trivial _) hc hρ0 hρ h4
    exact ⟨h5, h6 (fun _ ↦ f) r (fun _ ↦ hfo) hr⟩
  refine ⟨𝓛, K, fun x ↦ ?_, fun e ↦ ?_, fun x hx e ↦ ?_⟩
  · rw [gpeps_eq_clusterSum Λ o (𝓙 := clusterSets S M) (fun l hl ↦ ?_)
      (fun l hl ↦ ((hmem l).1 hl).1) (fun l hl ↦ ((hmem l).1 hl).2.2)
      (fun J hJ ↦ nonempty_of_mem_clusterSets hJ) hKK (fun J hJ x hx ↦ ?_) x,
      truncatedVacuum_eq h (isCentralCharge_trivial _) hc hρ0 hρ, clusterSum]
    · refine Eq.trans ?_ (sum_congr rfl fun 𝒥 h𝒥 ↦ by
        rw [CreationAlgebra.familyFactor_trivial (mem_filter.1 h𝒥).2])
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter, filter_filter]
      refine sum_congr (filter_congr fun 𝒥 _ ↦ and_congr_right fun _ ↦ ?_) fun _ _ ↦ rfl
      constructor
      · intro h1 e he
        obtain ⟨J, hJ, h2⟩ := h1 e ((mem_excited oE).1 he)
        exact mem_biUnion.2 ⟨J, hJ, h2⟩
      · intro h1 e he
        obtain ⟨J, hJ, h2⟩ := mem_biUnion.1 (h1 ((mem_excited oE).2 he))
        exact ⟨J, hJ, h2⟩
    · obtain ⟨⟨Q, hQ, -, h1⟩, -⟩ := hspec l hl
      rw [h1]
      exact isConnectedFamily_biUnion_links hS hQ
    · refine (hmem _).2 ⟨hJ, by rwa [hKK], fun e he ↦ ?_⟩
      exact ite_eq_right he
  · rw [card_clusterBond, Nat.cast_add, Nat.cast_one, add_comm]
    refine add_le_add_right ?_ 1
    refine card_labels_le h.one_le h.card_support_le hd1 h.card_terms_le hfo hz hz1 hZ e
      fun l hl ↦ ?_
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨⟨Q, h1, h2, h3⟩, h4⟩ := hspec l hl1
    exact ⟨⟨Q, h1, h2, h3⟩, hl2, ((hmem l).1 hl1).2.2, h4⟩
  · -- A link that is not in the vacuum state belongs to a cluster.
    rw [truncatedVacuum_eq h (isCentralCharge_trivial _) hc hρ0 hρ] at hx
    obtain ⟨𝒥, -, h𝒥⟩ := exists_ne_zero_of_sum_ne_zero hx
    have h1 := (ite_ne_right_iff.1 (left_ne_zero_of_mul h𝒥)).1
    by_cases he : x e = o
    · rw [he, hfo]
      exact Nat.zero_le _
    · obtain ⟨J, hJ, heJ⟩ := mem_biUnion.1 (h1 ((mem_excited oE).2 he))
      have h2 := prod_ne_zero_iff.1 (right_ne_zero_of_mul h𝒥) J hJ
      have h3 := (clusterFun_ne_zero h (isCentralCharge_trivial _) hc hρ0 hρ h2).2.2
        (fun _ ↦ f) r (fun _ ↦ hfo) hr
      refine le_trans ?_ ((single_le_sum (f := fun e ↦ f (keep oE J x e))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ e)).trans h3)
      rw [keep, ite_eq_left (show e ∈ J from heJ)]

end PEPS

end LGT

end
