/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CrossingSign
import LGTLean.Net.PolymerSums
import LGTLean.Reduction.ProductVacuum.CreationAlgebra
import LGTLean.Reduction.ProductVacuum.LocalOperators
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Parities on the bonds of a cluster, and the sign between clusters

The sites of a finite system with fermions are the vertices of a graph, with an order, and the bonds
of a tensor network are its edges.

* `LGT.FermionicPEPS.exists_chain`: let `J` be a set of sites that is connected by bonds inside
  `J` (`LGT.FermionicPEPS.IsSiteConnected`), and let `p` be parities of the sites of `J` with sum
  zero. **There are parities `q` of the bonds inside `J` with `p_s = Σ_{b ∋ s} q_b` for every
  site.** So a cluster of even fermion number can be written with even tensors.
* `LGT.FermionicPEPS.pairSignValue_sum`: for such parities `q_J` of pairwise disjoint sets `J` of
  sites, the sign of the interlaced bonds of `Σ_J q_J` is the product of the signs of the `q_J` and
  of the factor `LGT.ProductVacuum.CreationAlgebra.familyFactor` of the fermions, the sign of the
  product of the creation operators of the clusters.

The proof of the first statement collects parities at a root along the paths to it. The second is
`LGT.Lattice.pairSignValue_add` for one cluster after the other.
-/

open ManyBody LGT.Lattice LGT.ProductVacuum

noncomputable section

namespace LGT

namespace FermionicPEPS

variable {𝕊 𝔹 : Type*} [Fintype 𝔹]

section Chain

variable [DecidableEq 𝕊] {Λ : Lattice 𝕊 𝔹}

/-- The set `J` of sites is **connected by bonds inside `J`**: for every nonempty proper subset
there is a bond from the subset to the rest of `J`. -/
def IsSiteConnected (Λ : Lattice 𝕊 𝔹) (J : Finset 𝕊) : Prop :=
  J.Nonempty ∧ ∀ U ⊆ J, U.Nonempty → U ≠ J → ∃ b, (Λ.src b ∈ U ∧ Λ.dst b ∈ J \ U) ∨
    (Λ.dst b ∈ U ∧ Λ.src b ∈ J \ U)

/-- The bond lies inside the set of sites. -/
def BondIn (Λ : Lattice 𝕊 𝔹) (J : Finset 𝕊) (b : 𝔹) : Prop := Λ.src b ∈ J ∧ Λ.dst b ∈ J

theorem linkParity_single [DecidableEq 𝔹] (b : 𝔹) (s : 𝕊) :
    Λ.linkParity (Pi.single b 1) s =
      (if Λ.src b = s then 1 else 0) + if Λ.dst b = s then 1 else 0 := by
  rw [linkParity, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Fintype.sum_bool, add_comm]
    simp [endVertex]
  · intro b' _ hb'
    simp [hb']
  · exact fun h ↦ (h (Finset.mem_univ b)).elim

theorem linkParity_smul (c : ZMod 2) (q : 𝔹 → ZMod 2) (s : 𝕊) :
    Λ.linkParity (c • q) s = c * Λ.linkParity q s := by
  simp only [linkParity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

theorem linkParity_sum {α : Type*} (A : Finset α) (q : α → 𝔹 → ZMod 2) (s : 𝕊) :
    Λ.linkParity (∑ i ∈ A, q i) s = ∑ i ∈ A, Λ.linkParity (q i) s := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [linkParity]
  | insert i A hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, linkParity_add, ih]

/-- The parity at a site that no bond touches vanishes. -/
theorem linkParity_eq_zero {J : Finset 𝕊} {q : 𝔹 → ZMod 2} (hq : ∀ b, q b ≠ 0 → BondIn Λ J b)
    {s : 𝕊} (hs : s ∉ J) : Λ.linkParity q s = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  split_ifs with h
  · by_contra h0
    obtain ⟨h1, h2⟩ := hq a.1 h0
    subst h
    refine hs ?_
    unfold endVertex
    split_ifs
    exacts [h2, h1]
  · rfl

/-- **Parities on the bonds of a connected set of sites** that leave given parities at the sites, if
these have the sum zero. -/
theorem exists_chain {J : Finset 𝕊} (hJ : IsSiteConnected Λ J) (p : 𝕊 → ZMod 2)
    (hp : ∑ s ∈ J, p s = 0) :
    ∃ q : 𝔹 → ZMod 2, (∀ b, q b ≠ 0 → BondIn Λ J b) ∧ ∀ s ∈ J, Λ.linkParity q s = p s := by
  classical
  obtain ⟨r, hr⟩ := hJ.1
  -- a path from `s` to the root
  let R (s : 𝕊) (q : 𝔹 → ZMod 2) : Prop := (∀ b, q b ≠ 0 → BondIn Λ J b) ∧
    ∀ t, Λ.linkParity q t = (if s = t then 1 else 0) + if r = t then 1 else 0
  have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ CharTwo.add_self_eq_zero a
  have hall : (J.filter fun s ↦ ∃ q, R s q) = J := by
    by_contra hne
    obtain ⟨b, hb⟩ := hJ.2 _ (Finset.filter_subset _ _) ⟨r, Finset.mem_filter.2 ⟨hr, 0,
      fun b hb ↦ (hb rfl).elim, fun t ↦ by rw [h2]; simp [linkParity]⟩⟩ hne
    -- the other end of the bond is connected to the root as well
    have key : ∀ s t, s ∈ J.filter (fun s ↦ ∃ q, R s q) → t ∈ J \ J.filter (fun s ↦ ∃ q, R s q) →
        BondIn Λ J b → (∀ u, Λ.linkParity (Pi.single b 1) u =
          (if s = u then 1 else 0) + if t = u then 1 else 0) → False := by
      intro s t hs ht hbJ hb1
      obtain ⟨htJ, ht⟩ := Finset.mem_sdiff.1 ht
      obtain ⟨-, q, hq1, hq2⟩ := Finset.mem_filter.1 hs
      refine ht (Finset.mem_filter.2 ⟨htJ, q + Pi.single b 1, fun b' hb' ↦ ?_, fun u ↦ ?_⟩)
      · by_cases h : b' = b
        · exact h ▸ hbJ
        · exact hq1 b' (by simpa [h] using hb')
      · rw [linkParity_add, hq2, hb1]
        linear_combination h2 (if s = u then (1 : ZMod 2) else 0)
    rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact key _ _ h3 h4 ⟨(Finset.mem_filter.1 h3).1, (Finset.mem_sdiff.1 h4).1⟩
        fun u ↦ linkParity_single b u
    · exact key _ _ h3 h4 ⟨(Finset.mem_sdiff.1 h4).1, (Finset.mem_filter.1 h3).1⟩
        fun u ↦ by rw [linkParity_single, add_comm]
  have hq : ∀ s ∈ J, ∃ q, R s q := fun s hs ↦ by
    rw [← hall] at hs
    exact (Finset.mem_filter.1 hs).2
  choose! q hq1 hq2 using hq
  refine ⟨∑ s ∈ J, p s • q s, fun b hb ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Finset.sum_apply] at hb
    obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact hq1 s hs b (right_ne_zero_of_mul h)
  · rw [linkParity_sum, Finset.sum_congr rfl fun s hs ↦ by
        rw [linkParity_smul, hq2 s hs t, mul_add],
      Finset.sum_add_distrib, ← Finset.sum_mul, hp, zero_mul, add_zero]
    simp [ht]


/-- The union of the supports of a connected set of terms is connected by bonds, if every support
is. -/
theorem IsSiteConnected.biUnion {𝕊 𝔹 ι : Type*} [Fintype 𝔹] [DecidableEq 𝕊] [DecidableEq ι]
    {Λ : Lattice 𝕊 𝔹} {S : ι → Finset 𝕊} (hS : ∀ i, IsSiteConnected Λ (S i)) {Q : Finset ι}
    (hQ : IsConnectedFamily S Q) : IsSiteConnected Λ (Q.biUnion S) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hQ.1
  refine ⟨(hS i₀).1.mono (Finset.subset_biUnion_of_mem S hi₀), fun U hU hne hUQ ↦ ?_⟩
  by_cases h1 : ∃ i ∈ Q, (U ∩ S i).Nonempty ∧ U ∩ S i ≠ S i
  · obtain ⟨i, hi, h2, h3⟩ := h1
    have h4 : ∀ {s}, s ∈ S i \ (U ∩ S i) → s ∈ Q.biUnion S \ U := fun {s} hs ↦ by
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hs
      exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨i, hi, h5⟩,
        fun h7 ↦ h6 (Finset.mem_inter.2 ⟨h7, h5⟩)⟩
    obtain ⟨b, h⟩ := (hS i).2 _ Finset.inter_subset_right h2 h3
    exact ⟨b, h.imp (fun h ↦ ⟨(Finset.mem_inter.1 h.1).1, h4 h.2⟩)
      fun h ↦ ⟨(Finset.mem_inter.1 h.1).1, h4 h.2⟩⟩
  have h2 : ∀ i ∈ Q, ∀ s ∈ S i, s ∈ U → S i ⊆ U := fun i hi s hs hsU ↦ by
    by_contra h3
    exact h1 ⟨i, hi, ⟨s, Finset.mem_inter.2 ⟨hsU, hs⟩⟩,
      fun h4 ↦ h3 (Finset.inter_eq_right.1 h4)⟩
  obtain ⟨i, hi, h3⟩ := hQ.2 (Q.filter fun i ↦ S i ⊆ U) (Finset.filter_subset _ _) (by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨i, hi, h3⟩ := Finset.mem_biUnion.1 (hU hs)
    exact ⟨i, Finset.mem_filter.2 ⟨hi, h2 i hi s h3 hs⟩⟩) fun h3 ↦ hUQ (hU.antisymm
      (Finset.biUnion_subset.2 fun i hi ↦ (Finset.filter_eq_self.1 h3) i hi))
  obtain ⟨s, hs, h4⟩ := Finset.not_disjoint_iff.1 h3
  obtain ⟨j, hj, h5⟩ := Finset.mem_biUnion.1 h4
  obtain ⟨hjQ, h6⟩ := Finset.mem_sdiff.1 hj
  exact (h6 (Finset.mem_filter.2 ⟨hjQ, h2 j hjQ s h5 ((Finset.mem_filter.1 hi).2 hs)⟩)).elim

end Chain

section Sign

variable [Fintype 𝕊] [LinearOrder 𝕊] {Λ : Lattice 𝕊 𝔹} {X : 𝕊 → Type*} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)] {o : Config X} {p : ∀ s, X s → ZMod 2} (hp : ∀ s, p s (o s) = 0)

variable (p) in
/-- The exchange factor of fermions on ordered sites. -/
abbrev siteFactor : ExchangeFactor o := .fermionic p (· < ·) hp

omit [Fintype 𝔹] [∀ s, Fintype (X s)] in
theorem isOddOrder_lt : IsOddOrder p (· < ·) := fun _ _ _ _ h _ _ ↦
  ⟨fun h1 ↦ h1.asymm, fun h1 ↦ lt_of_le_of_ne (not_lt.1 h1) h⟩

theorem paritySign_eq_sign (a : ZMod 2) : paritySign a = sign a := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl
  · simp [sign]
  · simp [sign, ZMod.val_one]

/-- **The sign of the interlaced bonds of disjoint clusters** is the product of the signs of the
clusters and the factor of the product of their fermions. -/
theorem pairSignValue_sum [DecidableEq 𝔹] {𝒥 : Finset (Finset 𝕊)}
    (h𝒥 : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id) (x : Config X) {q : Finset 𝕊 → 𝔹 → ZMod 2}
    (hq : ∀ J ∈ 𝒥, ∀ b, q J b ≠ 0 → BondIn Λ J b)
    (hqp : ∀ J ∈ 𝒥, ∀ s ∈ J, Λ.linkParity (q J) s = p s (x s))
    (h0 : ∀ J ∈ 𝒥, ∑ s ∈ J, p s (x s) = 0) :
    pairSignValue Λ.interlacedPairs (fun b ↦ paritySign ((∑ J ∈ 𝒥, q J) b)) =
      (∏ J ∈ 𝒥, pairSignValue Λ.interlacedPairs fun b ↦ paritySign (q J b)) *
        CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x := by
  classical
  induction 𝒥 using Finset.induction_on with
  | empty =>
    rw [CreationAlgebra.familyFactor_empty, Finset.prod_empty, one_mul, pairSignValue_paritySign,
      Finset.sum_empty]
    have h1 : ∀ e ∈ Λ.interlacedPairs, pairProduct (0 : 𝔹 → ZMod 2) e = 0 := fun e _ ↦ by
      induction e with
      | _ a b => exact zero_mul (0 : ZMod 2)
    rw [Finset.sum_eq_zero h1, paritySign_zero]
  | insert J 𝒥 hJ ih =>
    have hd : Disjoint (id J) (𝒥.biUnion id) := (Finset.disjoint_biUnion_right _ _ _).2 fun J' hJ' ↦
      h𝒥 (by simp) (by simp [hJ']) fun h ↦ hJ (h ▸ hJ')
    have h1 := ih (h𝒥.subset (by simp)) (fun J' hJ' ↦ hq J' (Finset.mem_insert_of_mem hJ'))
      (fun J' hJ' ↦ hqp J' (Finset.mem_insert_of_mem hJ'))
      fun J' hJ' ↦ h0 J' (Finset.mem_insert_of_mem hJ')
    have hqJ := hq J (Finset.mem_insert_self J 𝒥)
    -- the bonds of the other clusters are inside their union
    have hin : ∀ b, (∑ J' ∈ 𝒥, q J') b ≠ 0 → BondIn Λ (𝒥.biUnion id) b := fun b hb ↦ by
      rw [Finset.sum_apply] at hb
      obtain ⟨J', hJ', h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
      obtain ⟨h2, h3⟩ := hq J' (Finset.mem_insert_of_mem hJ') b h
      exact ⟨Finset.mem_biUnion.2 ⟨J', hJ', h2⟩, Finset.mem_biUnion.2 ⟨J', hJ', h3⟩⟩
    have hpar1 : ∀ s, Λ.linkParity (q J) s = p s (keep o J x s) := fun s ↦ by
      rw [keep]
      split_ifs with hs
      · exact hqp J (Finset.mem_insert_self J 𝒥) s hs
      · rw [hp, linkParity_eq_zero hqJ hs]
    have hpar2 : ∀ s, Λ.linkParity (∑ J' ∈ 𝒥, q J') s =
        p s (keep o (𝒥.biUnion id) x s) := fun s ↦ by
      rw [keep]
      split_ifs with hs
      · obtain ⟨J', hJ', hs'⟩ := Finset.mem_biUnion.1 hs
        rw [linkParity_sum, Finset.sum_eq_single J']
        · exact hqp J' (Finset.mem_insert_of_mem hJ') s hs'
        · intro J'' hJ'' hne
          refine linkParity_eq_zero (hq J'' (Finset.mem_insert_of_mem hJ'')) fun h ↦ ?_
          exact Finset.disjoint_left.1 (h𝒥 (by simp [hJ'']) (by simp [hJ']) hne) h hs'
        · exact fun h ↦ (h hJ').elim
      · rw [hp, linkParity_eq_zero hin hs]
    have hcen : (siteFactor p hp).IsCentral (keep o J x) := by
      refine isCentral_fermionic hp isOddOrder_lt ?_
      rw [parity, ← h0 J (Finset.mem_insert_self J 𝒥), ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (· ∈ J)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ J)) fun s hs ↦ by
        rw [keep, ite_eq_right (Finset.mem_filter.1 hs).2, hp], add_zero]
      refine Finset.sum_congr (by ext; simp) fun s hs ↦ ?_
      rw [keep, ite_eq_left hs]
    rw [Finset.sum_insert hJ, Finset.prod_insert hJ, pairSignValue_add, h1,
      CreationAlgebra.familyFactor_insert hJ hd, ite_eq_left (show (siteFactor p hp).IsCentral
        (keep o (id J) x) from hcen)]
    · have h2 : (siteFactor p hp).factor (keep o (id J) x) (keep o (𝒥.biUnion id) x) =
          paritySign (∑ v, ∑ u, if u < v then Λ.linkParity (q J) v *
            Λ.linkParity (∑ J' ∈ 𝒥, q J') u else 0) := by
        rw [paritySign_eq_sign]
        change sign (exchangeExponent p (· < ·) _ _) = _
        rw [exchangeExponent]
        simp only [hpar1, hpar2]
        rfl
      rw [h2]
      ring
    · intro b c hb hc ht
      obtain ⟨h2, h3⟩ := hqJ b hb
      obtain ⟨h4, h5⟩ := hin c hc
      have h6 := Finset.disjoint_left.1 hd
      rcases ht with h | h | h | h
      exacts [h6 (h ▸ h2) h4, h6 (h ▸ h2) h5, h6 (h ▸ h3) h4, h6 (h ▸ h3) h5]

end Sign

end FermionicPEPS

end LGT

end
