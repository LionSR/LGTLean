/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.ExpansionNetwork
import LGTLean.States.PEPS.Fermionic.ClusterNetwork

/-!
# The fermionic tensor network of the truncated polymer expansion

Let a product vacuum of a finite system with fermions be perturbed weakly by terms that preserve the
parity of the fermions, and let every term act on a set of sites that is connected by the bonds of a
graph. The truncation of the polymer expansion to clusters of order at most `M`
(`LGT.ProductVacuum.truncatedVacuum`) is the state of a **fermionic** projected entangled pair state
on this graph (`LGT.FermionicPEPS.exists_projectedState_eq_truncatedVacuum`), with the bond
dimension of the network without fermions (`LGT.PEPS.exists_gpeps_eq_truncatedVacuum`), up to a
factor of four.

The states of a site are partial functions `st s` of the occupied modes at the site, with the parity
of their number, and the tensor of a site depends on the function of this site only. The states of a
site without modes, such as a link with a gauge field, are parameters of its tensor.
-/

open Finset ManyBody LGT.Lattice LGT.ProductVacuum LGT.PEPS LGT.FermionFock
open scoped ENNReal

noncomputable section

namespace LGT

namespace FermionicPEPS

/-- The union of the supports of a connected set of terms is connected by bonds, if every support
is. -/
theorem IsSiteConnected.biUnion {𝕊 𝔹 ι : Type*} [Fintype 𝔹] [DecidableEq 𝕊] [DecidableEq ι]
    {Λ : Lattice 𝕊 𝔹} {S : ι → Finset 𝕊} (hS : ∀ i, IsSiteConnected Λ (S i)) {Q : Finset ι}
    (hQ : IsConnectedFamily S Q) : IsSiteConnected Λ (Q.biUnion S) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hQ.1
  refine ⟨(hS i₀).1.mono (subset_biUnion_of_mem S hi₀), fun U hU hne hUQ ↦ ?_⟩
  by_cases h1 : ∃ i ∈ Q, (U ∩ S i).Nonempty ∧ U ∩ S i ≠ S i
  · -- a term with sites in `U` and outside
    obtain ⟨i, hi, h2, h3⟩ := h1
    have h4 : ∀ {s}, s ∈ S i \ (U ∩ S i) → s ∈ Q.biUnion S \ U := fun {s} hs ↦ by
      obtain ⟨h5, h6⟩ := mem_sdiff.1 hs
      exact mem_sdiff.2 ⟨mem_biUnion.2 ⟨i, hi, h5⟩, fun h7 ↦ h6 (mem_inter.2 ⟨h7, h5⟩)⟩
    obtain ⟨b, h⟩ := (hS i).2 _ inter_subset_right h2 h3
    exact ⟨b, h.imp (fun h ↦ ⟨(mem_inter.1 h.1).1, h4 h.2⟩) fun h ↦ ⟨(mem_inter.1 h.1).1, h4 h.2⟩⟩
  -- otherwise `U` is a union of supports
  have h2 : ∀ i ∈ Q, ∀ s ∈ S i, s ∈ U → S i ⊆ U := fun i hi s hs hsU ↦ by
    by_contra h3
    exact h1 ⟨i, hi, ⟨s, mem_inter.2 ⟨hsU, hs⟩⟩, fun h4 ↦ h3 (inter_eq_right.1 h4)⟩
  obtain ⟨i, hi, h3⟩ := hQ.2 (Q.filter fun i ↦ S i ⊆ U) (filter_subset _ _) (by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨i, hi, h3⟩ := mem_biUnion.1 (hU hs)
    exact ⟨i, mem_filter.2 ⟨hi, h2 i hi s h3 hs⟩⟩) fun h3 ↦ hUQ (hU.antisymm
      (biUnion_subset.2 fun i hi ↦ (filter_eq_self.1 h3) i hi))
  obtain ⟨s, hs, h4⟩ := not_disjoint_iff.1 h3
  obtain ⟨j, hj, h5⟩ := mem_biUnion.1 h4
  obtain ⟨hjQ, h6⟩ := mem_sdiff.1 hj
  exact (h6 (mem_filter.2 ⟨hjQ, h2 j hjQ s h5 ((mem_filter.1 hi).2 hs)⟩)).elim

variable {𝕊 𝔹 : Type*} [Fintype 𝕊] [LinearOrder 𝕊] [Fintype 𝔹] [LinearOrder 𝔹] {α : Type*}
  [Fintype α] [DecidableEq α] {o : α} {p : 𝕊 → α → ZMod 2} (hp : ∀ s, p s o = 0) {ι : Type*}
  [Fintype ι] [DecidableEq ι] {S : ι → Finset 𝕊} {ε : 𝕊 → α → ℝ}
  {A : ι → Matrix (Config fun _ : 𝕊 ↦ α) (Config fun _ : 𝕊 ↦ α) ℂ} {Δ v : ℝ} {k d : ℕ} {c : ι → ℂ}
  {ρ : ℝ} {n : 𝕊 → Type*} [∀ s, Fintype (n s)] [∀ s, LinearOrder (n s)]

/-- **The truncated polymer expansion with fermions is a fermionic tensor network.** Let the terms
be local for the exchange factor of the fermions, preserve their parity, and act on sets of sites
that are connected by the bonds of `Λ`. Let the total height `Σ_s f(x_s)` of the configurations in
the order `j` of the dressing be at most `r j`, and let `Σ_a z^{f a} ≤ Z`, `0 < z ≤ 1`. Then there
are `N` virtual modes and tensors `C st`, for all partial functions `st` from the occupied modes of
the sites to their states with the parity of the number of modes, such that

* the tensor of a site depends on the function `st s` of this site only;
* the tensors are even, and their contraction is `Σ_B a_B (c†)^B |0⟩`, with `a_B = ψ(st B)` for the
  truncated vacuum `ψ` if all sites have a state, and `a_B = 0` otherwise;
* the bond space has the dimension `2^N ≤ 4 (1 + 2 (e k d Z^k / z^r)^M)`, `e = exp 1`. -/
theorem exists_projectedState_eq_truncatedVacuum (Λ : Lattice 𝕊 𝔹)
    (h : IsWeakPerturbationIn (siteFactor p hp) 2 ε S A Δ v k d)
    (hch : IsCentralCharge (siteFactor p hp) A (ProductVacuum.parity p)) (hc : ‖c‖ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hd1 : 1 ≤ d) (hS : ∀ i, IsSiteConnected Λ (S i)) {f : α → ℕ} {r : ℕ}
    (hfo : f o = 0)
    (hr : ∀ j x, dressingCoeff (siteFactor p hp) ε A c j x ≠ 0 → ∑ s, f (x s) ≤ r * j) {z Z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hZ : ∑ a, z ^ f a ≤ Z) (M : ℕ) :
    ∃ (N : ℕ)
      (C : (∀ s, Finset (n s) → Option α) → ∀ s, Finset (n s) → (𝔹 × Bool → Finset (Fin N)) → ℂ),
      (2 : ℝ) ^ N ≤ 4 * (1 + 2 * (Real.exp 1 * k * d * (Z ^ k / z ^ r)) ^ M) ∧
      (∀ st st' s, st s = st' s → C st s = C st' s) ∧
      ∀ (st : ∀ s, Finset (n s) → Option α) (a : (∀ s, Finset (n s)) → ℂ),
        (∀ s B y, st s B = some y → p s y = (B.card : ZMod 2)) →
        (∀ B x, (∀ s, st s (B s) = some (x s)) →
          a B = truncatedVacuum S (siteFactor p hp) ε A c ρ M x) →
        (∀ B s, st s (B s) = none → a B = 0) →
        ∃ hC : IsEvenTensor Λ (C st), (ofTensors (C st) hC).projectedState 1 =
          ∑ B : ∀ s, Finset (n s), a B • occupiedState 𝔹 (Fin N) B := by
  classical
  set oE : 𝕊 → α := fun _ ↦ o with hoE
  set σ : ExchangeFactor oE := siteFactor p hp with hσ
  set K : SiteLabel (fun _ : 𝕊 ↦ α) → ℂ := fun l ↦ clusterFun S σ ε A c ρ M l.1 l.2 with hK
  set 𝓛 : Finset (SiteLabel fun _ : 𝕊 ↦ α) := (clusterSets S M ×ˢ univ).filter fun l ↦
    K l ≠ 0 ∧ keep oE l.1 l.2 = l.2 with h𝓛def
  have h𝓛 : ∀ l, l ∈ 𝓛 ↔ l.1 ∈ clusterSets S M ∧ K l ≠ 0 ∧ keep oE l.1 l.2 = l.2 := fun l ↦ by
    rw [h𝓛def, mem_filter, mem_product]
    simp
  have hspec : ∀ l ∈ 𝓛, (∃ Q : Finset ι, IsConnectedFamily S Q ∧ Q.card ≤ M ∧ l.1 = Q.biUnion S) ∧
      ∑ s, f (l.2 s) ≤ r * M := fun l hl ↦ by
    obtain ⟨h5, -, h6⟩ := clusterFun_ne_zero h hch hc hρ0 hρ ((h𝓛 l).1 hl).2.1
    exact ⟨h5, h6 (fun _ ↦ f) r (fun _ ↦ hfo) hr⟩
  have hout : ∀ l ∈ 𝓛, ∀ s ∉ l.1, l.2 s = o := fun l hl s hs ↦ by
    rw [← ((h𝓛 l).1 hl).2.2]
    exact ite_eq_right hs
  have hconn : ∀ l ∈ 𝓛, IsSiteConnected Λ l.1 := fun l hl ↦ by
    obtain ⟨⟨Q, hQ, -, h1⟩, -⟩ := hspec l hl
    rw [h1]
    exact IsSiteConnected.biUnion hS hQ
  have heven : ∀ l ∈ 𝓛, ∑ s ∈ l.1, p s (l.2 s) = 0 := fun l hl ↦ by
    have h1 : ProductVacuum.parity p l.2 = 0 := not_not.1 fun h1 ↦ ((h𝓛 l).1 hl).2.1
      (clusterFun_eq_zero_of_charge h hch hc hρ0 hρ h1)
    rw [← h1, ProductVacuum.parity]
    exact sum_subset (subset_univ _) fun s _ hs ↦ by rw [hout l hl s hs, hp]
  -- the number of the labels of a bond
  set D : ℝ := 2 * (Real.exp 1 * k * d * (Z ^ k / z ^ r)) ^ M with hD
  have hcount : ∀ b, ((bondLabels Λ 𝓛 b).card : ℝ) ≤ D := fun b ↦
    card_labels_le h.one_le h.card_support_le hd1 h.card_terms_le hfo hz hz1 hZ (Λ.src b)
      fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
        exact ⟨(hspec l hl1).1, hl2.1, hout l hl1, (hspec l hl1).2⟩
  have hD0 : 0 ≤ D := by
    have hZ0 : 0 ≤ Z := (sum_nonneg fun a _ ↦ by positivity).trans hZ
    positivity
  set q := ⌊D⌋₊ + 1 with hq
  set m := Nat.log 2 q + 1 with hm
  have hqm : ∀ b, (bondLabels Λ 𝓛 b).card + 1 ≤ 2 ^ m := fun b ↦
    (Nat.succ_le_succ (Nat.le_floor (hcount b))).trans (Nat.lt_pow_succ_log_self one_lt_two q).le
  obtain ⟨T, enc, hcode⟩ := exists_isClusterCode (X := fun _ : 𝕊 ↦ α) (p := p) hconn heven hqm
  refine ⟨m + 1, fun st ↦ clusterTensor Λ oE 𝓛 T enc K st, ?_,
    fun st st' s hs ↦ clusterTensor_congr hs, fun st a hst ha ha0 ↦
      ⟨hcode.isEvenTensor hp K hst, ?_⟩⟩
  · have h1 : (2 : ℝ) ^ Nat.log 2 q ≤ q := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have h2 : (q : ℝ) ≤ 1 + D := by
      rw [hq, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add_right (Nat.floor_le hD0) 1
    calc (2 : ℝ) ^ (m + 1) = 4 * 2 ^ Nat.log 2 q := by rw [hm, pow_succ, pow_succ]; ring
      _ ≤ 4 * (1 + D) := by linarith
  · refine projectedState_clusterTensor hcode hp h𝓛 hst (fun x ↦ ?_) ha ha0
    rw [truncatedVacuum_eq h hch hc hρ0 hρ]

end FermionicPEPS

end LGT

end
