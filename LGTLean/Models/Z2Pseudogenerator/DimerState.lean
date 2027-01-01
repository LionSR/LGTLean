/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.BondAction

/-!
# Dimer states of the `ℤ₂` gauge theory on an open chain

The states of `LGTLean/Models/Z2Pseudogenerator/Defs.lean` in which the bosons form pairs on
neighbouring sites, with the value `-1` of `τˣ` exactly on the links inside the pairs, satisfy
Gauss's law `G_j = 1`. Let `r` be the ratio of the amplitudes of the hops to the right and to the
left. The superposition of all these states with the weights `∏ (-r)^l` over the pairs `(l, l + 1)`
(`LGT.Z2Pseudogenerator.dimerVec`) is annihilated by the hopping, for every length of the chain: a
pair of bosons at the distance two is reached from two states, whose contributions cancel, and
nothing else is reached (`LGT.Z2Pseudogenerator.sum_hop_dimerVec`).

The same holds for the state in which Gauss's law is violated at the first and at the third site and
dimers follow from the fourth site on (`LGT.Z2Pseudogenerator.violatedVec`), for the hops that keep
the values of the pseudogenerators (`LGT.Z2Pseudogenerator.sum_hop_violatedVec`).

## Main definitions

* `LGT.Z2Pseudogenerator.IsDimer`, `LGT.Z2Pseudogenerator.dimerVec`,
  `LGT.Z2Pseudogenerator.violatedVec`.

## Main results

* `LGT.Z2Pseudogenerator.bond_eq_hop`.
* `LGT.Z2Pseudogenerator.isDimer_hopBack_iff`, `LGT.Z2Pseudogenerator.dimerVec_hopBack`.
* `LGT.Z2Pseudogenerator.sum_hop_dimerVec`, `LGT.Z2Pseudogenerator.sum_hop_violatedVec`.
-/

open Finset ManyBody Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ} [NeZero L]

/-! ### Local changes of a configuration -/

theorem prevLink_flipLink_of_ne {l j : Fin L} (hj : j ≠ l + 1) (b : Config L) :
    prevLink j (flipLink l b) = prevLink j b := by
  rw [prevLink, prevLink]
  split_ifs with h
  · rfl
  · have h1 : j - 1 ≠ l := fun e ↦ hj (by rw [← e, sub_add_cancel])
    exact Function.update_of_ne h1 _ _

theorem prevLink_add_one {l : Fin L} (hl : (l : ℕ) + 1 < L) (b : Config L) :
    prevLink (l + 1) b = b.1 l := by
  rw [prevLink, val_add_one hl, ite_eq_right (by omega), add_sub_cancel_right]

omit [NeZero L] in
theorem flipLink_link_self (l : Fin L) (b : Config L) : (flipLink l b).1 l = !b.1 l :=
  Function.update_self _ _ _

omit [NeZero L] in
theorem flipLink_link_of_ne {l j : Fin L} (hj : j ≠ l) (b : Config L) :
    (flipLink l b).1 j = b.1 j := Function.update_of_ne hj _ _

theorem swapSites_site_self {l : Fin L} (hl : (l : ℕ) + 1 < L) (b : Config L) :
    (swapSites l b).2 l = !b.2 l :=
  (Function.update_of_ne (add_one_ne hl).symm _ _).trans (Function.update_self _ _ _)

theorem swapSites_site_add_one (l : Fin L) (b : Config L) :
    (swapSites l b).2 (l + 1) = !b.2 (l + 1) := Function.update_self _ _ _

theorem swapSites_site_of_ne {l j : Fin L} (h1 : j ≠ l) (h2 : j ≠ l + 1) (b : Config L) :
    (swapSites l b).2 j = b.2 j :=
  (Function.update_of_ne h2 _ _).trans (Function.update_of_ne h1 _ _)

theorem prevLink_swapSites (l j : Fin L) (b : Config L) :
    prevLink j (swapSites l b) = prevLink j b := rfl

/-- The configuration before a hop on the bond `l` that flips the link. -/
def hopBack (l : Fin L) (b : Config L) : Config L := flipLink l (swapSites l b)

/-- The part of a bond that hops and flips the link. -/
def hop (J α₁ α₂ lam : ℝ) (l : Fin L) (ψ : Config L → ℂ) (b : Config L) : ℂ :=
  if b.2 l = b.2 (l + 1) then 0 else (hopAmp J α₁ α₂ lam l b : ℂ) * ψ (hopBack l b)

variable {J h α₁ α₂ α₃ α₄ lam : ℝ}

/-- **On the level of the protection only the hops that flip the link act.** Let the
pseudogenerators have the values `W` on the support of `ψ`. At a configuration `b` with the same
value of the protection, a bond acts by the hop that flips the link, and this vanishes unless the
pseudogenerators have the values `W` at `b`. -/
theorem bond_eq_hop {ψ : Config L → ℂ} {W : Fin L → ℤ}
    (hW : ∀ c, ψ c ≠ 0 → ∀ j, pseudoVal j c = W j) {l : Fin L} (hl : (l : ℕ) + 1 < L)
    {b : Config L} (hb : protectionVal b = ∑ j, sequence j * (W j - 1)) :
    bond J α₁ α₂ α₃ α₄ lam l ψ b = hop J α₁ α₂ lam l ψ b ∧
      ((∃ j, pseudoVal j b ≠ W j) → hop J α₁ α₂ lam l ψ b = 0) := by
  have hne := add_one_ne hl
  have key : ∀ c, ψ c ≠ 0 → (∀ j, j ≠ l → j ≠ l + 1 → pseudoVal j b = pseudoVal j c) →
      ∀ j, pseudoVal j b = pseudoVal j c := fun c hc h1 ↦ by
    refine pseudoVal_eq_of_protectionVal_eq l hl h1 ?_
    rw [hb, protectionVal]
    exact sum_congr rfl fun j _ ↦ by rw [hW c hc j]
  have h1 : ψ (flipLink l b) = 0 := by
    by_contra hc
    have h2 := key _ hc (fun j j1 j2 ↦ by
      rw [pseudoVal_eq, pseudoVal_eq, prevLink_flipLink_of_ne j2, flipLink_link_of_ne j1]
      rfl) l
    rw [pseudoVal_eq, pseudoVal_eq, prevLink_flipLink_of_ne hne.symm, flipLink_link_self] at h2
    change _ = _ + 2 * ((b.2 l).toNat : ℤ) at h2
    revert h2
    cases prevLink l b <;> cases b.1 l <;> simp [sgn]
  have h2 : ψ (swapSites l b) = 0 := by
    by_contra hc
    have h2 := key _ hc (fun j j1 j2 ↦ by
      rw [pseudoVal_eq, pseudoVal_eq, prevLink_swapSites, swapSites_site_of_ne j1 j2]
      rfl) l
    rw [pseudoVal_eq, pseudoVal_eq, prevLink_swapSites, swapSites_site_self hl] at h2
    change _ = sgn (prevLink l b) * sgn (b.1 l) + _ at h2
    revert h2
    cases b.2 l <;> simp
  refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rw [bond, hop, h1, h2, mul_zero, add_zero, mul_zero, add_zero]
    rfl
  · rw [hop]
    split_ifs with h3
    · rfl
    have h4 : ψ (hopBack l b) = 0 := by
      by_contra hc
      refine hj ((key _ hc (fun j j1 j2 ↦ ?_) j).trans (hW _ hc j))
      rw [hopBack, pseudoVal_eq, pseudoVal_eq, prevLink_flipLink_of_ne j2, flipLink_link_of_ne j1,
        prevLink_swapSites]
      change _ = _ + 2 * (((swapSites l b).2 j).toNat : ℤ)
      rw [swapSites_site_of_ne j1 j2]
      rfl
    rw [h4, mul_zero]

/-! ### The dimer configurations -/

/-- **A configuration of dimers**: Gauss's law `G_j = 1` holds, no two neighbouring links have the
value `-1`, and the last link has the value `1`. So the bosons are pairs on neighbouring sites, and
the link has the value `-1` exactly inside the pairs. -/
def IsDimer (b : Config L) : Prop :=
  (∀ j, gaussVal j b = 1 ∧ (prevLink j b = true ∨ b.1 j = true)) ∧
    ∀ j : Fin L, (j : ℕ) + 1 = L → b.1 j = true

instance (b : Config L) : Decidable (IsDimer b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The local form of Gauss's law for dimers: a site is occupied if exactly one of its links has the
value `-1`. -/
theorem site_eq {b : Config L} (hb : IsDimer b) (j : Fin L) :
    b.2 j = !(prevLink j b && b.1 j) ∧ (prevLink j b = true ∨ b.1 j = true) := by
  have h1 := hb.1 j
  rw [gaussVal_eq] at h1
  revert h1
  cases prevLink j b <;> cases b.1 j <;> cases b.2 j <;> simp [sgn]

omit [NeZero L] in
theorem local_iff (p s n : Bool) : (sgn (!n) * (sgn p * sgn s) = 1 ∧ (p = true ∨ s = true)) ↔
    (n = !(p && s) ∧ (p = true ∨ s = true)) := by
  cases p <;> cases s <;> cases n <;> simp [sgn]

theorem isDimer_iff (b : Config L) : IsDimer b ↔
    (∀ j, b.2 j = !(prevLink j b && b.1 j) ∧ (prevLink j b = true ∨ b.1 j = true)) ∧
      ∀ j : Fin L, (j : ℕ) + 1 = L → b.1 j = true := by
  rw [IsDimer]
  refine and_congr (forall_congr' fun j ↦ ?_) Iff.rfl
  rw [gaussVal_eq]
  exact local_iff _ _ _

/-- The weight `∏ (-r)^l` over the dimers `(l, l + 1)`. -/
def dimerWeight (r : ℝ) (b : Config L) : ℝ := ∏ j, if b.1 j then 1 else (-r) ^ (j : ℕ)

/-- The sum of `τˣ` over the links. -/
def linkSum (b : Config L) : ℤ := ∑ j, sgn (b.1 j)

/-- **The dimer state** with the ratio `r` of the hopping amplitudes and with `Σ_j τˣ_{j,j+1} = K`,
that is, with `L - K` bosons. -/
def dimerVec (r : ℝ) (K : ℤ) (b : Config L) : ℂ :=
  if IsDimer b ∧ linkSum b = K then (dimerWeight r b : ℂ) else 0

omit [NeZero L] in
theorem linkSum_flipLink (l : Fin L) (b : Config L) (hl : b.1 l = false) :
    linkSum (flipLink l b) = linkSum b + 2 := by
  rw [linkSum, linkSum, ← add_sum_erase _ _ (mem_univ l),
    ← add_sum_erase univ (fun j ↦ sgn (b.1 j)) (mem_univ l), flipLink_link_self, hl,
    sum_congr rfl fun j hj ↦ by rw [flipLink_link_of_ne (ne_of_mem_erase hj)]]
  simp only [sgn, Bool.not_false]
  ring

omit [NeZero L] in
theorem dimerWeight_flipLink (r : ℝ) (l : Fin L) (b : Config L) (hl : b.1 l = false) :
    dimerWeight r b = (-r) ^ (l : ℕ) * dimerWeight r (flipLink l b) := by
  rw [dimerWeight, dimerWeight, ← mul_prod_erase _ _ (mem_univ l),
    ← mul_prod_erase univ (fun j ↦ if (flipLink l b).1 j then (1 : ℝ) else (-r) ^ (j : ℕ))
      (mem_univ l), flipLink_link_self, hl,
    prod_congr rfl fun j hj ↦ by rw [← flipLink_link_of_ne (ne_of_mem_erase hj)]]
  simp

/-! ### The cancellation of the hops -/

/-- The configuration before the hop, site by site. -/
theorem hopBack_facts {l : Fin L} (hl : (l : ℕ) + 1 < L) (b : Config L) :
    ((hopBack l b).2 l = !b.2 l ∧ (hopBack l b).2 (l + 1) = !b.2 (l + 1) ∧
      ∀ j, j ≠ l → j ≠ l + 1 → (hopBack l b).2 j = b.2 j) ∧
    ((hopBack l b).1 l = !b.1 l ∧ ∀ j, j ≠ l → (hopBack l b).1 j = b.1 j) ∧
    (prevLink (l + 1) (hopBack l b) = !b.1 l) ∧
      ∀ j, j ≠ l + 1 → prevLink j (hopBack l b) = prevLink j b :=
  ⟨⟨swapSites_site_self hl b, swapSites_site_add_one l b, fun _ h1 h2 ↦
    swapSites_site_of_ne h1 h2 b⟩, ⟨flipLink_link_self l _, fun _ h1 ↦ flipLink_link_of_ne h1 _⟩,
    (prevLink_add_one hl _).trans (flipLink_link_self l _),
    fun _ h1 ↦ prevLink_flipLink_of_ne h1 _⟩

/-- **A pair of bosons at the distance two is reached from two dimers.** Let the site `p + 1` of `b`
be empty. If the hop from the left to `p + 2` starts at a dimer configuration, then the hop from the
right to `p` does, and conversely. In this case the links `p` and `p + 1` have the value `-1`. -/
theorem isDimer_hopBack_iff {b : Config L} {p : Fin L} (hp : (p : ℕ) + 2 < L)
    (hm : b.2 (p + 1) = false) :
    ((b.2 (p + 1 + 1) = true ∧ IsDimer (hopBack (p + 1) b)) ↔
      (b.2 p = true ∧ IsDimer (hopBack p b))) ∧
    (b.2 p = true → IsDimer (hopBack p b) → b.1 p = false ∧ b.1 (p + 1) = false) := by
  have hl1 : (p : ℕ) + 1 < L := by omega
  have v1 := val_add_one hl1
  have hl2 : ((p + 1 : Fin L) : ℕ) + 1 < L := by omega
  have v2 := val_add_one hl2
  have n1 : p + 1 ≠ p := add_one_ne hl1
  have n2 : p + 1 + 1 ≠ p + 1 := add_one_ne hl2
  have n3 : p + 1 + 1 ≠ p := fun e ↦ by
    have := congrArg Fin.val e
    omega
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩ := hopBack_facts hl1 b
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6, c7⟩ := hopBack_facts hl2 b
  have pm : prevLink (p + 1) b = b.1 p := prevLink_add_one hl1 b
  have pq : prevLink (p + 1 + 1) b = b.1 (p + 1) := prevLink_add_one hl2 b
  have nlast : ∀ j : Fin L, (j : ℕ) + 1 = L → j ≠ p ∧ j ≠ p + 1 := fun j hj ↦
    ⟨fun e ↦ by rw [e] at hj; omega, fun e ↦ by rw [e] at hj; omega⟩
  -- the values that follow from either side
  have left : b.2 (p + 1 + 1) = true → IsDimer (hopBack (p + 1) b) →
      b.1 (p + 1) = false ∧ b.1 (p + 1 + 1) = true ∧ b.1 p = false ∧ prevLink p b = true ∧
        b.2 p = true := fun h1 h2 ↦ by
    have e1 := site_eq h2 (p + 1 + 1)
    have e2 := site_eq h2 (p + 1)
    have e3 := site_eq h2 p
    rw [c2, c6, c5 _ n2, h1] at e1
    rw [c1, c7 _ n2.symm, c4, pm, hm] at e2
    rw [c3 p n1.symm n3.symm, c7 p n3.symm, c5 p n1.symm] at e3
    revert e1 e2 e3
    cases b.1 (p + 1) <;> cases b.1 (p + 1 + 1) <;> cases b.1 p <;> cases prevLink p b <;>
      cases b.2 p <;> simp
  have right : b.2 p = true → IsDimer (hopBack p b) →
      b.1 (p + 1) = false ∧ b.1 (p + 1 + 1) = true ∧ b.1 p = false ∧ prevLink p b = true ∧
        b.2 (p + 1 + 1) = true := fun h1 h2 ↦ by
    have e1 := site_eq h2 p
    have e2 := site_eq h2 (p + 1)
    have e3 := site_eq h2 (p + 1 + 1)
    rw [a1, a7 p n1.symm, a4, h1] at e1
    rw [a2, a6, a5 _ n1, hm] at e2
    rw [a3 _ n3 n2, a7 _ n2, a5 _ n3, pq] at e3
    revert e1 e2 e3
    cases b.1 (p + 1) <;> cases b.1 (p + 1 + 1) <;> cases b.1 p <;> cases prevLink p b <;>
      cases b.2 (p + 1 + 1) <;> simp
  refine ⟨⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩, fun h1 h2 ↦
    ⟨(right h1 h2).2.2.1, (right h1 h2).1⟩⟩
  · obtain ⟨d1, d2, d3, d4, d5⟩ := left h1 h2
    refine ⟨d5, (isDimer_iff _).mpr ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩⟩
    · by_cases j1 : j = p
      · rw [j1, a1, a7 p n1.symm, a4, d3, d4, d5]
        simp
      by_cases j2 : j = p + 1
      · rw [j2, a2, a6, a5 _ n1, hm, d1, d3]
        simp
      by_cases j3 : j = p + 1 + 1
      · rw [j3, a3 _ n3 n2, a7 _ n2, a5 _ n3, pq, d1, d2, h1]
        simp
      have e := site_eq h2 j
      rwa [c3 j j2 j3, c7 j j3, c5 j j2, ← a3 j j1 j2, ← a7 j j2, ← a5 j j1] at e
    · obtain ⟨j1, j2⟩ := nlast j hj
      have e := ((isDimer_iff _).mp h2).2 j hj
      rwa [c5 j j2, ← a5 j j1] at e
  · obtain ⟨d1, d2, d3, d4, d5⟩ := right h1 h2
    refine ⟨d5, (isDimer_iff _).mpr ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩⟩
    · by_cases j1 : j = p
      · rw [j1, c3 p n1.symm n3.symm, c7 p n3.symm, c5 p n1.symm, d3, d4, h1]
        simp
      by_cases j2 : j = p + 1
      · rw [j2, c1, c7 _ n2.symm, c4, pm, hm, d1, d3]
        simp
      by_cases j3 : j = p + 1 + 1
      · rw [j3, c2, c6, c5 _ n2, d1, d2, d5]
        simp
      have e := site_eq h2 j
      rwa [a3 j j1 j2, a7 j j2, a5 j j1, ← c3 j j2 j3, ← c7 j j3, ← c5 j j2] at e
    · obtain ⟨j1, j2⟩ := nlast j hj
      have e := ((isDimer_iff _).mp h2).2 j hj
      rwa [a5 j j1, ← c5 j j2] at e

omit [NeZero L] in
/-- The amplitude of a hop to the right, from the dimer on the left. -/
theorem hopAmp_of_right {l : Fin L} {b : Config L} (h1 : b.1 l = false) (h2 : b.2 l = false) :
    hopAmp J α₁ α₂ lam l b = J - lam * (α₁ - α₂) / 2 := by
  rw [hopAmp, h1, h2]
  simp [sgn]
  ring

omit [NeZero L] in
/-- The amplitude of a hop to the left, from the dimer on the right. -/
theorem hopAmp_of_left {l : Fin L} {b : Config L} (h1 : b.1 l = false) (h2 : b.2 l = true) :
    hopAmp J α₁ α₂ lam l b = J + lam * (α₁ - α₂) / 2 := by
  rw [hopAmp, h1, h2]
  simp [sgn]

/-- The part of the hop on the bond `l` that arrives at `l + 1` and leaves `l` empty. -/
def hopRight (J α₁ α₂ lam : ℝ) (l : Fin L) (ψ : Config L → ℂ) (b : Config L) : ℂ :=
  if b.2 l = false ∧ b.2 (l + 1) = true then (hopAmp J α₁ α₂ lam l b : ℂ) * ψ (hopBack l b) else 0

/-- The part of the hop on the bond `l` that arrives at `l` and leaves `l + 1` empty. -/
def hopLeft (J α₁ α₂ lam : ℝ) (l : Fin L) (ψ : Config L → ℂ) (b : Config L) : ℂ :=
  if b.2 l = true ∧ b.2 (l + 1) = false then (hopAmp J α₁ α₂ lam l b : ℂ) * ψ (hopBack l b) else 0

theorem hop_eq_add (l : Fin L) (ψ : Config L → ℂ) (b : Config L) :
    hop J α₁ α₂ lam l ψ b = hopRight J α₁ α₂ lam l ψ b + hopLeft J α₁ α₂ lam l ψ b := by
  rw [hop, hopRight, hopLeft]
  cases b.2 l <;> cases b.2 (l + 1) <;> simp

/-- **Two dimer configurations that differ by the shift of one dimer by one site** have the ratio
`-r` of their amplitudes. -/
theorem dimerVec_hopBack {r : ℝ} (hr : r ≠ 0) (K : ℤ) {p : Fin L} (hp : (p : ℕ) + 2 < L)
    {b : Config L} (h1 : b.2 p = true) (hm : b.2 (p + 1) = false) (h3 : b.2 (p + 1 + 1) = true) :
    dimerVec r K (hopBack p b) = ((-r : ℝ) : ℂ) * dimerVec r K (hopBack (p + 1) b) := by
  obtain ⟨hiff, h2⟩ := isDimer_hopBack_iff hp hm
  by_cases hd : IsDimer (hopBack p b)
  · obtain ⟨s1, s2⟩ := h2 h1 hd
    have hd' := (hiff.mpr ⟨h1, hd⟩).2
    have e1 := dimerWeight_flipLink r p b s1
    have e2 := dimerWeight_flipLink r (p + 1) b s2
    have w1 : dimerWeight r (hopBack p b) = dimerWeight r (flipLink p b) := rfl
    have w2 : dimerWeight r (hopBack (p + 1) b) = dimerWeight r (flipLink (p + 1) b) := rfl
    have k1 : linkSum (hopBack p b) = linkSum b + 2 := linkSum_flipLink p b s1
    have k2 : linkSum (hopBack (p + 1) b) = linkSum b + 2 := linkSum_flipLink (p + 1) b s2
    rw [dimerVec, dimerVec, k1, k2]
    simp only [hd, hd', true_and]
    split_ifs
    · rw [w1, w2]
      rw [val_add_one (by omega), pow_succ, e1] at e2
      have e3 : dimerWeight r (flipLink p b) = -r * dimerWeight r (flipLink (p + 1) b) := by
        refine mul_left_cancel₀ (pow_ne_zero (p : ℕ) (neg_ne_zero.mpr hr)) ?_
        rw [e2]
        ring
      rw [e3]
      push_cast
      ring
    · simp
  · have hd' : ¬IsDimer (hopBack (p + 1) b) := fun h ↦ hd (hiff.mp ⟨h3, h⟩).2
    simp [dimerVec, hd, hd']

/-- **The hops from two neighbouring dimer configurations cancel.** Let `r` be the ratio of the
amplitudes of the hops to the right and to the left. -/
theorem hopRight_add_hopLeft {r : ℝ} (hr : r ≠ 0)
    (hrat : J - lam * (α₁ - α₂) / 2 = r * (J + lam * (α₁ - α₂) / 2)) (K : ℤ) {p : Fin L}
    (hp : (p : ℕ) + 2 < L) (b : Config L) :
    hopRight J α₁ α₂ lam (p + 1) (dimerVec r K) b + hopLeft J α₁ α₂ lam p (dimerVec r K) b = 0 := by
  rw [hopRight, hopLeft]
  by_cases hm : b.2 (p + 1) = false
  swap
  · simp [hm]
  obtain ⟨h1, h2⟩ := isDimer_hopBack_iff hp hm
  simp only [hm, true_and, and_true]
  by_cases hd : b.2 p = true ∧ IsDimer (hopBack p b)
  · obtain ⟨s1, s2⟩ := h2 hd.1 hd.2
    have hd' := h1.mpr hd
    rw [ite_eq_left hd.1, ite_eq_left hd'.1, hopAmp_of_right s2 hm, hopAmp_of_left s1 hd.1,
      dimerVec_hopBack hr K hp hd.1 hm hd'.1, hrat]
    push_cast
    ring
  · have hd' := mt h1.mp hd
    have z1 : (if b.2 p = true then (hopAmp J α₁ α₂ lam p b : ℂ) * dimerVec r K (hopBack p b)
        else 0) = 0 := by
      split_ifs with h3
      · rw [dimerVec, ite_eq_right fun h ↦ hd ⟨h3, h.1⟩, mul_zero]
      · rfl
    have z2 : (if b.2 (p + 1 + 1) = true then (hopAmp J α₁ α₂ lam (p + 1) b : ℂ) *
        dimerVec r K (hopBack (p + 1) b) else 0) = 0 := by
      split_ifs with h3
      · rw [dimerVec, ite_eq_right fun h ↦ hd' ⟨h3, h.1⟩, mul_zero]
      · rfl
    rw [z1, z2, add_zero]

/-- A sum over the bonds in which every site cancels the terms of its two bonds. -/
theorem sum_bonds_eq_zero {R S : Fin L → ℂ} (h0 : 1 < L → R 0 = 0)
    (hlast : ∀ p : Fin L, (p : ℕ) + 2 = L → S p = 0)
    (hpair : ∀ p : Fin L, (p : ℕ) + 2 < L → R (p + 1) + S p = 0) :
    ∑ l : Fin L, (if (l : ℕ) + 1 < L then R l + S l else 0) = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have e : ∀ l : Fin (M + 1), (if (l : ℕ) + 1 < M + 1 then R l + S l else 0) =
      (if (l : ℕ) + 1 < M + 1 then R l else 0) + if (l : ℕ) + 1 < M + 1 then S l else 0 :=
    fun l ↦ by split_ifs <;> simp
  rw [sum_congr rfl fun l _ ↦ e l, sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc
    (f := fun l : Fin (M + 1) ↦ if (l : ℕ) + 1 < M + 1 then S l else 0)]
  have e0 : (if ((0 : Fin (M + 1)) : ℕ) + 1 < M + 1 then R 0 else 0) = 0 := by
    split_ifs with h
    · exact h0 (by simpa using h)
    · rfl
  have e1 : (if ((Fin.last M : Fin (M + 1)) : ℕ) + 1 < M + 1 then S (Fin.last M) else 0) = 0 :=
    ite_eq_right (by simp)
  rw [e0, e1, zero_add, add_zero, ← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  have hi1 : (i.castSucc : ℕ) + 1 < M + 1 := by simp
  have hi : i.succ = i.castSucc + 1 := Fin.ext (by rw [val_add_one hi1]; rfl)
  rw [ite_eq_left hi1]
  split_ifs with h2
  · rw [hi]
    refine hpair _ ?_
    simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢
    omega
  · rw [zero_add]
    refine hlast _ ?_
    have := i.isLt
    simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢
    omega

theorem isDimer_of_ne_zero {r : ℝ} {K : ℤ} {b : Config L} (h : dimerVec r K b ≠ 0) :
    IsDimer b ∧ linkSum b = K := by
  by_contra h1
  exact h (ite_eq_right h1)

theorem pseudoVal_of_dimer {r : ℝ} {K : ℤ} (c : Config L) (h : dimerVec r K c ≠ 0) (j : Fin L) :
    pseudoVal j c = 1 :=
  (pseudoVal_eq_one_iff j c).mpr ((isDimer_of_ne_zero h).1.1 j).1

theorem hopRight_zero (hL : 1 < L) (r : ℝ) (K : ℤ) (b : Config L) :
    hopRight J α₁ α₂ lam 0 (dimerVec r K) b = 0 := by
  rw [hopRight]
  split_ifs with h
  swap
  · rfl
  have hl : ((0 : Fin L) : ℕ) + 1 < L := by simpa using hL
  obtain ⟨⟨a1, a2, -⟩, -, a6, a7⟩ := hopBack_facts hl b
  have hz : dimerVec r K (hopBack 0 b) = 0 := by
    by_contra hc
    have hd := (isDimer_of_ne_zero hc).1
    have e1 := site_eq hd 0
    have e2 := site_eq hd (0 + 1)
    have hp : prevLink 0 (hopBack 0 b) = true := by simp [prevLink]
    rw [a1, hp, h.1] at e1
    rw [a2, prevLink_add_one hl, h.2] at e2
    revert e1 e2
    cases (hopBack 0 b).1 0 <;> simp
  rw [hz, mul_zero]

theorem hopLeft_last {p : Fin L} (hp : (p : ℕ) + 2 = L) (r : ℝ) (K : ℤ) (b : Config L) :
    hopLeft J α₁ α₂ lam p (dimerVec r K) b = 0 := by
  rw [hopLeft]
  split_ifs with h
  swap
  · rfl
  have hl : (p : ℕ) + 1 < L := by omega
  obtain ⟨⟨a1, a2, -⟩, -⟩ := hopBack_facts hl b
  have hz : dimerVec r K (hopBack p b) = 0 := by
    by_contra hc
    have hd := (isDimer_of_ne_zero hc).1
    have e1 := site_eq hd p
    have e2 := site_eq hd (p + 1)
    have e3 := ((isDimer_iff _).mp hd).2 (p + 1) (by rw [val_add_one hl]; omega)
    rw [a1, h.1] at e1
    rw [a2, prevLink_add_one hl, h.2, e3] at e2
    revert e1 e2
    cases (hopBack p b).1 p <;> simp
  rw [hz, mul_zero]

/-- **The hops cancel on the dimer state.** -/
theorem sum_hop_dimerVec (hL : 1 < L) {r : ℝ} (hr : r ≠ 0)
    (hrat : J - lam * (α₁ - α₂) / 2 = r * (J + lam * (α₁ - α₂) / 2)) (K : ℤ) (b : Config L) :
    ∑ l : Fin L, (if (l : ℕ) + 1 < L then hop J α₁ α₂ lam l (dimerVec r K) b else 0) = 0 := by
  simp only [hop_eq_add]
  exact sum_bonds_eq_zero (fun _ ↦ hopRight_zero hL r K b) (fun p hp ↦ hopLeft_last hp r K b)
    fun p hp ↦ hopRight_add_hopLeft hr hrat K hp b

/-! ### The dimer state next to a violation of Gauss's law -/

/-- The links `0` and `1` flipped. -/
def flipFirst (b : Config L) : Config L := flipLink 0 (flipLink 1 b)

/-- **The state with `G = -1` at the first and the third site.** The first two sites are occupied
and the third is empty, the first three links have the values `1`, `-1`, `1`, and dimers follow. -/
def violatedVec (r : ℝ) (K : ℤ) (b : Config L) : ℂ :=
  if b.1 0 = true ∧ b.1 1 = false ∧ b.2 (1 + 1) = false then dimerVec r K (flipFirst b) else 0

/-- The values of the pseudogenerators in `violatedVec`. -/
def violatedVal (j : Fin L) : ℤ := if j = 0 then 3 else if j = 1 + 1 then -1 else 1

/-- The numbers of the first sites. -/
theorem val_first (hL : 3 ≤ L) : ((0 : Fin L) : ℕ) = 0 ∧ ((1 : Fin L) : ℕ) = 1 ∧
    ((1 + 1 : Fin L) : ℕ) = 2 := by
  have h1 : ((1 : Fin L) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, h1, by rw [val_add_one (by omega), h1]⟩

theorem ne_first (hL : 3 ≤ L) : (1 : Fin L) ≠ 0 ∧ (1 + 1 : Fin L) ≠ 0 ∧ (1 + 1 : Fin L) ≠ 1 := by
  obtain ⟨h0, h1, h2⟩ := val_first hL
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;> have := congrArg Fin.val e <;> omega

/-- The links after the first two are flipped. -/
theorem flipFirst_facts (hL : 3 ≤ L) (b : Config L) :
    (flipFirst b).2 = b.2 ∧ (flipFirst b).1 0 = !b.1 0 ∧ (flipFirst b).1 1 = !b.1 1 ∧
      (∀ j, j ≠ 0 → j ≠ 1 → (flipFirst b).1 j = b.1 j) ∧ prevLink 0 (flipFirst b) = true ∧
      prevLink 1 (flipFirst b) = !b.1 0 ∧ prevLink (1 + 1) (flipFirst b) = !b.1 1 ∧
      ∀ j, j ≠ 1 → j ≠ 1 + 1 → prevLink j (flipFirst b) = prevLink j b := by
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  have l0 : (flipFirst b).1 0 = !b.1 0 := by
    rw [flipFirst, flipLink_link_self, flipLink_link_of_ne n1.symm]
  have l1 : (flipFirst b).1 1 = !b.1 1 := by
    rw [flipFirst, flipLink_link_of_ne n1, flipLink_link_self]
  refine ⟨rfl, l0, l1, fun j j0 j1 ↦ ?_, by simp [prevLink], ?_, ?_, fun j j1 j2 ↦ ?_⟩
  · rw [flipFirst, flipLink_link_of_ne j0, flipLink_link_of_ne j1]
  · have h := prevLink_add_one (l := (0 : Fin L)) (by omega) (flipFirst b)
    rwa [zero_add, l0] at h
  · rw [prevLink_add_one (by omega), l1]
  · rw [flipFirst, prevLink_flipLink_of_ne (by rwa [zero_add]), prevLink_flipLink_of_ne j2]

/-- The first sites of a configuration in `violatedVec`. -/
theorem violated_facts (hL : 3 ≤ L) {r : ℝ} {K : ℤ} {c : Config L} (h : violatedVec r K c ≠ 0) :
    (c.1 0 = true ∧ c.1 1 = false ∧ c.1 (1 + 1) = true) ∧
      (c.2 0 = true ∧ c.2 1 = true ∧ c.2 (1 + 1) = false) ∧ dimerVec r K (flipFirst c) ≠ 0 := by
  have h1 : c.1 0 = true ∧ c.1 1 = false ∧ c.2 (1 + 1) = false := by
    by_contra h2
    exact h (ite_eq_right h2)
  rw [violatedVec, ite_eq_left h1] at h
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨s1, s2, s3⟩ := h1
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, -⟩ := flipFirst_facts hL c
  have hd := (isDimer_of_ne_zero h).1
  have e0 := site_eq hd 0
  have e1 := site_eq hd 1
  have e2 := site_eq hd (1 + 1)
  rw [f0, f1, f4, s1] at e0
  rw [f0, f2, f5, s1, s2] at e1
  rw [f0, f3 _ n2 n3, f6, s2, s3] at e2
  refine ⟨⟨s1, s2, ?_⟩, ⟨by simpa using e0.1, by simpa using e1.1, s3⟩, h⟩
  simpa using e2.1

theorem pseudoVal_of_violated (hL : 3 ≤ L) {r : ℝ} {K : ℤ} (c : Config L)
    (h : violatedVec r K c ≠ 0) (j : Fin L) : pseudoVal j c = violatedVal j := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, hd⟩ := violated_facts hL h
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := flipFirst_facts hL c
  rw [violatedVal]
  by_cases j0 : j = 0
  · rw [ite_eq_left j0, j0, pseudoVal_eq, s1, s4, prevLink, ite_eq_left v0]
    rfl
  by_cases j2 : j = 1 + 1
  · rw [ite_eq_right j0, ite_eq_left j2, j2, pseudoVal_eq, s3, s6, prevLink_add_one (by omega), s2]
    rfl
  rw [ite_eq_right j0, ite_eq_right j2]
  by_cases j1 : j = 1
  · have h := prevLink_add_one (l := (0 : Fin L)) (by omega) c
    rw [zero_add, s1] at h
    rw [j1, pseudoVal_eq, h, s2, s5]
    rfl
  rw [← pseudoVal_of_dimer _ hd j, pseudoVal_eq, pseudoVal_eq, f7 j j1 j2, f3 j j0 j1, f0]

theorem flipFirst_hopBack (hL : 3 ≤ L) {l : Fin L} (hl : 3 ≤ (l : ℕ)) (b : Config L) :
    flipFirst (hopBack l b) = hopBack l (flipFirst b) := by
  obtain ⟨v0, v1, v2⟩ := val_first hL
  have l0 : l ≠ 0 := fun e ↦ by rw [e] at hl; omega
  have l1 : l ≠ 1 := fun e ↦ by rw [e] at hl; omega
  obtain ⟨n1, -, -⟩ := ne_first hL
  refine Prod.ext (funext fun j ↦ ?_) rfl
  obtain ⟨-, f1, f2, f3, -⟩ := flipFirst_facts hL (hopBack l b)
  obtain ⟨-, g1, g2, g3, -⟩ := flipFirst_facts hL b
  have k : ∀ (x : Config L) (i : Fin L), i ≠ l → (hopBack l x).1 i = x.1 i :=
    fun x i hi ↦ flipLink_link_of_ne hi _
  have k' : ∀ x : Config L, (hopBack l x).1 l = !x.1 l := fun x ↦ flipLink_link_self l _
  by_cases j0 : j = 0
  · rw [j0, f1, k _ _ l0.symm, k _ _ l0.symm, g1]
  by_cases j1 : j = 1
  · rw [j1, f2, k _ _ l1.symm, k _ _ l1.symm, g2]
  rw [f3 j j0 j1]
  by_cases jl : j = l
  · rw [jl, k', k', g3 l l0 l1]
  · rw [k _ _ jl, k _ _ jl, g3 j j0 j1]

/-- Beyond the first three sites the hops act on `violatedVec` as on the dimer state. -/
theorem hop_violatedVec (hL : 3 ≤ L) (r : ℝ) (K : ℤ) {l : Fin L} (hl : 3 ≤ (l : ℕ))
    (hl' : (l : ℕ) + 1 < L) (b : Config L) :
    violatedVec r K (hopBack l b) = if b.1 0 = true ∧ b.1 1 = false ∧ b.2 (1 + 1) = false then
      dimerVec r K (hopBack l (flipFirst b)) else 0 := by
  obtain ⟨v0, v1, v2⟩ := val_first hL
  have l0 : (0 : Fin L) ≠ l := fun e ↦ by rw [← e] at hl; omega
  have l1 : (1 : Fin L) ≠ l := fun e ↦ by rw [← e] at hl; omega
  have l2 : (1 + 1 : Fin L) ≠ l := fun e ↦ by rw [← e] at hl; omega
  have l3 : (1 + 1 : Fin L) ≠ l + 1 := fun e ↦ by
    have := congrArg Fin.val e
    rw [val_add_one hl'] at this
    omega
  obtain ⟨⟨-, -, a3⟩, ⟨-, a5⟩, -⟩ := hopBack_facts hl' b
  rw [violatedVec, a5 0 l0, a5 1 l1, a3 _ l2 l3, flipFirst_hopBack hL hl]

/-- **The hops cancel on `violatedVec`**, at the configurations with its values of the
pseudogenerators. The hop between the third and the fourth site changes the pseudogenerators. -/
theorem sum_hop_violatedVec (hL : 3 ≤ L) {r : ℝ} (hr : r ≠ 0)
    (hrat : J - lam * (α₁ - α₂) / 2 = r * (J + lam * (α₁ - α₂) / 2)) (K : ℤ) (b : Config L)
    (hb : ∀ j, pseudoVal j b = violatedVal j) :
    ∑ l : Fin L, (if (l : ℕ) + 1 < L then hop J α₁ α₂ lam l (violatedVec r K) b else 0) = 0 := by
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  -- the third site is empty
  have b2 : b.2 (1 + 1) = false := by
    have h := hb (1 + 1)
    rw [violatedVal, ite_eq_right n2, ite_eq_left rfl, pseudoVal_eq] at h
    revert h
    cases prevLink (1 + 1) b <;> cases b.1 (1 + 1) <;> cases b.2 (1 + 1) <;> simp [sgn]
  -- the bonds of the first three sites
  have first : ∀ l : Fin L, (l : ℕ) + 1 < L → (l : ℕ) < 3 →
      hopRight J α₁ α₂ lam l (violatedVec r K) b = 0 ∧
        hopLeft J α₁ α₂ lam l (violatedVec r K) b = 0 := fun l hl hl3 ↦ by
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := hopBack_facts hl b
    have hv := val_add_one hl
    by_cases hc : violatedVec r K (hopBack l b) = 0
    · simp [hopRight, hopLeft, hc]
    obtain ⟨-, ⟨s4, s5, s6⟩, -⟩ := violated_facts hL hc
    have hl0 : (l : ℕ) = 0 ∨ (l : ℕ) = 1 ∨ (l : ℕ) = 2 := by omega
    rcases hl0 with h | h | h
    · obtain rfl : l = 0 := Fin.ext (h.trans v0.symm)
      rw [zero_add] at a2
      rw [a1] at s4
      rw [a2] at s5
      rw [hopRight, hopLeft, zero_add]
      revert s4 s5
      cases b.2 0 <;> cases b.2 1 <;> simp
    · obtain rfl : l = 1 := Fin.ext (h.trans v1.symm)
      rw [a2, b2] at s6
      exact absurd s6 (by decide)
    · obtain rfl : l = 1 + 1 := Fin.ext (h.trans v2.symm)
      rw [a1, b2] at s6
      exact absurd s6 (by decide)
  have amp : ∀ l : Fin L, 3 ≤ (l : ℕ) →
      hopAmp J α₁ α₂ lam l (flipFirst b) = hopAmp J α₁ α₂ lam l b := fun l hl ↦ by
    have l0 : l ≠ 0 := fun e ↦ by rw [e] at hl; omega
    have l1 : l ≠ 1 := fun e ↦ by rw [e] at hl; omega
    obtain ⟨f0, -, -, f3, -⟩ := flipFirst_facts hL b
    rw [hopAmp, hopAmp, f3 l l0 l1, f0]
  have far : ∀ l : Fin L, 3 ≤ (l : ℕ) → (l : ℕ) + 1 < L →
      hopRight J α₁ α₂ lam l (violatedVec r K) b =
        (if b.1 0 = true ∧ b.1 1 = false ∧ b.2 (1 + 1) = false then
          hopRight J α₁ α₂ lam l (dimerVec r K) (flipFirst b) else 0) ∧
      hopLeft J α₁ α₂ lam l (violatedVec r K) b =
        if b.1 0 = true ∧ b.1 1 = false ∧ b.2 (1 + 1) = false then
          hopLeft J α₁ α₂ lam l (dimerVec r K) (flipFirst b) else 0 := fun l hl hl' ↦ by
    have hf : (flipFirst b).2 = b.2 := rfl
    simp only [hopRight, hopLeft, hop_violatedVec hL r K hl hl', amp l hl, hf]
    constructor <;> split_ifs <;> simp
  simp only [hop_eq_add]
  refine sum_bonds_eq_zero (fun h1 ↦ (first 0 (by omega) (by omega)).1) (fun p hp ↦ ?_)
    fun p hp ↦ ?_
  · by_cases h3 : (p : ℕ) < 3
    · exact (first p (by omega) h3).2
    rw [(far p (by omega) (by omega)).2, hopLeft_last hp]
    simp
  · have hv := val_add_one (l := p) (by omega)
    rcases lt_trichotomy (p : ℕ) 2 with h3 | h3 | h3
    · rw [(first (p + 1) (by omega) (by omega)).1, (first p (by omega) (by omega)).2, add_zero]
    · -- the third site is empty and its links have the value `1`
      rw [(first p (by omega) (by omega)).2, add_zero, hopRight]
      split_ifs with h
      swap
      · rfl
      obtain rfl : p = 1 + 1 := Fin.ext (h3.trans v2.symm)
      have hl : ((1 + 1 + 1 : Fin L) : ℕ) + 1 < L := by omega
      obtain ⟨⟨a1, a2, -⟩, -⟩ := hopBack_facts hl b
      by_cases hc : violatedVec r K (hopBack (1 + 1 + 1) b) = 0
      · rw [hc, mul_zero]
      obtain ⟨⟨-, -, s3⟩, -, hd⟩ := violated_facts hL hc
      set x := hopBack (1 + 1 + 1) b
      obtain ⟨f0, -, -, f3, -⟩ := flipFirst_facts hL x
      have hd := (isDimer_of_ne_zero hd).1
      have e1 := site_eq hd (1 + 1 + 1)
      have e2 := site_eq hd (1 + 1 + 1 + 1)
      rw [f0, a1, h.1, prevLink_add_one (by omega), f3 _ n2 n3, s3] at e1
      rw [f0, a2, h.2, prevLink_add_one hl] at e2
      revert e1 e2
      cases (flipFirst x).1 (1 + 1 + 1) <;> simp
    · rw [(far (p + 1) (by omega) (by omega)).1, (far p (by omega) (by omega)).2]
      split_ifs
      · exact hopRight_add_hopLeft hr hrat K hp _
      · simp

/-! ### Numbers of bosons -/

omit [NeZero L] in
theorem flipLink_flipLink (l : Fin L) (b : Config L) : flipLink l (flipLink l b) = b := by
  refine Prod.ext ?_ rfl
  simp [flipLink]

omit [NeZero L] in
theorem flipLink_comm {l m : Fin L} (h : l ≠ m) (b : Config L) :
    flipLink l (flipLink m b) = flipLink m (flipLink l b) := by
  refine Prod.ext ?_ rfl
  simp [flipLink, h, h.symm, Function.update_comm h]

theorem flipFirst_flipFirst (hL : 3 ≤ L) (b : Config L) : flipFirst (flipFirst b) = b := by
  rw [flipFirst, flipFirst, flipLink_comm (ne_first hL).1, flipLink_flipLink, flipLink_flipLink]

theorem linkSum_of_violated (hL : 3 ≤ L) {r : ℝ} {K : ℤ} {c : Config L}
    (h : violatedVec r K c ≠ 0) : linkSum c = K := by
  obtain ⟨⟨s1, s2, -⟩, -, hd⟩ := violated_facts hL h
  have e1 := (isDimer_of_ne_zero hd).2
  have e2 := linkSum_flipLink 1 c s2
  have e3 := linkSum_flipLink 0 (flipFirst c) (by rw [(flipFirst_facts hL c).2.1, s1]; rfl)
  rw [flipFirst, flipLink_flipLink] at e3
  rw [flipFirst] at e1
  omega

/-- **The number of bosons of a dimer configuration** is twice the number of dimers. -/
theorem bosons_of_isDimer {b : Config L} (hb : IsDimer b) : (bosons b : ℤ) = L - linkSum b := by
  have h1 : ∀ j, (((b.2 j).toNat : ℕ) : ℤ) =
      (1 - sgn (prevLink j b)) / 2 + (1 - sgn (b.1 j)) / 2 := fun j ↦ by
    obtain ⟨e1, e2⟩ := site_eq hb j
    rw [e1]
    revert e2
    cases prevLink j b <;> cases b.1 j <;> simp [sgn]
  have h2 : ∑ j, (1 - sgn (prevLink j b)) / 2 = ∑ j, (1 - sgn (b.1 j)) / 2 := by
    obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun j ↦ (1 - sgn (b.1 j)) / 2),
      ((isDimer_iff b).mp hb).2 (Fin.last M) (by simp), add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ ↦ ?_) (by simp [prevLink, sgn])
    have hi1 : (i.castSucc : ℕ) + 1 < M + 1 := by simp
    have hi : i.succ = i.castSucc + 1 := Fin.ext (by rw [val_add_one hi1]; rfl)
    rw [hi, prevLink_add_one hi1]
  have h3 : ∀ j, 2 * ((1 - sgn (b.1 j)) / 2) = 1 - sgn (b.1 j) := fun j ↦ by
    cases b.1 j <;> rfl
  rw [bosons, Nat.cast_sum, sum_congr rfl fun j _ ↦ h1 j, sum_add_distrib, h2, ← two_mul, mul_sum,
    sum_congr rfl fun j _ ↦ h3 j, sum_sub_distrib, linkSum]
  simp

/-- The dimers `(0, 1)`, `(3, 4)`, `(5, 6)`, …, with `N` bosons. -/
def exampleDimer (L N : ℕ) [NeZero L] : Config L :=
  let s : Fin L → Bool := fun j ↦
    decide ¬((j : ℕ) = 0 ∨ 3 ≤ (j : ℕ) ∧ (j : ℕ) % 2 = 1 ∧ (j : ℕ) < N)
  (s, fun j ↦ !((if (j : ℕ) = 0 then true else s (j - 1)) && s j))

theorem isDimer_exampleDimer {N : ℕ} (hN : N < L) (hL : 3 ≤ L) :
    IsDimer (exampleDimer L N) := by
  refine (isDimer_iff _).mpr ⟨fun j ↦ ⟨rfl, ?_⟩, fun j hj ↦ ?_⟩
  · rw [prevLink]
    split_ifs with h0
    · exact Or.inl rfl
    have h1 : ((j - 1 : Fin L) : ℕ) = j - 1 := by
      have h2 := val_add_one (l := j - 1) (by
        by_contra h3
        have h4 : ((j - 1 : Fin L) : ℕ) = L - 1 := by have := (j - 1).isLt; omega
        have h5 : j - 1 + 1 = (0 : Fin L) := Fin.ext (by
          rw [Fin.val_add, h4, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L),
            Nat.sub_add_cancel (by omega), Nat.mod_self]
          rfl)
        rw [sub_add_cancel] at h5
        exact h0 (congrArg Fin.val h5))
      rw [sub_add_cancel] at h2
      omega
    simp only [exampleDimer, h1, decide_eq_true_eq]
    omega
  · simp only [exampleDimer, decide_eq_true_eq]
    omega

theorem linkSum_exampleDimer {N : ℕ} (hN : N < L) (hE : Even N) (h2 : 2 ≤ N) :
    linkSum (exampleDimer L N) = L - N := by
  obtain ⟨k, rfl⟩ := hE
  let g : Fin k → Fin L := fun i ↦ ⟨if (i : ℕ) = 0 then 0 else 2 * i + 1, by
    have := i.isLt
    split_ifs <;> omega⟩
  have hg : Function.Injective g := fun i j h ↦ by
    have h1 := congrArg Fin.val h
    simp only [g] at h1
    refine Fin.ext ?_
    split_ifs at h1 <;> omega
  have h1 : ∀ j : Fin L, sgn ((exampleDimer L (k + k)).1 j) =
      1 - if j ∈ univ.image g then 2 else 0 := fun j ↦ by
    have h3 : j ∈ univ.image g ↔
        ((j : ℕ) = 0 ∨ 3 ≤ (j : ℕ) ∧ (j : ℕ) % 2 = 1 ∧ (j : ℕ) < k + k) := by
      simp only [mem_image, mem_univ, true_and, g, Fin.ext_iff]
      constructor
      · rintro ⟨i, hi⟩
        have := i.isLt
        split_ifs at hi <;> omega
      · intro h
        refine ⟨⟨(j : ℕ) / 2, by omega⟩, ?_⟩
        simp only
        split_ifs <;> omega
    by_cases h4 : (j : ℕ) = 0 ∨ 3 ≤ (j : ℕ) ∧ (j : ℕ) % 2 = 1 ∧ (j : ℕ) < k + k
    · have h5 : (exampleDimer L (k + k)).1 j = false := decide_eq_false (not_not.mpr h4)
      rw [h5, ite_eq_left (h3.mpr h4)]
      rfl
    · have h5 : (exampleDimer L (k + k)).1 j = true := decide_eq_true h4
      rw [h5, ite_eq_right (mt h3.mp h4)]
      rfl
  rw [linkSum, sum_congr rfl fun j _ ↦ h1 j, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, sum_const, card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  simp
  ring

/-- **The violated sector is not empty** for an even number `N ≥ 2` of bosons on more than `N`
sites. -/
theorem exists_violatedVec_ne_zero (hL : 3 ≤ L) {N : ℕ} (hN : N < L) (hE : Even N) (h2 : 2 ≤ N)
    {r : ℝ} (hr : r ≠ 0) : ∃ b : Config L, violatedVec r (L - N) b ≠ 0 := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨v0, v1, v2⟩ := val_first hL
  set d := exampleDimer L N with hd
  have s0 : d.1 0 = false := by simp [hd, exampleDimer]
  have s1 : d.1 1 = true := by
    simp only [hd, exampleDimer, v1]
    simp
  have s2 : d.1 (1 + 1) = true := by
    simp only [hd, exampleDimer, v2]
    simp
  have e2 : d.2 (1 + 1) = false := by
    rw [(site_eq (isDimer_exampleDimer hN hL) (1 + 1)).1, ← hd, prevLink_add_one (by omega), s1, s2]
    rfl
  refine ⟨flipFirst d, ?_⟩
  obtain ⟨f0, f1, f2, -⟩ := flipFirst_facts hL d
  rw [violatedVec, f0, f1, f2, s0, s1, e2, flipFirst_flipFirst hL, ite_eq_left ⟨rfl, rfl, rfl⟩,
    dimerVec, ite_eq_left ⟨isDimer_exampleDimer hN hL, linkSum_exampleDimer hN hE h2⟩]
  refine Complex.ofReal_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (neg_ne_zero.mpr hr)

end Z2Pseudogenerator

end LGT

end
