/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.Resonance

/-!
# Product states that leave their sector under the Stark gauge protection, for every length

For the `ℤ₂` gauge theory with the Stark gauge protection `V Σ_j j (W_j - 1)` of Lang, Hauke,
Knolle, Grusdt and Halimeh, arXiv:2203.01338v3 (`LGTLean/Models/Z2Stark/Defs.lean`), this file
gives a product state with two bosons, for every number `L ≥ 6` of sites, on the ring and on the
open chain, whose leaving probability is at least a constant at times of the order `V`, however
large `V` is (`LGT.Z2Stark.exists_le_leaving_twoBosons`). So the `W_j` are not conserved for
indefinite times.

**The resonance.** Counting the sites from `1`, the bosons are at the sites `2` and `6`, and `τˣ`
has the value `-1` on the links `(1,2)` and `(2,3)` and the value `1` on the other links. Then
`W = (-1, 3, -1, 1, 1, 3, 1, …)`, no bond is free, and the state is an eigenvector of the part of
`H₀ + λ H₁` that commutes with the protection. The sector
`W = (1, -1, 1, 1, 1, 3, 1, …)` is on the same level, because the change of the `W_j` is
`(2, -4, 2, 0, …)` and `1 · 2 - 2 · 4 + 3 · 2 = 0`. In it a boson hops between the sites `3`, `4`
and `5`, with the energies `e - 2 h`, `e` and `e + 2 h` of the links, where `e` is the energy of the
product state, and with one amplitude `t = J - λ (α₁ - α₂) / 2` for both hops. This matrix always
has the eigenvalue `e`.

The resonance is a violation that changes the dipole moment of the `W_j` by zero, and it needs only
that the weights are linear on three neighbouring sites, `c₁ + c₃ = 2 c₂`. The theorem
`LGT.Z2Stark.exists_le_leaving_of_linear` is stated for such weights and an arbitrary set of bonds
that contains the first four.

The state is not in the target sector `G_j = 1`, and the theorem says nothing about the imbalance
of the bosons, by which the source measures the localization.

## Main definitions

* `LGT.Z2Stark.twoBosons`.

## Main results

* `LGT.Z2Stark.exists_le_leaving_of_linear`, `LGT.Z2Stark.exists_le_leaving_twoBosons`.
-/

open Finset ManyBody Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

variable {L : ℕ}

/-- The configuration with `τˣ = -1` on the links `a, …, b` and bosons at the sites `m` and `5`,
counted from `0`. -/
def conf (L a b m : ℕ) : Config L :=
  (fun j ↦ !(decide (a ≤ (j : ℕ)) && decide ((j : ℕ) ≤ b)),
    fun j ↦ decide ((j : ℕ) = m) || decide ((j : ℕ) = 5))

/-- **The product state**: counted from `1`, the bosons are at the sites `2` and `6`, and
`τˣ = -1` on the links `(1,2)` and `(2,3)`. -/
def twoBosons (L : ℕ) : Config L := conf L 0 1 1

variable [NeZero L]

private theorem val_succ (hL : 6 ≤ L) (l : Fin L) :
    ((l + 1 : Fin L) : ℕ) = if (l : ℕ) + 1 = L then 0 else (l : ℕ) + 1 := by
  have hl := l.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem val_pred (hL : 6 ≤ L) (l : Fin L) :
    ((l - 1 : Fin L) : ℕ) = if (l : ℕ) = 0 then L - 1 else (l : ℕ) - 1 := by
  have h := val_succ hL (l - 1)
  rw [sub_add_cancel] at h
  have hl := (l - 1).isLt
  split_ifs at h ⊢ <;> omega

/-- The site `k`, counted from `0`. -/
private def ix (hL : 6 ≤ L) (k : ℕ) (hk : k < 6) : Fin L := ⟨k, by omega⟩

private theorem ix_succ (hL : 6 ≤ L) {k : ℕ} (hk : k + 1 < 6) :
    ix hL k (by omega) + 1 = ix hL (k + 1) hk := by
  refine Fin.ext ?_
  rw [val_succ hL, ite_eq_right (by simp only [ix]; omega)]
  rfl

omit [NeZero L] in
/-- Equality of configurations, with the changed positions checked one by one. -/
private theorem conf_ext {b b' : Config L} (h1 : ∀ j : Fin L, b.1 j = b'.1 j)
    (h2 : ∀ j : Fin L, b.2 j = b'.2 j) : b = b' := Prod.ext (funext h1) (funext h2)

omit [NeZero L] in
private theorem flipLink_apply (l : Fin L) (b : Config L) (j : Fin L) :
    (flipLink l b).1 j = if (j : ℕ) = l then !b.1 j else b.1 j := by
  by_cases h : j = l
  · simp [flipLink, h]
  · simp [flipLink, h, Fin.ext_iff.not.mp h]

private theorem swapSites_apply (hL : 6 ≤ L) {k : ℕ} (hk : k + 1 < 6) (b : Config L) (j : Fin L) :
    (swapSites (ix hL k (by omega)) b).2 j =
      if (j : ℕ) = k ∨ (j : ℕ) = k + 1 then !b.2 j else b.2 j := by
  rw [swapSites_site (by omega), ix_succ hL hk]
  simp only [Fin.ext_iff, ix]

/-- The configurations that are connected by single terms. -/
private theorem moves (hL : 6 ≤ L) :
    flipLink (ix hL 0 (by omega)) (conf L 1 1 1) = conf L 0 1 1 ∧
    swapSites (ix hL 1 (by omega)) (conf L 1 1 2) = conf L 1 1 1 ∧
    flipLink (ix hL 0 (by omega)) (conf L 1 1 2) = conf L 0 1 2 ∧
    swapSites (ix hL 1 (by omega)) (conf L 0 1 2) = conf L 0 1 1 := by
  refine ⟨conf_ext (fun j ↦ ?_) fun j ↦ rfl, conf_ext (fun j ↦ rfl) fun j ↦ ?_,
    conf_ext (fun j ↦ ?_) fun j ↦ rfl, conf_ext (fun j ↦ rfl) fun j ↦ ?_⟩ <;>
  first
    | rw [flipLink_apply]
    | rw [swapSites_apply hL (by norm_num)]
  all_goals
    obtain ⟨j, hj⟩ := j
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [conf, ix]

private theorem hops (hL : 6 ≤ L) :
    flipLink (ix hL 2 (by omega)) (swapSites (ix hL 2 (by omega)) (conf L 1 1 2)) =
      conf L 1 2 3 ∧
    flipLink (ix hL 2 (by omega)) (swapSites (ix hL 2 (by omega)) (conf L 1 2 3)) =
      conf L 1 1 2 ∧
    flipLink (ix hL 3 (by omega)) (swapSites (ix hL 3 (by omega)) (conf L 1 2 3)) =
      conf L 1 3 4 ∧
    flipLink (ix hL 3 (by omega)) (swapSites (ix hL 3 (by omega)) (conf L 1 3 4)) =
      conf L 1 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine conf_ext (fun j ↦ ?_) fun j ↦ ?_
  all_goals first
    | rw [flipLink_apply]
    | (change (swapSites _ _).2 j = _
       rw [swapSites_apply hL (by norm_num)])
  all_goals
    obtain ⟨j, hj⟩ := j
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [swapSites, conf, ix]

/-- **The free bonds** of the product state and of the three configurations of the partner. -/
private theorem free_conf (hL : 6 ≤ L) :
    (∀ l : Fin L, ¬ IsFree l (conf L 0 1 1)) ∧
    (∀ l : Fin L, IsFree l (conf L 1 1 2) ↔ (l : ℕ) = 2) ∧
    (∀ l : Fin L, IsFree l (conf L 1 2 3) ↔ (l : ℕ) = 2 ∨ (l : ℕ) = 3) ∧
    (∀ l : Fin L, IsFree l (conf L 1 3 4) ↔ (l : ℕ) = 3) := by
  have h1 : ¬ L - 1 ≤ 1 := by omega
  have h2 : ¬ L - 1 ≤ 2 := by omega
  have h3 : ¬ L - 1 ≤ 3 := by omega
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  all_goals
    simp only [IsFree, gaussVal, linkPair, add_sub_cancel_right, conf, val_succ hL, val_pred hL]
    obtain ⟨j, hj⟩ := l
    have e0 : 0 + 1 ≠ L := by omega
    have e1 : 1 + 1 ≠ L := by omega
    have e2 : 2 + 1 ≠ L := by omega
    have e3 : 3 + 1 ≠ L := by omega
    have e4 : 4 + 1 ≠ L := by omega
    rcases j with _ | _ | _ | _ | _ | _ | j <;>
      simp [sgn, h1, h2, h3, e0, e1, e2, e3, e4]
    split_ifs <;> simp

/-! ### The levels and the energies -/

variable {c : Fin L → ℝ} {B : Finset (Fin L)}

private theorem levels (hL : 6 ≤ L) (hc : IsSplitting c)
    (hlin : c (ix hL 0 (by omega)) + c (ix hL 2 (by omega)) = 2 * c (ix hL 1 (by omega))) :
    let d := c (ix hL 0 (by omega)) - c (ix hL 1 (by omega))
    protection c (conf L 1 1 1) = protection c (conf L 0 1 1) + 2 * d ∧
    protection c (conf L 0 1 2) = protection c (conf L 0 1 1) - 2 * d ∧
    protection c (conf L 1 1 2) = protection c (conf L 0 1 1) ∧
    protection c (conf L 1 2 3) = protection c (conf L 0 1 1) ∧
    protection c (conf L 1 3 4) = protection c (conf L 0 1 1) := by
  have hL2 : 2 ≤ L := by omega
  obtain ⟨m1, m2, m3, m4⟩ := moves hL
  obtain ⟨h1, -, h3, -⟩ := hops hL
  obtain ⟨-, f1, f2, -⟩ := free_conf hL
  have a1 := protection_flipLink (c := c) hL2 (ix hL 0 (by omega)) (conf L 1 1 1)
  have a2 := protection_swapSites (c := c) hL2 (ix hL 1 (by omega)) (conf L 1 1 2)
  have a4 := protection_swapSites (c := c) hL2 (ix hL 1 (by omega)) (conf L 0 1 2)
  have b1 := (protection_hop_eq_iff hL2 hc ((f1 (ix hL 2 (by omega))).mpr rfl).1).mpr
    ((f1 (ix hL 2 (by omega))).mpr rfl)
  have b3 := (protection_hop_eq_iff hL2 hc ((f2 (ix hL 3 (by omega))).mpr (Or.inr rfl)).1).mpr
    ((f2 (ix hL 3 (by omega))).mpr (Or.inr rfl))
  have h7 : ¬ L - 1 ≤ 1 := by omega
  rw [m1, ix_succ hL (by norm_num)] at a1
  rw [m2, ix_succ hL (by norm_num)] at a2
  rw [m4, ix_succ hL (by norm_num)] at a4
  rw [h1] at b1
  rw [h3] at b3
  have x0 : linkPair (ix hL 0 (by omega)) (conf L 1 1 1) = 1 := by
    have h : ((ix hL 0 (by omega) - 1 : Fin L) : ℕ) = L - 1 := by
      rw [val_pred hL]
      rfl
    simp only [linkPair, conf, h]
    simp [ix, h7, sgn]
  have x1 : linkPair (ix hL 1 (by omega)) (conf L 1 1 1) = -1 := by
    rw [linkPair, ← ix_succ hL (by norm_num : 0 + 1 < 6), add_sub_cancel_right,
      ix_succ hL (by norm_num)]
    simp [conf, ix, sgn]
  have s1 : ∀ a, sgn (!(conf L a 1 2).2 (ix hL 1 (by omega))) = 1 := fun a ↦ by
    simp [conf, ix, sgn]
  have s2 : ∀ a, sgn (!(conf L a 1 2).2 (ix hL (1 + 1) (by omega))) = -1 := fun a ↦ by
    simp [conf, ix, sgn]
  rw [x0, x1] at a1
  rw [s1, s2] at a2 a4
  push_cast at a1 a2 a4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

omit [NeZero L] in
private theorem linkEnergy_flip (p : Couplings) (l : Fin L) (b : Config L) :
    linkEnergy p (flipLink l b) = linkEnergy p b + 2 * p.h * sgn (b.1 l) := by
  have h : ∑ j, (sgn ((flipLink l b).1 j) : ℝ) = ∑ j, (sgn (b.1 j) : ℝ) - 2 * sgn (b.1 l) := by
    rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase univ (fun j ↦ (sgn (b.1 j) : ℝ))
      (mem_univ l), sum_congr rfl fun j hj ↦
        show (sgn ((flipLink l b).1 j) : ℝ) = sgn (b.1 j) from ?_]
    · simp only [flipLink, Function.update_self]
      cases b.1 l <;> simp [sgn] <;> ring
    · simp [flipLink, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [linkEnergy, linkEnergy, h]
  ring

private theorem energies (hL : 6 ≤ L) (p : Couplings) :
    linkEnergy p (conf L 1 1 2) = linkEnergy p (conf L 0 1 1) - 2 * p.h ∧
    linkEnergy p (conf L 1 2 3) = linkEnergy p (conf L 0 1 1) ∧
    linkEnergy p (conf L 1 3 4) = linkEnergy p (conf L 0 1 1) + 2 * p.h := by
  obtain ⟨m1, m2, m3, m4⟩ := moves hL
  obtain ⟨h1, -, h3, -⟩ := hops hL
  have a1 := linkEnergy_flip p (ix hL 0 (by omega)) (conf L 1 1 1)
  have a2 := linkEnergy_flip p (ix hL 2 (by omega))
    (swapSites (ix hL 2 (by omega)) (conf L 1 1 2))
  have a3 := linkEnergy_flip p (ix hL 3 (by omega))
    (swapSites (ix hL 3 (by omega)) (conf L 1 2 3))
  rw [m1] at a1
  rw [h1] at a2
  rw [h3] at a3
  have e1 : linkEnergy p (conf L 1 1 1) = linkEnergy p (conf L 1 1 2) := rfl
  have e2 : ∀ (l : Fin L) b, linkEnergy p (swapSites l b) = linkEnergy p b := fun _ _ ↦ rfl
  rw [e2] at a2 a3
  rw [show sgn ((conf L 1 1 1).1 (ix hL 0 (by omega))) = 1 by simp [conf, ix, sgn]] at a1
  rw [show sgn ((swapSites (ix hL 2 (by omega)) (conf L 1 1 2)).1 (ix hL 2 (by omega))) = 1 by
    simp [swapSites, conf, ix, sgn]] at a2
  rw [show sgn ((swapSites (ix hL 3 (by omega)) (conf L 1 2 3)).1 (ix hL 3 (by omega))) = 1 by
    simp [swapSites, conf, ix, sgn]] at a3
  push_cast at a1 a2 a3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### The partner of the product state -/

section Partner

variable (p : Couplings)

/-- The amplitude of the hops. -/
private def hopAmplitude : ℝ := p.J - p.lam * (p.α₁ - p.α₂) / 2

private theorem block_twoBosons (hL : 6 ≤ L) (hc : IsSplitting c) :
    blockPart B c p *ᵥ Pi.single (conf L 0 1 1) 1 =
      (linkEnergy p (conf L 0 1 1) : ℂ) • (Pi.single (conf L 0 1 1) 1 : Config L → ℂ) := by
  rw [blockPart_mulVec_single (by omega) hc, filter_eq_empty_iff.mpr fun l _ ↦
    (free_conf hL).1 l, sum_empty, add_zero]

/-- The hopping of the boson between the sites `3`, `4` and `5`. -/
private theorem block_partner (hL : 6 ≤ L) (hc : IsSplitting c) (h2 : ix hL 2 (by omega) ∈ B)
    (h3 : ix hL 3 (by omega) ∈ B) :
    blockPart B c p *ᵥ Pi.single (conf L 1 1 2) 1 =
      (linkEnergy p (conf L 1 1 2) : ℂ) • (Pi.single (conf L 1 1 2) 1 : Config L → ℂ) +
        (hopAmplitude p : ℂ) • (Pi.single (conf L 1 2 3) 1 : Config L → ℂ) ∧
    blockPart B c p *ᵥ Pi.single (conf L 1 2 3) 1 =
      (linkEnergy p (conf L 1 2 3) : ℂ) • (Pi.single (conf L 1 2 3) 1 : Config L → ℂ) +
        ((hopAmplitude p : ℂ) • (Pi.single (conf L 1 1 2) 1 : Config L → ℂ) +
          (hopAmplitude p : ℂ) • (Pi.single (conf L 1 3 4) 1 : Config L → ℂ)) ∧
    blockPart B c p *ᵥ Pi.single (conf L 1 3 4) 1 =
      (linkEnergy p (conf L 1 3 4) : ℂ) • (Pi.single (conf L 1 3 4) 1 : Config L → ℂ) +
        (hopAmplitude p : ℂ) • (Pi.single (conf L 1 2 3) 1 : Config L → ℂ) := by
  obtain ⟨-, f1, f2, f3⟩ := free_conf hL
  obtain ⟨q1, q2, q3, q4⟩ := hops hL
  have g1 : B.filter (IsFree · (conf L 1 1 2)) = {ix hL 2 (by omega)} := by
    ext l
    simp only [mem_filter, f1, mem_singleton, Fin.ext_iff, ix]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Fin.ext h : l = ix hL 2 (by omega)) ▸ h2, h⟩⟩
  have g3 : B.filter (IsFree · (conf L 1 3 4)) = {ix hL 3 (by omega)} := by
    ext l
    simp only [mem_filter, f3, mem_singleton, Fin.ext_iff, ix]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Fin.ext h : l = ix hL 3 (by omega)) ▸ h3, h⟩⟩
  have g2 : B.filter (IsFree · (conf L 1 2 3)) = {ix hL 2 (by omega), ix hL 3 (by omega)} := by
    ext l
    simp only [mem_filter, f2, mem_insert, mem_singleton, Fin.ext_iff, ix]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rcases h with h | h
    · exact (Fin.ext h : l = ix hL 2 (by omega)) ▸ h2
    · exact (Fin.ext h : l = ix hL 3 (by omega)) ▸ h3
  have n : ix hL 2 (by omega) ≠ ix hL 3 (by omega) := by simp [ix]
  have r1 : hopAmp p.J p.α₁ p.α₂ p.lam (ix hL 2 (by omega)) (conf L 1 1 2) = hopAmplitude p := by
    simp [hopAmp, hopAmplitude, conf, ix, sgn]
    ring
  have r2 : hopAmp p.J p.α₁ p.α₂ p.lam (ix hL 2 (by omega)) (conf L 1 2 3) = hopAmplitude p := by
    simp [hopAmp, hopAmplitude, conf, ix, sgn]
    ring
  have r3 : hopAmp p.J p.α₁ p.α₂ p.lam (ix hL 3 (by omega)) (conf L 1 2 3) = hopAmplitude p := by
    simp [hopAmp, hopAmplitude, conf, ix, sgn]
    ring
  have r4 : hopAmp p.J p.α₁ p.α₂ p.lam (ix hL 3 (by omega)) (conf L 1 3 4) = hopAmplitude p := by
    simp [hopAmp, hopAmplitude, conf, ix, sgn]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [blockPart_mulVec_single (by omega) hc, g1, sum_singleton, q1, r1]
  · rw [blockPart_mulVec_single (by omega) hc, g2, sum_pair n, q2, q3, r2, r3]
  · rw [blockPart_mulVec_single (by omega) hc, g3, sum_singleton, q4, r4]

/-! ### The second order -/

/-- The values of neighbouring configurations at the positions below `6`. -/
private theorem near_ix (hL : 6 ≤ L) {l : Fin L} {b b' : Config L} (h : IsNear l b b') :
    (∀ (k : ℕ) (hk : k < 6), (l : ℕ) ≠ k → b.1 (ix hL k hk) = b'.1 (ix hL k hk)) ∧
    (∀ (k : ℕ) (hk : k + 1 < 6), (l : ℕ) ≠ k → (l : ℕ) ≠ k + 1 →
      b.2 (ix hL (k + 1) hk) = b'.2 (ix hL (k + 1) hk)) ∧
    ((l : ℕ) ≠ 0 → (l : ℕ) + 1 ≠ L → b.2 (ix hL 0 (by omega)) = b'.2 (ix hL 0 (by omega))) ∧
    (∀ (k : ℕ) (hk : k + 1 < 6), (l : ℕ) = k →
      (b.2 (ix hL k (by omega))).toNat + (b.2 (ix hL (k + 1) hk)).toNat =
        (b'.2 (ix hL k (by omega))).toNat + (b'.2 (ix hL (k + 1) hk)).toNat) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k hk e ↦ h1 _ fun e' ↦ e (by rw [← e']; rfl), fun k hk e e' ↦ h2 _ (fun e'' ↦ ?_)
    fun e'' ↦ ?_, fun e e' ↦ h2 _ (fun e'' ↦ ?_) fun e'' ↦ ?_, fun k hk e ↦ ?_⟩
  · exact e' (by rw [← e'']; rfl)
  · have h4 := congrArg Fin.val e''
    rw [val_succ hL] at h4
    simp only [ix] at h4
    split_ifs at h4
    omega
  · exact e (by rw [← e'']; rfl)
  · have h4 := congrArg Fin.val e''
    rw [val_succ hL, ite_eq_right e'] at h4
    simp only [ix] at h4
    omega
  · have h4 : l = ix hL k (by omega) := Fin.ext e
    rwa [h4, ix_succ hL hk] at h3

/-- The sites and the links at which two configurations differ are changed by one of the terms. -/
private theorem or_of_link_ne (hL : 6 ≤ L) {l l' : Fin L} {b k b' : Config L} (h : IsNear l b k)
    (h' : IsNear l' k b') (i : ℕ) (hi : i < 6) (hne : b.1 (ix hL i hi) ≠ b'.1 (ix hL i hi)) :
    (l : ℕ) = i ∨ (l' : ℕ) = i := by
  by_contra h0
  rw [not_or] at h0
  exact hne (((near_ix hL h).1 i hi h0.1).trans ((near_ix hL h').1 i hi h0.2))

private theorem secondOrder_partner_eq_zero (hL : 6 ≤ L) (hc : IsSplitting c)
    (hlin : c (ix hL 0 (by omega)) + c (ix hL 2 (by omega)) = 2 * c (ix hL 1 (by omega))) :
    secondOrder B c p (conf L 1 2 3) (conf L 0 1 1) = 0 ∧
      secondOrder B c p (conf L 1 3 4) (conf L 0 1 1) = 0 := by
  obtain ⟨-, -, -, e2, e3⟩ := levels hL hc hlin
  refine ⟨secondOrder_apply_eq_zero (by omega) e2 fun k l l' h h' ↦ ?_,
    secondOrder_apply_eq_zero (by omega) e3 fun k l l' h h' ↦ ?_⟩
  · have d0 := or_of_link_ne hL h h' 0 (by omega) (by simp [conf, ix])
    have d2 := or_of_link_ne hL h h' 2 (by omega) (by simp [conf, ix])
    obtain ⟨-, a2, a3, a4⟩ := near_ix hL h
    obtain ⟨-, b2, b3, b4⟩ := near_ix hL h'
    rcases d0 with d0 | d0
    · have q := a4 0 (by omega) d0
      rw [b3 (by omega) (by omega), b2 0 (by omega) (by omega) (by omega)] at q
      simp [conf, ix] at q
    · have q := b4 0 (by omega) d0
      rw [← a3 (by omega) (by omega), ← a2 0 (by omega) (by omega) (by omega)] at q
      simp [conf, ix] at q
  · have d0 := or_of_link_ne hL h h' 0 (by omega) (by simp [conf, ix])
    have d2 := or_of_link_ne hL h h' 2 (by omega) (by simp [conf, ix])
    have d3 := or_of_link_ne hL h h' 3 (by omega) (by simp [conf, ix])
    omega

/-- The two intermediate configurations between the product state and its partner. -/
private theorem intermediate (hL : 6 ≤ L) {k : Config L} {l l' : Fin L}
    (h : IsNear l (conf L 1 1 2) k) (h' : IsNear l' k (conf L 0 1 1)) :
    k = conf L 1 1 1 ∨ k = conf L 0 1 2 := by
  have d0 := or_of_link_ne hL h h' 0 (by omega) (by simp [conf, ix])
  obtain ⟨-, a2, a3, a4⟩ := near_ix hL h
  obtain ⟨-, b2, b3, b4⟩ := near_ix hL h'
  have hl := l.isLt
  have hl' := l'.isLt
  have val : ∀ {j l : Fin L} {i : ℕ}, (l : ℕ) = i → (j : ℕ) ≠ i → j ≠ l := fun hl hj e ↦
    hj (e ▸ hl)
  have val' : ∀ {j l : Fin L} {i : ℕ}, i + 1 < 6 → (l : ℕ) = i → (j : ℕ) ≠ i + 1 → j ≠ l + 1 :=
    fun hi hl hj e ↦ hj (by rw [e, val_succ hL, hl, ite_eq_right (by omega)])
  rcases d0 with d0 | d0
  · -- the flip of the link acts last
    refine Or.inr ?_
    have q := a4 0 (by omega) d0
    have q2 := a2 1 (by omega) (by omega) (by omega)
    have d1 : (l' : ℕ) = 1 := by
      by_contra n1
      by_cases n2 : (l' : ℕ) = 2
      · rw [b2 0 (by omega) (by omega) (by omega)] at q
        simp [conf, ix] at q
      · rw [b2 1 (by omega) (by omega) (by omega)] at q2
        simp [conf, ix] at q2
    replace q2 : k.2 ⟨2, by omega⟩ = true := q2.symm.trans (by simp [conf, ix])
    have q1 : k.2 ⟨1, by omega⟩ = false := by
      have e : (k.2 (ix hL (0 + 1) (by omega))).toNat = 0 := by
        have z : ((conf L 1 1 2).2 (ix hL 0 (by omega))).toNat +
            ((conf L 1 1 2).2 (ix hL (0 + 1) (by omega))).toNat = 0 := by simp [conf, ix]
        omega
      exact Bool.toNat_eq_zero.mp e
    refine conf_ext (fun j ↦ ?_) fun j ↦ ?_
    · by_cases j1 : (j : ℕ) = 1
      · rw [← h.1 j (val d0 (by omega))]
        simp [conf, j1]
      · rw [h'.1 j (val d1 j1)]
        rfl
    · by_cases j1 : (j : ℕ) = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext j1, q1]
        simp [conf]
      by_cases j2 : (j : ℕ) = 2
      · rw [show j = ⟨2, by omega⟩ from Fin.ext j2, q2]
        simp [conf]
      rw [h'.2.1 j (val d1 j1) (val' (by omega) d1 j2)]
      simp [conf, j1, j2]
  · -- the flip of the link acts first
    refine Or.inl ?_
    have q := b4 0 (by omega) d0
    have q2 := b2 1 (by omega) (by omega) (by omega)
    have d1 : (l : ℕ) = 1 := by
      by_contra n1
      by_cases n2 : (l : ℕ) = 2
      · rw [← a3 (by omega) (by omega), ← a2 0 (by omega) (by omega) (by omega)] at q
        simp [conf, ix] at q
      · rw [← a2 1 (by omega) (by omega) (by omega)] at q2
        simp [conf, ix] at q2
    have q0 := a3 (by omega) (by omega)
    replace q2 : k.2 ⟨2, by omega⟩ = false := q2.trans (by simp [conf, ix])
    replace q : k.2 ⟨1, by omega⟩ = true := by
      have e : (k.2 (ix hL (0 + 1) (by omega))).toNat = 1 := by
        have z : ((conf L 0 1 1).2 (ix hL 0 (by omega))).toNat +
            ((conf L 0 1 1).2 (ix hL (0 + 1) (by omega))).toNat = 1 := by simp [conf, ix]
        have z' : ((conf L 1 1 2).2 (ix hL 0 (by omega))).toNat = 0 := by simp [conf, ix]
        rw [← q0] at q
        omega
      exact Bool.toNat_eq_one.mp e
    refine conf_ext (fun j ↦ ?_) fun j ↦ ?_
    · by_cases j1 : (j : ℕ) = 1
      · rw [h'.1 j (val d0 (by omega))]
        simp [conf, j1]
      · rw [← h.1 j (val d1 j1)]
        rfl
    · by_cases j1 : (j : ℕ) = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext j1, q]
        simp [conf]
      by_cases j2 : (j : ℕ) = 2
      · rw [show j = ⟨2, by omega⟩ from Fin.ext j2, q2]
        simp [conf]
      rw [← h.2.1 j (val d1 j1) (val' (by omega) d1 j2)]
      simp [conf, j1, j2]

/-- **The coupling of the product state to its partner.** -/
private theorem secondOrder_partner (hL : 6 ≤ L) (hc : IsSplitting c)
    (hlin : c (ix hL 0 (by omega)) + c (ix hL 2 (by omega)) = 2 * c (ix hL 1 (by omega)))
    (h0 : ix hL 0 (by omega) ∈ B) (h1 : ix hL 1 (by omega) ∈ B) :
    secondOrder B c p (conf L 1 1 2) (conf L 0 1 1) =
      ((p.lam ^ 2 * p.α₄ * (1 - (p.α₁ + p.α₂) / 2) /
        (2 * (c (ix hL 0 (by omega)) - c (ix hL 1 (by omega)))) : ℝ) : ℂ) := by
  obtain ⟨m1, m2, m3, m4⟩ := moves hL
  obtain ⟨e1, e2, e3, -, -⟩ := levels hL hc hlin
  have hd : c (ix hL 0 (by omega)) - c (ix hL 1 (by omega)) ≠ 0 := by
    have h := (hc (ix hL 0 (by omega))).2.1
    rw [ix_succ hL (by omega)] at h
    exact sub_ne_zero.mpr h
  have hne : conf L 1 1 1 ≠ conf L 0 1 2 := fun e ↦ by
    have h := congrFun (congrArg Prod.fst e) (ix hL 0 (by omega))
    simp [conf, ix] at h
  have a1 := amp_swapSites (B := B) (p := p) (by omega) h1 (b := conf L 1 1 2)
    (by rw [ix_succ hL (by omega)]; simp [conf, ix])
  have a2 := amp_flipLink (B := B) (p := p) (by omega) h0 (conf L 1 1 1)
  have a3 := amp_flipLink (B := B) (p := p) (by omega) h0 (conf L 1 1 2)
  have a4 := amp_swapSites (B := B) (p := p) (by omega) h1 (b := conf L 0 1 2)
    (by rw [ix_succ hL (by omega)]; simp [conf, ix])
  rw [m2] at a1
  rw [m1, ix_succ hL (by omega)] at a2
  rw [m3, ix_succ hL (by omega)] at a3
  rw [m4] at a4
  simp only [conf, ix] at a1 a2 a3 a4 hd
  simp only [secondOrder_apply_pair (by omega : 2 ≤ L) e3 hne (by rw [e1]; simpa [ix] using hd)
    (by rw [e2]; simpa [ix] using hd) fun k l l' h h' _ _ ↦ intermediate hL h h', e1, e2]
  simp only [conf, ix]
  rw [a1, a2, a3, a4]
  congr 1
  simp [sgn, occ]
  field_simp
  ring

end Partner

omit [NeZero L] in
/-- The product state has two bosons. -/
theorem bosons_twoBosons (hL : 6 ≤ L) : bosons (twoBosons L) = 2 := by
  have h : ∀ j : Fin L, ((twoBosons L).2 j).toNat =
      if j ∈ ({ix hL 1 (by omega), ix hL 5 (by omega)} : Finset (Fin L)) then 1 else 0 := fun j ↦ by
    simp only [twoBosons, conf, mem_insert, mem_singleton, Fin.ext_iff, ix]
    by_cases j1 : (j : ℕ) = 1 <;> by_cases j2 : (j : ℕ) = 5 <;> simp [j1, j2]
  rw [bosons, sum_congr rfl fun j _ ↦ h j, sum_ite_mem, univ_inter, sum_const, smul_eq_mul,
    mul_one, card_pair (by simp [ix])]

/-- **A product state that leaves its sector, for weights that are linear on three neighbouring
sites.** Let `L ≥ 6`, let the weights satisfy `c_j ≠ 0`, `c_j ≠ ± c_{j+1}` and `c₀ + c₂ = 2 c₁`, and
let the set of bonds contain the first four bonds. Let `λ ≠ 0`, `J ≠ λ (α₁ - α₂) / 2`, `α₄ ≠ 0`
and `α₁ + α₂ ≠ 2`. Then there are constants `s, a > 0` such that for all large `V` the leaving
probability of the product state `twoBosons L` is at least `a` at all times between `s V / 2` and
`s V`, and its mean over `[0, s V]` is at least `a / 2`. -/
theorem exists_le_leaving_of_linear (hL : 6 ≤ L) (hc : IsSplitting c)
    (hlin : c ⟨0, by omega⟩ + c ⟨2, by omega⟩ = 2 * c ⟨1, by omega⟩)
    (hB : ∀ l : Fin L, (l : ℕ) < 4 → l ∈ B) (p : Couplings) (hlam : p.lam ≠ 0)
    (hJ : p.J ≠ p.lam * (p.α₁ - p.α₂) / 2) (h4 : p.α₄ ≠ 0) (h12 : p.α₁ + p.α₂ ≠ 2) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      (∀ t ∈ Set.Icc (s * V / 2) (s * V),
        a ≤ leaving (faulty B c p V) (Pi.single (twoBosons L) 1) t) ∧
      a / 2 ≤ meanLeaving (faulty B c p V) (Pi.single (twoBosons L) 1) (s * V) := by
  have ht0 : hopAmplitude p ≠ 0 := sub_ne_zero.mpr hJ
  have b0 : ix hL 0 (by omega) ∈ B := hB _ (by simp [ix])
  have b1 : ix hL 1 (by omega) ∈ B := hB _ (by simp [ix])
  obtain ⟨-, -, e1, e2, e3⟩ := levels hL hc hlin
  obtain ⟨g1, g2, g3⟩ := energies hL p
  obtain ⟨r1, r2, r3⟩ := block_partner p hL hc (hB _ (by simp [ix])) (hB _ (by simp [ix]))
  obtain ⟨z2, z3⟩ := secondOrder_partner_eq_zero (B := B) p hL hc hlin
  have z1 := secondOrder_partner (B := B) p hL hc hlin b0 b1
  set t := hopAmplitude p
  have hsing : ∀ {x b : Config L}, (Pi.single b 1 : Config L → ℂ) x ≠ 0 → x = b := fun h ↦ by
    by_contra h1
    exact h (Pi.single_eq_of_ne h1 _)
  -- the values of `W` at the first site
  have hw : ∀ a b m, a ≤ 1 → 1 ≤ m → b ≤ 3 → pseudoVal 0 (conf L a b m) =
      if a = 0 then -1 else 1 := fun a b m ha hm hb ↦ by
    have h : ((0 - 1 : Fin L) : ℕ) = L - 1 := by
      rw [val_pred hL]
      simp
    have h2 : ¬ L - 1 ≤ b := by omega
    have h3 : ¬ 0 = m := by omega
    simp only [pseudoVal, linkPair, conf, h]
    interval_cases a <;> simp [h2, h3, sgn]
  refine exists_le_leaving (b₀ := twoBosons L) (e := linkEnergy p (conf L 0 1 1))
    (ν := protection c (conf L 0 1 1)) (u := Pi.single (conf L 0 1 1) 1) (y := 0)
    (φ := (t : ℂ) • (Pi.single (conf L 1 1 2) 1 : Config L → ℂ) +
      ((2 * p.h : ℝ) : ℂ) • (Pi.single (conf L 1 2 3) 1 : Config L → ℂ) -
        (t : ℂ) • (Pi.single (conf L 1 3 4) 1 : Config L → ℂ)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mulVec_zero, smul_zero, sub_zero, add_zero]
    funext b
    rw [sectorPart]
    split_ifs with h
    · rfl
    · have h1 : b ≠ conf L 0 1 1 := fun e ↦ h (by rw [e, twoBosons])
      rw [Pi.single_eq_of_ne h1]
  · exact block_twoBosons p hL hc
  · rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, r1, r2, r3, g1, g2, g3]
    push_cast
    module
  · intro b hb
    rw [hsing hb]
    exact ⟨rfl, fun j ↦ rfl⟩
  · intro b hb
    have h1 : b = conf L 1 1 2 ∨ b = conf L 1 2 3 ∨ b = conf L 1 3 4 := by
      by_contra h0
      simp only [not_or] at h0
      exact hb (by simp [Pi.single_eq_of_ne h0.1, Pi.single_eq_of_ne h0.2.1,
        Pi.single_eq_of_ne h0.2.2])
    rcases h1 with rfl | rfl | rfl
    · exact ⟨e1, 0, by rw [twoBosons, hw 1 1 2, hw 0 1 1] <;> norm_num⟩
    · exact ⟨e2, 0, by rw [twoBosons, hw 1 2 3, hw 0 1 1] <;> norm_num⟩
    · exact ⟨e3, 0, by rw [twoBosons, hw 1 3 4, hw 0 1 1] <;> norm_num⟩
  · have hr : ∀ x : ℝ, star (x : ℂ) = x := Complex.conj_ofReal
    have hs : ∀ x y : Config L, star (Pi.single x 1 : Config L → ℂ) ⬝ᵥ
        secondOrder B c p *ᵥ Pi.single y 1 = secondOrder B c p x y := fun x y ↦ by
      have h : star (Pi.single x 1 : Config L → ℂ) = Pi.single x 1 := by
        funext b
        simp [Pi.single_apply, apply_ite]
      rw [h]
      simp
    rw [star_sub, star_add, star_smul, star_smul, star_smul, hr, hr]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, hs, z1, z2, z3, smul_eq_mul,
      mul_zero, add_zero, sub_zero]
    rw [← Complex.ofReal_mul]
    have hd : c (ix hL 0 (by omega)) - c (ix hL 1 (by omega)) ≠ 0 := by
      have h := (hc (ix hL 0 (by omega))).2.1
      rw [ix_succ hL (by omega)] at h
      exact sub_ne_zero.mpr h
    have h5 : 1 - (p.α₁ + p.α₂) / 2 ≠ 0 := fun h ↦ h12 (by linarith)
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero ht0 (div_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 hlam) h4) h5) (mul_ne_zero two_ne_zero hd)))

/-- **The Stark gauge protection does not conserve the `W_j` for indefinite times, for every length
`L ≥ 6`.** Let `λ ≠ 0`, `J ≠ λ (α₁ - α₂) / 2`, `α₄ ≠ 0` and `α₁ + α₂ ≠ 2`. For the faulty theory
`H₀ + λ H₁ + V Σ_j j (W_j - 1)` on the ring and on the open chain, and for the product state with
two bosons `twoBosons L`, there are constants `s, a > 0` such that for all large `V` the leaving
probability is at least `a` at all times between `s V / 2` and `s V`, and its mean over `[0, s V]`
is at least `a / 2`. -/
theorem exists_le_leaving_twoBosons (hL : 6 ≤ L)
    (hB : B = ringBonds L ∨ B = openBonds L) (p : Couplings) (hlam : p.lam ≠ 0)
    (hJ : p.J ≠ p.lam * (p.α₁ - p.α₂) / 2) (h4 : p.α₄ ≠ 0) (h12 : p.α₁ + p.α₂ ≠ 2) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      (∀ t ∈ Set.Icc (s * V / 2) (s * V),
        a ≤ leaving (faulty B starkWeight p V) (Pi.single (twoBosons L) 1) t) ∧
      a / 2 ≤ meanLeaving (faulty B starkWeight p V) (Pi.single (twoBosons L) 1) (s * V) := by
  refine exists_le_leaving_of_linear hL (isSplitting_starkWeight (by omega)) ?_ (fun l hl ↦ ?_) p
    hlam hJ h4 h12
  · simp only [starkWeight]
    norm_num
  · rcases hB with rfl | rfl
    · exact mem_univ l
    · exact mem_filter.mpr ⟨mem_univ l, by omega⟩

end Z2Stark

end LGT

end
