/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.Defs
import LGTLean.Net.Leakage.ResonantTransition

/-!
# Resonances of second order under the protection by local pseudogenerators

For the faulty theory `H₀ + λ H₁ + V Σ_j c_j (W_j - 1)` of `LGTLean/Models/Z2Stark/Defs.lean`, let
the weights satisfy `c_j ≠ 0` and `c_j ≠ ± c_{j+1}`, as the weights `c_j = j` do. Then the part of
`H₀ + λ H₁` that commutes with the protection consists of the energy of the links and of the hops
between two sites with `G = 1` (`LGT.Z2Stark.blockPart_mulVec_single`). It conserves every `W_j`.

In second order two terms on neighbouring bonds can act, one that flips the link and one that moves
a boson without flipping the link. `LGT.Z2Stark.secondOrder_apply_pair` gives the matrix element of
second order between two configurations with only two intermediate configurations.
`LGT.Z2Stark.exists_le_leaving` turns a matrix element that is not zero, between two eigenvectors
with one energy, into a lower bound for the leaving probability that does not depend on `V`, at
times of the order `V`.

## Main definitions

* `LGT.Z2Stark.IsSplitting`, `LGT.Z2Stark.IsFree`, `LGT.Z2Stark.IsNear`.
* `LGT.Z2Stark.blockPart`, `LGT.Z2Stark.offPart`.

## Main results

* `LGT.Z2Stark.blockPart_mulVec_single`.
* `LGT.Z2Stark.secondOrder_apply_pair`.
* `LGT.Z2Stark.exists_le_leaving`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

variable {L : ℕ} [NeZero L] {B : Finset (Fin L)} {c : Fin L → ℝ} {p : Couplings}

/-! ### The level of the protection -/

theorem sgn_not (x : Bool) : sgn (!x) = -sgn x := by cases x <;> rfl

theorem sgn_eq_or (x : Bool) : (sgn x : ℝ) = 1 ∨ (sgn x : ℝ) = -1 := by
  cases x <;> simp [sgn]

theorem linkPair_eq_or (j : Fin L) (b : Config L) :
    (linkPair j b : ℝ) = 1 ∨ (linkPair j b : ℝ) = -1 := by
  rw [linkPair]
  cases b.1 (j - 1) <;> cases b.1 j <;> simp [sgn]

/-- A change of the link pairs and of the occupations on the two sites of a bond. -/
private theorem protection_sub (hL : 2 ≤ L) (l : Fin L) {b b' : Config L}
    (h : ∀ j, j ≠ l → j ≠ l + 1 → pseudoVal j b' = pseudoVal j b) :
    protection c b' = protection c b + (c l * (pseudoVal l b' - pseudoVal l b) +
      c (l + 1) * (pseudoVal (l + 1) b' - pseudoVal (l + 1) b)) := by
  rw [← sub_eq_iff_eq_add', protection, protection, ← sum_sub_distrib,
    ← sum_subset (subset_univ {l, l + 1}) fun j _ hj ↦ ?_, sum_pair (add_one_ne_self hL l).symm]
  · ring
  · simp only [mem_insert, mem_singleton, not_or] at hj
    rw [h j hj.1 hj.2]
    ring

theorem linkPair_flipLink (hL : 2 ≤ L) (l : Fin L) (b : Config L) (j : Fin L) :
    linkPair j (flipLink l b) = if j = l ∨ j = l + 1 then -linkPair j b else linkPair j b := by
  have h1 := add_one_ne_self hL l
  by_cases e1 : j = l
  · have h2 : l - 1 ≠ l := fun e ↦ h1 (sub_eq_iff_eq_add.mp e).symm
    rw [ite_eq_left (Or.inl e1), e1]
    simp only [linkPair, flipLink, Function.update_self, Function.update_of_ne h2, sgn_not]
    ring
  by_cases e2 : j = l + 1
  · rw [ite_eq_left (Or.inr e2), e2]
    simp only [linkPair, flipLink, add_sub_cancel_right, Function.update_self,
      Function.update_of_ne h1, sgn_not]
    ring
  · have h2 : j - 1 ≠ l := fun e ↦ e2 (sub_eq_iff_eq_add.mp e)
    rw [ite_eq_right (by simp [e1, e2])]
    simp only [linkPair, flipLink, Function.update_of_ne h2, Function.update_of_ne e1]

theorem swapSites_site (hL : 2 ≤ L) (l : Fin L) (b : Config L) (j : Fin L) :
    (swapSites l b).2 j = if j = l ∨ j = l + 1 then !b.2 j else b.2 j := by
  have h1 := add_one_ne_self hL l
  by_cases e2 : j = l + 1
  · rw [ite_eq_left (Or.inr e2), e2]
    simp [swapSites]
  by_cases e1 : j = l
  · rw [ite_eq_left (Or.inl e1), e1]
    simp [swapSites, Function.update_of_ne h1.symm]
  · rw [ite_eq_right (by simp [e1, e2])]
    simp [swapSites, Function.update_of_ne e2, Function.update_of_ne e1]

theorem protection_flipLink (hL : 2 ≤ L) (l : Fin L) (b : Config L) :
    protection c (flipLink l b) =
      protection c b - 2 * (c l * linkPair l b + c (l + 1) * linkPair (l + 1) b) := by
  rw [protection_sub hL l fun j h1 h2 ↦ ?_]
  · simp only [pseudoVal, linkPair_flipLink hL, true_or, or_true, ite_true]
    simp only [flipLink]
    push_cast
    ring
  · simp only [pseudoVal, linkPair_flipLink hL, h1, h2, or_self, ite_false]
    rfl

theorem protection_swapSites (hL : 2 ≤ L) (l : Fin L) (b : Config L) :
    protection c (swapSites l b) =
      protection c b + 2 * (c l * sgn (!b.2 l) + c (l + 1) * sgn (!b.2 (l + 1))) := by
  rw [protection_sub hL l fun j h1 h2 ↦ ?_]
  · simp only [pseudoVal, swapSites_site hL, true_or, or_true, ite_true]
    simp only [linkPair, swapSites]
    cases b.2 l <;> cases b.2 (l + 1) <;> simp [sgn] <;> ring
  · simp only [pseudoVal, swapSites_site hL, h1, h2, or_self, ite_false]
    rfl

/-- **The assumption on the weights**: no weight vanishes, and neighbouring weights have different
absolute values. -/
def IsSplitting (c : Fin L → ℝ) : Prop := ∀ l, c l ≠ 0 ∧ c l ≠ c (l + 1) ∧ c l + c (l + 1) ≠ 0

/-- **The weights of the Stark gauge protection satisfy the assumption.** -/
theorem isSplitting_starkWeight (hL : 2 ≤ L) : IsSplitting (starkWeight (L := L)) := fun l ↦ by
  have h1 : (0 : ℝ) < starkWeight l := by rw [starkWeight]; positivity
  have h2 : (0 : ℝ) < starkWeight (l + 1) := by rw [starkWeight]; positivity
  refine ⟨h1.ne', fun e ↦ add_one_ne_self hL l (Fin.ext ?_), (add_pos h1 h2).ne'⟩
  rw [starkWeight, starkWeight, add_left_inj] at e
  exact_mod_cast e.symm

/-- The bond `l` is *free* at `b`: one of its sites is occupied, and Gauss's law `G = 1` holds at
both. -/
def IsFree (l : Fin L) (b : Config L) : Prop :=
  b.2 l ≠ b.2 (l + 1) ∧ gaussVal l b = 1 ∧ gaussVal (l + 1) b = 1

instance (l : Fin L) (b : Config L) : Decidable (IsFree l b) := by
  unfold IsFree
  infer_instance

/-- A flip of a link changes the level. -/
theorem protection_flipLink_ne (hL : 2 ≤ L) (hc : IsSplitting c) (l : Fin L) (b : Config L) :
    protection c (flipLink l b) ≠ protection c b := by
  obtain ⟨h1, h2, h3⟩ := hc l
  rw [protection_flipLink hL]
  intro e
  rcases linkPair_eq_or l b with x | x <;> rcases linkPair_eq_or (l + 1) b with y | y <;>
    rw [x, y] at e
  · exact h3 (by linarith)
  · exact h2 (by linarith)
  · exact h2 (by linarith)
  · exact h3 (by linarith)

/-- A hop that does not flip the link changes the level. -/
theorem protection_swapSites_ne (hL : 2 ≤ L) (hc : IsSplitting c) {l : Fin L} {b : Config L}
    (hb : b.2 l ≠ b.2 (l + 1)) : protection c (swapSites l b) ≠ protection c b := by
  obtain ⟨h1, h2, h3⟩ := hc l
  rw [protection_swapSites hL]
  intro e
  clear h1 h3
  cases x : b.2 l <;> cases y : b.2 (l + 1) <;> simp [x, y, sgn] at hb e <;>
    exact h2 (by linarith)

theorem protection_hop (hL : 2 ≤ L) (l : Fin L) (b : Config L) :
    protection c (flipLink l (swapSites l b)) = protection c b +
      2 * (c l * (sgn (!b.2 l) - linkPair l b) +
        c (l + 1) * (sgn (!b.2 (l + 1)) - linkPair (l + 1) b)) := by
  rw [protection_flipLink hL, protection_swapSites hL]
  change _ - 2 * (c l * linkPair l b + c (l + 1) * linkPair (l + 1) b) = _
  ring

/-- **A hop that flips the link keeps the level exactly on a free bond.** -/
theorem protection_hop_eq_iff (hL : 2 ≤ L) (hc : IsSplitting c) {l : Fin L} {b : Config L}
    (hb : b.2 l ≠ b.2 (l + 1)) :
    protection c (flipLink l (swapSites l b)) = protection c b ↔ IsFree l b := by
  have hc1 := (hc l).1
  have hc2 := (hc (l + 1)).1
  have hc3 := (hc l).2.1
  have key : ∀ {x y : ℤ}, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      (c l * ((s : ℝ) - x) + c (l + 1) * (((-s : ℤ) : ℝ) - y) = 0 ↔ s * x = 1 ∧ -s * y = 1) := by
    rintro x y (rfl | rfl) (rfl | rfl) s (rfl | rfl) <;> norm_num <;>
      first
        | (intro e; exact hc3 (by linarith))
        | exact hc1
        | exact hc2
  have hs : ∀ v, sgn v = 1 ∨ sgn v = -1 := by decide
  have hx : ∀ j, linkPair j b = 1 ∨ linkPair j b = -1 := fun j ↦ by
    rcases linkPair_eq_or j b with e | e
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr (by exact_mod_cast e)
  have h1 : sgn (!b.2 (l + 1)) = -sgn (!b.2 l) := by
    cases x : b.2 l <;> cases y : b.2 (l + 1) <;> simp_all [sgn]
  rw [protection_hop hL, IsFree, gaussVal, gaussVal, h1, add_eq_left,
    mul_eq_zero, or_iff_right two_ne_zero, key (hx l) (hx (l + 1)) _ (hs _)]
  exact (and_iff_right hb).symm

/-! ### Neighbouring configurations -/

/-- The configurations `b` and `b'` differ at most on the bond `l`, with the same number of bosons
on it. -/
def IsNear (l : Fin L) (b b' : Config L) : Prop :=
  (∀ j, j ≠ l → b.1 j = b'.1 j) ∧ (∀ j, j ≠ l → j ≠ l + 1 → b.2 j = b'.2 j) ∧
    (b.2 l).toNat + (b.2 (l + 1)).toNat = (b'.2 l).toNat + (b'.2 (l + 1)).toNat

instance (l : Fin L) (b b' : Config L) : Decidable (IsNear l b b') := by
  unfold IsNear
  infer_instance

theorem isNear_flipLink (l : Fin L) (b : Config L) : IsNear l b (flipLink l b) :=
  ⟨fun j hj ↦ by simp [flipLink, Function.update_of_ne hj], fun _ _ _ ↦ rfl, rfl⟩

theorem isNear_swapSites (hL : 2 ≤ L) {l : Fin L} {b : Config L} (hb : b.2 l ≠ b.2 (l + 1)) :
    IsNear l b (swapSites l b) := by
  refine ⟨fun _ _ ↦ rfl, fun j h1 h2 ↦ ?_, ?_⟩
  · rw [swapSites_site hL, ite_eq_right (by simp [h1, h2])]
  · rw [swapSites_site hL, swapSites_site hL, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    cases x : b.2 l <;> cases y : b.2 (l + 1) <;> simp_all

theorem isNear_hop (hL : 2 ≤ L) {l : Fin L} {b : Config L} (hb : b.2 l ≠ b.2 (l + 1)) :
    IsNear l b (flipLink l (swapSites l b)) := by
  obtain ⟨h1, h2, h3⟩ := isNear_swapSites hL hb
  exact ⟨fun j hj ↦ (h1 j hj).trans ((isNear_flipLink l _).1 j hj), h2, h3⟩

theorem isNear_of_entry_ne_zero (hL : 2 ≤ L) {l : Fin L} {b b' : Config L}
    (h : entry p l b b' ≠ 0) : IsNear l b b' := by
  by_contra hn
  refine h ?_
  have h1 : ¬ flipLink l b = b' := fun e ↦ hn (e ▸ isNear_flipLink l b)
  rw [entry, ite_eq_right h1, mul_zero, add_zero]
  split_ifs with hb h2 h3 h3
  · rfl
  · exact absurd (h2 ▸ isNear_hop hL hb) hn
  · exact absurd (h2 ▸ isNear_hop hL hb) hn
  · exact absurd (h3 ▸ isNear_swapSites hL hb) hn
  · simp

theorem exists_isNear_of_amp_ne_zero (hL : 2 ≤ L) {b b' : Config L} (hb : b ≠ b')
    (h : amp B p b b' ≠ 0) : ∃ l, IsNear l b b' := by
  rw [amp, ite_eq_right hb, zero_add] at h
  obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨l, isNear_of_entry_ne_zero hL hl⟩

omit [NeZero L] in
theorem flipLink_ne (l : Fin L) (b : Config L) : flipLink l b ≠ b := fun e ↦ by
  have h := congrFun (congrArg Prod.fst e) l
  simp [flipLink] at h

theorem swapSites_ne (hL : 2 ≤ L) (l : Fin L) (b : Config L) : swapSites l b ≠ b := fun e ↦ by
  have h := congrFun (congrArg Prod.snd e) l
  rw [swapSites_site hL] at h
  simp at h

/-- **The matrix element of a flip of a link.** -/
theorem amp_flipLink (hL : 2 ≤ L) {l : Fin L} (hl : l ∈ B) (b : Config L) :
    amp B p b (flipLink l b) = p.lam * (p.α₃ * occ (b.2 l) - p.α₄ * occ (b.2 (l + 1)) + 1) := by
  rw [amp, ite_eq_right (flipLink_ne l b).symm, zero_add, sum_eq_single l]
  · have h1 : ¬ flipLink l (swapSites l b) = flipLink l b := fun e ↦ by
      have h := congrFun (congrArg Prod.snd e) l
      change (swapSites l b).2 l = b.2 l at h
      rw [swapSites_site hL] at h
      simp at h
    have h2 : ¬ swapSites l b = flipLink l b := fun e ↦ by
      have h := congrFun (congrArg Prod.snd e) l
      change (swapSites l b).2 l = b.2 l at h
      rw [swapSites_site hL] at h
      simp at h
    rw [entry, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
    simp
  · intro l' _ h
    by_contra h0
    have h1 := (isNear_of_entry_ne_zero hL h0).1 l h.symm
    simp [flipLink] at h1
  · exact fun h ↦ absurd hl h

/-- **The matrix element of a hop that does not flip the link.** -/
theorem amp_swapSites (hL : 3 ≤ L) {l : Fin L} (hl : l ∈ B) {b : Config L}
    (hb : b.2 l ≠ b.2 (l + 1)) :
    amp B p b (swapSites l b) = p.lam * ((p.α₁ + p.α₂) / 2 * sgn (b.1 l) + 1) := by
  have hL2 : 2 ≤ L := by omega
  rw [amp, ite_eq_right (swapSites_ne hL2 l b).symm, zero_add, sum_eq_single l]
  · have h1 : ¬ flipLink l b = swapSites l b := fun e ↦ by
      have h := congrFun (congrArg Prod.fst e) l
      simp [flipLink, swapSites] at h
    rw [entry, ite_eq_right (flipLink_ne l _), ite_eq_left rfl, ite_eq_right h1, ite_eq_right hb]
    ring
  · intro l' _ h
    by_contra h0
    have h1 := (isNear_of_entry_ne_zero hL2 h0).2.1
    have h2 : l + 1 = l' := by
      by_contra h3
      have h4 := h1 (l + 1) h3 fun e ↦ h (add_right_cancel e).symm
      rw [swapSites_site hL2] at h4
      simp at h4
    have h5 : l = l' + 1 := by
      by_contra h3
      have h4 := h1 l h.symm h3
      rw [swapSites_site hL2] at h4
      simp at h4
    rw [← h2, add_assoc, left_eq_add] at h5
    have h6 := congrArg Fin.val h5
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hL] at h6
    simp at h6
  · exact fun h ↦ absurd hl h

/-! ### The two parts of the Hamiltonian -/

section Parts

variable (B c p)

/-- The part of `H₀ + λ H₁` that commutes with the protection. -/
def blockPart : Matrix (Config L) (Config L) ℂ := levelPart (protection c) (total B p)

/-- The part of `H₀ + λ H₁` that changes the protection. -/
def offPart : Matrix (Config L) (Config L) ℂ := total B p - blockPart B c p

theorem isHermitian_offPart : (offPart B c p).IsHermitian :=
  (isHermitian_total B p).sub (isHermitian_levelPart (isHermitian_total B p))

theorem levelPart_offPart : levelPart (protection c) (offPart B c p) = 0 := by
  rw [offPart, levelPart_sub, blockPart, levelPart_of_commute (commute_levelPart _ _), sub_self]

theorem faulty_eq (V : ℝ) :
    faulty B c p V = blockPart B c p + offPart B c p + V • diagonalReal (protection c) := by
  rw [offPart, add_sub_cancel]
  rfl

end Parts

theorem blockPart_apply (hL : 2 ≤ L) (a b : Config L) :
    blockPart B c p a b = if protection c a = protection c b then (amp B p a b : ℂ) else 0 := by
  rw [blockPart, levelPart, of_apply, total_apply hL]

theorem offPart_apply (hL : 2 ≤ L) (a b : Config L) :
    offPart B c p a b = if protection c a = protection c b then 0 else (amp B p a b : ℂ) := by
  rw [offPart, Matrix.sub_apply, blockPart_apply hL, total_apply hL]
  split_ifs <;> simp

omit [NeZero L] in
theorem flipLink_flipLink (l : Fin L) (b : Config L) : flipLink l (flipLink l b) = b := by
  simp [flipLink]

theorem swapSites_swapSites (hL : 2 ≤ L) (l : Fin L) (b : Config L) :
    swapSites l (swapSites l b) = b := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  rw [swapSites_site hL, swapSites_site hL]
  split_ifs <;> simp

private theorem entry_level (hL : 2 ≤ L) (hc : IsSplitting c) (l : Fin L) (a b : Config L) :
    (if protection c a = protection c b then entry p l a b else 0) =
      if IsFree l b then hopAmp p.J p.α₁ p.α₂ p.lam l b *
        (if a = flipLink l (swapSites l b) then 1 else 0) else 0 := by
  have e1 : flipLink l a = b ↔ a = flipLink l b :=
    ⟨fun e ↦ by rw [← e, flipLink_flipLink], fun e ↦ by rw [e, flipLink_flipLink]⟩
  have e2 : swapSites l a = b ↔ a = swapSites l b :=
    ⟨fun e ↦ by rw [← e, swapSites_swapSites hL], fun e ↦ by rw [e, swapSites_swapSites hL]⟩
  have e3 : flipLink l (swapSites l a) = b ↔ a = flipLink l (swapSites l b) :=
    ⟨fun e ↦ by
      rw [← e]
      change a = flipLink l (flipLink l (swapSites l (swapSites l a)))
      rw [flipLink_flipLink, swapSites_swapSites hL], fun e ↦ by
      rw [e]
      change flipLink l (flipLink l (swapSites l (swapSites l b))) = b
      rw [flipLink_flipLink, swapSites_swapSites hL]⟩
  have hs := swapSites_site hL l b
  simp only [entry, e1, e2, e3]
  by_cases ha : a = flipLink l (swapSites l b)
  · have h1 : ¬ a = swapSites l b := ha ▸ flipLink_ne l _
    have h2 : ¬ a = flipLink l b := fun e ↦ by
      have h := congrFun (congrArg Prod.snd (ha.symm.trans e)) l
      change (swapSites l b).2 l = b.2 l at h
      simp [hs] at h
    have s1 : a.2 l = !b.2 l := by
      rw [ha]
      exact (hs l).trans (ite_eq_left (Or.inl rfl))
    have s2 : a.2 (l + 1) = !b.2 (l + 1) := by
      rw [ha]
      exact (hs (l + 1)).trans (ite_eq_left (Or.inr rfl))
    have s3 : a.1 l = !b.1 l := by
      rw [ha]
      simp [flipLink, swapSites]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ha, s1, s2]
    by_cases hb : b.2 l = b.2 (l + 1)
    · rw [ite_eq_left (congrArg _ hb), ite_eq_right fun h : IsFree l b ↦ h.1 hb]
      simp
    · rw [ite_eq_right fun h ↦ hb (Bool.not_inj h)]
      have h3 := protection_hop_eq_iff hL hc hb
      rw [← ha] at h3
      simp only [h3, hopAmp, s1, s3, sgn_not]
      split_ifs <;> push_cast <;> ring
  · rw [ite_eq_right ha]
    by_cases hp : protection c a = protection c b
    · have h1 : ¬ a = flipLink l b := fun e ↦ protection_flipLink_ne hL hc l b (e ▸ hp)
      rw [ite_eq_left hp, ite_eq_right h1]
      by_cases hb : a.2 l = a.2 (l + 1)
      · simp [hb]
      · have h2 : ¬ a = swapSites l b := fun e ↦
          protection_swapSites_ne hL hc hb (by rw [e2.mpr e, hp])
        simp [h2]
    · simp [hp]

/-- **The part that commutes with the protection**, on a basis vector: the energy of the links, and
the hops on the free bonds. -/
theorem blockPart_mulVec_single (hL : 2 ≤ L) (hc : IsSplitting c) (b : Config L) :
    blockPart B c p *ᵥ Pi.single b 1 = (linkEnergy p b : ℂ) • (Pi.single b 1 : Config L → ℂ) +
      ∑ l ∈ B.filter (IsFree · b), (hopAmp p.J p.α₁ p.α₂ p.lam l b : ℂ) •
        (Pi.single (flipLink l (swapSites l b)) 1 : Config L → ℂ) := by
  funext a
  have h1 : (blockPart B c p *ᵥ Pi.single b 1) a = blockPart B c p a b := by simp
  rw [h1, blockPart_apply hL, Pi.add_apply, Finset.sum_apply, sum_filter]
  have h2 : (if protection c a = protection c b then (amp B p a b : ℂ) else 0) =
      (((if a = b then linkEnergy p b else 0) + ∑ l ∈ B,
        if protection c a = protection c b then entry p l a b else 0 : ℝ) : ℂ) := by
    by_cases hp : protection c a = protection c b
    · simp only [hp, ite_true, amp]
      by_cases hab : a = b
      · rw [hab]
      · simp [hab]
    · have hab : a ≠ b := fun e ↦ hp (e ▸ rfl)
      simp [hp, hab]
  rw [h2, sum_congr rfl fun l _ ↦ entry_level hL hc l a b, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · rw [Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  · refine sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp_all

/-! ### The second order -/

/-- The operator `E 𝒮(E)` of second order. -/
def secondOrder (B : Finset (Fin L)) (c : Fin L → ℝ) (p : Couplings) :
    Matrix (Config L) (Config L) ℂ := offPart B c p * levelPrimitive (protection c) (offPart B c p)

private theorem secondOrder_apply (hL : 2 ≤ L) {x y : Config L}
    (hxy : protection c x = protection c y) :
    secondOrder B c p x y = ((∑ k, if protection c k = protection c y then 0 else
      amp B p x k * amp B p k y / (protection c y - protection c k) : ℝ) : ℂ) := by
  rw [secondOrder, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [levelPrimitive, of_apply, offPart_apply hL, offPart_apply hL, hxy]
  by_cases h : protection c k = protection c y
  · simp [h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ite_eq_right h]
    push_cast
    ring

/-- **No intermediate configuration**: the matrix element of second order vanishes. -/
theorem secondOrder_apply_eq_zero (hL : 2 ≤ L) {x y : Config L}
    (hxy : protection c x = protection c y)
    (hk : ∀ k l l', IsNear l x k → IsNear l' k y → False) : secondOrder B c p x y = 0 := by
  rw [secondOrder_apply hL hxy, sum_eq_zero fun k _ ↦ ?_, Complex.ofReal_zero]
  split_ifs with h
  · rfl
  by_contra h0
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  obtain ⟨l, hl⟩ := exists_isNear_of_amp_ne_zero hL (fun e ↦ h (by rw [← e, hxy])) h1
  obtain ⟨l', hl'⟩ := exists_isNear_of_amp_ne_zero hL (fun e ↦ h (by rw [e])) h2
  exact hk k l l' hl hl'

/-- **Two intermediate configurations**: the matrix element of second order from `y` to `x`. -/
theorem secondOrder_apply_pair (hL : 2 ≤ L) {x y k₁ k₂ : Config L}
    (hxy : protection c x = protection c y) (hne : k₁ ≠ k₂)
    (h1 : protection c k₁ ≠ protection c y) (h2 : protection c k₂ ≠ protection c y)
    (hk : ∀ k l l', IsNear l x k → IsNear l' k y → k ≠ x → k ≠ y → k = k₁ ∨ k = k₂) :
    secondOrder B c p x y =
      ((amp B p x k₁ * amp B p k₁ y / (protection c y - protection c k₁) +
        amp B p x k₂ * amp B p k₂ y / (protection c y - protection c k₂) : ℝ) : ℂ) := by
  rw [secondOrder_apply hL hxy, ← sum_subset (subset_univ {k₁, k₂}) fun k _ hk' ↦ ?_,
    sum_pair hne, ite_eq_right h1, ite_eq_right h2]
  simp only [mem_insert, mem_singleton] at hk'
  split_ifs with h
  · rfl
  by_contra h0
  have h3 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have n1 : x ≠ k := fun e ↦ h (e ▸ hxy)
  have n2 : k ≠ y := fun e ↦ h (e ▸ rfl)
  obtain ⟨l, hl⟩ := exists_isNear_of_amp_ne_zero hL n1 h3
  obtain ⟨l', hl'⟩ := exists_isNear_of_amp_ne_zero hL n2 h4
  exact hk' (hk k l l' hl hl' n1.symm n2)

/-! ### The lower bound -/

/-- **A resonance of second order between two sectors gives a leaving probability that does not
depend on `V`.** Let the part of `ψ` in the sector of `b₀` be `u + (H₀' - e) y`, where `H₀'` is the
part of `H₀ + λ H₁` that commutes with the protection. Let `φ` vanish on this sector, let `u` and
`φ` be eigenvectors of `H₀'` with the eigenvalue `e` on one level of the protection, and let the
matrix element of second order between them be different from zero. Then the leaving probability is
at least a constant at all times between `s V / 2` and `s V`, for all large `V`. -/
theorem exists_le_leaving {ψ u φ y : Config L → ℂ} {b₀ : Config L} {e ν : ℝ}
    (hψ : sectorPart (fun j ↦ pseudoVal j b₀) ψ = u + (blockPart B c p *ᵥ y - (e : ℂ) • y))
    (hu : blockPart B c p *ᵥ u = (e : ℂ) • u) (hφ : blockPart B c p *ᵥ φ = (e : ℂ) • φ)
    (huN : ∀ b, u b ≠ 0 → protection c b = ν ∧ ∀ j, pseudoVal j b = pseudoVal j b₀)
    (hφN : ∀ b, φ b ≠ 0 → protection c b = ν ∧ ∃ j, pseudoVal j b ≠ pseudoVal j b₀)
    (hA : star φ ⬝ᵥ secondOrder B c p *ᵥ u ≠ 0) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      (∀ t ∈ Set.Icc (s * V / 2) (s * V), a ≤ leaving (faulty B c p V) ψ t) ∧
        a / 2 ≤ meanLeaving (faulty B c p V) ψ (s * V) := by
  have hd : ∀ χ : Config L → ℂ, (∀ b, χ b ≠ 0 → protection c b = ν) →
      diagonalReal (protection c) *ᵥ χ = (ν : ℂ) • χ := fun χ hχ ↦ by
    funext b
    rw [diagonalReal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hb : χ b = 0
    · simp [hb]
    · rw [hχ b hb]
  have h0 : star φ ⬝ᵥ u = 0 := by
    refine sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : φ b = 0
    · simp [h1]
    · by_cases h2 : u b = 0
      · simp [h2]
      · obtain ⟨j, hj⟩ := (hφN b h1).2
        exact absurd ((huN b h2).2 j) hj
  obtain ⟨s, a, V₀, hs, ha, hV₀, h1⟩ := exists_le_norm_resonant_transition
    (isHermitian_levelPart (isHermitian_total B p)) (commute_levelPart _ _)
    (isHermitian_offPart B c p) (levelPart_offPart B c p) hu hφ
    (hd u fun b hb ↦ (huN b hb).1) (hd φ fun b hb ↦ (hφN b hb).1) h0 hA y
  have hφ0 : 0 < ‖toLp 2 φ‖ := norm_pos_iff.mpr fun h2 ↦ hA (by
    rw [show φ = 0 from congrArg ofLp h2, star_zero, zero_dotProduct])
  refine ⟨s, a ^ 2 / ‖toLp 2 φ‖ ^ 2, V₀, hs, by positivity, hV₀, fun V hV ↦ ?_⟩
  have h3 : ∀ t ∈ Set.Icc (s * V / 2) (s * V),
      a ^ 2 / ‖toLp 2 φ‖ ^ 2 ≤ leaving (faulty B c p V) ψ t := fun t ht ↦ by
    rw [div_le_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (le_leaving _ ψ φ b₀ (fun b hb ↦ (hφN b hb).2) t)
    have h4 := h1 V hV t ht
    rw [hψ, faulty_eq]
    exact pow_le_pow_left₀ ha.le h4 2
  exact ⟨h3, half_le_mean (continuous_leaving _ _) (leaving_nonneg _ _)
    (mul_pos hs (one_pos.trans_le (hV₀.trans hV))) h3⟩

end Z2Stark

end LGT

end
