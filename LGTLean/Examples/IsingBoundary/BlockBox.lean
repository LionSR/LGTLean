/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockTime

/-!
# Exit tests in a fixed spatial square

To average the failure of the finite criterion we let the centre run
over the middle third of a square of side 3R and let the spatial radius
run over 0, …, R−1. Every such box lies inside the same cylinder. For
each point in that cylinder a given spatial coordinate can meet the
boundary at most twice, counting the two orientations.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

variable {L N : ℕ} [NeZero L] [NeZero N] {w y : ℝ} {m n R r h k : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)

/-- The square [m,n)² in the standard representatives. -/
def boxSites (L m n : ℕ) :=
  Fintype.piFinset (fun _ : Fin 2 ↦ (Ico m n).image (fun j : ℕ ↦ (j : ZMod L)))

theorem mem_boxSites (hn : n ≤ L) (p : 𝕍) :
    p ∈ boxSites L m n ↔ ∀ i, m ≤ (p i).val ∧ (p i).val < n := by
  rw [boxSites, Fintype.mem_piFinset]
  constructor
  · intro hp i
    obtain ⟨j, hj, hij⟩ := mem_image.mp (hp i)
    rcases mem_Ico.mp hj with ⟨h₁, h₂⟩
    rw [← hij, ZMod.val_natCast_of_lt (h₂.trans_le hn)]
    exact ⟨h₁, h₂⟩
  exact fun hp i ↦ mem_image.mpr ⟨_, mem_Ico.mpr (hp i), ZMod.natCast_zmod_val _⟩

omit [NeZero L] in
theorem card_boxSites (m : ℕ) (hn : n ≤ L) :
    (boxSites L m n).card = (n - m) ^ 2 := by
  have hi : Set.InjOn (fun j : ℕ ↦ (j : ZMod L)) ↑(Ico m n) := by
    intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt ((mem_Ico.mp hi).2.trans_le hn),
      ZMod.val_natCast_of_lt ((mem_Ico.mp hj).2.trans_le hn)] using congrArg ZMod.val he
  rw [boxSites, Fintype.card_piFinset]
  simp only [card_image_of_injOn hi, Nat.card_Ico, prod_const, card_univ, Fintype.card_fin]

theorem boxSites_middle (hl : 4 * R ≤ L) :
    boxSites L R (2 * R) ⊆ boxSites L 0 (3 * R) := by
  intro u hu
  rw [mem_boxSites (by omega : 2 * R ≤ L)] at hu
  rw [mem_boxSites (by omega : 3 * R ≤ L)]
  exact fun i ↦ ⟨Nat.zero_le _, (hu i).2.trans_le (by omega)⟩

/-- Space-time centre. -/
def blockCentre (u : 𝕍) (k : ℕ) : Option (Fin 2) → ℕ
  | none => k
  | some i => (u i).val

/-- The window of times of radius h around k. -/
def blockWindow (N k h : ℕ) [NeZero N] := univ.filter fun z : ZMod N ↦ z.val ≤ k + h ∧ k ≤ z.val + h

/-- Two boundary indicators, counted separately even at zero radius. -/
def faceCount (d c r : ℕ) : ℝ := (if d = c + r then 1 else 0) + if d + r = c then 1 else 0

theorem faceCount_nonneg (d c r : ℕ) : 0 ≤ faceCount d c r := by
  unfold faceCount
  split_ifs <;> norm_num

theorem sum_faceCount (d c R : ℕ) : ∑ r ∈ range R, faceCount d c r ≤ 2 := by
  have h₁ : ((range R).filter fun r ↦ d = c + r).card ≤ 1 := by
    refine card_le_one.mpr fun r hr s hs ↦ ?_
    have := (mem_filter.mp hr).2
    have := (mem_filter.mp hs).2
    omega
  have h₂ : ((range R).filter fun r ↦ d + r = c).card ≤ 1 := by
    refine card_le_one.mpr fun r hr s hs ↦ ?_
    have := (mem_filter.mp hr).2
    have := (mem_filter.mp hs).2
    omega
  simp only [faceCount, sum_add_distrib, sum_boole]
  exact_mod_cast show _ + _ ≤ 2 by exact Nat.add_le_add h₁ h₂

variable {u : Fin 2 → ZMod L} (hl : 4 * R ≤ L) (hn : 2 * k ≤ N) (hu : u ∈ boxSites L R (2 * R))
  (hr : r < R) (hh : h < k)

local notation "B" => centredBox (sides L N) (blockCentre u k) (sides r h)

include hl hu hr in
theorem block_inside :
    B ⊆ ((boxSites L 0 (3 * R) ×ˢ blockWindow N k h).image (columnEquiv L N)) := by
  intro v hv
  have hv' := (mem_filter.mp hv).2
  rw [mem_boxSites (by omega : 2 * R ≤ L)] at hu
  refine mem_image.mpr ⟨_, mem_product.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, hv' none⟩⟩,
    (columnEquiv L N).apply_symm_apply v⟩
  rw [mem_boxSites (by omega : 3 * R ≤ L)]
  intro i
  have hi : (v (some i)).val ≤ (u i).val + r := (hv' (some i)).1
  have := hu i
  exact ⟨Nat.zero_le _, show (v (some i)).val < 3 * R by omega⟩

include hl hu hr hh in
theorem block_radii (i : Option (Fin 2)) : sides r h i < blockCentre u k i := by
  rw [mem_boxSites (by omega : 2 * R ≤ L)] at hu
  cases i with
  | none => exact hh
  | some i => exact hr.trans_le (hu i).1

include hl hu hn in
omit [NeZero N] in
theorem block_bounds (i : Option (Fin 2)) : 2 * blockCentre u k i ≤ sides L N i := by
  rw [mem_boxSites (by omega : 2 * R ≤ L)] at hu
  cases i with
  | none => exact hn
  | some i =>
    have := (hu i).2
    change 2 * (u i).val ≤ L
    omega

include hl hn hu hr hh in
theorem block_internal : Disjoint B (walls _) ∧ pt L N u k ∈ B := by
  constructor
  · refine disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨i, hi⟩ := (mem_filter.mp hv').2
    have hv'' := ((mem_filter.mp hv).2 i).2
    rw [hi, ZMod.val_zero, zero_add] at hv''
    exact (block_radii hl hu hr hh i).not_ge hv''
  refine mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩
  have hv : (pt L N u k i).val = blockCentre u k i := by
    cases i with
    | none => exact ZMod.val_natCast_of_lt (by omega : k < N)
    | some i => rfl
  rw [hv]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

end LGT.Ising.Boundary
