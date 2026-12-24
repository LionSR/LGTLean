/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CyclicCover
import LGTLean.Gauge.LatticeIso
import LGTLean.Gauge.Lattices.RectangularTorus

/-!
# A torus as a ring of blocks of rows

The rectangular torus with `M` columns and `N k` rows is the cyclic cover of length `N` of the torus
with `k` rows, cut along the vertical links that enter the row `0`
(`LGT.rectangularTorusCover`). A layer of the cover is a block of `k` rows. For `k = 1` the layers
are the rows. For `k = 2` a layer has one row of each kind of a pattern that alternates from row to
row, for example of a state that is invariant under the translation by one row only together with
the charge conjugation.

This is the geometry of the transfer operators of Zohar, Wahl, Burrello and Cirac,
arXiv:1607.08115, `SU2PEPS.tex`, lines 1227–1250, where also pairs of rows are
blocked (lines 1398–1399), for tori of any width and height.
-/

namespace LGT

variable {M N k : ℕ}

/-- The vertical links of a torus that enter the row `0`. -/
def rowCut (M k : ℕ) : Set ((ZMod M × ZMod k) × Bool) :=
  {e | e.2 = true ∧ e.1.2 + 1 = 0}

instance : DecidablePred (· ∈ rowCut M k) := fun e ↦
  inferInstanceAs (Decidable (e.2 = true ∧ e.1.2 + 1 = 0))

/-- The row with the number `b + k j`: the row `b` of the block `j`. -/
def blockRow (p : ZMod k × ZMod N) : ZMod (N * k) :=
  ((p.1.val + k * p.2.val : ℕ) : ZMod (N * k))

variable [NeZero k] [NeZero N]

theorem bijective_blockRow : Function.Bijective (blockRow (k := k) (N := N)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q h ↦ ?_, ?_⟩
  · have hlt : ∀ p : ZMod k × ZMod N, p.1.val + k * p.2.val < N * k := fun p ↦ by
      have h1 := ZMod.val_lt p.1
      have h2 : k * (p.2.val + 1) ≤ k * N := Nat.mul_le_mul_left k (ZMod.val_lt p.2)
      rw [mul_comm N k]
      rw [mul_add_one] at h2
      omega
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt (hlt p), Nat.mod_eq_of_lt (hlt q)] at h1
    have h2 := congrArg (· % k) h1
    have h3 := congrArg (· / k) h1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h2
    simp only [Nat.add_mul_div_left _ _ (NeZero.pos k), Nat.div_eq_of_lt (ZMod.val_lt _),
      zero_add] at h3
    exact Prod.ext (ZMod.val_injective k h2) (ZMod.val_injective N h3)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, mul_comm]

omit [NeZero N] in
/-- The row above the row `b` of a block, inside the block. -/
theorem blockRow_add_one {b : ZMod k} (hb : b + 1 ≠ 0) (j : ZMod N) :
    blockRow (b + 1, j) = blockRow (b, j) + 1 := by
  have h : (b + 1).val = b.val + 1 := by
    have h1 : b.val + 1 ≠ k := fun h ↦ hb (by
      rw [← ZMod.natCast_zmod_val b, ← Nat.cast_add_one, h, ZMod.natCast_self])
    have h2 := ZMod.val_lt b
    rw [← ZMod.val_natCast_of_lt (show b.val + 1 < k by omega), Nat.cast_add_one,
      ZMod.natCast_zmod_val]
  simp only [blockRow, h]
  push_cast
  ring

/-- The row above the last row of a block is the first row of the next block. -/
theorem blockRow_last {b : ZMod k} (hb : b + 1 = 0) (j : ZMod N) :
    blockRow (b + 1, j) = blockRow (b, j - 1) + 1 := by
  have h1 : b.val + 1 = k := by
    refine le_antisymm (ZMod.val_lt b) (Nat.le_of_dvd (Nat.succ_pos _) ?_)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add_one, ZMod.natCast_zmod_val, hb]
  have h2 : ((k * j.val : ℕ) : ZMod (N * k)) = ((k * ((j - 1).val + 1) : ℕ) : ZMod (N * k)) := by
    rw [ZMod.natCast_eq_natCast_iff, mul_comm N k]
    refine Nat.ModEq.mul_left' k ?_
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add_one, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_add_cancel]
  simp only [blockRow, hb, ZMod.val_zero, zero_add]
  rw [h2, ← Nat.cast_add_one]
  congr 1
  rw [mul_add_one]
  omega

/-- The vertices of the torus as pairs of a vertex of a block and the number of the block. -/
noncomputable def blockVertex (M k N : ℕ) [NeZero k] [NeZero N] :
    (ZMod M × ZMod k) × ZMod N ≃ ZMod M × ZMod (N * k) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.ofBijective _ bijective_blockRow))

theorem blockVertex_apply (a : ZMod M) (b : ZMod k) (j : ZMod N) :
    blockVertex M k N ((a, b), j) = (a, blockRow (b, j)) :=
  rfl

/-- The links of the torus by their sources: the bijection from the links of the cover. -/
noncomputable def blockLink (M k N : ℕ) [NeZero k] [NeZero N] :
    ((ZMod M × ZMod k) × Bool) × ZMod N ≃ (ZMod M × ZMod (N * k)) × Bool where
  toFun e := (blockVertex M k N (e.1.1, if e.1 ∈ rowCut M k then e.2 - 1 else e.2), e.1.2)
  invFun f :=
    let p := (blockVertex M k N).symm f.1
    ((p.1, f.2), if (p.1, f.2) ∈ rowCut M k then p.2 + 1 else p.2)
  left_inv e := by
    simp only [Equiv.symm_apply_apply]
    by_cases h : e.1 ∈ rowCut M k <;> simp [h]
  right_inv f := by
    by_cases h : (((blockVertex M k N).symm f.1).1, f.2) ∈ rowCut M k <;> simp [h]

/-- **A torus is a ring of blocks of rows**: the torus with `N k` rows is the cyclic cover of length
`N` of the torus with `k` rows, cut along the vertical links that enter the row `0`. -/
noncomputable def rectangularTorusCover (M k N : ℕ) [NeZero k] [NeZero N] :
    ((rectangularTorus M k).cyclicCover (rowCut M k) N).Iso (rectangularTorus M (N * k)) where
  vertex := blockVertex M k N
  link := blockLink M k N
  rev _ := false
  src_link _ := rfl
  dst_link := by
    rintro ⟨⟨⟨a, b⟩, _ | _⟩, j⟩
    · have h : ((a, b), false) ∉ rowCut M k := fun h ↦ Bool.false_ne_true h.1
      simp only [blockLink, Equiv.coe_fn_mk, ite_eq_right h]
      rfl
    · by_cases h : ((a, b), true) ∈ rowCut M k
      · simp only [blockLink, Equiv.coe_fn_mk, ite_eq_left h]
        exact Prod.ext rfl (blockRow_last h.2 j).symm
      · simp only [blockLink, Equiv.coe_fn_mk, ite_eq_right h]
        exact Prod.ext rfl (blockRow_add_one (fun hb ↦ h ⟨rfl, hb⟩) j).symm

end LGT
