/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Gauge.Lattices.SquareTorusSymmetry
import Mathlib.Algebra.Group.Nat.Even

/-!
# The two sublattices of a torus under translations and rotations

Let every link of the square lattice on a torus join an even and an odd vertex. The hypothesis is
stated for an arbitrary set of even vertices, without a formula for it. Then a translation by `v`
either preserves the two sublattices or exchanges them
(`LGT.even_add_iff_even_iff`), according to the parity of `v₁ + v₂` for representatives of `v`
(`LGT.even_add_iff`), and the rotation by `π/2` preserves them (`LGT.even_squareTorusRotation`).

Source for the two operations: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`,
`Transop` and `latrot`, lines 185–208.

## Main definitions

* `LGT.rectangularTorusTranslation` — the translations of a rectangular torus.
-/

namespace LGT

/-- **The translation of a rectangular torus** by the vector `v`. For `M = N` this is
`LGT.squareTorusTranslation`. -/
def rectangularTorusTranslation (M N : ℕ) (v : ZMod M × ZMod N) :
    (rectangularTorus M N).Iso (rectangularTorus M N) where
  vertex := Equiv.addRight v
  link := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl Bool)
  rev _ := false
  src_link _ := rfl
  dst_link := by
    rintro ⟨⟨x, y⟩, _ | _⟩ <;> refine Prod.ext ?_ ?_ <;> simp <;> abel

theorem rectangularTorusTranslation_self (L : ℕ) (v : ZMod L × ZMod L) :
    rectangularTorusTranslation L L v = squareTorusTranslation L v :=
  rfl

variable {M N : ℕ} {even : ZMod M × ZMod N → Prop}

/-- **A translation by `n` steps to the right and `m` steps up** changes the sublattice if and only
if `n + m` is odd. -/
theorem even_add_iff
    (hbip : ∀ e, even ((rectangularTorus M N).dst e) ↔ ¬even ((rectangularTorus M N).src e))
    (x : ZMod M × ZMod N) (n m : ℕ) :
    even (x + ((n : ZMod M), (m : ZMod N))) ↔ (even x ↔ Even (n + m)) := by
  induction n with
  | zero =>
    induction m with
    | zero =>
      have h : x + (((0 : ℕ) : ZMod M), ((0 : ℕ) : ZMod N)) = x := by
        refine Prod.ext ?_ ?_ <;> simp
      rw [h]
      simp
    | succ m ih =>
      have h := hbip (x + (((0 : ℕ) : ZMod M), (m : ZMod N)), true)
      have h1 : x + (((0 : ℕ) : ZMod M), ((m + 1 : ℕ) : ZMod N)) =
          (rectangularTorus M N).dst (x + (((0 : ℕ) : ZMod M), (m : ZMod N)), true) := by
        refine Prod.ext ?_ ?_ <;> simp [add_assoc]
      rw [h1, h]
      change ¬even (x + _) ↔ _
      rw [ih, ← add_assoc, Nat.even_add_one]
      tauto
  | succ n ih =>
    have h := hbip (x + ((n : ZMod M), (m : ZMod N)), false)
    have h1 : x + (((n + 1 : ℕ) : ZMod M), (m : ZMod N)) =
        (rectangularTorus M N).dst (x + ((n : ZMod M), (m : ZMod N)), false) := by
      refine Prod.ext ?_ ?_ <;> simp [add_assoc]
    rw [h1, h]
    change ¬even (x + _) ↔ _
    rw [ih, add_right_comm, Nat.even_add_one]
    tauto

/-- **A translation preserves the two sublattices or exchanges them.** -/
theorem even_add_iff_even_iff [NeZero M] [NeZero N]
    (hbip : ∀ e, even ((rectangularTorus M N).dst e) ↔ ¬even ((rectangularTorus M N).src e))
    (x v : ZMod M × ZMod N) : (even (x + v) ↔ even x) ↔ Even (v.1.val + v.2.val) := by
  have h := even_add_iff hbip x v.1.val v.2.val
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  rw [h]
  tauto

/-- **The rotation of the square torus preserves the two sublattices.** -/
theorem even_squareTorusRotation {L : ℕ} [NeZero L] {even : ZMod L × ZMod L → Prop}
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e))
    (x : ZMod L × ZMod L) : even ((squareTorusRotation L).vertex x) ↔ even x := by
  have h1 := even_add_iff (M := L) (N := L) hbip 0 x.1.val x.2.val
  have h2 := even_add_iff (M := L) (N := L) hbip 0 x.2.val 0
  have h3 := even_add_iff (M := L) (N := L) hbip (x.2, -x.1) 0 x.1.val
  simp only [ZMod.natCast_zmod_val, zero_add, Nat.cast_zero, add_zero] at h1 h2 h3
  rw [show ((x.2, -x.1) : ZMod L × ZMod L) + (0, x.1) = (x.2, 0) by simp, h2] at h3
  change even (x.2, -x.1) ↔ even (x.1, x.2)
  rw [h1, Nat.even_add]
  tauto

end LGT
