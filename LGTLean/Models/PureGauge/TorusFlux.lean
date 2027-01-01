/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Gauge.Lattices.TorusDistance
import LGTLean.Models.PureGauge.AbelianDuality

/-!
# Holonomies and neutrality for finite abelian lattice fields on a torus

The row and column identities, and hence neutrality, also hold for
infinite abelian groups. These definitions and lemmas were previously
in `Examples.TorusTopologicalDegeneracy`.
-/

open Finset

noncomputable section

namespace LGT.AbelianDuality

/-- The plaquettes of the torus. -/
abbrev torusPlaquettes (M N : ℕ) :
    ZMod M × ZMod N → Σ x : ZMod M × ZMod N, (rectangularTorus M N).Path x x :=
  fun v ↦ ⟨v, rectangularPlaquette v⟩

variable {M N : ℕ}

section Group

variable {G : Type*} [CommGroup G]

theorem flux_torus (g : TorusLink M N → G) (p : ZMod M × ZMod N) :
    flux (torusPlaquettes M N) g p =
      g (p, false) * g ((p.1 + 1, p.2), true) * (g ((p.1, p.2 + 1), false))⁻¹ *
        (g (p, true))⁻¹ := by
  simp [flux_apply, rectangularPlaquette, Lattice.Path.holonomy, mul_assoc]

variable [NeZero M] [NeZero N]

/-- The product of the horizontal links in the row `y`, a character with values in the group. -/
def rowHolonomy (y : ZMod N) : (TorusLink M N → G) →* G where
  toFun g := ∏ x, g ((x, y), false)
  map_one' := by simp
  map_mul' g g' := by simp [Finset.prod_mul_distrib]

/-- The product of the vertical links in the column `x`. -/
def columnHolonomy (x : ZMod M) : (TorusLink M N → G) →* G where
  toFun g := ∏ y, g ((x, y), true)
  map_one' := by simp
  map_mul' g g' := by simp [Finset.prod_mul_distrib]

omit [NeZero N] in
/-- The product of the fluxes in a row. -/
theorem prod_flux_row (g : TorusLink M N → G) (y : ZMod N) :
    ∏ x, flux (torusPlaquettes M N) g (x, y) =
      rowHolonomy (M := M) y g * (rowHolonomy (M := M) (y + 1) g)⁻¹ := by
  simp only [flux_torus, Finset.prod_mul_distrib, Finset.prod_inv_distrib, rowHolonomy,
    MonoidHom.coe_mk, OneHom.coe_mk]
  have h : ∏ x : ZMod M, g ((x + 1, y), true) = ∏ x : ZMod M, g ((x, y), true) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [h]
  rw [mul_right_comm _ _ (_)⁻¹, mul_inv_cancel_right]

omit [NeZero M] in
/-- The product of the fluxes in a column. -/
theorem prod_flux_column (g : TorusLink M N → G) (x : ZMod M) :
    ∏ y, flux (torusPlaquettes M N) g (x, y) =
      columnHolonomy (N := N) (x + 1) g * (columnHolonomy (N := N) x g)⁻¹ := by
  simp only [flux_torus, Finset.prod_mul_distrib, Finset.prod_inv_distrib, columnHolonomy,
    MonoidHom.coe_mk, OneHom.coe_mk]
  have h : ∏ y : ZMod N, g ((x, y + 1), false) = ∏ y : ZMod N, g ((x, y), false) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [h, mul_inv_cancel_comm]

/-- **The product of all fluxes on the torus is one.** -/
theorem prod_flux_torus (g : TorusLink M N → G) : ∏ p, flux (torusPlaquettes M N) g p = 1 := by
  rw [Fintype.prod_prod_type_right]
  simp only [prod_flux_row, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have h : ∏ y : ZMod N, rowHolonomy (M := M) (y + 1) g = ∏ y : ZMod N, rowHolonomy (M := M) y g :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [h, mul_inv_cancel]

end Group

end LGT.AbelianDuality

end
