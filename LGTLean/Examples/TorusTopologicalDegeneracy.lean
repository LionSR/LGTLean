/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Gauge.Lattices.SquareTorusWindings
import LGTLean.Models.PureGauge.TopologicalSectors
import LGTLean.Examples.RectangleWeakCouplingInformation

/-!
# The topological degeneracy of the `ℤ_n` theory on the torus at weak coupling

Let `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` be the Hamiltonian of the `ℤ_n` gauge theory on the
periodic `M × N` lattice, `n ≥ 2`, and let `96 e |λ| ≤ Δ_n = 2 - 2 cos(2 π / n)`. The `n²` lowest
gauge-invariant energies lie in an interval whose length is a polynomial in `M` and `N` times
`e^{-min(M, N)/4}`, and the others are at least `4 Δ_n / 3` above
(`LGT.AbelianDuality.exists_topological_degeneracy_torus`). The states belong to the sectors of the
two 't Hooft loops around the torus, and no operator on a region away from a row and a column tells
them apart, up to an exponentially small error. This holds for every finite abelian group
(`LGT.AbelianDuality.exists_degenerate_groundStates_torus`). No gap is assumed, and the condition on
`λ` does not depend on the size of the torus.

The general part is `LGTLean/Models/PureGauge/TopologicalSectors.lean`. This file supplies the
fluxes and the windings of the torus: the product of the fluxes is one
(`LGT.AbelianDuality.prod_flux_torus`), every configuration of fluxes with the product one occurs
(`LGT.AbelianDuality.exists_flux_torus_eq`), and a configuration without flux and with trivial
holonomies around the torus is a pure gauge (`LGT.AbelianDuality.exists_gaugeAct_of_flux_torus`).
The holonomies of a row and of a column are characters of the configurations, and without flux they
do not depend on the row and the column, which may be chosen far from a given region.

The paper version, a numerical check and the relation to known results are in
`docs/conjectures/torus_degeneracy.md`.
-/

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section


namespace LGT

namespace AbelianDuality

open Z2 (cyclicPrefixProd cyclicPrefixProd_zero cyclicPrefixProd_add_one
  apply_eq_apply_zero_of_add_one)

/-- The links of the torus. -/
abbrev TorusLink (M N : ℕ) : Type := (ZMod M × ZMod N) × Bool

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

/-- **Every configuration of fluxes with the product one occurs on the torus.** -/
theorem exists_flux_torus_eq (u : ZMod M × ZMod N → G) (hu : ∏ p, u p = 1) :
    ∃ g : TorusLink M N → G, flux (torusPlaquettes M N) g = u := by
  classical
  set R : ZMod N → G := fun y ↦ ∏ x, u (x, y) with hR
  have hR1 : ∏ y, R y = 1 := by rw [← hu, Fintype.prod_prod_type_right]
  set w : ZMod N → ZMod M → G := fun y x ↦
    u (x, y) * (Pi.mulSingle 0 (R y)⁻¹ : ZMod M → G) x with hw
  have hw1 (y : ZMod N) : ∏ x, w y x = 1 := by
    simp only [hw, Finset.prod_mul_distrib]
    rw [Finset.prod_pi_mulSingle']
    simp [hR]
  refine ⟨fun e ↦ if e.2 then cyclicPrefixProd (w e.1.2) e.1.1 else
    (Pi.mulSingle 0 (cyclicPrefixProd R e.1.2)⁻¹ : ZMod M → G) e.1.1, funext fun p ↦ ?_⟩
  rw [flux_torus]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [cyclicPrefixProd_add_one _ (hw1 p.2), cyclicPrefixProd_add_one _ hR1]
  simp only [hw]
  by_cases h : p.1 = 0
  · rw [h, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, ← h, Prod.mk.eta]
    simp only [_root_.mul_inv_rev, inv_inv]
    generalize cyclicPrefixProd R p.2 = a
    generalize cyclicPrefixProd (fun x ↦ u (x, p.2) * _) p.1 = b
    generalize u p = c
    generalize R p.2 = d
    calc _ = (b⁻¹ * b) * (a * a⁻¹) * (d⁻¹ * d) * c := by ac_rfl
      _ = c := by simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
    simp only [mul_one, one_mul, inv_one, Prod.mk.eta]
    exact mul_inv_cancel_comm _ _

/-- The holonomies along two rows agree without flux. -/
theorem rowHolonomy_eq_of_flux_eq_one {g : TorusLink M N → G}
    (hg : flux (torusPlaquettes M N) g = 1) (y y' : ZMod N) :
    rowHolonomy (M := M) y g = rowHolonomy (M := M) y' g := by
  have h (y : ZMod N) : rowHolonomy (M := M) (y + 1) g = rowHolonomy (M := M) y g := by
    have h1 := prod_flux_row g y
    rw [hg] at h1
    simp only [Pi.one_apply, Finset.prod_const_one] at h1
    exact (mul_inv_eq_one.1 h1.symm).symm
  have h1 := apply_eq_apply_zero_of_add_one (fun y ↦ rowHolonomy (M := M) y g) h
  exact (h1 y).trans (h1 y').symm

/-- The holonomies along two columns agree without flux. -/
theorem columnHolonomy_eq_of_flux_eq_one {g : TorusLink M N → G}
    (hg : flux (torusPlaquettes M N) g = 1) (x x' : ZMod M) :
    columnHolonomy (N := N) x g = columnHolonomy (N := N) x' g := by
  have h (x : ZMod M) : columnHolonomy (N := N) (x + 1) g = columnHolonomy (N := N) x g := by
    have h1 := prod_flux_column g x
    rw [hg] at h1
    simp only [Pi.one_apply, Finset.prod_const_one] at h1
    exact mul_inv_eq_one.1 h1.symm
  have h1 := apply_eq_apply_zero_of_add_one (fun x ↦ columnHolonomy (N := N) x g) h
  exact (h1 x).trans (h1 x').symm

/-- **A configuration without flux and with trivial holonomies around the torus is a pure
gauge.** -/
theorem exists_gaugeAct_of_flux_torus {g : TorusLink M N → G}
    (hg : flux (torusPlaquettes M N) g = 1) (hrow : rowHolonomy (M := M) (0 : ZMod N) g = 1)
    (hcol : columnHolonomy (N := N) (0 : ZMod M) g = 1) :
    ∃ k, g = GroupElement.gaugeAct (Λ := rectangularTorus M N) k 1 := by
  have hr (y : ZMod N) : ∏ x, g ((x, y), false) = 1 :=
    (rowHolonomy_eq_of_flux_eq_one hg y 0).trans hrow
  set row : ZMod N → ZMod M → G := fun y ↦ cyclicPrefixProd fun x ↦ g ((x, y), false) with hrowd
  set col : ZMod N → G := cyclicPrefixProd fun y ↦ g ((0, y), true) with hcold
  have hrow1 (y x) : row y (x + 1) = row y x * g ((x, y), false) :=
    cyclicPrefixProd_add_one _ (hr y) x
  have hcol1 (y) : col (y + 1) = col y * g ((0, y), true) := cyclicPrefixProd_add_one _ hcol y
  -- the vertical links
  have hv (y : ZMod N) (x : ZMod M) :
      row y x * g ((x, y), true) = g ((0, y), true) * row (y + 1) x := by
    have h : ∀ x, row y (x + 1) * g ((x + 1, y), true) * (row (y + 1) (x + 1))⁻¹ =
        row y x * g ((x, y), true) * (row (y + 1) x)⁻¹ := fun x ↦ by
      have h1 := congrFun hg (x, y)
      rw [flux_torus, Pi.one_apply, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      change g ((x, y), false) * g ((x + 1, y), true) =
        g ((x, y), true) * g ((x, y + 1), false) at h1
      rw [hrow1, hrow1, mul_assoc (row y x), h1, _root_.mul_inv_rev]
      calc _ = (g ((x, y + 1), false) * (g ((x, y + 1), false))⁻¹) *
            (row y x * g ((x, y), true) * (row (y + 1) x)⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel, one_mul]
    have h2 := apply_eq_apply_zero_of_add_one (fun x ↦ row y x * g ((x, y), true) *
      (row (y + 1) x)⁻¹) h x
    simp only [hrowd, cyclicPrefixProd_zero, one_mul, inv_one, mul_one] at h2
    exact mul_inv_eq_iff_eq_mul.1 h2
  refine ⟨fun v ↦ (col v.2 * row v.2 v.1)⁻¹, funext fun e ↦ ?_⟩
  simp only [GroupElement.gaugeAct, Pi.one_apply, mul_one, inv_inv]
  rw [eq_inv_mul_iff_mul_eq]
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · change col y * row y x * g ((x, y), false) = col y * row y (x + 1)
    rw [hrow1, mul_assoc]
  · change col y * row y x * g ((x, y), true) = col (y + 1) * row (y + 1) x
    rw [mul_assoc, hv, hcol1, mul_assoc]

/-- The holonomy around the torus of a pure gauge is one. -/
theorem holonomy_gaugeAct_one (k : ZMod M × ZMod N → G) (y : ZMod N) (x : ZMod M) :
    rowHolonomy (M := M) y (GroupElement.gaugeAct (Λ := rectangularTorus M N) k 1) = 1 ∧
      columnHolonomy (N := N) x (GroupElement.gaugeAct (Λ := rectangularTorus M N) k 1) = 1 := by
  simp only [rowHolonomy, columnHolonomy, MonoidHom.coe_mk, OneHom.coe_mk, GroupElement.gaugeAct,
    Pi.one_apply, mul_one, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  constructor
  · rw [show ∏ x : ZMod M, k (x + 1, y) = ∏ x : ZMod M, k (x, y) from
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl, mul_inv_cancel]
  · rw [show ∏ y : ZMod N, k (x, y + 1) = ∏ y : ZMod N, k (x, y) from
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl, mul_inv_cancel]

/-- **The two 't Hooft loops**: `a` on the horizontal links from the column `x`, and `b` on the
vertical links from the row `y`. -/
def windingLoop (x : ZMod M) (y : ZMod N) (a b : G) : TorusLink M N → G
  | ((x', _), false) => if x' = x then a else 1
  | ((_, y'), true) => if y' = y then b else 1

omit [NeZero M] [NeZero N] in
theorem flux_windingLoop (x : ZMod M) (y : ZMod N) (a b : G) :
    flux (torusPlaquettes M N) (windingLoop x y a b) = 1 := by
  funext p
  rw [flux_torus]
  simp only [windingLoop, Pi.one_apply]
  exact mul_inv_eq_one.2 (mul_inv_cancel_comm _ _)

omit [NeZero N] in
theorem rowHolonomy_windingLoop (x : ZMod M) (y y' : ZMod N) (a b : G) :
    rowHolonomy (M := M) y' (windingLoop x y a b) = a := by
  simp [rowHolonomy, windingLoop]

omit [NeZero M] in
theorem columnHolonomy_windingLoop (x x' : ZMod M) (y : ZMod N) (a b : G) :
    columnHolonomy (N := N) x' (windingLoop x y a b) = b := by
  simp [columnHolonomy, windingLoop]

end Group

/-! ### Distances on the torus -/

/-- The distance of two residues on the cycle. -/
def cycleDist (a b : ZMod M) : ℕ := (a - b).valMinAbs.natAbs

theorem cycleDist_self (a : ZMod M) : cycleDist a a = 0 := by simp [cycleDist]

theorem cycleDist_comm (a b : ZMod M) : cycleDist a b = cycleDist b a := by
  rw [cycleDist, ← neg_sub, ZMod.natAbs_valMinAbs_neg, cycleDist]

variable [NeZero M] [NeZero N]

omit [NeZero M] [NeZero N] in
theorem cycleDist_triangle (a b c : ZMod M) : cycleDist a c ≤ cycleDist a b + cycleDist b c := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

omit [NeZero N] in
theorem cycleDist_add_one_le (a : ZMod M) : cycleDist (a + 1) a ≤ 1 := by
  rw [cycleDist, add_sub_cancel_left]
  rcases Nat.lt_or_ge M 2 with h | h
  · have h1 : M = 1 := by have := NeZero.pos M; omega
    subst h1
    simp [Subsingleton.elim (1 : ZMod 1) 0]
  · have h1 := ZMod.valMinAbs_natCast_of_le_half (n := M) (a := 1) (by omega)
    rw [Nat.cast_one] at h1
    rw [h1]
    rfl

omit [NeZero M] [NeZero N] in
theorem cycleDist_half (a : ZMod M) : cycleDist a (a + (M / 2 : ℕ)) = M / 2 := by
  rw [cycleDist_comm, cycleDist, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half le_rfl]
  rfl

/-- The distance of two plaquettes of the torus. -/
def torusDist (p q : ZMod M × ZMod N) : ℕ := cycleDist p.1 q.1 + cycleDist p.2 q.2

omit [NeZero M] [NeZero N] in
theorem mem_plaquettesAt_torus [NeZero M] [NeZero N] {e : TorusLink M N} {p : ZMod M × ZMod N} :
    p ∈ plaquettesAt (torusPlaquettes M N) e ↔
      p = e.1 ∨ (if e.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)) = e.1 := by
  obtain ⟨v, _ | _⟩ := e <;>
    simp [plaquettesAt, rectangularPlaquette, Lattice.Path.links, eq_comm, or_comm]

/-- Two plaquettes with a common link agree in one coordinate and differ by at most one in the
other one. -/
theorem torusDist_le_one {e : TorusLink M N} {p q : ZMod M × ZMod N}
    (hp : p ∈ plaquettesAt (torusPlaquettes M N) e)
    (hq : q ∈ plaquettesAt (torusPlaquettes M N) e) : torusDist q p ≤ 1 := by
  rw [mem_plaquettesAt_torus] at hp hq
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · simp only [Bool.false_eq_true, ite_false, Prod.ext_iff] at hp hq
    have h1 : q.1 = p.1 := by
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> exact hq.1.trans hp.1.symm
    rw [torusDist, h1, cycleDist_self, zero_add]
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hp.2, hq.2, cycleDist_self]; exact zero_le_one
    · rw [hp.2, ← hq.2, cycleDist_comm]; exact cycleDist_add_one_le _
    · rw [hq.2, ← hp.2]; exact cycleDist_add_one_le _
    · rw [add_right_cancel (hq.2.trans hp.2.symm), cycleDist_self]; exact zero_le_one
  · simp only [ite_true, Prod.ext_iff] at hp hq
    have h1 : q.2 = p.2 := by
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> exact hq.2.trans hp.2.symm
    rw [torusDist, h1, cycleDist_self, add_zero]
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hp.1, hq.1, cycleDist_self]; exact zero_le_one
    · rw [hp.1, ← hq.1, cycleDist_comm]; exact cycleDist_add_one_le _
    · rw [hq.1, ← hp.1]; exact cycleDist_add_one_le _
    · rw [add_right_cancel (hq.1.trans hp.1.symm), cycleDist_self]; exact zero_le_one

theorem torusDist_le_add_one (p : ZMod M × ZMod N) (e : TorusLink M N) (p₁ : ZMod M × ZMod N)
    (h₁ : p₁ ∈ plaquettesAt (torusPlaquettes M N) e) (p₂ : ZMod M × ZMod N)
    (h₂ : p₂ ∈ plaquettesAt (torusPlaquettes M N) e) : torusDist p p₁ ≤ torusDist p p₂ + 1 := by
  have h := torusDist_le_one h₁ h₂
  have h1 := cycleDist_triangle p.1 p₂.1 p₁.1
  have h2 := cycleDist_triangle p.2 p₂.2 p₁.2
  simp only [torusDist] at h ⊢
  omega

/-! ### The characters of the windings -/

section Sectors

variable {G : Type*} [CommGroup G]

/-- A character of an abelian group in multiplicative notation. -/
def characterHom (χ : AddChar (Additive G) ℂ) : G →* ℂ where
  toFun a := χ (Additive.ofMul a)
  map_one' := χ.map_zero_eq_one
  map_mul' _ _ := χ.map_add_eq_mul _ _

/-- The character `χ₁(w₁) χ₂(w₂)` of the holonomies `w₁` in the row `y` and `w₂` in the column
`x`. -/
def windingCharacter (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ) (x : ZMod M)
    (y : ZMod N) : (TorusLink M N → G) →* ℂ :=
  (characterHom χ.1).comp (rowHolonomy y) * (characterHom χ.2).comp (columnHolonomy x)

theorem windingCharacter_apply (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ) (x : ZMod M)
    (y : ZMod N) (g : TorusLink M N → G) : windingCharacter χ x y g =
      χ.1 (Additive.ofMul (rowHolonomy y g)) * χ.2 (Additive.ofMul (columnHolonomy x g)) :=
  rfl

theorem norm_windingCharacter [Finite G] (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ)
    (x : ZMod M) (y : ZMod N) (g : TorusLink M N → G) : ‖windingCharacter χ x y g‖ = 1 := by
  rw [windingCharacter_apply, norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul]

/-- Without flux the row and the column do not matter. -/
theorem windingCharacter_eq_of_flux (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ)
    (x x' : ZMod M) (y y' : ZMod N) {t : TorusLink M N → G}
    (ht : flux (torusPlaquettes M N) t = 1) :
    windingCharacter χ x y t = windingCharacter χ x' y' t := by
  rw [windingCharacter_apply, windingCharacter_apply, rowHolonomy_eq_of_flux_eq_one ht y y',
    columnHolonomy_eq_of_flux_eq_one ht x x']

/-- The character is trivial on the links outside the row and the column. -/
theorem windingCharacter_mulSingle (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ)
    {x : ZMod M} {y : ZMod N} {e : TorusLink M N}
    (he : if e.2 then e.1.1 ≠ x else e.1.2 ≠ y) (a : G) :
    windingCharacter χ x y (Pi.mulSingle e a) = 1 := by
  have h1 : rowHolonomy (M := M) y (Pi.mulSingle e a) = 1 := by
    refine Finset.prod_eq_one fun x' _ ↦ Pi.mulSingle_eq_of_ne (M := fun _ : TorusLink M N ↦ G) ?_ a
    rintro rfl
    exact he rfl
  have h2 : columnHolonomy (N := N) x (Pi.mulSingle e a) = 1 := by
    refine Finset.prod_eq_one fun y' _ ↦ Pi.mulSingle_eq_of_ne (M := fun _ : TorusLink M N ↦ G) ?_ a
    rintro rfl
    exact he rfl
  rw [windingCharacter_apply, h1, h2, ofMul_one, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one,
    one_mul]

/-- The links of the row `y` and the column `x`. -/
def crossLinks (x : ZMod M) (y : ZMod N) : Finset (TorusLink M N) :=
  Finset.univ.image (fun x' ↦ ((x', y), false)) ∪ Finset.univ.image fun y' ↦ ((x, y'), true)

theorem mem_crossLinks {x : ZMod M} {y : ZMod N} {e : TorusLink M N} :
    e ∈ crossLinks x y ↔ if e.2 then e.1.1 = x else e.1.2 = y := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> simp [crossLinks, eq_comm]

theorem card_crossLinks_le (x : ZMod M) (y : ZMod N) : (crossLinks x y).card ≤ M + N := by
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_) <;>
    refine Finset.card_image_le.trans ?_ <;> simp [ZMod.card]

/-- A plaquette of a link in the row or in the column is near it. -/
theorem le_one_of_mem_crossLinks {x : ZMod M} {y : ZMod N} {e : TorusLink M N}
    (he : e ∈ crossLinks x y) {p : ZMod M × ZMod N}
    (hp : p ∈ plaquettesAt (torusPlaquettes M N) e) :
    cycleDist p.1 x ≤ 1 ∨ cycleDist p.2 y ≤ 1 := by
  rw [mem_crossLinks] at he
  have h1 : e.1 ∈ plaquettesAt (torusPlaquettes M N) e := mem_plaquettesAt_torus.2 (.inl rfl)
  have h2 := torusDist_le_one h1 hp
  rw [torusDist] at h2
  split_ifs at he
  · left; rw [he] at h2; omega
  · right; rw [he] at h2; omega

/-- **Two sectors have distant paths** for every region whose plaquettes `F` are at a distance of at
least `r + 1` from a column and from a row. -/
theorem hasDistantPaths_torus [Finite G] (χ χ' : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ)
    {B : Finset (TorusLink M N)} {F : Finset (ZMod M × ZMod N)}
    (hF : ∀ p ∉ F, Disjoint (torusPlaquettes M N p).2.links B) {n r : ℕ} (hn : F.card ≤ n)
    {x : ZMod M} {y : ZMod N}
    (hr : ∀ p ∈ F, r + 1 ≤ cycleDist p.1 x ∧ r + 1 ≤ cycleDist p.2 y) :
    HasDistantPaths (torusPlaquettes M N) torusDist (windingCharacter χ 0 0)
      (windingCharacter χ' 0 0) B (M + N) n r := by
  refine ⟨windingCharacter χ x y, windingCharacter χ' x y, crossLinks x y, F,
    ⟨norm_windingCharacter _ _ _, norm_windingCharacter _ _ _⟩, fun t ht ↦
      ⟨windingCharacter_eq_of_flux _ _ _ _ _ ht, windingCharacter_eq_of_flux _ _ _ _ _ ht⟩,
    fun e he a ↦ ?_, ?_, hF, card_crossLinks_le _ _, hn, fun e he p hp p' hp' ↦ ?_⟩
  · have h1 : if e.2 then e.1.1 ≠ x else e.1.2 ≠ y := by
      rw [mem_crossLinks] at he
      split_ifs at he ⊢ <;> exact he
    exact ⟨windingCharacter_mulSingle _ h1 a, windingCharacter_mulSingle _ h1 a⟩
  · refine Finset.disjoint_left.2 fun e he heB ↦ ?_
    have h1 : e.1 ∈ plaquettesAt (torusPlaquettes M N) e := mem_plaquettesAt_torus.2 (.inl rfl)
    have h2 : e.1 ∈ F := by
      by_contra h2
      exact Finset.disjoint_left.1 (hF _ h2) (Finset.mem_filter.1 h1).2 heB
    obtain ⟨h3, h4⟩ := hr _ h2
    rw [mem_crossLinks] at he
    split_ifs at he
    · rw [he, cycleDist_self] at h3; omega
    · rw [he, cycleDist_self] at h4; omega
  · obtain ⟨h3, h4⟩ := hr _ hp'
    have h5 := cycleDist_triangle p'.1 p.1 x
    have h6 := cycleDist_triangle p'.2 p.2 y
    rw [cycleDist_comm p'.1 p.1] at h5
    rw [cycleDist_comm p'.2 p.2] at h6
    rw [torusDist]
    rcases le_one_of_mem_crossLinks he hp with h7 | h7 <;> omega

/-- The plaquettes with a common link with the plaquette `p`. -/
def neighbours (p : ZMod M × ZMod N) : Finset (ZMod M × ZMod N) :=
  {p, (p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

theorem mem_neighbours {p q : ZMod M × ZMod N} {e : TorusLink M N}
    (hp : p ∈ plaquettesAt (torusPlaquettes M N) e)
    (hq : q ∈ plaquettesAt (torusPlaquettes M N) e) : q ∈ neighbours p := by
  rw [mem_plaquettesAt_torus] at hp hq
  simp only [neighbours, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · simp only [Bool.false_eq_true, ite_false, Prod.ext_iff] at hp hq ⊢
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h3.trans h1.symm, h4.trans h2.symm⟩
    · exact .inr (.inr (.inr (.inr ⟨h3.trans h1.symm, by rw [h2, ← h4, add_sub_cancel_right]⟩)))
    · exact .inr (.inr (.inr (.inl ⟨h3.trans h1.symm, by rw [h2, h4]⟩)))
    · exact .inl ⟨h3.trans h1.symm, add_right_cancel (h4.trans h2.symm)⟩
  · simp only [ite_true, Prod.ext_iff] at hp hq ⊢
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h3.trans h1.symm, h4.trans h2.symm⟩
    · exact .inr (.inr (.inl ⟨by rw [h1, ← h3, add_sub_cancel_right], h4.trans h2.symm⟩))
    · exact .inr (.inl ⟨by rw [h1, h3], h4.trans h2.symm⟩)
    · exact .inl ⟨add_right_cancel (h3.trans h1.symm), h4.trans h2.symm⟩

theorem cycleDist_neighbours {p q : ZMod M × ZMod N} (hq : q ∈ neighbours p) :
    cycleDist q.1 p.1 ≤ 1 ∧ cycleDist q.2 p.2 ≤ 1 := by
  have h1 {M : ℕ} [NeZero M] (a : ZMod M) : cycleDist (a - 1) a ≤ 1 := by
    have := cycleDist_add_one_le (a - 1)
    rwa [sub_add_cancel, cycleDist_comm] at this
  simp only [neighbours, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp [cycleDist_self, cycleDist_add_one_le, h1]

/-- A set of links around one plaquette is far from the opposite row and column. -/
theorem hasDistantPaths_torus_near [Finite G]
    (χ χ' : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ)
    (p : ZMod M × ZMod N) {B : Finset (TorusLink M N)}
    (hB : ∀ e ∈ B, e ∈ (torusPlaquettes M N p).2.links) {r : ℕ} (hM : r + 2 ≤ M / 2)
    (hN : r + 2 ≤ N / 2) :
    HasDistantPaths (torusPlaquettes M N) torusDist (windingCharacter χ 0 0)
      (windingCharacter χ' 0 0) B (M + N) 5 r := by
  refine hasDistantPaths_torus χ χ' (F := neighbours p) (fun q hq ↦ ?_) Finset.card_le_five
    (x := p.1 + (M / 2 : ℕ)) (y := p.2 + (N / 2 : ℕ)) fun q hq ↦ ?_
  · refine Finset.disjoint_left.2 fun e he heB ↦ hq (mem_neighbours (e := e) ?_ ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hB e heB⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  · obtain ⟨h1, h2⟩ := cycleDist_neighbours hq
    have h3 := cycleDist_triangle p.1 q.1 (p.1 + (M / 2 : ℕ))
    have h4 := cycleDist_triangle p.2 q.2 (p.2 + (N / 2 : ℕ))
    rw [cycleDist_half, cycleDist_comm p.1 q.1] at h3
    rw [cycleDist_half, cycleDist_comm p.2 q.2] at h4
    omega

/-! ### The degeneracy -/

/-- Two different pairs of characters are told apart by one of the two 't Hooft loops. -/
theorem exists_windingLoop_ne {χ χ' : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ}
    (h : χ ≠ χ') (x : ZMod M) (y : ZMod N) :
    ∃ a b : G, windingCharacter χ' (0 : ZMod M) (0 : ZMod N) (windingLoop x y a b) ≠
      windingCharacter χ 0 0 (windingLoop x y a b) := by
  by_contra! h1
  refine h (Prod.ext (DFunLike.ext _ _ fun a ↦ ?_) (DFunLike.ext _ _ fun b ↦ ?_))
  · have h2 := h1 a.toMul 1
    rw [windingCharacter_apply, windingCharacter_apply, rowHolonomy_windingLoop,
      columnHolonomy_windingLoop, ofMul_one, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one,
      mul_one, mul_one] at h2
    exact h2.symm
  · have h2 := h1 1 b.toMul
    rw [windingCharacter_apply, windingCharacter_apply, rowHolonomy_windingLoop,
      columnHolonomy_windingLoop, ofMul_one, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one,
      one_mul, one_mul] at h2
    exact h2.symm

variable [Fintype G]

/-- **The degenerate ground states of a finite abelian gauge theory on the torus at weak coupling.**
Let `G` be a finite abelian group and `H = Σ_e T_e - Σ_p v_p(hol_p)` on the periodic `M × N`
lattice, weakly coupled (`LGT.AbelianDuality.IsWeaklyCoupled`) with `|v_p| ≤ w`. For the pairs `χ`
of
characters of `G`, `|G|²` in number, there are orthonormal gauge-invariant eigenvectors `Ω_χ` with
the energies `E_χ` and the following properties.

* `Ω_χ` is the only ground state in the sector in which the two 't Hooft loops around the torus have
  the eigenvalues given by `χ`, with the gap `4 Δ / 3` in the sector.
* Every gauge-invariant eigenvector is a combination of the `Ω_χ`, or its energy is at least
  `E_χ + 4 Δ / 3` for some `χ`.
* `|E_χ - E_χ'| ≤ M N (2 Σ_h |c(h)| + w) 8 (M + N) (1 + 5 r) e^{-r/2}` for
  `1 ≤ r ≤ min(⌊M/2⌋, ⌊N/2⌋) - 2`.
* Let `B` be a set of links and `F` a set of plaquettes that contains those with a link in `B`, at a
  distance of at least `r + 1 ≥ 2` from a column and from a row. For every operator `K` on `B`, the
  expectation values in `Ω_χ` and `Ω_χ'` differ by at most `8 (M + N) (1 + |F| r) e^{-r/2} ‖K‖`, and
  `⟨Ω_χ, K Ω_χ'⟩ = 0` for `χ ≠ χ'`.

No gap is assumed, and the condition on the couplings does not depend on `M` and `N`. -/
theorem exists_degenerate_groundStates_torus [DecidableEq G] {c : G → ℂ}
    {v : ZMod M × ZMod N → G → ℝ} {Δ w : ℝ}
    (hw : IsWeaklyCoupled (torusPlaquettes M N) c v Δ 2 4) (hv : ∀ p a, |v p a| ≤ w) :
    ∃ (E₀ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ → ℝ)
      (Ω : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ →
        EuclideanSpace ℂ (Config fun _ : TorusLink M N ↦ G)),
      Orthonormal ℂ Ω ∧
      (∀ χ (k : ZMod M × ZMod N → G) (g : TorusLink M N → G),
        Ω χ (GroupElement.gaugeAct (Λ := rectangularTorus M N) k g) = Ω χ g) ∧
      (∀ χ, IsSectorGroundState (torusPlaquettes M N) c v (windingCharacter χ 0 0) (4 * Δ / 3)
        (E₀ χ) (Ω χ)) ∧
      (∀ ψ : EuclideanSpace ℂ (Config fun _ : TorusLink M N ↦ G),
        (∀ (k : ZMod M × ZMod N → G) (g : TorusLink M N → G),
          ψ (GroupElement.gaugeAct (Λ := rectangularTorus M N) k g) = ψ g) → ∀ μ : ℂ,
        fluxHamiltonian (torusPlaquettes M N) c v ψ = μ • ψ →
        ψ ∈ Submodule.span ℂ (Set.range Ω) ∨ ∃ (s : ℝ) (χ : _), μ = s ∧ E₀ χ + 4 * Δ / 3 ≤ s) ∧
      (∀ r : ℕ, 0 < r → r + 2 ≤ M / 2 → r + 2 ≤ N / 2 → ∀ χ χ',
        |E₀ χ' - E₀ χ| ≤ M * N * (2 * ∑ h, ‖c h‖ + w) * lineBound (M + N) 5 r) ∧
      ∀ (B : Finset (TorusLink M N)) (F : Finset (ZMod M × ZMod N)) (x : ZMod M) (y : ZMod N)
        (r : ℕ), 0 < r → (∀ p ∉ F, Disjoint (torusPlaquettes M N p).2.links B) →
        (∀ p ∈ F, r + 1 ≤ cycleDist p.1 x ∧ r + 1 ≤ cycleDist p.2 y) →
        ∀ K : Matrix (RegionConfig (fun _ : TorusLink M N ↦ G) B)
          (RegionConfig (fun _ : TorusLink M N ↦ G) B) ℂ,
        (∀ χ χ', ‖⟪Ω χ', toEuclideanLin (place B K) (Ω χ')⟫_ℂ -
          ⟪Ω χ, toEuclideanLin (place B K) (Ω χ)⟫_ℂ‖ ≤ lineBound (M + N) F.card r * ‖K‖) ∧
        ∀ χ χ', χ ≠ χ' → ⟪Ω χ, toEuclideanLin (place B K) (Ω χ')⟫_ℂ = 0 := by
  classical
  have hrange (u : ZMod M × ZMod N → G) (hu : ∏ p, u p = 1) := exists_flux_torus_eq u hu
  have hδ : 2 * (Δ * (2 : ℕ) / ((2 : ℕ) + 1)) = 4 * Δ / 3 := by push_cast; ring
  have hδ0 : 0 < 4 * Δ / 3 := by have := hw.pos; positivity
  have hpure (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ) (k : ZMod M × ZMod N → G) :
      windingCharacter χ (0 : ZMod M) (0 : ZMod N)
        (GroupElement.gaugeAct (Λ := rectangularTorus M N) k 1) = 1 := by
    rw [windingCharacter_apply, (holonomy_gaugeAct_one k 0 0).1, (holonomy_gaugeAct_one k 0 0).2,
      ofMul_one, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, one_mul]
  have hpflux (k : ZMod M × ZMod N → G) : flux (torusPlaquettes M N)
      (GroupElement.gaugeAct (Λ := rectangularTorus M N) k 1) = 1 := funext fun p ↦ by
    rw [flux_apply, GroupElement.holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one,
      mul_inv_cancel]
    rfl
  have hex (χ : AddChar (Additive G) ℂ × AddChar (Additive G) ℂ) :=
    hw.exists_isSectorGroundState prod_flux_torus hrange (norm_windingCharacter χ 0 0)
  choose E₀ Ω hΩ using hex
  rw [hδ] at hΩ
  have hplace (B : Finset (TorusLink M N)) (K : Matrix (RegionConfig (fun _ : TorusLink M N ↦ G) B)
      (RegionConfig (fun _ : TorusLink M N ↦ G) B) ℂ) := mem_supportedOperators_iff.1
        (place_mem_supportedOperators K)
  have hoff (B : Finset (TorusLink M N)) (K : Matrix (RegionConfig (fun _ : TorusLink M N ↦ G) B)
      (RegionConfig (fun _ : TorusLink M N ↦ G) B) ℂ) (y z : TorusLink M N → G)
      (h : place B K y z ≠ 0) (e : TorusLink M N) (he : e ∉ B) : y e = z e := by
    by_contra h1
    exact h ((hplace B K).1 _ _ ⟨e, he, h1⟩)
  have htrans (B : Finset (TorusLink M N)) (K : Matrix (RegionConfig (fun _ : TorusLink M N ↦ G) B)
      (RegionConfig (fun _ : TorusLink M N ↦ G) B) ℂ) (s : TorusLink M N → G)
      (hs : ∀ e ∈ B, s e = 1) (y z : TorusLink M N → G) :
      place B K (s * y) (s * z) = place B K y z := by
    by_cases h : ∃ e ∉ B, y e ≠ z e
    · obtain ⟨e, he, h⟩ := h
      rw [(hplace B K).1 _ _ ⟨e, he, h⟩,
        (hplace B K).1 _ _ ⟨e, he, fun h' ↦ h (mul_left_cancel h')⟩]
    · push Not at h
      exact (hplace B K).2 _ _ _ _ (fun e he ↦ by simp [hs e he]) (fun e he ↦ by simp [hs e he])
        (fun e he ↦ by simp [h e he]) h
  refine ⟨E₀, Ω, ⟨fun χ ↦ (hΩ χ).norm_eq, fun χ χ' hne ↦ ?_⟩, fun χ k g ↦ ?_, hΩ,
    fun ψ hψ μ hμ ↦ ?_, fun r hr hM hN χ χ' ↦ ?_,
    fun B F x y r hr hF hdist K ↦ ⟨fun χ χ' ↦ ?_, fun χ χ' hne ↦ ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := exists_windingLoop_ne hne (0 : ZMod M) (0 : ZMod N)
    have h := inner_eq_zero_of_sector (norm_windingCharacter χ 0 0) (flux_windingLoop _ _ a b) hab
      (A := 1) (fun y z ↦ by simp [Matrix.one_apply]) (hΩ χ).mem (hΩ χ').mem
    rwa [toLpLin_one, LinearMap.id_apply] at h
  · have h := (hΩ χ).mem _ (hpflux k) g
    rw [hpure, one_mul] at h
    rw [← h]
    refine congrArg (Ω χ) (funext fun e ↦ ?_)
    simp only [GroupElement.gaugeAct, Pi.mul_apply, Pi.one_apply, mul_one]
    exact mul_right_comm _ _ _
  · refine mem_span_or_le_of_sectors (V := ZMod M × ZMod N) (Λ := rectangularTorus M N) hpure
      (fun t ht ↦ ?_) hΩ hψ hμ
    by_cases h : rowHolonomy (M := M) (0 : ZMod N) t = 1 ∧
        columnHolonomy (N := N) (0 : ZMod M) t = 1
    · exact .inl (exists_gaugeAct_of_flux_torus ht h.1 h.2)
    · right
      simp only [windingCharacter_apply]
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rcases not_and_or.1 h with h1 | h1
      · rw [AddChar.sum_apply_eq_zero_iff_ne_zero.2 fun h2 ↦ h1 (ofMul_eq_zero.1 h2), zero_mul]
      · rw [AddChar.sum_apply_eq_zero_iff_ne_zero.2 fun h2 ↦ h1 (ofMul_eq_zero.1 h2), mul_zero]
  · have h := hw.abs_energy_sub_le prod_flux_torus hrange
      (dist := torusDist) (fun p ↦ by simp [torusDist, cycleDist_self]) torusDist_le_add_one hr
      (fun e ↦ hasDistantPaths_torus_near χ χ' e.1 (fun e' he' ↦ by
        rw [Finset.mem_singleton.1 he']
        exact (Finset.mem_filter.1 (mem_plaquettesAt_torus.2 (.inl rfl))).2) hM hN)
      (fun p ↦ hasDistantPaths_torus_near χ χ' p (fun _ h ↦ h) hM hN) hv hδ0 (hΩ χ) (hΩ χ')
    refine h.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  · refine (hw.norm_expectation_sub_le_of_sectors prod_flux_torus hrange (dist := torusDist)
      (fun p ↦ by simp [torusDist, cycleDist_self]) torusDist_le_add_one hr
      (hasDistantPaths_torus χ χ' hF le_rfl hdist) (hoff B K) (htrans B K) hδ0 (hΩ χ)
      (hΩ χ')).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_place_le _) (lineBound_nonneg _ _ _)
  · obtain ⟨a, b, hab⟩ := exists_windingLoop_ne hne x y
    refine inner_eq_zero_of_sector (norm_windingCharacter χ 0 0) (flux_windingLoop _ _ a b) hab
      (htrans B K _ fun e he ↦ ?_) (hΩ χ).mem (hΩ χ').mem
    have h1 : e.1 ∈ F := by
      by_contra h1
      exact Finset.disjoint_left.1 (hF _ h1)
        (Finset.mem_filter.1 (mem_plaquettesAt_torus.2 (.inl rfl))).2 he
    obtain ⟨h2, h3⟩ := hdist _ h1
    obtain ⟨⟨x', y'⟩, _ | _⟩ := e
    · refine ite_eq_right fun h4 ↦ ?_
      simp only [h4, cycleDist_self] at h2
      omega
    · refine ite_eq_right fun h4 ↦ ?_
      simp only [h4, cycleDist_self] at h3
      omega

end Sectors

/-! ### The `ℤ_N` theory -/

/-- **Weak coupling of the `ℤ_n` theory on the torus**: `96 e |λ| ≤ 2 - 2 cos(2 π / n)`. -/
theorem isWeaklyCoupled_torus {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 96 * Real.exp 1 * |lam| ≤ znGap n) :
    IsWeaklyCoupled (torusPlaquettes M N) (znKernel n lam) (fun _ ↦ znPotential n)
      (znGap n) 2 4 where
  inv := (isWeaklyCoupled_rectangle (m := 1) (n := 1) hn hlam).inv
  pos := znGap_pos hn
  add_le _ a ha := znPotential_add_le a ha
  card_plaquettes_le e := by
    refine (Finset.card_le_card (t := {e.1, if e.2 then (e.1.1 - 1, e.1.2) else
      (e.1.1, e.1.2 - 1)}) fun p hp ↦ ?_).trans Finset.card_le_two
    rw [mem_plaquettesAt_torus] at hp
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine hp.imp_right fun h ↦ ?_
    split_ifs at h ⊢ <;> rw [← h] <;> simp
  card_links_le p := Lattice.Path.card_links_le_length _
  two_le_left := le_rfl
  two_le_right := by norm_num
  weak := (isWeaklyCoupled_rectangle (m := 1) (n := 1) hn hlam).weak

/-- **The topological degeneracy of the `ℤ_n` theory on the torus at weak coupling, uniformly in the
volume.** Let `n ≥ 2` and `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` on the periodic `M × N`
lattice, with `96 e |λ| ≤ Δ_n`, `Δ_n = 2 - 2 cos(2 π / n)`. There are `n²` orthonormal
gauge-invariant eigenvectors whose energies differ by at most
`η = M N (4 |λ| + 2) 8 (M + N) (1 + 5 r) e^{-r/2}` for `1 ≤ r ≤ min(⌊M/2⌋, ⌊N/2⌋) - 2`, and every
gauge-invariant eigenvector outside their span has an energy of at least `4 Δ_n / 3` above one of
them. If `η < 4 Δ_n / 3`, the gauge-invariant eigenvectors with energies less than `4 Δ_n / 3` above
all of these span a space of dimension exactly `n²`. The eigenvectors belong to different
sectors of the 't Hooft loops around the torus, and no
operator on a region away from a row and a column distinguishes them, up to an exponentially small
error (`LGT.AbelianDuality.exists_degenerate_groundStates_torus`). -/
theorem exists_topological_degeneracy_torus {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 96 * Real.exp 1 * |lam| ≤ znGap n) :
    ∃ (ι : Type) (_ : Fintype ι) (E₀ : ι → ℝ) (Ω : ι → EuclideanSpace ℂ
        (Config fun _ : TorusLink M N ↦ Multiplicative (ZMod n))),
      Fintype.card ι = n ^ 2 ∧ Orthonormal ℂ Ω ∧
      (∀ i (k : ZMod M × ZMod N → Multiplicative (ZMod n)) (g : TorusLink M N → _),
        Ω i (GroupElement.gaugeAct (Λ := rectangularTorus M N) k g) = Ω i g) ∧
      (∀ i, fluxHamiltonian (torusPlaquettes M N) (znKernel n lam) (fun _ ↦ znPotential n) (Ω i) =
        (E₀ i : ℂ) • Ω i) ∧
      (∀ r : ℕ, 0 < r → r + 2 ≤ M / 2 → r + 2 ≤ N / 2 → ∀ i j,
        |E₀ i - E₀ j| ≤ M * N * (4 * |lam| + 2) * lineBound (M + N) 5 r) ∧
      (∀ ψ : EuclideanSpace ℂ (Config fun _ : TorusLink M N ↦ Multiplicative (ZMod n)),
        (∀ (k : ZMod M × ZMod N → Multiplicative (ZMod n)) (g : TorusLink M N → _),
          ψ (GroupElement.gaugeAct (Λ := rectangularTorus M N) k g) = ψ g) → ∀ μ : ℂ,
        fluxHamiltonian (torusPlaquettes M N) (znKernel n lam) (fun _ ↦ znPotential n) ψ = μ • ψ →
        ψ ∈ Submodule.span ℂ (Set.range Ω) ∨
          ∃ (s : ℝ) (i : ι), μ = s ∧ E₀ i + 4 * znGap n / 3 ≤ s) ∧
      ∀ r : ℕ, 0 < r → r + 2 ≤ M / 2 → r + 2 ≤ N / 2 →
        M * N * (4 * |lam| + 2) * lineBound (M + N) 5 r < 4 * znGap n / 3 →
        Module.finrank ℂ (Submodule.span ℂ
          {ψ : EuclideanSpace ℂ (Config fun _ : TorusLink M N ↦ Multiplicative (ZMod n)) |
            (∀ (k : ZMod M × ZMod N → Multiplicative (ZMod n)) (g : TorusLink M N → _),
              ψ (GroupElement.gaugeAct (Λ := rectangularTorus M N) k g) = ψ g) ∧
            ∃ μ : ℝ, fluxHamiltonian (torusPlaquettes M N) (znKernel n lam)
              (fun _ ↦ znPotential n) ψ = (μ : ℂ) • ψ ∧ ∀ i, μ < E₀ i + 4 * znGap n / 3}) =
          n ^ 2 := by
  obtain ⟨E₀, Ω, h1, h2, h3, h4, h5, -⟩ := exists_degenerate_groundStates_torus (M := M) (N := N)
    (isWeaklyCoupled_torus hn hlam) (w := 2) fun _ a ↦ by
      rw [znPotential, abs_mul, abs_two]
      linarith [Real.abs_cos_le_one (2 * Real.pi / n * a.toAdd.val)]
  have hE (r : ℕ) (hr : 0 < r) (hM : r + 2 ≤ M / 2) (hN : r + 2 ≤ N / 2) (i j) :
      |E₀ i - E₀ j| ≤ M * N * (4 * |lam| + 2) * lineBound (M + N) 5 r := by
    refine (h5 r hr hM hN j i).trans ?_
    have h6 := sum_norm_znKernel_le (N := n) lam
    have h7 := lineBound_nonneg (M + N) 5 r
    have h8 : 2 * ∑ h, ‖znKernel n lam h‖ + 2 ≤ 4 * |lam| + 2 := by linarith
    gcongr
  have hcard : Fintype.card (AddChar (Additive (Multiplicative (ZMod n))) ℂ ×
      AddChar (Additive (Multiplicative (ZMod n))) ℂ) = n ^ 2 := by
    rw [Fintype.card_prod, AddChar.card_eq, sq]
    simp [ZMod.card]
  refine ⟨_, inferInstance, E₀, Ω, hcard, h1, h2, fun i ↦ (h3 i).eigen, hE, h4,
    fun r hr hM hN hlt ↦ ?_⟩
  rw [← hcard, ← finrank_span_eq_card h1.linearIndependent]
  refine congrArg (fun K : Submodule ℂ _ ↦ Module.finrank ℂ K) (le_antisymm
    (Submodule.span_le.2 ?_) (Submodule.span_mono ?_))
  · rintro ψ ⟨hψ, μ, hμ, hlow⟩
    refine (h4 ψ hψ μ hμ).resolve_right ?_
    rintro ⟨s, i, hs, hi⟩
    have := hlow i
    rw [Complex.ofReal_inj.1 hs] at this
    linarith
  · rintro _ ⟨i, rfl⟩
    refine ⟨h2 i, E₀ i, (h3 i).eigen, fun j ↦ ?_⟩
    have := (abs_le.1 (hE r hr hM hN i j)).2
    linarith

end AbelianDuality

end LGT

end
