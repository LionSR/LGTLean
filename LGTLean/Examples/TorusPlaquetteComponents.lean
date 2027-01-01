/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.TorusTopologicalDegeneracy
import LGTLean.Gauge.Forest
import LGTLean.Gauge.Lattices.RectangularTorusParity
import LGTLean.Gauge.PlaquetteComponents

/-!
# Additive invariants of the electric flux on a torus

Gauss charges and the two seam fluxes generate all additive invariants
of the plaquette moves on a rectangular torus. This holds for values in
any abelian group. One applies the classification of flat connections
to the values of the invariant on the unit link fields.

In particular, when `w` has divergence `2q`, reflection about `w/2`
fixes a plaquette component in charge sector `q` precisely when both
seam fluxes of `w` are even. This is the component version of the
decomposition into plaquettes and two loops in arXiv:2006.10038v2,
lines 160–162 and 613–614.
-/

open Finset

noncomputable section

namespace LGT.RectangularTorus

open AbelianDuality

variable {M N : ℕ} [NeZero M] [NeZero N] {G : Type*} [AddCommGroup G]
  {χ : (TorusLink M N → ℤ) →+ G}

private theorem values_on_links (hχ : ∀ p, χ (rectangularPlaquette p).flow = 0) :
    ∃ (k : ZMod M × ZMod N → G) (a b : G), ∀ e,
      χ (Pi.single e 1) = k ((rectangularTorus M N).src e) - k ((rectangularTorus M N).dst e) +
        (windingLoop 0 0 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) e).toAdd := by
  let f := fun e ↦ Multiplicative.ofAdd (χ (Pi.single e 1))
  have hf : flux (torusPlaquettes M N) f = 1 := by
    funext p
    have hh := hχ p
    simp only [rectangularPlaquette, Lattice.Path.flow, map_zero, map_add, map_neg] at hh
    rw [flux_torus]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, Pi.one_apply,
      toAdd_one, f, toAdd_ofAdd]
    rw [← hh]
    abel
  let a := rowHolonomy (M := M) (0 : ZMod N) f
  let b := columnHolonomy (N := N) (0 : ZMod M) f
  let g := windingLoop (0 : ZMod M) (0 : ZMod N) a b
  obtain ⟨k, hk⟩ := exists_gaugeAct_of_flux_torus (g := f * g⁻¹)
    (by rw [map_mul, map_inv, hf, flux_windingLoop, inv_one, mul_one])
    (by rw [map_mul, map_inv, rowHolonomy_windingLoop]; exact mul_inv_cancel _)
    (by rw [map_mul, map_inv, columnHolonomy_windingLoop]; exact mul_inv_cancel _)
  refine ⟨fun v ↦ (k v).toAdd, a.toAdd, b.toAdd, fun e ↦ ?_⟩
  have he := congrFun (mul_inv_eq_iff_eq_mul.mp hk) e
  have hh := congrArg Multiplicative.toAdd he
  simpa only [f, g, Pi.mul_apply, GroupElement.gaugeAct, Pi.one_apply, mul_one,
    toAdd_mul, toAdd_inv, toAdd_ofAdd,
    ofAdd_toAdd, sub_eq_add_neg] using hh

private theorem sum_loop (l : TorusLink M N → ℤ) (a b : G) :
    (∑ e, l e • (windingLoop 0 0 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) e).toAdd) =
      (windings l).1 • a + (windings l).2 • b := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, windingLoop, apply_ite Multiplicative.toAdd,
    toAdd_one, toAdd_ofAdd, smul_ite, smul_zero, sum_add_distrib]
  rw [sum_comm (f := fun x y ↦ if x = 0 then l ((x, y), false) • a else 0)]
  simp [windings, Finset.sum_smul, add_comm]

/-- Every additive flux observable conserved by all plaquette moves
is a linear combination of the Gauss charges and the two seam fluxes.
The coefficients can belong to any abelian group. -/
theorem invariant_decomposition (hχ : ∀ p, χ (rectangularPlaquette p).flow = 0) :
    ∃ (k : ZMod M × ZMod N → G) (a b : G), ∀ l, χ l =
      (∑ v, (rectangularTorus M N).divergence l v • k v) +
      ((windings l).1 • a + (windings l).2 • b) := by
  obtain ⟨k, a, b, hk⟩ := values_on_links hχ
  refine ⟨k, a, b, fun l ↦ ?_⟩
  have hl : ∑ e, l e • Pi.single e (1 : ℤ) = l := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hl, map_sum]
  simp only [map_zsmul, hk, smul_add, sum_add_distrib, sum_loop, Lattice.sum_divergence_zsmul]

/-- Two integral electric fields are related by plaquette moves
precisely when their divergences and both windings agree. -/
theorem plaquetteClass_eq_iff (l r : TorusLink M N → ℤ) :
    Lattice.plaquetteClass (torusPlaquettes M N) l =
      Lattice.plaquetteClass (torusPlaquettes M N) r ↔
      (rectangularTorus M N).divergence l = (rectangularTorus M N).divergence r ∧
        windings l = windings r := by
  constructor
  · intro he
    refine ⟨Lattice.divergence_eq_of_plaquetteClass he, ?_⟩
    have hh : Lattice.plaquetteGroup (torusPlaquettes M N) ≤
        (windings (M := M) (N := N) (X := ℤ)).ker :=
      Lattice.plaquetteGroup_le_ker windings_plaquette
    have h : windings (l - r) = 0 := hh (QuotientAddGroup.eq_iff_sub_mem.mp he)
    rwa [map_sub, sub_eq_zero] at h
  · rintro ⟨hd, hw⟩
    obtain ⟨k, a, b, hk⟩ := invariant_decomposition
      (χ := Lattice.plaquetteClass (torusPlaquettes M N)) Lattice.plaquetteClass_flow
    rw [hk l, hk r, hd, hw]

/-- Reflection about `w/2` has a fixed component in the sector of
half the divergence if and only if both seam sums are even. -/
theorem fixed_iff_even {w : TorusLink M N → ℤ} {q : ZMod M × ZMod N → ℤ}
    (hd : ∀ v, (rectangularTorus M N).divergence w v = 2 * q v) :
    (∃ l, (rectangularTorus M N).divergence l = q ∧
      Lattice.plaquetteClass (torusPlaquettes M N) (w - l) =
        Lattice.plaquetteClass (torusPlaquettes M N) l) ↔
      ∃ a : ℤ × ℤ, windings w = a + a := by
  constructor
  · rintro ⟨l, _, hl⟩
    have he := ((plaquetteClass_eq_iff _ _).mp hl).2
    rw [map_sub] at he
    exact ⟨_, sub_eq_iff_eq_add.mp he⟩
  · rintro ⟨c, hc⟩
    rw [Lattice.exists_fixed_iff hd]
    obtain ⟨k, a, b, hk⟩ := invariant_decomposition
      (χ := Lattice.plaquetteClass (torusPlaquettes M N)) Lattice.plaquetteClass_flow
    refine ⟨(∑ v, q v • k v) + (c.1 • a + c.2 • b), ?_⟩
    rw [hk, hc]
    simp only [hd, two_mul, Prod.fst_add, Prod.snd_add, add_smul, sum_add_distrib]
    abel

end LGT.RectangularTorus
