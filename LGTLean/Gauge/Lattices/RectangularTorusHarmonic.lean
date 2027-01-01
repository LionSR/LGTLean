/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Lattices.RectangularTorusOddWinding
import LGTLean.Net.CyclicDifference

/-!
# Binary harmonic functions on rectangular tori

In characteristic two the Laplacian factors, up to translation, into
the first differences in the two diagonal directions. Each first
difference has kernel of dimension `gcd M N`. For an even period
the two diagonals share a half-period. For odd periods they generate
the whole torus and their common invariants are the constants.

This is the count of binary harmonic functions in arXiv:2210.03727v2,
Appendix A and equations (B.8), (B.12), (B.16). The ground state
count in those equations is the square of the count here. The proof
works directly on the torus, including periods one and two, with loops
and parallel links counted according to the lattice conventions.
-/

open Finset ManyBody.CyclicDifference

namespace LGT.RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- Binary potentials harmonic modulo two. The factorization is
checked against the integer Laplacian in `mem_harmonic_iff`. -/
def harmonic (M N : ℕ) : AddSubgroup (ZMod M × ZMod N → ZMod 2) :=
  ((diff (1, 1)).comp (diff (1, -1))).ker

/-- The diagonal factorization of the Laplacian over the binary field. -/
theorem mem_harmonic_iff (φ : ZMod M × ZMod N → ℤ) :
    (fun v ↦ (φ v : ZMod 2)) ∈ harmonic M N ↔
      ∀ v, Even ((rectangularTorus M N).divergence
        ((rectangularTorus M N).intGradient φ) v) := by
  let f := fun v ↦ (φ v : ZMod 2)
  have he (x : ZMod M) (y : ZMod N) :
      diff (1, -1) f (x, y) = -corner φ x (y - 1) := by
    change f (x + 1, y + -1) - f (x, y) = _
    rw [corner, sub_add_cancel, Int.cast_sub, neg_sub, ← sub_eq_add_neg]
  change diff (1, -1) f ∈ (diff (1, 1)).ker ↔ _
  rw [mem_ker]
  constructor
  · intro h
    apply even_of_corner_step
    intro x y
    have hh : diff (1, -1) f (x + 1, y + 1) = diff (1, -1) f (x, y) := h (x, y)
    rwa [he, he, add_sub_cancel_right, neg_inj] at hh
  · rintro hd ⟨x, y⟩
    change diff (1, -1) f (x + 1, y + 1) = diff (1, -1) f (x, y)
    rw [he, he, add_sub_cancel_right, corner_step φ hd]

private theorem diagonal_card {v : ZMod M × ZMod N}
    (ho : addOrderOf v = M.lcm N) :
    Nat.card (diff (X := ZMod 2) v).ker = 2 ^ M.gcd N := by
  have hh := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (AddSubgroup.zmultiples v)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod M),
    Nat.card_eq_fintype_card (α := ZMod N), ZMod.card, ZMod.card,
    Nat.card_eq_fintype_card (α := ↥(AddSubgroup.zmultiples v)),
    Fintype.card_zmultiples, ho, ← Nat.gcd_mul_lcm] at hh
  rw [card_ker, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
    (Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (NeZero.pos M) (NeZero.pos N)) hh).symm]

private theorem diagonals_card (M N : ℕ) [NeZero M] [NeZero N] :
    Nat.card (diff (X := ZMod 2) ((1, -1) : ZMod M × ZMod N)).ker *
        Nat.card (diff (X := ZMod 2) ((1, 1) : ZMod M × ZMod N)).ker =
      2 ^ (2 * M.gcd N) := by
  rw [diagonal_card (by rw [Prod.addOrderOf_mk, addOrderOf_neg, ZMod.addOrderOf_one,
      ZMod.addOrderOf_one]),
    diagonal_card (by rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, ZMod.addOrderOf_one]),
    ← pow_add, two_mul]

/-- With an even period, both families of diagonals contribute
independently to the dimension. This gives the square root of the
counts in arXiv:2210.03727v2, (B.8) and (B.12). -/
theorem card_harmonic_even (h : Even M ∨ Even N) :
    Nat.card (harmonic M N) = 2 ^ (2 * M.gcd N) := by
  have hl : Even (M.lcm N) := by
    apply even_iff_two_dvd.mpr
    rcases h with hm | hn
    · exact dvd_trans (even_iff_two_dvd.mp hm) (Nat.dvd_lcm_left M N)
    · exact dvd_trans (even_iff_two_dvd.mp hn) (Nat.dvd_lcm_right M N)
  obtain ⟨k, hk⟩ := hl
  have ho : addOrderOf ((1, -1) : ZMod M × ZMod N) = M.lcm N := by
    rw [Prod.addOrderOf_mk, addOrderOf_neg, ZMod.addOrderOf_one, ZMod.addOrderOf_one]
  have h2 := addOrderOf_nsmul_eq_zero ((1, -1) : ZMod M × ZMod N)
  rw [ho, hk, add_smul] at h2
  have he : k • ((1, -1) : ZMod M × ZMod N) = k • ((1, 1) : ZMod M × ZMod N) := by
    refine Prod.ext rfl ?_
    have hh := congrArg Prod.snd h2
    simp only [Prod.smul_mk, Prod.snd_add, Prod.snd_zero, smul_neg] at hh ⊢
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← neg_add, neg_eq_zero] at hh; exact hh)
  have hn : k • ((1, -1) : ZMod M × ZMod N) ≠ 0 := by
    intro hz
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [ho] at hd
    have hp := Nat.lcm_pos (NeZero.pos M) (NeZero.pos N)
    have := Nat.le_of_dvd (show 0 < k by omega) hd
    omega
  exact (card_ker_comp_even hn he h2).trans (diagonals_card M N)

omit [NeZero M] in
private theorem half_one (ho : Odd M) : ∃ k : ℕ, k • ((1 : ZMod M) + 1) = 1 := by
  obtain ⟨k, hk⟩ := ho
  refine ⟨k + 1, ?_⟩
  rw [smul_add, ← add_smul, Nat.smul_one_eq_cast, show k + 1 + (k + 1) = M + 1 by omega,
    Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

private theorem common_card (hm : Odd M) (hn : Odd N) :
    Nat.card ((diff (X := ZMod 2) ((1, 1) : ZMod M × ZMod N)).ker ⊓
      (diff (1, -1)).ker : AddSubgroup (ZMod M × ZMod N → ZMod 2)) = 2 := by
  let K := ((diff (X := ZMod 2) ((1, 1) : ZMod M × ZMod N)).ker ⊓
    (diff (1, -1)).ker : AddSubgroup (ZMod M × ZMod N → ZMod 2))
  have he (f : K) (v : ZMod M × ZMod N) : f.val v = f.val 0 := by
    obtain ⟨m, hm'⟩ := half_one hm
    obtain ⟨n, hn'⟩ := half_one hn
    have hu := mem_ker.mp f.property.1
    have hv := mem_ker.mp f.property.2
    have hx : Function.Periodic f.val (1, 0) := by
      have hh := (hu.add_period hv).nsmul m
      simpa only [Prod.mk_add_mk, add_neg_cancel, Prod.smul_mk, smul_zero, hm'] using hh
    have hy : Function.Periodic f.val (0, 1) := by
      have hh := (hu.sub_period hv).nsmul n
      simpa only [Prod.mk_sub_mk, sub_self, sub_neg_eq_add, Prod.smul_mk, smul_zero, hn'] using hh
    have h := ((hx.nsmul v.1.val).add_period (hy.nsmul v.2.val)) 0
    simpa [Prod.smul_mk] using h
  let e : K ≃ ZMod 2 :=
    { toFun := fun f ↦ f.val 0
      invFun := fun a ↦ ⟨fun _ ↦ a, mem_ker.mpr fun _ ↦ rfl, mem_ker.mpr fun _ ↦ rfl⟩
      left_inv := fun f ↦ Subtype.ext (funext fun v ↦ (he f v).symm)
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

/-- When both periods are odd the two families of diagonals share
one constant mode. This gives the square root of the count in
arXiv:2210.03727v2, (B.16). -/
theorem card_harmonic_odd (hm : Odd M) (hn : Odd N) :
    Nat.card (harmonic M N) * 2 = 2 ^ (2 * M.gcd N) := by
  have hp := hm.mul hn
  have ht : (M * N) • ((1, 1) : ZMod M × ZMod N) = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, Prod.addOrderOf_mk, ZMod.addOrderOf_one,
      ZMod.addOrderOf_one]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have he := card_ker_comp_odd (1, -1) _ hp ht
  rw [common_card hm hn, diagonals_card] at he
  exact he

end LGT.RectangularTorus
