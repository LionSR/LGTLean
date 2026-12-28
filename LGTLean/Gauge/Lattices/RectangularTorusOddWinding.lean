/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Lattices.RectangularTorusParity
import Mathlib.GroupTheory.Index

/-!
# Which tori have an odd winding?

Consider integer potentials with even Laplacian on a rectangular
torus. A potential with at least one odd winding exists precisely
when at least one period is even. A binary potential suffices.
For mixed parity one can take alternating columns or rows. If the
periods are both even, one can pull back a triangular pattern from
the square whose side is their greatest common divisor.

The statements refer to the seam sums and plaquette conventions of
`LGTLean/Gauge/Lattices/RectangularTorusParity.lean`.
-/

open Finset

namespace LGT.RectangularTorus

variable {M N D : ℕ} [NeZero M] [NeZero N] [NeZero D]

/-- The potential which is one on even columns and zero on odd columns. -/
def stripe (hM : 2 ∣ M) (v : ZMod M × ZMod N) : ℤ :=
  if ZMod.castHom hM (ZMod 2) v.1 = 0 then 1 else 0

omit [NeZero M] [NeZero N] in
theorem stripe_binary (hM : 2 ∣ M) (v : ZMod M × ZMod N) :
    stripe hM v = 0 ∨ stripe hM v = 1 := by
  unfold stripe
  split <;> simp

omit [NeZero M] [NeZero N] in
private theorem stripe_succ (hM : 2 ∣ M) (x : ZMod M) (y : ZMod N) :
    stripe hM (x + 1, y) = 1 - stripe hM (x, y) := by
  simp only [stripe, map_add, map_one, show ∀ a : ZMod 2, a + 1 = 0 ↔ a ≠ 0 by decide]
  by_cases hx : ZMod.castHom hM (ZMod 2) x = 0 <;> simp only [hx, ne_eq, not_true_eq_false,
    not_false_eq_true, ite_true, ite_false] <;> norm_num

/-- The half-Laplacian of the striped potential is a unit charge at
each vertex, with sign alternating by columns. -/
theorem stripe_divergence (hM : 2 ∣ M) (v : ZMod M × ZMod N) :
    (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient (stripe hM)) v = 2 * (2 * stripe hM v - 1) := by
  obtain ⟨x, y⟩ := v
  have hh := stripe_succ hM (x - 1) y
  rw [sub_add_cancel] at hh
  rw [divergence_apply]
  simp only [Lattice.intGradient, sub_add_cancel, stripe_succ]
  change _ + ((stripe hM (x, y) - stripe hM (x, y)) -
    (stripe hM (x, y) - stripe hM (x, y))) = _
  omega

/-- The seam flux of the striped potential gradient. -/
theorem stripe_windings (hM : 2 ∣ M) :
    windings ((rectangularTorus M N).intGradient (stripe hM)) = ((N : ℤ), 0) := by
  apply Prod.ext
  · change (∑ j : ZMod N, (stripe hM (0, j) - stripe hM (0 + 1, j))) = _
    simp only [stripe, map_zero, zero_add, map_one, ite_true, one_ne_zero, ite_false]
    simp [ZMod.card]
  · change (∑ i : ZMod M, (stripe hM (i, (0 : ZMod N)) - stripe hM (i, (0 : ZMod N) + 1))) = _
    simp [stripe]

private theorem val_succ (hD : 2 ∣ D) (x : ZMod D) :
    (x + 1).val = if x.val + 1 < D then x.val + 1 else 0 := by
  have h := x.val_lt
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show x.val + 1 = D by omega, Nat.mod_self]

/-- The triangular pattern on a square of even side. On odd
antidiagonals it jumps at the diagonal and at the periodic seam.
It vanishes on the other antidiagonals. -/
def triangle (v : ZMod D × ZMod D) : ℤ :=
  if (v.1.val + v.2.val) % 2 = 1 ∧
    (v.1.val > v.2.val ↔ v.1.val + v.2.val < D) then 1 else 0

omit [NeZero D] in
theorem triangle_binary (v : ZMod D × ZMod D) :
    triangle v = 0 ∨ triangle v = 1 := by
  unfold triangle
  split <;> simp

/-- The corner differences of the pattern are one precisely along
the diagonal, including across both periodic seams. -/
theorem corner_triangle (hD : 2 ∣ D) (x y : ZMod D) :
    corner triangle x y = if x = y then 1 else 0 := by
  have hx := x.val_lt
  have hy := y.val_lt
  have he : x = y ↔ x.val = y.val := (ZMod.val_injective D).eq_iff.symm
  simp only [corner, triangle, val_succ hD, he]
  split_ifs <;> norm_num <;> first | decide | omega

private theorem sum_kernel (h : D ∣ N) :
    (∑ j : ZMod N, if ZMod.castHom h (ZMod D) j = 0 then (1 : ZMod 2) else 0) =
      ((N / D : ℕ) : ZMod 2) := by
  let f := (ZMod.castHom h (ZMod D)).toAddMonoidHom
  have hc := AddSubgroup.card_ker_mul_card_of_surjective (f := f) (ZMod.castHom_surjective h)
  rw [Nat.card_eq_fintype_card (α := ZMod D), Nat.card_eq_fintype_card (α := ZMod N),
    ZMod.card, ZMod.card] at hc
  rw [show N / D = Nat.card f.ker by
    conv => lhs; rw [← hc, Nat.mul_div_cancel _ (NeZero.pos D)]]
  rw [Nat.card_eq_fintype_card, sum_boole]
  congr 1
  exact (Fintype.card_subtype (fun j ↦ f j = 0)).symm

/-- On a common even divisor, the diagonal pattern gives both seam
parities at once. The horizontal parity counts the repeats in the
vertical direction, and conversely. -/
theorem exists_diagonal (hD : 2 ∣ D) (hM : D ∣ M) (hN : D ∣ N) :
    ∃ φ : ZMod M × ZMod N → ℤ, (∀ v, φ v = 0 ∨ φ v = 1) ∧
      (∀ v, Even ((rectangularTorus M N).divergence
        ((rectangularTorus M N).intGradient φ) v)) ∧
      ((windings ((rectangularTorus M N).intGradient φ)).1 : ZMod 2) = ((N / D : ℕ) : ZMod 2) ∧
      ((windings ((rectangularTorus M N).intGradient φ)).2 : ZMod 2) = ((M / D : ℕ) : ZMod 2) := by
  let p := ZMod.castHom hM (ZMod D)
  let r := ZMod.castHom hN (ZMod D)
  let φ := fun v : ZMod M × ZMod N ↦ triangle (p v.1, r v.2)
  have hc (x y) : corner φ x y = if p x = r y then 1 else 0 := by
    rw [← corner_triangle hD]
    simp only [corner, φ, map_add, map_one]
  have hd := even_of_corner_step φ (by
    intro x y
    simp only [hc, map_add, map_one, map_sub, eq_sub_iff_add_eq])
  refine ⟨φ, fun v ↦ triangle_binary _, hd, ?_, ?_⟩
  · rw [← sum_corner_horizontal φ hd 0 0]
    simp_rw [zero_add, hc, map_zero]
    simp_rw [map_natCast]
    have h := sum_range_residues (fun j ↦ if r j = 0 then 1 else 0)
    simp only [map_natCast] at h
    exact h.trans (sum_kernel hN)
  · rw [← sum_corner_vertical φ hd 0 0]
    simp_rw [zero_add, hc, map_zero]
    rw [sum_range_residues (fun j ↦ if p j = 0 then 1 else 0)]
    exact sum_kernel hM

/-- Every cut of the rectangular torus has even size. -/
theorem parityCut_even (φ : ZMod M × ZMod N → ℤ) :
    Even ((rectangularTorus M N).parityCut φ).card := by
  let T := rectangularTorus M N
  have he (e) : (if e ∈ T.parityCut φ then (1 : ZMod 2) else 0) = (T.intGradient φ e : ℤ) := by
    have hh : e ∈ T.parityCut φ ↔ ((T.intGradient φ e : ℤ) : ZMod 2) ≠ 0 := by
      rw [Lattice.parityCut, mem_filter, and_iff_right (mem_univ _), ne_eq, ne_eq,
        ZMod.intCast_eq_zero_iff_even, Lattice.intGradient]
      simp only [Int.even_iff]
      omega
    simp only [hh]
    exact (show ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x by decide) _
  have hr (y : ZMod N) : (∑ i, φ (i + 1, y)) = ∑ i, φ (i, y) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun i ↦ φ (i, y))
  have hu (x : ZMod M) : (∑ j, φ (x, j + 1)) = ∑ j, φ (x, j) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ φ (x, j))
  rw [← ZMod.natCast_eq_zero_iff_even]
  change ((T.parityCut φ).card : ZMod 2) = 0
  have hs : ∑ e, (if e ∈ T.parityCut φ then (1 : ZMod 2) else 0) = (T.parityCut φ).card := by
    simp
  rw [← hs]
  simp only [he, ← Int.cast_sum, Fintype.sum_prod_type, Fintype.sum_bool, T, Lattice.intGradient,
    sum_add_distrib, sum_sub_distrib, hu]
  rw [sum_comm, sum_comm (f := fun x y ↦ φ (x + 1, y))]
  simp only [hr, sub_self, Int.cast_zero]

/-- At least one period must be even. This necessity applies also
to potentials with arbitrary integral values. -/
theorem even_of_odd_winding {φ : ZMod M × ZMod N → ℤ}
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v))
    (ho : ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient φ) ≠ a + a) :
    Even M ∨ Even N := by
  rw [← Nat.even_mul, ← card_parityCut φ hd ho]
  exact parityCut_even φ

private theorem mixed_stripe (hN : 2 ∣ N) (v : ZMod M × ZMod N) :
    (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient (fun v ↦ stripe hN v.swap)) v =
      2 * (2 * stripe hN v.swap - 1) := by
  obtain ⟨x, y⟩ := v
  have hh := stripe_divergence hN (y, x)
  rw [divergence_apply] at hh ⊢
  rw [add_comm]
  exact hh

private theorem reduces_to_odd {i j : ℤ} {m n : ℕ}
    (hi : (i : ZMod 2) = (n : ZMod 2)) (hj : (j : ZMod 2) = (m : ZMod 2))
    (h : ¬(Even n ∧ Even m)) (a : ℤ × ℤ) : (i, j) ≠ a + a := by
  intro he
  refine h ⟨?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff_even, ← hi, ZMod.intCast_eq_zero_iff_even]
    exact ⟨a.1, congrArg Prod.fst he⟩
  · rw [← ZMod.natCast_eq_zero_iff_even, ← hj, ZMod.intCast_eq_zero_iff_even]
    exact ⟨a.2, congrArg Prod.snd he⟩

/-- Dividing both periods by their gcd leaves at least one odd period. -/
theorem reduced_parity (M N : ℕ) [NeZero M] [NeZero N] :
    ¬(Even (N / M.gcd N) ∧ Even (M / M.gcd N)) := by
  rintro ⟨hn, hm⟩
  have hd := Nat.gcd_pos_of_pos_left N (NeZero.pos M)
  have he : 2 * M.gcd N ∣ M.gcd N := by
    apply Nat.dvd_gcd
    · simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left M N)] using
        Nat.mul_dvd_mul_right (even_iff_two_dvd.mp hm) (M.gcd N)
    · simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_right M N)] using
        Nat.mul_dvd_mul_right (even_iff_two_dvd.mp hn) (M.gcd N)
  have := Nat.le_of_dvd hd he
  omega

/-- A binary potential with even Laplacian and a nonzero winding
modulo two exists precisely when at least one period is even. -/
theorem exists_odd_winding_iff (M N : ℕ) [NeZero M] [NeZero N] :
    (∃ φ : ZMod M × ZMod N → ℤ, (∀ v, φ v = 0 ∨ φ v = 1) ∧
      (∀ v, Even ((rectangularTorus M N).divergence
        ((rectangularTorus M N).intGradient φ) v)) ∧
      ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient φ) ≠ a + a) ↔
      Even M ∨ Even N := by
  constructor
  · rintro ⟨φ, _, hd, ho⟩
    exact even_of_odd_winding hd ho
  intro h
  by_cases hm : Even M
  · have hM := even_iff_two_dvd.mp hm
    by_cases hn : Even N
    · have hD := Nat.dvd_gcd hM (even_iff_two_dvd.mp hn)
      let _ : NeZero (M.gcd N) := ⟨(Nat.gcd_pos_of_pos_left N (NeZero.pos M)).ne'⟩
      obtain ⟨φ, hb, hd, hx, hy⟩ :=
        exists_diagonal hD (Nat.gcd_dvd_left M N) (Nat.gcd_dvd_right M N)
      exact ⟨φ, hb, hd, reduces_to_odd hx hy (reduced_parity M N)⟩
    refine ⟨stripe hM, stripe_binary hM, fun v ↦ ?_, fun a ↦ ?_⟩
    · rw [stripe_divergence, two_mul]
      exact Even.add_self _
    · rw [stripe_windings]
      intro he
      have hh : (N : ℤ) = a.1 + a.1 := congrArg Prod.fst he
      exact hn (by rw [Nat.even_iff]; omega)
  · have hN := even_iff_two_dvd.mp (h.resolve_left hm)
    refine ⟨fun v ↦ stripe hN v.swap, fun v ↦ stripe_binary hN _, fun v ↦ ?_, fun a he ↦ ?_⟩
    · rw [mixed_stripe, two_mul]
      exact Even.add_self _
    · have hh : (M : ℤ) = a.2 + a.2 := by
        have h₁ := congrArg Prod.fst (stripe_windings (N := M) hN)
        exact h₁.symm.trans (congrArg Prod.snd he)
      exact hm (by rw [Nat.even_iff]; omega)

end LGT.RectangularTorus
