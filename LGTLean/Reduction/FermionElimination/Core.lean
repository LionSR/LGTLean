/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Elimination of fermionic matter: the building blocks

Zohar and Cirac eliminate staggered fermions of a `U(N)` or `SU(2N)` lattice gauge theory by a
local unitary transformation that uses auxiliary Majorana modes. The construction uses on every
link an operator `P = e^{iπE}` with `P² = 1` that anticommutes with the link variable,
`P U + U P = 0` (`PU`). At a vertex, every incident link `i` carries an auxiliary Majorana mode
`ζ_i`, the vertex a further Majorana mode `c`, and `C_i = i c ζ_i` satisfies `C_i² = 1`. The
building blocks of the transformation are `V_i = P_i^{(1-C_i)/2} = ½(1 + C_i) + ½(1 - C_i) P_i`
(`VVV`).

This file proves, in any complex algebra and from these relations only:

* `V² = 1`, so conjugation by `V` is an automorphism;
* `V U V = C U` when `U` anticommutes with `P` and commutes with `C` (`VUV`);
* `V c V = P c` when `c` anticommutes with `C` and commutes with `P` (`ctrans`), and likewise
  for the Majorana modes `ζ`;
* `V X V = X` when `X` commutes with `C` and `P`.

Source: Zohar and Cirac, arXiv:1805.05347, lines 222–239 (`Ulocdef`, `VVdef`), lines 520–546 of
the appendix (`ZZZ`, `VVV`, `VUV`, `ctrans`), and line 144 (`PU`).

## Main definitions

* `LGT.FermionElimination.vOp` — `V = ½(1 + C) + ½(1 - C) P`.

## Main results

* `LGT.FermionElimination.vOp_mul_self`, `LGT.FermionElimination.vOp_conj_anticomm_P`,
  `LGT.FermionElimination.vOp_conj_anticomm_C`, `LGT.FermionElimination.vOp_conj_of_commute`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The building block `V = P^{(1-C)/2} = ½(1 + C) + ½(1 - C) P` of the transformation.
Source: arXiv:1805.05347, `VVV`, line 532. -/
def vOp (C P : R) : R :=
  (1 / 2 : ℂ) • (1 + C) + (1 / 2 : ℂ) • (1 - C) * P

section Projectors

/-! ### Computations with the two spectral projectors of `C` -/

theorem vOp_eq (C P : R) :
    vOp C P = (1 / 2 : ℂ) • (1 + C) + (1 / 2 : ℂ) • (1 - C) * P :=
  rfl

omit [Algebra ℂ R] in
theorem proj_mul_self_add (a b P : R) (hab : a + b = 1) (ha : a * a = a) (hb : b * b = b)
    (hab0 : a * b = 0) (hba0 : b * a = 0) (hPa : Commute P a) (hPb : Commute P b)
    (hP : P * P = 1) : (a + b * P) * (a + b * P) = 1 := by
  have t2 : a * (b * P) = 0 := by rw [← mul_assoc, hab0, zero_mul]
  have t3 : b * P * a = 0 := by rw [mul_assoc, hPa.eq, ← mul_assoc, hba0, zero_mul]
  have t4 : b * P * (b * P) = b := by
    rw [mul_assoc, ← mul_assoc P b P, hPb.eq, mul_assoc b P P, hP, mul_one, hb]
  calc (a + b * P) * (a + b * P) = a * a + a * (b * P) + b * P * a + b * P * (b * P) := by
        noncomm_ring
    _ = 1 := by rw [ha, t2, t3, t4, add_zero, add_zero, hab]

omit [Algebra ℂ R] in
theorem proj_conj_anticomm (a b P U : R) (ha : a * a = a) (hb : b * b = b)
    (hab0 : a * b = 0) (hba0 : b * a = 0) (hPa : Commute P a) (hPb : Commute P b)
    (hP : P * P = 1) (hUa : Commute U a) (hUb : Commute U b) (hUP : P * U = -(U * P)) :
    (a + b * P) * U * (a + b * P) = (a - b) * U := by
  have t1 : a * U * a = a * U := by rw [mul_assoc, hUa.eq, ← mul_assoc, ha]
  have t2 : a * U * (b * P) = 0 := by
    rw [mul_assoc a U, ← mul_assoc U b P, hUb.eq, mul_assoc b U P, ← mul_assoc a b, hab0,
      zero_mul]
  have t3 : b * P * U * a = 0 := by
    rw [mul_assoc (b * P) U a, hUa.eq, ← mul_assoc, mul_assoc b P a, hPa.eq, ← mul_assoc,
      hba0, zero_mul, zero_mul]
  have t4 : b * P * U * (b * P) = -(b * U) := by
    calc b * P * U * (b * P) = b * (P * (U * b)) * P := by noncomm_ring
      _ = b * (P * b) * U * P := by rw [hUb.eq]; noncomm_ring
      _ = b * b * (P * U) * P := by rw [hPb.eq]; noncomm_ring
      _ = -(b * U) := by rw [hb, hUP]; rw [show b * -(U * P) * P = -(b * U * (P * P)) by
            noncomm_ring, hP, mul_one]
  calc (a + b * P) * U * (a + b * P)
      = a * U * a + a * U * (b * P) + b * P * U * a + b * P * U * (b * P) := by noncomm_ring
    _ = (a - b) * U := by rw [t1, t2, t3, t4]; noncomm_ring

omit [Algebra ℂ R] in
theorem proj_conj_swap (a b P c : R) (hab : a + b = 1) (hab0 : a * b = 0) (hba0 : b * a = 0)
    (ha : a * a = a) (hb : b * b = b) (hPa : Commute P a) (hPb : Commute P b)
    (hca : c * a = b * c) (hcb : c * b = a * c) (hcP : Commute c P) :
    (a + b * P) * c * (a + b * P) = P * c := by
  have t1 : a * c * a = 0 := by rw [mul_assoc, hca, ← mul_assoc, hab0, zero_mul]
  have t2 : a * c * (b * P) = a * c * P := by
    rw [← mul_assoc, mul_assoc a c b, hcb, ← mul_assoc, ha]
  have t3 : b * P * c * a = b * c * P := by
    calc b * P * c * a = b * (P * (c * a)) := by noncomm_ring
      _ = b * (P * b) * c := by rw [hca]; noncomm_ring
      _ = b * c * P := by rw [hPb.eq, ← mul_assoc, hb, mul_assoc b P c, ← hcP.eq, ← mul_assoc]
  have t4 : b * P * c * (b * P) = 0 := by
    calc b * P * c * (b * P) = b * (P * (c * b)) * P := by noncomm_ring
      _ = b * (P * a) * c * P := by rw [hcb]; noncomm_ring
      _ = 0 := by rw [hPa.eq, ← mul_assoc, hba0, zero_mul, zero_mul, zero_mul]
  calc (a + b * P) * c * (a + b * P)
      = a * c * a + a * c * (b * P) + b * P * c * a + b * P * c * (b * P) := by noncomm_ring
    _ = (a + b) * (c * P) := by rw [t1, t2, t3, t4]; noncomm_ring
    _ = P * c := by rw [hab, one_mul, hcP.eq]

end Projectors

variable {C P : R}

/-- The projector `½(1 + C)`. -/
def projPlus (C : R) : R := (1 / 2 : ℂ) • (1 + C)

/-- The projector `½(1 - C)`. -/
def projMinus (C : R) : R := (1 / 2 : ℂ) • (1 - C)

theorem vOp_eq_proj (C P : R) : vOp C P = projPlus C + projMinus C * P :=
  rfl

theorem projPlus_add_projMinus (C : R) : projPlus C + projMinus C = 1 := by
  rw [projPlus, projMinus, ← smul_add, show (1 + C) + (1 - C) = (2 : ℂ) • (1 : R) by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem projPlus_sub_projMinus (C : R) : projPlus C - projMinus C = C := by
  rw [projPlus, projMinus, ← smul_sub, show (1 + C) - (1 - C) = (2 : ℂ) • C by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem smul_half_mul (x y : R) : ((1 / 2 : ℂ) • x) * ((1 / 2 : ℂ) • y) =
    (1 / 4 : ℂ) • (x * y) := by
  rw [smul_mul_smul_comm]; norm_num

section Involution

variable (hC : C * C = 1)
include hC

theorem projPlus_mul_self : projPlus C * projPlus C = projPlus C := by
  rw [projPlus, smul_half_mul, show (1 + C) * (1 + C) = (2 : ℂ) • (1 + C) by
    rw [show (1 + C) * (1 + C) = 1 + C + C + C * C by noncomm_ring, hC, two_smul]; abel,
    smul_smul]
  norm_num

theorem projMinus_mul_self : projMinus C * projMinus C = projMinus C := by
  rw [projMinus, smul_half_mul, show (1 - C) * (1 - C) = (2 : ℂ) • (1 - C) by
    rw [show (1 - C) * (1 - C) = 1 - C - C + C * C by noncomm_ring, hC, two_smul]; abel,
    smul_smul]
  norm_num

theorem projPlus_mul_projMinus : projPlus C * projMinus C = 0 := by
  rw [projPlus, projMinus, smul_half_mul,
    show (1 + C) * (1 - C) = 1 - C * C by noncomm_ring, hC, sub_self, smul_zero]

theorem projMinus_mul_projPlus : projMinus C * projPlus C = 0 := by
  rw [projPlus, projMinus, smul_half_mul,
    show (1 - C) * (1 + C) = 1 - C * C by noncomm_ring, hC, sub_self, smul_zero]

end Involution

theorem commute_projPlus {X : R} (h : Commute X C) : Commute X (projPlus C) :=
  ((Commute.one_right X).add_right h).smul_right _

theorem commute_projMinus {X : R} (h : Commute X C) : Commute X (projMinus C) :=
  ((Commute.one_right X).sub_right h).smul_right _

/-- **`V² = 1`.** Source: arXiv:1805.05347, line 236 (`V_i† = V_i`, and `V_i` is unitary). -/
theorem vOp_mul_self (hC : C * C = 1) (hP : P * P = 1) (hCP : Commute C P) :
    vOp C P * vOp C P = 1 :=
  proj_mul_self_add _ _ P (projPlus_add_projMinus C) (projPlus_mul_self hC)
    (projMinus_mul_self hC) (projPlus_mul_projMinus hC) (projMinus_mul_projPlus hC)
    (commute_projPlus hCP.symm) (commute_projMinus hCP.symm) hP

/-- **`V U V = C U`** for `U` anticommuting with `P` and commuting with `C`. Source:
arXiv:1805.05347, `VUV`, line 539. -/
theorem vOp_conj_anticomm_P (hC : C * C = 1) (hP : P * P = 1) (hCP : Commute C P) {U : R}
    (hUC : Commute U C) (hUP : P * U = -(U * P)) :
    vOp C P * U * vOp C P = C * U := by
  rw [vOp_eq_proj, proj_conj_anticomm _ _ P U (projPlus_mul_self hC) (projMinus_mul_self hC)
    (projPlus_mul_projMinus hC) (projMinus_mul_projPlus hC) (commute_projPlus hCP.symm)
    (commute_projMinus hCP.symm) hP (commute_projPlus hUC) (commute_projMinus hUC) hUP,
    projPlus_sub_projMinus]

/-- **`V c V = P c`** for `c` anticommuting with `C` and commuting with `P`. Source:
arXiv:1805.05347, `ctrans`, line 546; the same holds for the Majorana modes `ζ` (line 556). -/
theorem vOp_conj_anticomm_C (hC : C * C = 1) (hCP : Commute C P) {c : R}
    (hcC : c * C = -(C * c)) (hcP : Commute c P) :
    vOp C P * c * vOp C P = P * c := by
  have hca : c * projPlus C = projMinus C * c := by
    rw [projPlus, projMinus, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, mul_one, one_mul,
      hcC, sub_eq_add_neg]
  have hcb : c * projMinus C = projPlus C * c := by
    rw [projPlus, projMinus, mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, mul_one, one_mul,
      hcC, sub_neg_eq_add]
  exact proj_conj_swap _ _ P c (projPlus_add_projMinus C) (projPlus_mul_projMinus hC)
    (projMinus_mul_projPlus hC) (projPlus_mul_self hC) (projMinus_mul_self hC)
    (commute_projPlus hCP.symm) (commute_projMinus hCP.symm) hca hcb hcP

/-- `V X V = X` for `X` commuting with `C` and `P`. -/
theorem vOp_conj_of_commute (hC : C * C = 1) (hP : P * P = 1) (hCP : Commute C P) {X : R}
    (hXC : Commute X C) (hXP : Commute X P) : vOp C P * X * vOp C P = X := by
  have hXV : Commute X (vOp C P) :=
    (commute_projPlus hXC).add_right ((commute_projMinus hXC).mul_right hXP)
  rw [mul_assoc, hXV.eq, ← mul_assoc, vOp_mul_self hC hP hCP, one_mul]

end FermionElimination

end LGT

end
