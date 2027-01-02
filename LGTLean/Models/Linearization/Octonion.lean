/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.QuaternionLinearization
import Mathlib.LinearAlgebra.Dimension.Constructions
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The octonions

Mathlib has no octonions. `Octonion` is the Cayley–Dickson double of the real quaternions: pairs of
quaternions with the product `(a, b) (c, d) = (a c - d* b, d a + b c*)`. It is a real algebra of
dimension eight with a unit, neither commutative nor associative, whose norm form is multiplicative
(`Octonion.normSq_mul`), and `Re ((x y) z) = Re (x (y z))` (`Octonion.re_mul_assoc`), the identity
that makes the density of lattice gauge theory with values in `S⁷` well defined in
M. Skopenkov, arXiv:2012.02591, the remark after Definition `def-lattice-gauge`.

The eight units `octUnit a` are labelled by `(ZMod 2)³`. The product of two units is, up to the sign
`octMulSign`, the unit labelled by the sum (`octUnit_mul`); this gives the structure constants
`Re ((e_a e_b) e_c)` as integers that can be evaluated by the kernel (`re_octUnit_mul_mul`).

The octonions mention no gauge theory; they belong in a lower library and are kept here while the
linearization identity is their only use.
-/

open Finset
open scoped Quaternion

namespace LGT.Euclidean

/-- The octonions, as pairs of quaternions. -/
def Octonion : Type := ℍ[ℝ] × ℍ[ℝ]

namespace Octonion

noncomputable instance : AddCommGroup Octonion := inferInstanceAs (AddCommGroup (ℍ[ℝ] × ℍ[ℝ]))

noncomputable instance : Module ℝ Octonion := inferInstanceAs (Module ℝ (ℍ[ℝ] × ℍ[ℝ]))

@[ext] theorem ext {x y : Octonion} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

/-- The octonion with the given quaternion components. -/
def mk (a b : ℍ[ℝ]) : Octonion := (a, b)

@[simp] theorem mk_fst (a b : ℍ[ℝ]) : (mk a b).1 = a := rfl
@[simp] theorem mk_snd (a b : ℍ[ℝ]) : (mk a b).2 = b := rfl

/-- The Cayley–Dickson product. -/
noncomputable instance : Mul Octonion :=
  ⟨fun x y => (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)⟩

noncomputable instance : One Octonion := ⟨((1 : ℍ[ℝ]), (0 : ℍ[ℝ]))⟩

/-- The conjugation `(a, b)* = (a*, -b)`. -/
noncomputable instance : Star Octonion := ⟨fun x => (star x.1, -x.2)⟩

@[simp] theorem mul_fst (x y : Octonion) : (x * y).1 = x.1 * y.1 - star y.2 * x.2 := rfl
@[simp] theorem mul_snd (x y : Octonion) : (x * y).2 = y.2 * x.1 + x.2 * star y.1 := rfl
@[simp] theorem add_fst (x y : Octonion) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem add_snd (x y : Octonion) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem zero_fst : (0 : Octonion).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : Octonion).2 = 0 := rfl
@[simp] theorem neg_fst (x : Octonion) : (-x).1 = -x.1 := rfl
@[simp] theorem neg_snd (x : Octonion) : (-x).2 = -x.2 := rfl
@[simp] theorem one_fst : (1 : Octonion).1 = 1 := rfl
@[simp] theorem one_snd : (1 : Octonion).2 = 0 := rfl
@[simp] theorem smul_fst (r : ℝ) (x : Octonion) : (r • x).1 = r • x.1 := rfl
@[simp] theorem smul_snd (r : ℝ) (x : Octonion) : (r • x).2 = r • x.2 := rfl
@[simp] theorem star_fst (x : Octonion) : (star x).1 = star x.1 := rfl
@[simp] theorem star_snd (x : Octonion) : (star x).2 = -x.2 := rfl

noncomputable instance : NonAssocRing Octonion where
  __ := (inferInstance : AddCommGroup Octonion)
  left_distrib x y z := by
    ext1 <;> simp only [mul_fst, mul_snd, add_fst, add_snd, star_add] <;> noncomm_ring
  right_distrib x y z := by
    ext1 <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> noncomm_ring
  zero_mul x := by ext1 <;> simp
  mul_zero x := by ext1 <;> simp
  one_mul x := by ext1 <;> simp
  mul_one x := by ext1 <;> simp

instance : IsScalarTower ℝ Octonion Octonion :=
  ⟨fun r x y => by ext1 <;> simp [smul_sub, smul_add]⟩

instance : SMulCommClass ℝ Octonion Octonion :=
  ⟨fun r x y => by ext1 <;> simp [smul_sub, smul_add]⟩

theorem finrank_eq : Module.finrank ℝ Octonion = 8 := by
  change Module.finrank ℝ (ℍ[ℝ] × ℍ[ℝ]) = 8
  rw [Module.finrank_prod, Quaternion.finrank_eq_four]

/-- The real part. -/
def re : Octonion →ₗ[ℝ] ℝ where
  toFun x := x.1.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem re_apply (x : Octonion) : re x = x.1.re := rfl

/-- The sum of the squares of the eight coordinates. -/
noncomputable def normSq (x : Octonion) : ℝ := Quaternion.normSq x.1 + Quaternion.normSq x.2

theorem star_mul_self (x : Octonion) : star x * x = normSq x • 1 := by
  ext1
  · simp only [mul_fst, star_fst, star_snd, mul_neg, sub_neg_eq_add, smul_fst, one_fst,
      Quaternion.star_mul_self, normSq]
    ext <;> simp
  · simp

/-- The norm form of the octonions is multiplicative. -/
theorem normSq_mul (x y : Octonion) : normSq (x * y) = normSq x * normSq y := by
  simp only [normSq, mul_fst, mul_snd, Quaternion.normSq_def', Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The real part of a triple product does not depend on the bracketing. -/
theorem re_mul_assoc (x y z : Octonion) : re (x * y * z) = re (x * (y * z)) := by
  simp only [re_apply, mul_fst, mul_snd, Quaternion.re_sub, star_add, star_mul, star_star,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

end Octonion

/-! ### The units and their signs -/

/-- `1` or `-1` according to an exponent modulo two. -/
def signOf (n : ZMod 2) : ℤ := if n = 0 then 1 else -1

/-- The sign with which `a b` is a unit: `i^{a₁} j^{a₂} i^{b₁} j^{b₂}` with `k = i j`. -/
def quatMulSign (a b : QuatLabel) : ℤ := signOf (a.1 * b.1 + a.2 * b.2 + a.2 * b.1)

/-- The sign of the conjugate of a unit. -/
def quatStarSign (a : QuatLabel) : ℤ := if a = 0 then 1 else -1

theorem quatUnit_mul (a b : QuatLabel) :
    quatUnit a * quatUnit b = (quatMulSign a b : ℝ) • quatUnit (a + b) := by
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    rcases quatLabel_cases b with rfl | rfl | rfl | rfl <;> ext <;>
    simp [quatMulSign, signOf, quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11,
      one_add_one_zmod_two]

theorem star_quatUnit (a : QuatLabel) :
    star (quatUnit a) = (quatStarSign a : ℝ) • quatUnit a := by
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;> ext <;>
    simp [quatStarSign, quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11, Prod.ext_iff]

/-- The labels of the eight octonion units. -/
abbrev OctLabel : Type := QuatLabel × ZMod 2

/-- The octonion units: `(a, 0)` for the four quaternion units `a`, and `(0, a)`. -/
noncomputable def octUnit (a : OctLabel) : Octonion :=
  if a.2 = 0 then .mk (quatUnit a.1) 0 else .mk 0 (quatUnit a.1)

/-- The sign with which `a b` is an octonion unit. -/
def octMulSign (a b : OctLabel) : ℤ :=
  if a.2 = 0 then
    if b.2 = 0 then quatMulSign a.1 b.1 else quatMulSign b.1 a.1
  else
    if b.2 = 0 then quatStarSign b.1 * quatMulSign a.1 b.1
    else -(quatStarSign b.1 * quatMulSign b.1 a.1)

theorem octUnit_mul (a b : OctLabel) :
    octUnit a * octUnit b = (octMulSign a b : ℝ) • octUnit (a + b) := by
  obtain ⟨a, s⟩ := a
  obtain ⟨b, t⟩ := b
  rcases Hypercube.zmod_two_eq_zero_or_one s with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one t with rfl | rfl <;>
    refine Octonion.ext ?_ ?_ <;>
    simp [octUnit, octMulSign, quatUnit_mul, star_quatUnit, one_add_one_zmod_two, smul_smul,
      add_comm b a]

/-- The structure constants `Re ((a b) c)` of the octonion units, as integers. -/
def octCoeffInt (a b c : OctLabel) : ℤ :=
  if a + b + c = 0 then octMulSign a b * octMulSign (a + b) c else 0

theorem re_octUnit (a : OctLabel) : Octonion.re (octUnit a) = if a = 0 then 1 else 0 := by
  obtain ⟨a, s⟩ := a
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    rcases Hypercube.zmod_two_eq_zero_or_one s with rfl | rfl <;>
    simp [Octonion.re_apply, octUnit, quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11,
      Prod.ext_iff]

theorem re_octUnit_mul_mul (a b c : OctLabel) :
    Octonion.re (octUnit a * octUnit b * octUnit c) = octCoeffInt a b c := by
  rw [octUnit_mul, smul_mul_assoc, octUnit_mul, map_smul, map_smul, re_octUnit, octCoeffInt]
  split_ifs <;> simp

theorem octUnit_zero : octUnit 0 = 1 := by
  refine Octonion.ext ?_ ?_ <;> simp [octUnit, quatUnit_zero]

theorem star_octUnit (a : OctLabel) :
    star (octUnit a) = octUnit a ∨ star (octUnit a) = -octUnit a := by
  obtain ⟨a, s⟩ := a
  rcases Hypercube.zmod_two_eq_zero_or_one s with rfl | rfl
  · by_cases h : a = 0
    · subst h
      exact .inl (Octonion.ext (by simp [octUnit, star_quatUnit, quatStarSign]) (by simp [octUnit]))
    · refine .inr (Octonion.ext ?_ ?_)
      · change star (octUnit (a, 0)).1 = -(octUnit (a, 0)).1
        simp [octUnit, star_quatUnit, quatStarSign, h]
      · change -(octUnit (a, 0)).2 = -(octUnit (a, 0)).2
        rfl
  · refine .inr (Octonion.ext ?_ rfl)
    change star (octUnit (a, 1)).1 = -(octUnit (a, 1)).1
    simp [octUnit]

/-- The octonions are not associative. -/
theorem octonion_not_assoc : ∃ x y z : Octonion, x * y * z ≠ x * (y * z) := by
  refine ⟨octUnit ((1, 0), 0), octUnit ((0, 1), 0), octUnit ((0, 0), 1), fun h => ?_⟩
  have h2 := congrArg (fun x : Octonion => x.2.imK) h
  simp [octUnit, quatUnit_00, quatUnit_10, quatUnit_01] at h2
  norm_num at h2

theorem sum_smul_octUnit (x : OctLabel → ℝ) : ∑ a, x a • octUnit a =
    .mk (∑ a, x (a, 0) • quatUnit a) (∑ a, x (a, 1) • quatUnit a) := by
  have h (f : OctLabel → Octonion) : ∑ a, f a = ∑ a, (f (a, 0) + f (a, 1)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => Fin.sum_univ_two _
  rw [h, sum_quatLabel, sum_quatLabel, sum_quatLabel]
  refine Octonion.ext ?_ ?_ <;> simp [octUnit]

/-- The octonion `∑ x_a a` has the norm of the vector `x`. -/
theorem normSq_sum_octUnit (x : OctLabel → ℝ) :
    Octonion.normSq (∑ a, x a • octUnit a) = ∑ a, x a ^ 2 := by
  have h (f : OctLabel → ℝ) : ∑ a, f a = ∑ a, (f (a, 0) + f (a, 1)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => Fin.sum_univ_two _
  rw [sum_smul_octUnit, h, sum_smul_quatUnit, sum_smul_quatUnit, sum_quatLabel]
  simp only [Octonion.normSq, Quaternion.normSq_def', Octonion.mk_fst, Octonion.mk_snd]
  ring

/-- The coordinates of an octonion. -/
def octCoord (x : Octonion) (a : OctLabel) : ℝ :=
  if a.2 = 0 then quatCoord x.1 a.1 else quatCoord x.2 a.1

theorem sum_octCoord (x : Octonion) : ∑ a, octCoord x a • octUnit a = x := by
  rw [sum_smul_octUnit]
  refine Octonion.ext ?_ ?_ <;> simp [octCoord, sum_quatCoord]

theorem octCoord_sum (x : OctLabel → ℝ) : octCoord (∑ a, x a • octUnit a) = x := by
  rw [sum_smul_octUnit]
  funext ⟨a, s⟩
  rcases Hypercube.zmod_two_eq_zero_or_one s with rfl | rfl
  · exact congrFun (quatCoord_sum fun a => x (a, 0)) a
  · exact congrFun (quatCoord_sum fun a => x (a, 1)) a

/-- Every octonion of norm one is the value of exactly one point of the sphere with coordinates
labelled by the eight units. -/
theorem existsUnique_unitSphere_oct {x : Octonion} (hx : Octonion.normSq x = 1) :
    ∃! y : UnitSphere OctLabel, ∑ a, y.1 a • octUnit a = x := by
  refine ⟨⟨WithLp.toLp 2 (octCoord x), ?_⟩, sum_octCoord x, fun y hy => ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← normSq_sum_octUnit, sum_octCoord, hx]
  · refine Subtype.ext (PiLp.ext fun a => ?_)
    rw [← congrFun (octCoord_sum y.1) a, hy]

end LGT.Euclidean
