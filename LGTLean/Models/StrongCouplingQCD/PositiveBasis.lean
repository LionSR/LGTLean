/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.NegativeWeight

/-!
# Bases of the hadron states with nonnegative matrix elements

For every baryon number there is a basis of the hadron states of a site in which the pion operators
`E_{ab}`, up to a sign that depends only on `a, b` and the baryon number, have nonnegative matrix
elements (`exists_nonneg_basis`). The sign is `-1` for `E_{ud'}` and `E_{d'u}` at baryon number zero
and `1` otherwise (`pionSign`).

**The basis at baryon number zero.** Each color carries a pair of flavor labels, and the hadron
states are the polynomials of degree three in the six pairs, modulo the relation `p₀ p₁ = z₁₁ z₂₂ +
z₁₂ z₂₁` between the pairs `p₀ = u'd'`, `p₁ = ud` and the four mixed pairs. With the sign above, the
pion operators act on the pairs with nonnegative coefficients, and so does the replacement of `p₀
p₁` by the right side. The monomials without the factor `p₀ p₁` are the basis. For the baryon
numbers `±1` the monomials in the four labels are a basis, and no relation is needed.

In the file the monomials are represented by the projections of occupation number states to the
color singlets. The tables were computed by a program and are checked by the kernel.
-/

open Finset

namespace LGT.StrongCoupling

/-! ### The tables

A basis vector is given by an occupation number state and a sign. The second list gives, for every
neutral state, the coefficients of its projection in the basis. -/

/-- The basis for the baryon number `-2`. -/
def basisZero : List (ℕ × ℤ) :=
  [(0, 1)]

/-- The projections of the neutral states in the basis for the baryon number `-2`. -/
def tableZero : List (ℕ × List (ℕ × ℤ)) :=
  [(0, [(0, 1)])]

/-- The basis for the baryon number `-1`. -/
def basisOne : List (ℕ × ℤ) :=
  [(7, 1), (14, 1), (28, 1), (56, 1), (70, 1), (84, -1), (112, 1), (196, 1), (224, 1), (448, 1),
    (518, 1), (532, -1), (560, 1), (644, -1), (672, -1), (896, 1), (1540, 1), (1568, 1), (1792, 1),
    (3584, 1)]

/-- The projections of the neutral states in the basis for the baryon number `-1`. -/
def tableOne : List (ℕ × List (ℕ × ℤ)) :=
  [(7, [(0, 1)]), (14, [(1, 1)]), (21, [(1, -1)]), (28, [(2, 1)]), (35, [(1, 1)]), (42, [(2, -1)]),
    (49, [(2, 1)]), (56, [(3, 1)]), (70, [(4, 1)]), (84, [(5, -1)]), (98, [(5, 1)]),
      (112, [(6, 1)]),
    (133, [(4, -1)]), (140, [(5, 1)]), (161, [(5, -1)]), (168, [(6, -1)]), (196, [(7, 1)]),
    (224, [(8, 1)]), (259, [(4, 1)]), (266, [(5, -1)]), (273, [(5, 1)]), (280, [(6, 1)]),
    (322, [(7, -1)]), (336, [(8, -1)]), (385, [(7, 1)]), (392, [(8, 1)]), (448, [(9, 1)]),
    (518, [(10, 1)]), (532, [(11, -1)]), (546, [(11, 1)]), (560, [(12, 1)]), (644, [(13, -1)]),
    (672, [(14, -1)]), (770, [(13, 1)]), (784, [(14, 1)]), (896, [(15, 1)]), (1029, [(10, -1)]),
    (1036, [(11, 1)]), (1057, [(11, -1)]), (1064, [(12, -1)]), (1092, [(13, 1)]), (1120, [(14, 1)]),
    (1281, [(13, -1)]), (1288, [(14, -1)]), (1344, [(15, -1)]), (1540, [(16, 1)]),
      (1568, [(17, 1)]),
    (1792, [(18, 1)]), (2051, [(10, 1)]), (2058, [(11, -1)]), (2065, [(11, 1)]), (2072, [(12, 1)]),
    (2114, [(13, -1)]), (2128, [(14, -1)]), (2177, [(13, 1)]), (2184, [(14, 1)]), (2240, [(15, 1)]),
    (2562, [(16, -1)]), (2576, [(17, -1)]), (2688, [(18, -1)]), (3073, [(16, 1)]),
      (3080, [(17, 1)]),
    (3136, [(18, 1)]), (3584, [(19, 1)])]

/-- The basis for the baryon number `0`. -/
def basisTwo : List (ℕ × ℤ) :=
  [(63, 1), (119, 1), (126, -1), (231, 1), (238, -1), (252, 1), (455, 1), (462, -1), (476, 1),
    (504, -1), (567, 1), (574, 1), (679, -1), (686, -1), (693, -1), (700, 1), (903, 1), (910, 1),
    (917, 1), (924, -1), (945, 1), (952, 1), (966, 1), (980, 1), (1008, 1), (1575, 1), (1582, 1),
    (1596, 1), (1799, 1), (1806, 1), (1820, 1), (1827, -1), (1834, 1), (1848, -1), (1862, 1),
    (1876, -1), (1890, -1), (1904, -1), (1988, 1), (2016, -1), (3591, 1), (3598, 1), (3612, 1),
    (3640, 1), (3654, 1), (3668, -1), (3696, 1), (3780, 1), (3808, 1), (4032, 1)]

/-- The projections of the neutral states in the basis for the baryon number `0`. -/
def tableTwo : List (ℕ × List (ℕ × ℤ)) :=
  [(63, [(0, 1)]), (119, [(1, 1)]), (126, [(2, -1)]), (175, [(1, -1)]), (189, [(2, 1)]),
    (231, [(3, 1)]),
    (238, [(4, -1)]), (245, [(4, 1)]), (252, [(5, 1)]), (287, [(1, 1)]), (315, [(2, -1)]),
    (343, [(3, -1)]), (350, [(4, 1)]), (371, [(4, -1)]), (378, [(5, -1)]), (399, [(3, 1)]),
    (413, [(4, -1)]), (427, [(4, 1)]), (441, [(5, 1)]), (455, [(6, 1)]), (462, [(7, -1)]),
    (469, [(7, 1)]), (476, [(8, 1)]), (483, [(7, -1)]), (490, [(8, -1)]), (497, [(8, 1)]),
    (504, [(9, -1)]), (567, [(10, 1)]), (574, [(11, 1)]), (630, [(13, 1), (14, 1)]),
      (679, [(12, -1)]),
    (686, [(13, -1)]), (693, [(14, -1)]), (700, [(15, 1)]), (742, [(17, 1), (18, 1)]),
    (756, [(19, 1), (20, 1)]), (791, [(12, 1)]), (798, [(13, 1)]), (819, [(14, 1)]),
      (826, [(15, -1)]),
    (854, [(17, -1), (18, -1)]), (882, [(19, -1), (20, -1)]), (903, [(16, 1)]), (910, [(17, 1)]),
    (917, [(18, 1)]), (924, [(19, -1)]), (931, [(18, -1)]), (938, [(19, 1)]), (945, [(20, 1)]),
    (952, [(21, 1)]), (966, [(22, 1)]), (980, [(23, 1)]), (994, [(23, -1)]), (1008, [(24, 1)]),
    (1071, [(10, -1)]), (1085, [(11, -1)]), (1127, [(12, 1)]), (1134, [(14, -1)]),
      (1141, [(13, -1)]),
    (1148, [(15, -1)]), (1197, [(13, 1), (14, 1)]), (1253, [(17, -1), (18, -1)]),
    (1260, [(19, -1), (20, -1)]), (1295, [(12, -1)]), (1309, [(13, -1)]), (1323, [(14, -1)]),
    (1337, [(15, 1)]), (1351, [(16, -1)]), (1358, [(18, 1)]), (1365, [(17, 1)]), (1372, [(19, 1)]),
    (1379, [(18, 1)]), (1386, [(20, 1)]), (1393, [(19, 1)]), (1400, [(21, -1)]),
    (1421, [(17, -1), (18, -1)]), (1449, [(19, -1), (20, -1)]), (1477, [(22, -1)]),
      (1484, [(23, -1)]),
    (1505, [(23, 1)]), (1512, [(24, -1)]), (1575, [(25, 1)]), (1582, [(26, 1)]), (1589, [(26, -1)]),
    (1596, [(27, 1)]), (1638, [(29, -1), (31, -1)]), (1652, [(30, 1), (32, 1)]),
      (1701, [(29, 1), (31, 1)]),
    (1708, [(30, -1), (32, -1)]), (1764, [(35, 1), (36, 1)]), (1799, [(28, 1)]), (1806, [(29, 1)]),
    (1813, [(29, -1)]), (1820, [(30, 1)]), (1827, [(31, -1)]), (1834, [(32, 1)]),
      (1841, [(32, -1)]),
    (1848, [(33, -1)]), (1862, [(34, 1)]), (1876, [(35, -1)]), (1890, [(36, -1)]),
      (1904, [(37, -1)]),
    (1925, [(34, -1)]), (1932, [(35, 1)]), (1953, [(36, 1)]), (1960, [(37, 1)]), (1988, [(38, 1)]),
    (2016, [(39, -1)]), (2079, [(10, 1)]), (2107, [(11, 1)]), (2135, [(12, -1)]), (2142, [(14, 1)]),
    (2163, [(13, 1)]), (2170, [(15, 1)]), (2191, [(12, 1)]), (2205, [(14, -1)]), (2219, [(13, -1)]),
    (2233, [(15, -1)]), (2247, [(16, 1)]), (2254, [(18, -1)]), (2261, [(18, 1)]), (2268, [(20, 1)]),
    (2275, [(17, 1)]), (2282, [(19, 1)]), (2289, [(19, -1)]), (2296, [(21, 1)]),
    (2331, [(13, 1), (14, 1)]), (2387, [(17, -1), (18, -1)]), (2394, [(19, -1), (20, -1)]),
    (2443, [(17, 1), (18, 1)]), (2457, [(19, 1), (20, 1)]), (2499, [(22, 1)]), (2506, [(23, 1)]),
    (2513, [(23, -1)]), (2520, [(24, 1)]), (2583, [(25, -1)]), (2590, [(26, -1)]),
      (2611, [(26, 1)]),
    (2618, [(27, -1)]), (2646, [(29, 1), (31, 1)]), (2674, [(30, -1), (32, -1)]),
      (2695, [(28, -1)]),
    (2702, [(29, -1)]), (2709, [(31, -1)]), (2716, [(32, 1)]), (2723, [(29, -1)]),
      (2730, [(30, 1)]),
    (2737, [(32, 1)]), (2744, [(33, 1)]), (2758, [(34, -1)]), (2772, [(36, -1)]),
      (2786, [(35, -1)]),
    (2800, [(37, 1)]), (2835, [(29, 1), (31, 1)]), (2842, [(30, -1), (32, -1)]),
      (2898, [(35, 1), (36, 1)]),
    (2947, [(34, 1)]), (2954, [(35, -1)]), (2961, [(36, -1)]), (2968, [(37, -1)]),
      (3010, [(38, -1)]),
    (3024, [(39, 1)]), (3087, [(25, 1)]), (3101, [(26, 1)]), (3115, [(26, -1)]), (3129, [(27, 1)]),
    (3143, [(28, 1)]), (3150, [(31, -1)]), (3157, [(29, -1)]), (3164, [(32, -1)]),
      (3171, [(29, 1)]),
    (3178, [(32, 1)]), (3185, [(30, 1)]), (3192, [(33, -1)]), (3213, [(29, 1), (31, 1)]),
    (3241, [(30, -1), (32, -1)]), (3269, [(34, 1)]), (3276, [(36, 1)]), (3297, [(35, 1)]),
    (3304, [(37, -1)]), (3339, [(29, -1), (31, -1)]), (3353, [(30, 1), (32, 1)]),
      (3395, [(34, -1)]),
    (3402, [(36, -1)]), (3409, [(35, -1)]), (3416, [(37, 1)]), (3465, [(35, 1), (36, 1)]),
    (3521, [(38, 1)]), (3528, [(39, -1)]), (3591, [(40, 1)]), (3598, [(41, 1)]), (3605, [(41, -1)]),
    (3612, [(42, 1)]), (3619, [(41, 1)]), (3626, [(42, -1)]), (3633, [(42, 1)]), (3640, [(43, 1)]),
    (3654, [(44, 1)]), (3668, [(45, -1)]), (3682, [(45, 1)]), (3696, [(46, 1)]), (3717, [(44, -1)]),
    (3724, [(45, 1)]), (3745, [(45, -1)]), (3752, [(46, -1)]), (3780, [(47, 1)]), (3808, [(48, 1)]),
    (3843, [(44, 1)]), (3850, [(45, -1)]), (3857, [(45, 1)]), (3864, [(46, 1)]), (3906, [(47, -1)]),
    (3920, [(48, -1)]), (3969, [(47, 1)]), (3976, [(48, 1)]), (4032, [(49, 1)])]

/-- The basis for the baryon number `1`. -/
def basisThree : List (ℕ × ℤ) :=
  [(511, 1), (959, -1), (1015, -1), (1022, 1), (1855, 1), (1911, 1), (1918, -1), (2023, 1),
    (2030, -1), (2044, 1), (3647, -1), (3703, -1), (3710, 1), (3815, -1), (3822, 1), (3836, -1),
    (4039, -1), (4046, 1), (4060, -1), (4088, 1)]

/-- The projections of the neutral states in the basis for the baryon number `1`. -/
def tableThree : List (ℕ × List (ℕ × ℤ)) :=
  [(511, [(0, 1)]), (959, [(1, -1)]), (1015, [(2, -1)]), (1022, [(3, 1)]), (1407, [(1, 1)]),
    (1519, [(2, 1)]), (1533, [(3, -1)]), (1855, [(4, 1)]), (1911, [(5, 1)]), (1918, [(6, -1)]),
    (1967, [(5, -1)]), (1981, [(6, 1)]), (2023, [(7, 1)]), (2030, [(8, -1)]), (2037, [(8, 1)]),
    (2044, [(9, 1)]), (2303, [(1, -1)]), (2527, [(2, -1)]), (2555, [(3, 1)]), (2751, [(4, -1)]),
    (2807, [(5, -1)]), (2814, [(6, 1)]), (2975, [(5, 1)]), (3003, [(6, -1)]), (3031, [(7, -1)]),
    (3038, [(8, 1)]), (3059, [(8, -1)]), (3066, [(9, -1)]), (3199, [(4, 1)]), (3311, [(5, 1)]),
    (3325, [(6, -1)]), (3423, [(5, -1)]), (3451, [(6, 1)]), (3535, [(7, 1)]), (3549, [(8, -1)]),
    (3563, [(8, 1)]), (3577, [(9, 1)]), (3647, [(10, -1)]), (3703, [(11, -1)]), (3710, [(12, 1)]),
    (3759, [(11, 1)]), (3773, [(12, -1)]), (3815, [(13, -1)]), (3822, [(14, 1)]),
      (3829, [(14, -1)]),
    (3836, [(15, -1)]), (3871, [(11, -1)]), (3899, [(12, 1)]), (3927, [(13, 1)]),
      (3934, [(14, -1)]),
    (3955, [(14, 1)]), (3962, [(15, 1)]), (3983, [(13, -1)]), (3997, [(14, 1)]), (4011, [(14, -1)]),
    (4025, [(15, -1)]), (4039, [(16, -1)]), (4046, [(17, 1)]), (4053, [(17, -1)]),
      (4060, [(18, -1)]),
    (4067, [(17, 1)]), (4074, [(18, 1)]), (4081, [(18, -1)]), (4088, [(19, 1)])]

/-- The basis for the baryon number `2`. -/
def basisFour : List (ℕ × ℤ) :=
  [(4095, 1)]

/-- The projections of the neutral states in the basis for the baryon number `2`. -/
def tableFour : List (ℕ × List (ℕ × ℤ)) :=
  [(4095, [(0, 1)])]

/-! ### The checks -/

/-- Add `c` times a vector to another vector. -/
def addScaled (c : ℤ) (v w : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.rec w (fun p _ ih ↦ addTerm p.1 (Int.mul c p.2) ih) v

theorem toFock_addScaled (c : ℤ) (v w : List (ℕ × ℤ)) :
    toFock (addScaled c v w) = (c : ℂ) • toFock v + toFock w := by
  induction v with
  | nil => simp [addScaled, toFock]
  | cons p v ih =>
    change toFock (addTerm p.1 (c * p.2) (addScaled c v w)) = _
    rw [toFock_addTerm, ih, toFock_cons, smul_add, Finsupp.smul_single, add_assoc]
    push_cast
    rfl

/-- The basis vector with the number `i`, as a vector with integer coefficients. -/
def basisVector (B : List (ℕ × ℤ)) (i : ℕ) : List (ℕ × ℤ) :=
  addScaled (B.getD i (0, 0)).2 (singletVector (B.getD i (0, 0)).1) []

/-- The check of a line of the table: the projection of the state minus the combination of the basis
vectors vanishes. -/
def checkLine (B : List (ℕ × ℤ)) (r : ℕ × List (ℕ × ℤ)) : Bool :=
  vanishes (List.rec (singletVector r.1) (fun p _ ih ↦ addScaled (Int.neg p.2) (basisVector B p.1)
ih)     r.2)

/-- The line of a state. -/
def line (t : List (ℕ × List (ℕ × ℤ))) (s : ℕ) : Option (List (ℕ × ℤ)) :=
  List.rec none (fun p _ ih ↦ cond (Nat.beq p.1 s) (some p.2) ih) t

/-- The sign of the pion operator `E_{ab}` for `k` quarks of each color. -/
def pionSign (k : ℕ) (a b : Fin 4) : ℤ :=
  if k = 2 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then -1 else 1

/-- The coefficients of the projection of a vector in the basis, or `none` if a state is not in the
table. -/
def applyTable (t : List (ℕ × List (ℕ × ℤ))) (v : List (ℕ × ℤ)) : Option (List (ℕ × ℤ)) :=
  List.rec (some []) (fun p _ ih ↦ ih.bind fun w ↦ (line t p.1).map fun r ↦ addScaled p.2 r w) v

theorem applyTable_cons (t : List (ℕ × List (ℕ × ℤ))) (p : ℕ × ℤ) (v : List (ℕ × ℤ)) :
    applyTable t (p :: v) =
      (applyTable t v).bind fun w ↦ (line t p.1).map fun r ↦ addScaled p.2 r w := rfl

/-- The coefficients of the image of a basis vector under a pion operator with its sign, or `none`
if a state is not in the table. -/
def column (k : ℕ) (B : List (ℕ × ℤ)) (t : List (ℕ × List (ℕ × ℤ))) (a b : Fin 4) (i : ℕ) :
    Option (List (ℕ × ℤ)) :=
  applyTable t
    (addBilinear (pionList a b) (pionSign k a b * (B.getD i (0, 0)).2) [((B.getD i (0, 0)).1, 1)]
[])

/-- The labels of the eight pion operators. -/
def pionLabels : List (Fin 4 × Fin 4) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)]

/-- The check that all coefficients are nonnegative and belong to basis vectors. -/
def checkColumns (k : ℕ) (B : List (ℕ × ℤ)) (t : List (ℕ × List (ℕ × ℤ))) : Bool :=
  pionLabels.all fun p ↦ (List.range B.length).all fun i ↦
    match column k B t p.1 p.2 i with
    | none => false
    | some w => w.all fun q ↦ decide (0 ≤ q.2) && decide (q.1 < B.length)

/-- The data of a basis with nonnegative matrix elements. -/
structure PositiveTable (k : ℕ) (B : List (ℕ × ℤ)) (t : List (ℕ × List (ℕ × ℤ))) : Prop where
  singlet : ∀ s ∈ neutralStates k, isSinglet k (singletVector s) = true
  states : t.map Prod.fst = neutralStates k
  basis_mem : ∀ p ∈ B, p.1 ∈ neutralStates k
  lines : ∀ r ∈ t, checkLine B r = true
  indices : ∀ r ∈ t, ∀ p ∈ r.2, p.1 < B.length
  columns : checkColumns k B t = true
  dimension : traceSum k [] = 1152 * B.length

/-! ### Soundness -/

attribute [local irreducible] neutralStates singletVector

/-- The operator `(6 - C) (12 - C) (16 - C)`. -/
noncomputable def projector : Module.End ℂ Fock := casimirOp 6 * casimirOp 12 * casimirOp 16

theorem toFock_singletVector (s : ℕ) :
    toFock (singletVector s) = projector (Finsupp.single s 1) := by
  unfold singletVector
  rw [toFock_casimirStep, toFock_casimirStep, toFock_casimirStep]
  simp [toFock, projector]

theorem pion_commute_casimirOp (a b : Fin 4) (x : ℤ) : Commute (pion a b) (casimirOp x) := by
  have h (c d : Fin 3) : Commute (pion a b) (color c d) := pion_mul_color a b c d
  refine LinearMap.ext fun v ↦ ?_
  have h2 (c d : Fin 3) (v : Fock) : pion a b (color c d v) = color c d (pion a b v) :=
    LinearMap.congr_fun (h c d) v
  simp [casimirOp, colorPairs, h2, Module.End.mul_apply]

/-- The pion operators commute with the projector. -/
theorem pion_projector (a b : Fin 4) (v : Fock) :
    pion a b (projector v) = projector (pion a b v) := by
  have h (x : ℤ) (v : Fock) : pion a b (casimirOp x v) = casimirOp x (pion a b v) :=
    LinearMap.congr_fun (pion_commute_casimirOp a b x) v
  simp only [projector, Module.End.mul_apply, h]

theorem projector_toFock (v : List (ℕ × ℤ)) : projector (toFock v) =
    (v.map fun p ↦ (p.2 : ℂ) • toFock (singletVector p.1)).sum := by
  induction v with
  | nil => simp [toFock]
  | cons p v ih =>
    rw [toFock_cons, map_add, ih, List.map_cons, List.sum_cons, toFock_singletVector, ← map_smul]
    simp

/-- The combination of vectors with integer coefficients. -/
noncomputable def combination (f : ℕ → Fock) (w : List (ℕ × ℤ)) : Fock :=
  (w.map fun p ↦ (p.2 : ℂ) • f p.1).sum

theorem combination_addTerm (f : ℕ → Fock) (i : ℕ) (x : ℤ) (w : List (ℕ × ℤ)) :
    combination f (addTerm i x w) = (x : ℂ) • f i + combination f w := by
  induction w with
  | nil => simp [combination, addTerm]
  | cons p w ih =>
    change combination f (cond (Nat.beq p.1 i) ((i, p.2 + x) :: w) (p :: addTerm i x w)) = _
    cases h : Nat.beq p.1 i
    · simp only [Bool.cond_false, combination, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]
    · simp only [Bool.cond_true, combination, List.map_cons, List.sum_cons,
        Nat.eq_of_beq_eq_true h]
      push_cast
      rw [add_smul, ← add_assoc, add_comm ((x : ℂ) • f i)]

theorem combination_addScaled (f : ℕ → Fock) (c : ℤ) (v w : List (ℕ × ℤ)) :
    combination f (addScaled c v w) = (c : ℂ) • combination f v + combination f w := by
  induction v with
  | nil => simp [addScaled, combination]
  | cons p v ih =>
    change combination f (addTerm p.1 (c * p.2) (addScaled c v w)) = _
    rw [combination_addTerm, ih]
    simp only [combination, List.map_cons, List.sum_cons, smul_add, smul_smul]
    push_cast
    rw [add_assoc]

variable {k : ℕ} {B : List (ℕ × ℤ)} {t : List (ℕ × List (ℕ × ℤ))}

/-- A line of the table expresses the projection of a state in the basis. -/
theorem toFock_of_checkLine {r : ℕ × List (ℕ × ℤ)} (h : checkLine B r = true) :
    toFock (singletVector r.1) = combination (fun i ↦ toFock (basisVector B i)) r.2 := by
  have h1 := toFock_eq_zero h
  have h2 (l : List (ℕ × ℤ)) (v : List (ℕ × ℤ)) : toFock (List.rec v
      (fun p _ ih ↦ addScaled (Int.neg p.2) (basisVector B p.1) ih) l) =
      toFock v - combination (fun i ↦ toFock (basisVector B i)) l := by
    induction l with
    | nil => simp [combination]
    | cons p l ih =>
      change toFock (addScaled (-p.2) (basisVector B p.1) (List.rec v
        (fun p _ ih ↦ addScaled (Int.neg p.2) (basisVector B p.1) ih) l)) = _
      rw [toFock_addScaled, ih]
      simp only [combination, List.map_cons, List.sum_cons]
      push_cast
      rw [neg_smul]
      abel
  rw [h2] at h1
  exact sub_eq_zero.mp h1

theorem line_mem {s : ℕ} {w : List (ℕ × ℤ)} (h : line t s = some w) : (s, w) ∈ t := by
  induction t with
  | nil => exact absurd h (by simp [line])
  | cons p t ih =>
    change cond (Nat.beq p.1 s) (some p.2) (line t s) = some w at h
    cases h1 : Nat.beq p.1 s
    · rw [h1] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [h1] at h
      have h2 : p.2 = w := by simpa using h
      rw [← Nat.eq_of_beq_eq_true h1, ← h2]
      exact List.mem_cons_self

/-- The image of a basis vector under a pion operator with its sign. -/
theorem pion_basisVector (hl : ∀ r ∈ t, checkLine B r = true) {a b : Fin 4} {i : ℕ}
    {w : List (ℕ × ℤ)} (h : column k B t a b i = some w) :
    (pionSign k a b : ℂ) • pion a b (toFock (basisVector B i)) =
      combination (fun j ↦ toFock (basisVector B j)) w := by
  have key (v w : List (ℕ × ℤ)) (hw : applyTable t v = some w) :
      projector (toFock v) = combination (fun j ↦ toFock (basisVector B j)) w := by
    induction v generalizing w with
    | nil =>
      have : ([] : List (ℕ × ℤ)) = w := Option.some.inj hw
      rw [← this]; simp [toFock, combination]
    | cons p v ih =>
      rw [applyTable_cons] at hw
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
      obtain ⟨w', h1, r, h2, h3⟩ := hw
      rw [← h3, combination_addScaled, ← ih w' h1, ← toFock_of_checkLine (hl _ (line_mem h2)),
        toFock_cons, map_add, toFock_singletVector, ← map_smul]
      simp
  have h0 : applyTable t (addBilinear (pionList a b) (pionSign k a b * (B.getD i (0, 0)).2)
      [((B.getD i (0, 0)).1, 1)] []) = some w := h
  have h1 := key _ _ h0
  rw [← h1, toFock_addBilinear, bilinear_pionList, basisVector, toFock_addScaled,
    toFock_singletVector]
  have h2 (s : ℕ) : toFock [(s, 1)] = Finsupp.single s 1 := by simp [toFock]
  have h3 : toFock [] = 0 := by simp [toFock]
  rw [h2, h3, add_zero, add_zero, map_smul, map_smul, pion_projector, smul_smul]
  push_cast
  rfl

end LGT.StrongCoupling
