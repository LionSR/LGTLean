/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The Wilson vertices and the one-loop numerators as Laurent polynomials

The one-loop inverse propagator of arXiv:2612.00849, Appendix `app:polsplit`, is built from the
cubic and quartic vertices of the `SU(2)` Wilson action in lattice perturbation theory. As there
(section `sec:tree`), a vertex is minus twice the coefficient linear in all waves of the trace of

`∏_{j=1}^4 exp (i s_j ∑_{i : μ_i = μ(j)} t_i (σ_{c_i} / 2) e^{i p_i · δ_j})`,

summed over the plaquettes `μ < ν`, with the directions `(μ, ν, μ, ν)`, the orientations
`s = (1, 1, -1, -1)`, and Fourier phases at the starts of the links, `δ = (0, μ̂, ν̂, 0)`
(Appendix `app:polintegrals`). Equivalently: assign every wave to a link of its direction; the
factor of a link with `r` waves is the sum over the orderings of the products of the generators,
divided by `r!`; take the ordered trace.

All momenta are integer combinations of the external components `p₁`, `p₄` and the loop momentum
`q₁, …, q₄` (`Freq`), so the vertices are Laurent polynomials in the six phases with rational
coefficients (`LPoly`), which the kernel can compute.

* `vertex` — the vertices;
* `tadpoleNum`, `bubbleNum` — the numerators of the one-loop terms: equation `oneloopgluonterms` and
  the Faddeev–Popov terms below it;
* `eval_tadpoleNum_sub_one`, `eval_tadpoleNum_sub_two`, `eval_tadpoleNum_sub_three`,
  `eval_bubbleNum_sub_two`, `eval_bubbleNum_sub_three` — their differences between the link
  directions `2` and `3`, the vector and the scalar polarization, in closed form.
-/

namespace LGT.Torelon

/-! ### Laurent polynomials in the phases of the momenta -/

/-- An integer combination of the momentum components `p₁, p₄, q₁, q₂, q₃, q₄`. -/
structure Freq where
  p₁ : ℤ
  p₄ : ℤ
  q₁ : ℤ
  q₂ : ℤ
  q₃ : ℤ
  q₄ : ℤ
deriving DecidableEq

namespace Freq

instance : Zero Freq := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add Freq := ⟨fun a b ↦ ⟨a.p₁ + b.p₁, a.p₄ + b.p₄, a.q₁ + b.q₁, a.q₂ + b.q₂, a.q₃ + b.q₃,
  a.q₄ + b.q₄⟩⟩
instance : Neg Freq := ⟨fun a ↦ ⟨-a.p₁, -a.p₄, -a.q₁, -a.q₂, -a.q₃, -a.q₄⟩⟩

/-- The value of a combination at given momenta. -/
def val (z : Fin 6 → ℂ) (a : Freq) : ℂ :=
  a.p₁ * z 0 + a.p₄ * z 1 + a.q₁ * z 2 + a.q₂ * z 3 + a.q₃ * z 4 + a.q₄ * z 5

theorem val_zero (z : Fin 6 → ℂ) : val z 0 = 0 := by
  change val z ⟨0, 0, 0, 0, 0, 0⟩ = 0
  simp [val]

theorem val_add (z : Fin 6 → ℂ) (a b : Freq) : val z (a + b) = val z a + val z b := by
  change val z ⟨_, _, _, _, _, _⟩ = _
  simp only [val]
  push_cast
  ring

theorem val_neg (z : Fin 6 → ℂ) (a : Freq) : val z (-a) = -val z a := by
  change val z ⟨_, _, _, _, _, _⟩ = _
  simp only [val]
  push_cast
  ring

end Freq

/-- A Laurent polynomial in the phases, as a list of monomials `c e^{i a}`. -/
abbrev LPoly : Type := List (Freq × ℚ)

namespace LPoly

/-- The value of a Laurent polynomial at complex momenta. -/
noncomputable def eval (z : Fin 6 → ℂ) (P : LPoly) : ℂ :=
  (P.map fun m ↦ (m.2 : ℂ) * Complex.exp (Complex.I * m.1.val z)).sum

/-- The product with a rational number. -/
def smul (c : ℚ) (P : LPoly) : LPoly := P.map fun m ↦ (m.1, c * m.2)

/-- The product of Laurent polynomials. -/
def mul (P Q : LPoly) : LPoly := P.flatMap fun m ↦ Q.map fun n ↦ (m.1 + n.1, m.2 * n.2)

/-- The Laurent polynomial `cos a`. -/
def cos (a : Freq) : LPoly := [(a, 1 / 2), (-a, 1 / 2)]

/-- The Laurent polynomial `sin a sin b`. -/
def sinMulSin (a b : Freq) : LPoly :=
  [(a + b, -1 / 4), (a + -b, 1 / 4), (-a + b, 1 / 4), (-a + -b, -1 / 4)]

theorem eval_nil (z : Fin 6 → ℂ) : eval z [] = 0 := rfl

theorem eval_cons (z : Fin 6 → ℂ) (m : Freq × ℚ) (P : LPoly) :
    eval z (m :: P) = m.2 * Complex.exp (Complex.I * m.1.val z) + eval z P := by
  simp [eval]

theorem eval_append (z : Fin 6 → ℂ) (P Q : LPoly) : eval z (P ++ Q) = eval z P + eval z Q := by
  simp [eval]

theorem eval_smul (z : Fin 6 → ℂ) (c : ℚ) (P : LPoly) : eval z (smul c P) = c * eval z P := by
  induction P with
  | nil => simp [smul, eval]
  | cons m P ih =>
    rw [smul, List.map_cons, eval_cons, eval_cons, ← smul, ih]
    push_cast
    ring

theorem eval_mul (z : Fin 6 → ℂ) (P Q : LPoly) : eval z (mul P Q) = eval z P * eval z Q := by
  induction P with
  | nil => simp [mul, eval]
  | cons m P ih =>
    have h : eval z (Q.map fun n ↦ (m.1 + n.1, m.2 * n.2)) =
        m.2 * Complex.exp (Complex.I * m.1.val z) * eval z Q := by
      clear ih
      induction Q with
      | nil => simp [eval]
      | cons n Q ih =>
        rw [List.map_cons, eval_cons, eval_cons, ih, Freq.val_add, mul_add, Complex.exp_add]
        push_cast
        ring
    rw [mul, List.flatMap_cons, eval_append, h, ← mul, ih, eval_cons]
    ring

theorem eval_cos (z : Fin 6 → ℂ) (a : Freq) : eval z (cos a) = Complex.cos (a.val z) := by
  rw [cos, eval_cons, eval_cons, eval_nil, Freq.val_neg, Complex.cos,
    show Complex.I * a.val z = a.val z * Complex.I by ring,
    show Complex.I * -a.val z = -a.val z * Complex.I by ring]
  push_cast
  ring

theorem eval_sinMulSin (z : Fin 6 → ℂ) (a b : Freq) :
    eval z (sinMulSin a b) = Complex.sin (a.val z) * Complex.sin (b.val z) := by
  rw [← sub_eq_zero, sinMulSin]
  simp only [eval_cons, eval_nil, Freq.val_neg, Freq.val_add, mul_add, mul_neg, Complex.exp_add]
  rw [Complex.sin, Complex.sin, show Complex.I * a.val z = a.val z * Complex.I by ring,
    show Complex.I * b.val z = b.val z * Complex.I by ring, neg_mul, neg_mul]
  push_cast
  linear_combination (-(1 / 4 : ℂ) * (Complex.exp (-(a.val z * Complex.I)) -
    Complex.exp (a.val z * Complex.I)) * (Complex.exp (-(b.val z * Complex.I)) -
      Complex.exp (b.val z * Complex.I))) * Complex.I_sq

/-- A search tree of monomials, ordered by a key. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → ℕ → Freq × ℚ → Tree → Tree

/-- The value of the sum of the monomials in a tree. -/
noncomputable def Tree.eval (z : Fin 6 → ℂ) : Tree → ℂ
  | leaf => 0
  | node l _ m r => l.eval z + m.2 * Complex.exp (Complex.I * m.1.val z) + r.eval z

/-- Add a monomial, and merge it with one that has the same exponent. -/
def Tree.insert (k : ℕ) (m : Freq × ℚ) : Tree → Tree
  | leaf => node leaf k m leaf
  | node l k' n r =>
    if Nat.blt k k' then node (l.insert k m) k' n r else
    if Nat.blt k' k then node l k' n (r.insert k m) else
    if n.1 = m.1 then node l k' (n.1, n.2 + m.2) r else node l k' n (r.insert k m)

/-- The monomials of a tree. -/
def Tree.toList : Tree → LPoly
  | leaf => []
  | node l _ m r => l.toList ++ m :: r.toList

/-- The key of an exponent; it separates the exponents with entries of absolute value below `8`. -/
def key (a : Freq) : ℕ :=
  ((((((a.p₁ + 8).toNat * 16 + (a.p₄ + 8).toNat) * 16 + (a.q₁ + 8).toNat) * 16 +
    (a.q₂ + 8).toNat) * 16 + (a.q₃ + 8).toNat) * 16 + (a.q₄ + 8).toNat)

/-- Collect the monomials with equal exponents. -/
def collect (P : LPoly) : LPoly :=
  (P.foldr (fun m t ↦ t.insert (key m.1) m) Tree.leaf).toList

theorem Tree.eval_insert (z : Fin 6 → ℂ) (k : ℕ) (m : Freq × ℚ) (t : Tree) :
    (t.insert k m).eval z = m.2 * Complex.exp (Complex.I * m.1.val z) + t.eval z := by
  induction t with
  | leaf => simp [Tree.insert, Tree.eval]
  | node l k' n r ihl ihr =>
    rw [Tree.insert]
    split_ifs with h1 h2 h3
    · simp only [Tree.eval, ihl]; ring
    · simp only [Tree.eval, ihr]; ring
    · simp only [Tree.eval, h3]; push_cast; ring
    · simp only [Tree.eval, ihr]; ring

theorem Tree.eval_toList (z : Fin 6 → ℂ) (t : Tree) : LPoly.eval z t.toList = t.eval z := by
  induction t with
  | leaf => rfl
  | node l k n r ihl ihr =>
    rw [Tree.toList, eval_append, eval_cons, ihl, ihr, Tree.eval]; ring

theorem eval_collect (z : Fin 6 → ℂ) (P : LPoly) : eval z (collect P) = eval z P := by
  rw [collect, Tree.eval_toList]
  induction P with
  | nil => rfl
  | cons m P ih => rw [List.foldr_cons, Tree.eval_insert, eval_cons, ih]

theorem eval_flatMap {α : Type*} (z : Fin 6 → ℂ) (L : List α) (f : α → LPoly) :
    eval z (L.flatMap f) = (L.map fun a ↦ eval z (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

/-- Two Laurent polynomials agree if all coefficients of their difference vanish. -/
theorem eval_eq_of_collect {P Q : LPoly}
    (h : (collect (P ++ smul (-1) Q)).all (fun m ↦ m.2 == 0) = true) (z : Fin 6 → ℂ) :
    eval z P = eval z Q := by
  have h0 : eval z (collect (P ++ smul (-1) Q)) = 0 := by
    generalize collect (P ++ smul (-1) Q) = R at h
    induction R with
    | nil => rfl
    | cons m R ih =>
      rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      rw [eval_cons, ih h.2, h.1]
      simp
  rw [eval_collect, eval_append, eval_smul] at h0
  push_cast at h0
  linear_combination h0

end LPoly

/-! ### The vertices -/

/-- A signed unit `± 1, ± i σ_1, ± i σ_2, ± i σ_3`: the index `0` stands for `1`. -/
abbrev PauliUnit : Type := ℤ × Fin 4

/-- The product of signed units: `(i σ_a) (i σ_b) = - δ_{ab} - ε_{abc} i σ_c`. -/
def pauliMul (x y : PauliUnit) : PauliUnit :=
  if x.2 = 0 then (x.1 * y.1, y.2) else if y.2 = 0 then (x.1 * y.1, x.2) else
  if x.2 = y.2 then (-(x.1 * y.1), 0) else
  if (x.2, y.2) = (1, 2) ∨ (x.2, y.2) = (2, 3) ∨ (x.2, y.2) = (3, 1) then
    (-(x.1 * y.1), 6 - x.2 - y.2) else (x.1 * y.1, 6 - x.2 - y.2)

/-- The matrix of a signed unit. -/
def pauliMatrix (x : PauliUnit) : Matrix (Fin 2) (Fin 2) ℂ :=
  (x.1 : ℂ) • (![1, !![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0],
    !![Complex.I, 0; 0, -Complex.I]] x.2)

/-- `pauliMul` is the product of the matrices `i σ_a`. -/
theorem pauliMatrix_mul (x y : PauliUnit) :
    pauliMatrix (pauliMul x y) = pauliMatrix x * pauliMatrix y := by
  obtain ⟨m, a⟩ := x
  obtain ⟨n, b⟩ := y
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMul, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two, show (6 : Fin 4) = 2 from rfl]
      <;> ring_nf <;> simp

/-- The trace of a signed unit is twice its sign for `± 1` and zero for `± i σ_a`. -/
theorem trace_pauliMatrix (x : PauliUnit) :
    (pauliMatrix x).trace = if x.2 = 0 then 2 * (x.1 : ℂ) else 0 := by
  obtain ⟨n, a⟩ := x
  fin_cases a <;> simp [pauliMatrix, Matrix.trace, Fin.sum_univ_two, two_mul]

/-- All insertions of an element into a list. -/
def insertions {α : Type*} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertions a l).map (b :: ·)

/-- All orderings of a list, with multiplicity. -/
def orderings {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => (orderings l).flatMap (insertions a)

/-- An external or internal line: color, link direction and incoming momentum. The colors `1, 2, 3`
are the elements `1, 2, 3` of `Fin 4`; the directions `1, 2, 3, 4` are `0, 1, 2, 3`. -/
structure Wave where
  color : Fin 4
  dir : Fin 4
  mom : Fin 4 → Freq

/-- The reversed wave. -/
def Wave.neg (w : Wave) : Wave := ⟨w.color, w.dir, fun μ ↦ -w.mom μ⟩

/-- The directions of the four links of the plaquette `μν`. -/
def linkDir (μ ν : Fin 4) : Fin 4 → Fin 4 := ![μ, ν, μ, ν]

/-- The orientations of the four links. -/
def linkSign : Fin 4 → ℤ := ![1, 1, -1, -1]

/-- The phase of a wave at the start of a link of the plaquette `μν`. -/
def linkPhase (μ ν : Fin 4) (w : Wave) : Fin 4 → Freq := ![0, w.mom μ, w.mom ν, 0]

/-- All assignments of the waves to links of the plaquette with the direction of the wave. -/
def assignments (μ ν : Fin 4) : List Wave → List (List (Wave × Fin 4))
  | [] => [[]]
  | w :: ws => ([0, 1, 2, 3].filter fun j ↦ linkDir μ ν j = w.dir).flatMap fun j ↦
      (assignments μ ν ws).map ((w, j) :: ·)

/-- The colors of the waves on the link `j`. -/
def colorsAt (A : List (Wave × Fin 4)) (j : Fin 4) : List (Fin 4) :=
  (A.filter fun x ↦ x.2 = j).map fun x ↦ x.1.color

/-- Half the trace of the ordered product over the four links, where each link carries the average
over the orderings of the product of its generators `i σ_c`. -/
def halfTrace (A : List (Wave × Fin 4)) : ℚ :=
  let L := fun j ↦ orderings (colorsAt A j)
  (((L 0).flatMap fun a ↦ (L 1).flatMap fun b ↦ (L 2).flatMap fun c ↦ (L 3).map fun d ↦
    let x := (a ++ b ++ c ++ d).foldl (fun x e ↦ pauliMul x (1, e)) (1, 0)
    if x.2 = 0 then (x.1 : ℚ) else 0).sum) /
      ((L 0).length * (L 1).length * (L 2).length * (L 3).length : ℕ)

/-- The monomial of an assignment: minus twice the trace of the product of the generators
`i σ_c / 2`, with the orientations and the phases. -/
def assignmentTerm (μ ν : Fin 4) (A : List (Wave × Fin 4)) : Freq × ℚ :=
  ((A.map fun x ↦ linkPhase μ ν x.1 x.2).foldr (· + ·) 0,
    -4 / 2 ^ A.length * (A.map fun x ↦ (linkSign x.2 : ℚ)).prod * halfTrace A)

/-- **The Wilson vertex** of the given waves. -/
def vertex (ws : List Wave) : LPoly :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].flatMap fun μν : Fin 4 × Fin 4 ↦
    (assignments μν.1 μν.2 ws).map (assignmentTerm μν.1 μν.2)

/-! ### The one-loop numerators -/

/-- The external momentum `(p₁, 0, 0, p₄)`. -/
def extMom : Fin 4 → Freq := ![⟨1, 0, 0, 0, 0, 0⟩, 0, 0, ⟨0, 1, 0, 0, 0, 0⟩]

/-- The loop momentum `q`. -/
def loopMom : Fin 4 → Freq :=
  ![⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩]

/-- The momentum `q' = -p - q`. -/
def loopMom' : Fin 4 → Freq := fun μ ↦ -(extMom μ + loopMom μ)

/-- The external wave of color `1` with polarization in the link direction `l`. -/
def extWave (l : Fin 4) : Wave := ⟨1, l, extMom⟩

/-- **The numerator of the terms with one propagator** for the external direction `l` and the loop
color `i`: the gluon tadpole `(1/2) ∑_μ V⁽⁴⁾(p, -p, q, -q)`, and for `i = 2, 3` the ghost tadpole
`(1/6) 4 sin² (q_l / 2)`. -/
def tadpoleNum (l i : Fin 4) : LPoly :=
  LPoly.smul (1 / 2) (([0, 1, 2, 3] : List (Fin 4)).flatMap fun μ ↦
    vertex [extWave l, (extWave l).neg, ⟨i, μ, loopMom⟩, Wave.neg ⟨i, μ, loopMom⟩]) ++
  if i = 1 then [] else [(0, 1 / 3)] ++ LPoly.smul (-1 / 3) (LPoly.cos (loopMom l))

/-- **The numerator of the terms with two propagators** for the external direction `l` and the loop
colors `(i, j) = (2, 3)` or `(3, 2)`: the gluon bubble
`-(1/2) ∑_{μν} V⁽³⁾(p, q, q') V⁽³⁾(-p, -q, -q')` and the ghost bubble `- sin q_l sin q'_l`. -/
def bubbleNum (l i j : Fin 4) : LPoly :=
  LPoly.smul (-1 / 2) (([0, 1, 2, 3] : List (Fin 4)).flatMap fun μ ↦
    ([0, 1, 2, 3] : List (Fin 4)).flatMap fun ν ↦
      LPoly.mul (vertex [extWave l, ⟨i, μ, loopMom⟩, ⟨j, ν, loopMom'⟩])
        (vertex [(extWave l).neg, Wave.neg ⟨i, μ, loopMom⟩, Wave.neg ⟨j, ν, loopMom'⟩])) ++
  LPoly.smul (-1) (LPoly.sinMulSin (loopMom l) (loopMom' l))

/-- `cos q₂ - cos q₃` as a Laurent polynomial. -/
def cosDiff : LPoly := LPoly.cos (loopMom 1) ++ LPoly.smul (-1) (LPoly.cos (loopMom 2))

/-- `(cos p₁ + cos p₄) / 2` as a Laurent polynomial. -/
def extCos : LPoly := LPoly.smul (1 / 2) (LPoly.cos (extMom 0) ++ LPoly.cos (extMom 3))

/-- `cos (2 q₂) - cos (2 q₃)` as a Laurent polynomial. -/
def cosTwoDiff : LPoly :=
  LPoly.cos (loopMom 1 + loopMom 1) ++ LPoly.smul (-1) (LPoly.cos (loopMom 2 + loopMom 2))

/-- The closed form of the difference of the tadpole numerators for the colors `2` and `3`. -/
def tadpoleClosed : LPoly := LPoly.mul cosDiff ([(0, 3 / 2)] ++ extCos)

/-- The closed form of the difference of the bubble numerators. -/
def bubbleClosed : LPoly :=
  LPoly.mul cosTwoDiff ([(0, 3 / 2)] ++ extCos) ++
    LPoly.mul cosDiff ([(0, -4)] ++ LPoly.smul (1 / 2)
      (LPoly.cos (extMom 0 + extMom 0 + loopMom 0) ++ LPoly.cos (loopMom 0 + -extMom 0) ++
        LPoly.cos (extMom 3 + extMom 3 + loopMom 3) ++ LPoly.cos (loopMom 3 + -extMom 3)))

theorem eval_tadpoleNum_sub_one (z : Fin 6 → ℂ) :
    (tadpoleNum 1 1 ++ LPoly.smul (-1) (tadpoleNum 2 1)).eval z =
      (LPoly.mul cosDiff ([(0, 1)] ++ LPoly.smul (-1) extCos)).eval z :=
  LPoly.eval_eq_of_collect (by decide +kernel) z

theorem eval_tadpoleNum_sub_two (z : Fin 6 → ℂ) :
    (tadpoleNum 1 2 ++ LPoly.smul (-1) (tadpoleNum 2 2)).eval z = tadpoleClosed.eval z :=
  LPoly.eval_eq_of_collect (by decide +kernel) z

theorem eval_tadpoleNum_sub_three (z : Fin 6 → ℂ) :
    (tadpoleNum 1 3 ++ LPoly.smul (-1) (tadpoleNum 2 3)).eval z = tadpoleClosed.eval z :=
  LPoly.eval_eq_of_collect (by decide +kernel) z

/-- The bubble numerator with the monomials collected after every step, for the evaluation in the
kernel. -/
def bubbleNumRed (l i j : Fin 4) : LPoly :=
  LPoly.smul (-1 / 2) (([0, 1, 2, 3] : List (Fin 4)).flatMap fun μ ↦
    LPoly.collect (([0, 1, 2, 3] : List (Fin 4)).flatMap fun ν ↦ LPoly.collect
      (LPoly.mul (LPoly.collect (vertex [extWave l, ⟨i, μ, loopMom⟩, ⟨j, ν, loopMom'⟩]))
        (LPoly.collect
          (vertex [(extWave l).neg, Wave.neg ⟨i, μ, loopMom⟩, Wave.neg ⟨j, ν, loopMom'⟩]))))) ++
  LPoly.smul (-1) (LPoly.sinMulSin (loopMom l) (loopMom' l))

theorem eval_bubbleNumRed (z : Fin 6 → ℂ) (l i j : Fin 4) :
    (bubbleNumRed l i j).eval z = (bubbleNum l i j).eval z := by
  simp only [bubbleNumRed, bubbleNum, LPoly.eval_append, LPoly.eval_smul, LPoly.eval_flatMap,
    LPoly.eval_collect, LPoly.eval_mul]

theorem eval_bubbleNum_sub_two (z : Fin 6 → ℂ) :
    (bubbleNum 1 2 3 ++ LPoly.smul (-1) (bubbleNum 2 2 3)).eval z = bubbleClosed.eval z := by
  have h := LPoly.eval_eq_of_collect (P := bubbleNumRed 1 2 3 ++
    LPoly.smul (-1) (bubbleNumRed 2 2 3)) (Q := bubbleClosed) (by decide +kernel) z
  rwa [LPoly.eval_append, LPoly.eval_smul, eval_bubbleNumRed, eval_bubbleNumRed,
    ← LPoly.eval_smul, ← LPoly.eval_append] at h

theorem eval_bubbleNum_sub_three (z : Fin 6 → ℂ) :
    (bubbleNum 1 3 2 ++ LPoly.smul (-1) (bubbleNum 2 3 2)).eval z = bubbleClosed.eval z := by
  have h := LPoly.eval_eq_of_collect (P := bubbleNumRed 1 3 2 ++
    LPoly.smul (-1) (bubbleNumRed 2 3 2)) (Q := bubbleClosed) (by decide +kernel) z
  rwa [LPoly.eval_append, LPoly.eval_smul, eval_bubbleNumRed, eval_bubbleNumRed,
    ← LPoly.eval_smul, ← LPoly.eval_append] at h

end LGT.Torelon
