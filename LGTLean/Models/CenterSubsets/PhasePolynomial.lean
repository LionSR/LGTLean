/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CenterSubsets.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Laurent polynomials in phases of the centre of `SU(3)`, computed with lists

Let `ω = e^{2πi/3}` (`cubeRoot`). The centre of `SU(3)` consists of the multiples of the identity
by `1, ω, ω²`. This file represents finite sums of monomials

`(a + b ω) q^n ∏_j z_j^{e_j}`, with integers `a, b, n, e_j`,

as lists (`PPoly`), so that the kernel can compute with them, and proves that the operations agree
with the values in `ℂ` for `q ≠ 0` and `z_j ≠ 0`. There are three operations of interest:

* the determinant of a matrix of such polynomials (`PPoly.det`, `PPoly.eval_det`);
* collecting the monomials with equal exponents (`PPoly.collect`, `PPoly.eval_collect`);
* the sum over all `z ∈ {1, ω, ω²}^V`, which is `3^V` times the sum of the monomials whose
  exponents `e_j` are all divisible by three (`PPoly.sum_eval_mul`).

They evaluate the determinants of the Dirac operator in
`LGTLean/Models/CenterSubsets/Counterexample.lean`, where `q = e^μ` for the chemical potential `μ`
and the `z_j` are the central factors of the temporal links.

## Main definitions

* `LGT.CenterSubsets.Mono`, `LGT.CenterSubsets.PPoly`, `LGT.CenterSubsets.PPoly.eval`,
  `LGT.CenterSubsets.PPoly.det`, `LGT.CenterSubsets.PPoly.neutralPart`

## Main results

* `LGT.CenterSubsets.PPoly.eval_det`, `LGT.CenterSubsets.PPoly.eval_collect`,
  `LGT.CenterSubsets.PPoly.sum_eval_mul`
-/

namespace LGT.CenterSubsets

/-- The monomial `(a + b ω) q^n ∏_j z_j^{e_j}`. -/
structure Mono where
  /-- The rational part of the coefficient `a + b ω`. -/
  a : ℤ
  /-- The coefficient of `ω` in `a + b ω`. -/
  b : ℤ
  /-- The exponent of `q`. -/
  n : ℤ
  /-- The exponents of `z_0, z_1, …`; the missing ones are zero. -/
  e : List ℤ
deriving DecidableEq

/-- The product `∏_j z_j^{e_j}` for a list `e` of exponents. -/
noncomputable def phase : (ℕ → ℂ) → List ℤ → ℂ
  | _, [] => 1
  | z, a :: l => z 0 ^ a * phase (fun j ↦ z (j + 1)) l

/-- The sum of exponent vectors. -/
def addExp : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: addExp l l'

/-- `∏ z_j^{e_j + e'_j} = ∏ z_j^{e_j} ∏ z_j^{e'_j}` if no `z_j` is zero. -/
theorem phase_addExp {z : ℕ → ℂ} (hz : ∀ j, z j ≠ 0) (l l' : List ℤ) :
    phase z (addExp l l') = phase z l * phase z l' := by
  induction l generalizing z l' with
  | nil => simp [addExp, phase]
  | cons a l ih =>
    cases l' with
    | nil => simp [addExp, phase]
    | cons b l' =>
      rw [addExp, phase, phase, phase, ih (fun j ↦ hz (j + 1)), zpow_add₀ (hz 0)]
      ring

namespace Mono

/-- The value `(a + b ω) q^n ∏_j z_j^{e_j}` of a monomial. -/
noncomputable def eval (q : ℂ) (z : ℕ → ℂ) (m : Mono) : ℂ :=
  (m.a + m.b * cubeRoot) * q ^ m.n * phase z m.e

/-- The product of two monomials; the coefficients are multiplied with `ω² = -1 - ω`. -/
def mul (m m' : Mono) : Mono :=
  ⟨m.a * m'.a - m.b * m'.b, m.a * m'.b + m.b * m'.a - m.b * m'.b, m.n + m'.n, addExp m.e m'.e⟩

theorem eval_mul {q : ℂ} (hq : q ≠ 0) {z : ℕ → ℂ} (hz : ∀ j, z j ≠ 0) (m m' : Mono) :
    (m.mul m').eval q z = m.eval q z * m'.eval q z := by
  simp only [mul, eval, phase_addExp hz, zpow_add₀ hq]
  push_cast
  linear_combination (-(m.b * m'.b * q ^ m.n * q ^ m'.n * phase z m.e * phase z m'.e : ℂ)) *
    cubeRoot_sq

end Mono

/-- A Laurent polynomial in `q` and the phases `z_j`, as the list of its monomials. The same
exponents may occur several times. -/
abbrev PPoly : Type := List Mono

namespace PPoly

/-- The value of a polynomial. -/
noncomputable def eval (q : ℂ) (z : ℕ → ℂ) (P : PPoly) : ℂ := (P.map (Mono.eval q z)).sum

@[simp] theorem eval_nil (q : ℂ) (z : ℕ → ℂ) : eval q z [] = 0 := rfl

@[simp] theorem eval_cons (q : ℂ) (z : ℕ → ℂ) (m : Mono) (P : PPoly) :
    eval q z (m :: P) = m.eval q z + eval q z P := by simp [eval]

@[simp] theorem eval_append (q : ℂ) (z : ℕ → ℂ) (P Q : PPoly) :
    eval q z (P ++ Q) = eval q z P + eval q z Q := by simp [eval]

/-- The product of a polynomial with an integer. -/
def smul (c : ℤ) (P : PPoly) : PPoly := P.map fun m ↦ ⟨c * m.a, c * m.b, m.n, m.e⟩

theorem eval_smul (q : ℂ) (z : ℕ → ℂ) (c : ℤ) (P : PPoly) :
    eval q z (smul c P) = c * eval q z P := by
  induction P with
  | nil => simp [smul]
  | cons m P ih =>
    rw [smul, List.map_cons, eval_cons, eval_cons, ← smul, ih, Mono.eval, Mono.eval]
    push_cast
    ring

/-- The product. -/
def mul (P Q : PPoly) : PPoly := P.flatMap fun m ↦ Q.map m.mul

theorem eval_mul {q : ℂ} (hq : q ≠ 0) {z : ℕ → ℂ} (hz : ∀ j, z j ≠ 0) (P Q : PPoly) :
    eval q z (mul P Q) = eval q z P * eval q z Q := by
  induction P with
  | nil => simp [mul]
  | cons m P ih =>
    have h : eval q z (Q.map m.mul) = m.eval q z * eval q z Q := by
      clear ih
      induction Q with
      | nil => simp
      | cons n Q ih => rw [List.map_cons, eval_cons, eval_cons, ih, Mono.eval_mul hq hz]; ring
    rw [mul, List.flatMap_cons, eval_append, h, ← mul, ih, eval_cons]
    ring

/-! ### Collecting monomials -/

/-- A binary search tree of monomials; every node has a key, the code of the exponents (`key`). -/
inductive Tree where
  | leaf : Tree
  | node : Tree → ℕ → Mono → Tree → Tree

/-- The value of the sum of the monomials in a tree. -/
noncomputable def Tree.eval (q : ℂ) (z : ℕ → ℂ) : Tree → ℂ
  | leaf => 0
  | node l _ m r => l.eval q z + m.eval q z + r.eval q z

/-- Add a monomial, and merge it with one that has the same exponents. -/
def Tree.insert (k : ℕ) (m : Mono) : Tree → Tree
  | leaf => node leaf k m leaf
  | node l k' n r =>
    if Nat.blt k k' then node (l.insert k m) k' n r else
    if Nat.blt k' k then node l k' n (r.insert k m) else
    if n.n = m.n ∧ n.e = m.e then node l k' ⟨n.a + m.a, n.b + m.b, n.n, n.e⟩ r
    else node l k' n (r.insert k m)

/-- The monomials of a tree with a nonzero coefficient. -/
def Tree.toList : Tree → PPoly
  | leaf => []
  | node l _ m r => l.toList ++ if m.a = 0 ∧ m.b = 0 then r.toList else m :: r.toList

/-- The key of a monomial; it separates exponents of absolute value below `32`. -/
def key (m : Mono) : ℕ := m.e.foldl (fun k a ↦ k * 64 + (a + 32).toNat) (m.n + 32).toNat

/-- Collect the monomials with equal exponents. -/
def collect (P : PPoly) : PPoly := (P.foldr (fun m t ↦ t.insert (key m) m) Tree.leaf).toList

theorem Tree.eval_insert (q : ℂ) (z : ℕ → ℂ) (k : ℕ) (m : Mono) (t : Tree) :
    (t.insert k m).eval q z = m.eval q z + t.eval q z := by
  induction t with
  | leaf => simp [Tree.insert, Tree.eval]
  | node l k' n r ihl ihr =>
    rw [Tree.insert]
    split_ifs with h1 h2 h3
    · simp only [Tree.eval, ihl]; ring
    · simp only [Tree.eval, ihr]; ring
    · simp only [Tree.eval, Mono.eval, h3.1, h3.2]; push_cast; ring
    · simp only [Tree.eval, ihr]; ring

theorem Tree.eval_toList (q : ℂ) (z : ℕ → ℂ) (t : Tree) :
    PPoly.eval q z t.toList = t.eval q z := by
  induction t with
  | leaf => rfl
  | node l k m r ihl ihr =>
    rw [Tree.toList, eval_append, Tree.eval, ihl]
    split_ifs with h
    · rw [ihr, Mono.eval, h.1, h.2]; simp
    · rw [eval_cons, ihr]; ring

/-- Collecting the monomials with equal exponents does not change the value. -/
theorem eval_collect (q : ℂ) (z : ℕ → ℂ) (P : PPoly) : eval q z (collect P) = eval q z P := by
  rw [collect, Tree.eval_toList]
  induction P with
  | nil => rfl
  | cons m P ih => rw [List.foldr_cons, Tree.eval_insert, eval_cons, ih]

/-! ### Determinants -/

/-- The determinant by expansion along the first row; zero entries are skipped. -/
def det : (n : ℕ) → (Fin n → Fin n → PPoly) → PPoly
  | 0, _ => [⟨1, 0, 0, []⟩]
  | n + 1, M => (List.finRange (n + 1)).flatMap fun j ↦
      if M 0 j = [] then [] else
        smul ((-1) ^ (j : ℕ)) (mul (M 0 j) (det n fun i k ↦ M i.succ (j.succAbove k)))

theorem eval_flatMap {α : Type*} (q : ℂ) (z : ℕ → ℂ) (L : List α) (f : α → PPoly) :
    eval q z (L.flatMap f) = (L.map fun a ↦ eval q z (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

/-- **The determinant** computed with lists has the value of the determinant of the matrix of
values, for `q ≠ 0` and nonzero `z_j`. -/
theorem eval_det {q : ℂ} (hq : q ≠ 0) {z : ℕ → ℂ} (hz : ∀ j, z j ≠ 0) (n : ℕ)
    (M : Fin n → Fin n → PPoly) :
    eval q z (det n M) = Matrix.det (Matrix.of fun i j ↦ eval q z (M i j)) := by
  induction n with
  | zero => simp [det, Mono.eval, phase]
  | succ n ih =>
    rw [det, eval_flatMap, Matrix.det_succ_row_zero, ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · simp [h]
    · rw [eval_smul, eval_mul hq hz, ih]
      push_cast
      rw [mul_assoc]
      rfl

/-! ### The average over the center -/

/-- The phases `z_j = ω^{k_j}` for `j < V` given by `k : Fin V → Fin 3`, and `z_j = 1` for
`j ≥ V`. -/
noncomputable def centerPhase {V : ℕ} (k : Fin V → Fin 3) (j : ℕ) : ℂ :=
  if h : j < V then cubeRoot ^ (k ⟨j, h⟩ : ℕ) else 1

theorem centerPhase_of_lt {V : ℕ} (k : Fin V → Fin 3) {j : ℕ} (h : j < V) :
    centerPhase k j = cubeRoot ^ (k ⟨j, h⟩ : ℕ) := by
  unfold centerPhase; simp [h]

theorem centerPhase_of_not_lt {V : ℕ} (k : Fin V → Fin 3) {j : ℕ} (h : ¬ j < V) :
    centerPhase k j = 1 := by
  unfold centerPhase; simp [h]

theorem centerPhase_ne_zero {V : ℕ} (k : Fin V → Fin 3) (j : ℕ) : centerPhase k j ≠ 0 := by
  unfold centerPhase
  split_ifs
  · exact pow_ne_zero _ cubeRoot_ne_zero
  · exact one_ne_zero

/-- Whether all exponents in the list are divisible by three. -/
def isNeutral (e : List ℤ) : Bool := e.all fun a ↦ a % 3 == 0

/-- Whether all entries of the sum of two lists of exponents are divisible by three. -/
def isNeutralAdd : List ℤ → List ℤ → Bool
  | [], l => isNeutral l
  | a :: l, [] => isNeutral (a :: l)
  | a :: l, b :: l' => if (a + b) % 3 = 0 then isNeutralAdd l l' else false

theorem isNeutralAdd_eq (l l' : List ℤ) : isNeutralAdd l l' = isNeutral (addExp l l') := by
  induction l generalizing l' with
  | nil => rfl
  | cons a l ih =>
    cases l' with
    | nil => rfl
    | cons b l' =>
      rw [isNeutralAdd, addExp, ih, isNeutral, isNeutral, List.all_cons]
      split_ifs with h <;> simp [h]

/-- The sum `1 + ω^a + ω^{2a}` is `3` if `3 ∣ a` and `0` otherwise. -/
theorem sum_cubeRoot_zpow (a : ℤ) :
    ∑ k : Fin 3, (cubeRoot ^ (k : ℕ)) ^ a = if a % 3 = 0 then 3 else 0 := by
  have h3 : cubeRoot ^ (3 : ℤ) = 1 := by exact_mod_cast cubeRoot_pow_three
  have key : ∀ k : ℕ, (cubeRoot ^ k) ^ a = (cubeRoot ^ k) ^ (a % 3) := fun k ↦ by
    have h : (cubeRoot ^ k) ^ (3 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, h3, one_zpow]
    conv_lhs => rw [← Int.emod_add_mul_ediv a 3]
    rw [zpow_add₀ (pow_ne_zero _ cubeRoot_ne_zero), zpow_mul, h, one_zpow, mul_one]
  simp only [Fin.sum_univ_three, key]
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg _ (by norm_num)
  have h1 : a % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  generalize a % 3 = r at h0 h1
  interval_cases r
  · norm_num
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zpow_one]
    norm_num
    linear_combination cubeRoot_sq
  · have h2 (x : ℂ) : x ^ (2 : ℤ) = x ^ 2 := by exact_mod_cast zpow_natCast x 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h2]
    norm_num
    linear_combination cubeRoot_sq + cubeRoot * cubeRoot_pow_three

/-- The sum of `∏_j z_j^{e_j}` over `z ∈ {1, ω, ω²}^V`, for a list `e` of length `V`, is `3^V` if
all `e_j` are divisible by three and `0` otherwise. -/
theorem sum_phase (e : List ℤ) {V : ℕ} (hV : e.length = V) :
    ∑ k : Fin V → Fin 3, phase (centerPhase k) e = if isNeutral e then 3 ^ V else 0 := by
  induction e generalizing V with
  | nil => subst hV; simp [phase, isNeutral]
  | cons a e ih =>
    subst hV
    refine ((Fin.consEquiv fun _ : Fin (e.length + 1) ↦ Fin 3).sum_comp
      fun k ↦ phase (centerPhase k) (a :: e)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    have h (k₀ : Fin 3) (k : Fin e.length → Fin 3) :
        phase (centerPhase (Fin.consEquiv (fun _ : Fin (e.length + 1) ↦ Fin 3) (k₀, k)))
          (a :: e) = (cubeRoot ^ (k₀ : ℕ)) ^ a * phase (centerPhase k) e := by
      rw [phase]
      congr 1
      congr 1
      funext j
      by_cases hj : j < e.length
      · rw [centerPhase_of_lt k hj]
        exact centerPhase_of_lt (V := e.length + 1) _ (Nat.succ_lt_succ hj)
      · rw [centerPhase_of_not_lt k hj]
        exact centerPhase_of_not_lt (V := e.length + 1) _ fun h ↦ hj (Nat.lt_of_succ_lt_succ h)
    simp only [List.length_cons] at h ⊢
    simp only [h, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_cubeRoot_zpow, ih rfl, isNeutral, isNeutral, List.all_cons]
    by_cases h1 : a % 3 = 0
    · simp only [h1, ite_true, beq_self_eq_true, Bool.true_and]
      split_ifs <;> ring
    · simp [h1]

/-- The monomials of the product `P Q` whose exponents `e_j` are all divisible by three, with
these exponents removed. -/
def neutralPart (P Q : PPoly) : PPoly :=
  P.flatMap fun m ↦ (Q.filter fun n ↦ isNeutralAdd m.e n.e).map fun n ↦
    ⟨m.a * n.a - m.b * n.b, m.a * n.b + m.b * n.a - m.b * n.b, m.n + n.n, []⟩

/-- **The sum over the central phases.** If all products of a monomial of `P` and one of `Q` have
`V` exponents, then `∑ P(q, z) Q(q, z)` over `z ∈ {1, ω, ω²}^V` is `3^V` times the value of
`neutralPart P Q`, the part of `P Q` whose exponents are divisible by three. -/
theorem sum_eval_mul {q : ℂ} (hq : q ≠ 0) (V : ℕ) (P Q : PPoly)
    (hPQ : ∀ m ∈ P, ∀ n ∈ Q, (addExp m.e n.e).length = V) (z : ℕ → ℂ) :
    ∑ k : Fin V → Fin 3, eval q (centerPhase k) P * eval q (centerPhase k) Q =
      3 ^ V * eval q z (neutralPart P Q) := by
  induction P with
  | nil => simp [neutralPart]
  | cons m P ih =>
    have h : ∑ k : Fin V → Fin 3, m.eval q (centerPhase k) * eval q (centerPhase k) Q =
        3 ^ V * eval q z ((Q.filter fun n ↦ isNeutralAdd m.e n.e).map fun n ↦
          ⟨m.a * n.a - m.b * n.b, m.a * n.b + m.b * n.a - m.b * n.b, m.n + n.n, []⟩) := by
      have hQ := hPQ m (by simp)
      clear ih hPQ
      induction Q with
      | nil => simp
      | cons n Q ihQ =>
        have h1 : ∑ k : Fin V → Fin 3, m.eval q (centerPhase k) * n.eval q (centerPhase k) =
            (((m.a * n.a - m.b * n.b : ℤ) : ℂ) +
              ((m.a * n.b + m.b * n.a - m.b * n.b : ℤ) : ℂ) * cubeRoot) * q ^ (m.n + n.n) *
              if isNeutralAdd m.e n.e then 3 ^ V else 0 := by
          rw [isNeutralAdd_eq, ← sum_phase _ (hQ n (by simp)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Mono.eval_mul hq (centerPhase_ne_zero k)]
          rfl
        simp only [eval_cons, mul_add, Finset.sum_add_distrib]
        rw [h1, ihQ fun n' hn' ↦ hQ n' (by simp [hn']), List.filter_cons]
        split_ifs with h2
        · rw [List.map_cons, eval_cons, Mono.eval, phase]
          ring
        · ring
    simp only [eval_cons, add_mul, Finset.sum_add_distrib]
    rw [h, ih fun m' hm' ↦ hPQ m' (by simp [hm']), neutralPart, neutralPart, List.flatMap_cons,
      eval_append]
    ring

/-- The polynomial with the exponents `e_j` reduced modulo three. The value does not change if
`z_j³ = 1` (`eval_reduce`). -/
def reduce (P : PPoly) : PPoly := P.map fun m ↦ ⟨m.a, m.b, m.n, m.e.map (· % 3)⟩

theorem phase_map_emod {z : ℕ → ℂ} (hz : ∀ j, z j ^ (3 : ℤ) = 1) (e : List ℤ) :
    phase z (e.map (· % 3)) = phase z e := by
  induction e generalizing z with
  | nil => rfl
  | cons a e ih =>
    have h0 : z 0 ≠ 0 := fun h ↦ by have := hz 0; rw [h] at this; norm_num at this
    rw [List.map_cons, phase, phase, ih fun j ↦ hz (j + 1)]
    congr 1
    conv_rhs => rw [← Int.emod_add_mul_ediv a 3]
    rw [zpow_add₀ h0, zpow_mul, hz 0, one_zpow, mul_one]

theorem centerPhase_zpow_three {V : ℕ} (k : Fin V → Fin 3) (j : ℕ) :
    centerPhase k j ^ (3 : ℤ) = 1 := by
  have h3 : cubeRoot ^ (3 : ℤ) = 1 := by exact_mod_cast cubeRoot_pow_three
  unfold centerPhase
  split_ifs
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, h3, one_zpow]
  · exact one_zpow _

/-- Reducing the exponents `e_j` modulo three does not change the value if `z_j³ = 1`. -/
theorem eval_reduce (q : ℂ) {z : ℕ → ℂ} (hz : ∀ j, z j ^ (3 : ℤ) = 1) (P : PPoly) :
    eval q z (reduce P) = eval q z P := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    rw [reduce, List.map_cons, eval_cons, eval_cons, ← reduce, ih, Mono.eval, Mono.eval,
      phase_map_emod hz]

end PPoly

end LGT.CenterSubsets
