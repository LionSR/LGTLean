/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.Fermions
import Mathlib.LinearAlgebra.Trace

/-!
# Hadron states of two-flavor strong coupling lattice QCD in continuous time

In the strong coupling limit the links of lattice QCD can be integrated out. In the continuous time
limit of the staggered theory (arXiv:2112.11875, arXiv:2212.11328) baryons are static, and
neighboring sites exchange single pions. For `SU(3)` and two flavors in the chiral limit a site then
has 92 states.

**The model of a site.** A static line of staggered quarks has two modes for each flavor and color,
one that lives on the even and one on the odd time slices. With two flavors this gives the four
flavor labels `u, d, u', d'` (here `0, 1, 2, 3`) and `4 × 3 = 12` fermion modes. The integral over
the static gauge field projects on color singlets. The singlets with `k` quarks of each color form
the sector of baryon number `k - 2` (`hadronStates k`). The pion operators are the color singlet
bilinears `E_{ab} = ∑_c ψ†_{ac} ψ_{bc}` with one primed and one unprimed label (`pion`).

**The trace.** `trace_eq` reduces the trace of an operator over a sector to a finite sum over
occupation numbers, given a projector on the color singlets. The projector is a polynomial in the
Casimir operator, and its properties are checked by the kernel.

**Scope restriction (derivation of the model):** the passage from the lattice path integral to this
Fock space is a paper argument; see `docs/paper-gaps/strong_coupling_two_flavors.tex`.
-/

open Finset

namespace LGT.StrongCoupling

/-! ### Bilinears -/

/-- The fermion mode of the flavor label `a` and the color `c`. -/
def mode (a : Fin 4) (c : Fin 3) : ℕ := 3 * a.val + c.val

/-- The pion operator `E_{ab} = ∑_c ψ†_{ac} ψ_{bc}`: a color singlet bilinear that changes the
flavor label `b` to `a`. -/
noncomputable def pion (a b : Fin 4) : Module.End ℂ Fock :=
  ∑ c, create (mode a c) * annihilate (mode b c)

/-- The generator `T_{cd} = ∑_a ψ†_{ac} ψ_{ad}` of the color group. For `c = d` it counts the quarks
of the color `c`. -/
noncomputable def color (c d : Fin 3) : Module.End ℂ Fock :=
  ∑ a, create (mode a c) * annihilate (mode a d)

theorem mode_injective {a b : Fin 4} {c d : Fin 3} (h : mode a c = mode b d) : a = b ∧ c = d := by
  unfold mode at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem mode_eq_iff (a b : Fin 4) (c d : Fin 3) : mode a c = mode b d ↔ a = b ∧ c = d :=
  ⟨mode_injective, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem sum_commutator {R I J : Type*} [Ring R] [Fintype I] [Fintype J] (A : I → R) (B : J → R) :
    (∑ i, A i) * ∑ j, B j - (∑ j, B j) * ∑ i, A i = ∑ i, ∑ j, (A i * B j - B j * A i) := by
  simp only [sum_sub_distrib, sum_mul_sum]
  rw [sum_comm (f := fun j i ↦ B j * A i)]

theorem sum_ite_sub_ite {R : Type*} [Ring R] (X : R) (a b : Fin 4) (c d : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 4,
      ((if b = j ∧ i = c then X else 0) - if j = a ∧ d = i then X else 0) = 0 := by
  simp [sum_sub_distrib, ite_and]

/-- The pion operators commute with the color generators. -/
theorem pion_mul_color (a b : Fin 4) (c d : Fin 3) :
    pion a b * color c d = color c d * pion a b := by
  have h0 := sum_commutator (R := Module.End ℂ Fock)
    (fun i : Fin 3 ↦ create (mode a i) * annihilate (mode b i))
    (fun j : Fin 4 ↦ create (mode j c) * annihilate (mode j d))
  refine eq_of_sub_eq_zero (Eq.trans h0 ?_)
  have h (i : Fin 3) (j : Fin 4) : create (mode a i) * annihilate (mode b i) *
      (create (mode j c) * annihilate (mode j d)) -
      create (mode j c) * annihilate (mode j d) * (create (mode a i) * annihilate (mode b i)) =
      (if b = j ∧ i = c then create (mode a c) * annihilate (mode b d) else 0) -
        if j = a ∧ d = i then create (mode a c) * annihilate (mode b d) else 0 := by
    refine (commutator_bilinear _ _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
    · by_cases h : b = j ∧ i = c
      · rw [if_pos h, if_pos ((mode_eq_iff _ _ _ _).mpr h), h.1, h.2]
      · rw [if_neg h, if_neg fun h' ↦ h ((mode_eq_iff _ _ _ _).mp h')]
    · by_cases h : j = a ∧ d = i
      · rw [if_pos h, if_pos ((mode_eq_iff _ _ _ _).mpr h), h.1, h.2]
      · rw [if_neg h, if_neg fun h' ↦ h ((mode_eq_iff _ _ _ _).mp h')]
  refine (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ h i j).trans ?_
  generalize create (mode a c) * annihilate (mode b d) = X
  exact sum_ite_sub_ite X a b c d

/-! ### The color singlets -/

/-- **The hadron states of a site** with `k` quarks of each color: the states of the 12 modes which
are invariant under the color group `SU(3)`, that is, annihilated by the generators `T_{cd}`, `c ≠
d`. The baryon number is `k - 2`. -/
noncomputable def hadronStates (k : ℕ) : Submodule ℂ Fock where
  carrier := {v | (∀ s, 4096 ≤ s → v s = 0) ∧
    ∀ c d, color c d v = if c = d then (k : ℂ) • v else 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun s hs ↦ by simp [h1 s hs, h3 s hs], fun c d ↦ ?_⟩
    rw [map_add, h2, h4]
    split_ifs <;> simp
  smul_mem' := by
    rintro x v ⟨h1, h2⟩
    refine ⟨fun s hs ↦ by simp [h1 s hs], fun c d ↦ ?_⟩
    rw [map_smul, h2]
    split_ifs
    · rw [smul_comm]
    · simp

theorem toggle_lt {s m : ℕ} (hs : s < 4096) (hm : m < 12) : toggle s m < 4096 := by
  have h : (2 : ℕ) ^ m < 2 ^ 12 := Nat.pow_lt_pow_right (by norm_num) hm
  exact Nat.xor_lt_two_pow (n := 12) hs h

theorem mode_lt (a : Fin 4) (c : Fin 3) : mode a c < 12 := by unfold mode; omega

/-- A bilinear of the 12 modes does not lead out of their Fock space. -/
theorem bilinear_apply_eq_zero {m n : ℕ} (hm : m < 12) (hn : n < 12) {v : Fock}
    (hv : ∀ s, 4096 ≤ s → v s = 0) : ∀ s, 4096 ≤ s → (create m * annihilate n) v s = 0 := by
  intro s hs
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun t ht ↦ ?_
  have ht' : t < 4096 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ht) (hv t (not_lt.mp h))
  rw [Module.End.mul_apply, annihilate_single]
  split_ifs
  · rw [create_single]
    split_ifs
    · simp
    · rw [Finsupp.single_apply, ite_eq_right]
      have := toggle_lt (toggle_lt ht' hn) hm
      omega
  · simp

theorem pion_mem (k : ℕ) (a b : Fin 4) {v : Fock} (hv : v ∈ hadronStates k) :
    pion a b v ∈ hadronStates k := by
  refine ⟨fun s hs ↦ ?_, fun c d ↦ ?_⟩
  · rw [pion, LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact sum_eq_zero fun c _ ↦
      bilinear_apply_eq_zero (mode_lt a c) (mode_lt b c) hv.1 s hs
  · have h := LinearMap.congr_fun (pion_mul_color a b c d) v
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [← h, hv.2 c d]
    split_ifs <;> simp

/-- The pion operators on the hadron states of a site. -/
noncomputable def pionOn (k : ℕ) (a b : Fin 4) : Module.End ℂ (hadronStates k) :=
  (pion a b).restrict fun _ hv ↦ pion_mem k a b hv

/-! ### Computation with integer vectors

A vector with integer coefficients is a list of pairs of an occupation number state and a
coefficient. The functions of this section are written with the recursors of `List` and `Bool` and
with the operations on natural numbers which the kernel evaluates directly, so that it can compute
with them. -/

/-- The value `∑ x |s⟩` of a list of pairs. -/
noncomputable def toFock (v : List (ℕ × ℤ)) : Fock :=
  (v.map fun p ↦ Finsupp.single p.1 (p.2 : ℂ)).sum

/-- The occupation number of the mode `n`. -/
def occ (s n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div s (Nat.pow 2 n)) 2) 1

/-- The parity of the number of the binary digits `1` of a number below `2 ^ 16`. -/
def digitParity (x : ℕ) : Bool :=
  (fun x ↦ (fun x ↦ (fun x ↦ occ (Nat.xor x (Nat.div x 2)) 0)
    (Nat.xor x (Nat.div x 4))) (Nat.xor x (Nat.div x 16))) (Nat.xor x (Nat.div x 256))

/-- The parity of the number of occupied modes below `m`. -/
def xorBelow (s : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => s.testBit m ^^ xorBelow s m

/-- The parity of the number of occupied modes below `m`, computed from `digitParity` if `m < 12`.
-/
def parityBelow (s m : ℕ) : Bool :=
  cond (Nat.blt m 12) (digitParity (Nat.mod s (Nat.pow 2 m))) (xorBelow s m)

/-- Multiplication by a sign. -/
def signed (b : Bool) (x : ℤ) : ℤ := cond b (Int.neg x) x

/-- Add `x |s⟩` to a vector. -/
def addTerm (s : ℕ) (x : ℤ) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.rec [(s, x)] (fun p v ih ↦ cond (Nat.beq p.1 s) ((s, Int.add p.2 x) :: v) (p :: ih)) v

/-- Add `x ψ†_m ψ_n |s⟩` to a vector. -/
def addHop (m n s : ℕ) (x : ℤ) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  cond (occ s n)
    ((fun t ↦ cond (occ t m) v (addTerm (Nat.xor t (Nat.pow 2 m))
      (signed (parityBelow t m) (signed (parityBelow s n) x)) v)) (Nat.xor s (Nat.pow 2 n)))
    v

/-- Add the image of a vector `w` under `x ∑_{(m, n) ∈ l} ψ†_m ψ_n` to a vector. -/
def addBilinear (l : List (ℕ × ℕ)) (x : ℤ) (w v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.rec v (fun p _ ih ↦
    List.rec ih (fun q _ ih ↦ addHop q.1 q.2 p.1 (Int.mul x p.2) ih) l) w

theorem sgn_eq_xorBelow (s m : ℕ) : sgn s m = if xorBelow s m then -1 else 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sgn, ih, xorBelow]
    cases s.testBit m <;> cases xorBelow s m <;> rfl

theorem occ_eq (s n : ℕ) : occ s n = s.testBit n := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq (s / 2 ^ n % 2) 1 = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨Nat.eq_of_beq_eq_true, fun h ↦ by rw [h]; rfl⟩

theorem xorBelow_eq {s m : ℕ} (hm : m < 12) : digitParity (s % 2 ^ m) = xorBelow s m := by
  unfold digitParity
  simp only [occ_eq]
  have h (x k : ℕ) (n : ℕ) : (Nat.xor x (Nat.div x (2 ^ k))).testBit n =
      (x.testBit n ^^ x.testBit (n + k)) := by
    change (x ^^^ (x / 2 ^ k)).testBit n = _
    rw [Nat.testBit_xor, Nat.testBit_div_two_pow]
  have h1 (x n : ℕ) : (Nat.xor x (Nat.div x 2)).testBit n = (x.testBit n ^^ x.testBit (n + 1)) :=
    h x 1 n
  have h2 (x n : ℕ) : (Nat.xor x (Nat.div x 4)).testBit n = (x.testBit n ^^ x.testBit (n + 2)) :=
    h x 2 n
  have h4 (x n : ℕ) : (Nat.xor x (Nat.div x 16)).testBit n = (x.testBit n ^^ x.testBit (n + 4)) :=
    h x 4 n
  have h8 (x n : ℕ) : (Nat.xor x (Nat.div x 256)).testBit n = (x.testBit n ^^ x.testBit (n + 8)) :=
    h x 8 n
  simp only [h1, h2, h4, h8, Nat.testBit_mod_two_pow]
  interval_cases m <;>
    simp only [xorBelow, Nat.reduceAdd, Nat.reduceLT, Nat.zero_add, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.xor_false] <;>
    try simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

theorem signed_parityBelow (s m : ℕ) (x : ℤ) : signed (parityBelow s m) x = x * sgn s m := by
  have h1 : parityBelow s m = xorBelow s m := by
    unfold parityBelow
    cases h : Nat.blt m 12
    · rfl
    · exact xorBelow_eq (Nat.blt_eq.mp h)
  rw [h1, sgn_eq_xorBelow]
  cases xorBelow s m
  · simp [signed]
  · simp only [signed, Bool.cond_true, ite_true, mul_neg, mul_one]
    rfl

theorem toFock_cons (p : ℕ × ℤ) (v : List (ℕ × ℤ)) :
    toFock (p :: v) = Finsupp.single p.1 (p.2 : ℂ) + toFock v := by simp [toFock]

theorem toFock_addTerm (s : ℕ) (x : ℤ) (v : List (ℕ × ℤ)) :
    toFock (addTerm s x v) = Finsupp.single s (x : ℂ) + toFock v := by
  induction v with
  | nil => simp [addTerm, toFock]
  | cons p v ih =>
    change toFock (cond (Nat.beq p.1 s) ((s, p.2 + x) :: v) (p :: addTerm s x v)) = _
    cases h : Nat.beq p.1 s
    · rw [Bool.cond_false, toFock_cons, toFock_cons, ih, add_left_comm]
    · rw [Bool.cond_true, toFock_cons, toFock_cons, Nat.eq_of_beq_eq_true h, ← add_assoc,
        ← Finsupp.single_add]
      push_cast
      rw [add_comm (x : ℂ)]

theorem toFock_addHop (m n s : ℕ) (x : ℤ) (v : List (ℕ × ℤ)) :
    toFock (addHop m n s x v) =
      (create m * annihilate n) (Finsupp.single s (x : ℂ)) + toFock v := by
  have h : addHop m n s x v = cond (s.testBit n) (cond ((toggle s n).testBit m) v
      (addTerm (toggle (toggle s n) m) (x * sgn s n * sgn (toggle s n) m) v)) v := by
    rw [← signed_parityBelow, ← signed_parityBelow, ← occ_eq, ← occ_eq]
    rfl
  rw [Module.End.mul_apply, annihilate_single, h]
  cases h1 : s.testBit n
  · simp
  · cases h2 : (toggle s n).testBit m
    · simp [create_single, toFock_addTerm, h2]
    · simp [create_single, h2]

/-- The operator `∑_{(m, n) ∈ l} ψ†_m ψ_n`. -/
noncomputable def bilinear (l : List (ℕ × ℕ)) : Module.End ℂ Fock :=
  (l.map fun q ↦ create q.1 * annihilate q.2).sum

theorem toFock_foldr_addHop (l : List (ℕ × ℕ)) (s : ℕ) (x : ℤ) (v : List (ℕ × ℤ)) :
    toFock (List.rec v (fun q _ ih ↦ addHop q.1 q.2 s x ih) l) =
      bilinear l (Finsupp.single s (x : ℂ)) + toFock v := by
  induction l with
  | nil => simp [bilinear]
  | cons q l ih =>
    change toFock (addHop q.1 q.2 s x (List.rec v (fun q _ ih ↦ addHop q.1 q.2 s x ih) l)) = _
    rw [toFock_addHop, ih, ← add_assoc]
    simp only [bilinear, List.map_cons, List.sum_cons, LinearMap.add_apply]

theorem toFock_addBilinear (l : List (ℕ × ℕ)) (x : ℤ) (w v : List (ℕ × ℤ)) :
    toFock (addBilinear l x w v) = (x : ℂ) • bilinear l (toFock w) + toFock v := by
  induction w with
  | nil => simp [addBilinear, toFock]
  | cons p w ih =>
    have h : addBilinear l x (p :: w) v = List.rec (addBilinear l x w v)
        (fun q _ ih ↦ addHop q.1 q.2 p.1 (x * p.2) ih) l := rfl
    have h2 : Finsupp.single p.1 ((x * p.2 : ℤ) : ℂ) = (x : ℂ) • Finsupp.single p.1 (p.2 : ℂ) := by
      rw [Finsupp.smul_single]; push_cast; rfl
    rw [h, toFock_foldr_addHop, ih, toFock_cons, map_add, smul_add, ← add_assoc, h2, map_smul]

/-! ### The projector on the color singlets -/

/-- The modes in the pion operator `E_{ab}`. -/
def pionList (a b : Fin 4) : List (ℕ × ℕ) :=
  [(3 * a.val, 3 * b.val), (3 * a.val + 1, 3 * b.val + 1), (3 * a.val + 2, 3 * b.val + 2)]

/-- The modes in the color generator `T_{cd}`. -/
def colorList (c d : Fin 3) : List (ℕ × ℕ) :=
  [(c.val, d.val), (3 + c.val, 3 + d.val), (6 + c.val, 6 + d.val), (9 + c.val, 9 + d.val)]

theorem bilinear_pionList (a b : Fin 4) : bilinear (pionList a b) = pion a b := by
  simp [bilinear, pionList, pion, Fin.sum_univ_three, add_assoc, mode]

theorem bilinear_colorList (c d : Fin 3) : bilinear (colorList c d) = color c d := by
  simp [bilinear, colorList, color, Fin.sum_univ_four, add_assoc, mode]

/-- The pairs of different colors. -/
def colorPairs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- The modes in the generators `T_{dc}` and `T_{cd}` for the pairs of different colors, written
out. -/
def generatorTable : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([(1, 0), (4, 3), (7, 6), (10, 9)], [(0, 1), (3, 4), (6, 7), (9, 10)]),
    ([(2, 0), (5, 3), (8, 6), (11, 9)], [(0, 2), (3, 5), (6, 8), (9, 11)]),
    ([(0, 1), (3, 4), (6, 7), (9, 10)], [(1, 0), (4, 3), (7, 6), (10, 9)]),
    ([(2, 1), (5, 4), (8, 7), (11, 10)], [(1, 2), (4, 5), (7, 8), (10, 11)]),
    ([(0, 2), (3, 5), (6, 8), (9, 11)], [(2, 0), (5, 3), (8, 6), (11, 9)]),
    ([(1, 2), (4, 5), (7, 8), (10, 11)], [(2, 1), (5, 4), (8, 7), (11, 10)])]

theorem generatorTable_eq : generatorTable =
    colorPairs.map fun p ↦ (colorList p.2 p.1, colorList p.1 p.2) := by decide

/-- The vector `(x - C) v`, where `C = ∑_{c ≠ d} T_{dc} T_{cd}` is the Casimir operator on states
with equally many quarks of each color. -/
def casimirStep (x : ℤ) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.rec (List.rec [] (fun p _ ih ↦ (p.1, Int.mul x p.2) :: ih) v)
    (fun p _ ih ↦ addBilinear p.1 (-1) (addBilinear p.2 1 v []) ih) generatorTable

/-- The image of an occupation number state under `(6 - C) (12 - C) (16 - C)`. On the states
considered this is `1152` times the projector on the color singlets. -/
def singletVector (s : ℕ) : List (ℕ × ℤ) :=
  casimirStep 6 (casimirStep 12 (casimirStep 16 [(s, 1)]))

/-- The operator `x - C`. -/
noncomputable def casimirOp (x : ℤ) : Module.End ℂ Fock :=
  (x : ℂ) • LinearMap.id - (colorPairs.map fun p ↦ color p.2 p.1 * color p.1 p.2).sum

theorem toFock_casimirStep (x : ℤ) (v : List (ℕ × ℤ)) :
    toFock (casimirStep x v) = casimirOp x (toFock v) := by
  have h0 : toFock (List.rec [] (fun p _ ih ↦ (p.1, Int.mul x p.2) :: ih) v) =
      (x : ℂ) • toFock v := by
    induction v with
    | nil => simp [toFock]
    | cons p v ih =>
      change toFock ((p.1, x * p.2) :: List.rec [] (fun p _ ih ↦ (p.1, Int.mul x p.2) :: ih) v) = _
      rw [toFock_cons, ih, toFock_cons, smul_add, Finsupp.smul_single]
      push_cast
      rfl
  have h (l : List (Fin 3 × Fin 3)) (w : List (ℕ × ℤ)) :
      toFock (List.rec w (fun p _ ih ↦ addBilinear p.1 (-1) (addBilinear p.2 1 v []) ih)
        (l.map fun p ↦ (colorList p.2 p.1, colorList p.1 p.2))) =
      toFock w - (l.map fun p ↦ color p.2 p.1 * color p.1 p.2).sum (toFock v) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      change toFock (addBilinear (colorList p.2 p.1) (-1) (addBilinear (colorList p.1 p.2) 1 v [])
        (List.rec w (fun p _ ih ↦ addBilinear p.1 (-1) (addBilinear p.2 1 v []) ih)
          (l.map fun p ↦ (colorList p.2 p.1, colorList p.1 p.2)))) = _
      rw [toFock_addBilinear, ih, toFock_addBilinear, bilinear_colorList,
        bilinear_colorList, List.map_cons, List.sum_cons, LinearMap.add_apply,
        Module.End.mul_apply]
      simp only [toFock, List.map_nil, List.sum_nil, add_zero, Int.cast_one, one_smul, Int.cast_neg,
        neg_smul]
      abel
  rw [casimirStep, generatorTable_eq, h, h0, casimirOp, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply]

theorem casimirOp_apply {k : ℕ} {v : Fock} (hv : v ∈ hadronStates k) (x : ℤ) :
    casimirOp x v = (x : ℂ) • v := by
  have h (c d : Fin 3) (hcd : c ≠ d) : color d c (color c d v) = 0 := by
    rw [hv.2 c d, ite_eq_right hcd, map_zero]
  simp [casimirOp, colorPairs, h]

/-- The number of quarks of the color `c`. -/
def colorCount (s c : ℕ) : ℕ :=
  Nat.add (cond (occ s c) 1 0) (Nat.add (cond (occ s (Nat.add 3 c)) 1 0)
    (Nat.add (cond (occ s (Nat.add 6 c)) 1 0) (cond (occ s (Nat.add 9 c)) 1 0)))

/-- Whether a state below `4096` has `k` quarks of each color. -/
def isNeutral (k s : ℕ) : Bool :=
  cond (Nat.blt s 4096) (cond (Nat.beq (colorCount s 0) k) (cond (Nat.beq (colorCount s 1) k)
    (Nat.beq (colorCount s 2) k) false) false) false

/-- The states with `k` quarks of each color, as a list of occupation numbers. -/
def neutralStates (k : ℕ) : List ℕ := (List.range 4096).filter (isNeutral k)

/-- Whether all coefficients of a vector vanish. -/
def vanishes (v : List (ℕ × ℤ)) : Bool :=
  List.rec true (fun p _ ih ↦ cond (Nat.beq p.2.natAbs 0) ih false) v

/-- The check that the vector `v` is a color singlet with `k` quarks of each color. -/
def isSinglet (k : ℕ) (v : List (ℕ × ℤ)) : Bool :=
  v.all (fun p ↦ isNeutral k p.1) && generatorTable.all fun p ↦ vanishes (addBilinear p.2 1 v [])

end LGT.StrongCoupling
