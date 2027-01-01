/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PhysicalDimension.SupportedFunctions
import Mathlib.Data.Matrix.Mul
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.IntervalCases

/-!
# The physical dimension of a truncated `U(1)` chain

The lattice Schwinger model on a periodic chain of `n` cells, each with an electron site and a
positron site, has `2n` links. If the electric field of a link is truncated to `d` values and is
not periodic, the Gauss law at an electron site is `o = i - ν⁻` and that at a positron site is
`o = i + ν⁺`, with the incoming field `i`, the outgoing field `o` and the occupation
`ν^± ∈ {0, 1}`, in the integers. The dimension `D(n)` of the space of states that satisfy all
Gauss laws is `tr Aⁿ` for a transfer matrix `A`.

For `d = 3` this gives `D(n) = tr Bⁿ` with `B = !![1, 1, 0; 1, 2, 1; 0, 1, 2]`, that is
`D = 5, 13, 38, 117, 370, …`, and
```
D(n + 3) = 5 D(n + 2) - 6 D(n + 1) + D(n).
```
**`D(n)` is never a power of `3`, and never a power of `2`**
(`LGT.finrank_truncatedU1Physical_ne_three_pow`, `LGT.finrank_truncatedU1Physical_ne_two_pow`).
So the physical space is not the code space of a stabilizer code on qutrits, nor on qubits, since
the dimension of the code space is a power of `3` or of `2`; that fact is not formalized here.

**Proof.** `D` has period `28` modulo `16` and never vanishes there. Modulo `819 = 9 · 7 · 13` it
has period `78`; if `9 ∣ D(n)`, then `D(n)` modulo `91` is not one of the six residues of the
powers of `3`. Finally `D(n) ≥ 5`.

Source: arXiv:2602.22121, Section `sec: dim of schwinger` and Appendix
`app: higher dimensional counting`. The source proves the case `d = 2`, where `D(n)` is a Lucas
number. For `d = 3` it states: "the extension of `U(1)^-_d` for symmetric gauge fields in `d = 3`
is expected to continue to be dimensionally incompatible with stabilizer codes", from a numerical
check up to `n = 10000`. Its stronger conjecture, that the numbers `D(n)` (OEIS A198636) contain no
perfect power, is not proved here.

**The case of a general `d`.** The source also conjectures "that the qudit physical subspace
dimension is also not a perfect power". This fails for `d = 5` and two cells, that is four sites
and four links, where the dimension is `25 = 5²` (`LGT.finrank_truncatedU1Physical_five`). So for
this chain the dimension alone does not exclude a stabilizer code on five-level systems; whether
the physical space is the code space of one is a different question.

## Main definitions

* `LGT.truncatedU1Physical` — the states that satisfy every Gauss law.

## Main results

* `LGT.sum_prod_cyclic_eq_trace_pow` — a sum over closed paths as the trace of a power.
* `LGT.finrank_truncatedU1Physical_three` — the dimension for `d = 3`.
* `LGT.finrank_truncatedU1Physical_ne_three_pow`, `LGT.finrank_truncatedU1Physical_ne_two_pow`.
* `LGT.finrank_truncatedU1Physical_five` — the dimension `5²` for `d = 5` and two cells.
-/

open Finset Matrix

namespace LGT

/-! ### Closed paths -/

section Cyclic

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

private lemma pow_succ_apply_eq_sum (M : Matrix α α R) (n : ℕ) (x y : α) :
    (M ^ (n + 1)) x y = ∑ a : Fin n → α,
      ∏ i : Fin (n + 1), M ((Fin.cons x a : Fin (n + 1) → α) i)
        ((Fin.snoc a y : Fin (n + 1) → α) i) := by
  induction n generalizing x with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    symm
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv, ← Fin.cons_snoc_eq_snoc_cons]

/-- **A sum over closed paths** of `n + 1` steps is the trace of the power of the transfer
matrix. -/
theorem sum_prod_cyclic_eq_trace_pow (M : Matrix α α R) (n : ℕ) :
    ∑ a : Fin (n + 1) → α, ∏ i, M (a i) (a (i + 1)) = (M ^ (n + 1)).trace := by
  rw [trace, ← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, pow_succ_apply_eq_sum]
  refine sum_congr rfl fun a _ ↦ prod_congr rfl fun i _ ↦ ?_
  congr 1
  induction i using Fin.lastCases with
  | last => simp [Fin.consEquiv]
  | cast i => simp [Fin.consEquiv]

end Cyclic

/-! ### The model -/

/-- A configuration of a chain of `n + 1` cells: for every cell the field that enters its electron
site, and the field between its two sites with the occupations of the electron and the positron
site. -/
abbrev TruncatedU1Config (d n : ℕ) : Type :=
  (Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d × Fin 2 × Fin 2)

variable {d n : ℕ}

/-- The Gauss law at the electron site of the cell `i`: the outgoing field minus the incoming one
minus the charge `-ν⁻`. Source: arXiv:2602.22121, Section `sec: dim of schwinger`. -/
def electronGauss (x : TruncatedU1Config d n) (i : Fin (n + 1)) : ℤ :=
  ((x.2 i).1 : ℤ) - (x.1 i : ℤ) + ((x.2 i).2.1 : ℤ)

/-- The Gauss law at the positron site of the cell `i`: the outgoing field, which enters the next
cell, minus the incoming one minus the charge `ν⁺`.
Source: arXiv:2602.22121, Section `sec: dim of schwinger`. -/
def positronGauss (x : TruncatedU1Config d n) (i : Fin (n + 1)) : ℤ :=
  (x.1 (i + 1) : ℤ) - ((x.2 i).1 : ℤ) - ((x.2 i).2.2 : ℤ)

variable (d n) in
/-- **The physical space** of the truncated `U(1)` chain with a non-periodic electric field: the
states that every Gauss law operator annihilates.
Source: arXiv:2602.22121, Section `sec: dim of schwinger`. -/
def truncatedU1Physical : Submodule ℂ (TruncatedU1Config d n → ℂ) where
  carrier := {ψ | ∀ i x, (electronGauss x i : ℂ) * ψ x = 0 ∧ (positronGauss x i : ℂ) * ψ x = 0}
  add_mem' h h' i x := by simp [mul_add, h i x, h' i x]
  zero_mem' i x := by simp
  smul_mem' c ψ h i x := by simp [mul_left_comm _ c, h i x]

private def IsPhysical (x : TruncatedU1Config d n) : Prop :=
  ∀ i, electronGauss x i = 0 ∧ positronGauss x i = 0

private lemma mem_truncatedU1Physical (ψ : TruncatedU1Config d n → ℂ) :
    ψ ∈ truncatedU1Physical d n ↔ ∀ x, ¬ IsPhysical x → ψ x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    by_contra h0
    refine hi ⟨?_, ?_⟩
    · simpa [h0] using (h i x).1
    · simpa [h0] using (h i x).2
  · intro h i x
    by_cases hx : IsPhysical x
    · simp [(hx i).1, (hx i).2]
    · simp [h x hx]

/-- The number of ways through one cell. -/
private def cellMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℕ :=
  of fun a a' ↦ ∑ l : Fin d × Fin 2 × Fin 2,
    if (l.1 : ℤ) - (a : ℤ) + (l.2.1 : ℤ) = 0 ∧ (a' : ℤ) - (l.1 : ℤ) - (l.2.2 : ℤ) = 0 then 1
    else 0

private lemma finrank_truncatedU1Physical_eq_trace (d n : ℕ) :
    Module.finrank ℂ (truncatedU1Physical d n) = (cellMatrix d ^ (n + 1)).trace := by
  classical
  rw [finrank_eq_card_of_mem_iff mem_truncatedU1Physical, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_filter, ← sum_prod_cyclic_eq_trace_pow, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [cellMatrix, of_apply]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [prod_ite_zero, prod_const_one]
  have h : IsPhysical (a, l) ↔ ∀ i ∈ univ, ((l i).1 : ℤ) - (a i : ℤ) + ((l i).2.1 : ℤ) = 0 ∧
      (a (i + 1) : ℤ) - ((l i).1 : ℤ) - ((l i).2.2 : ℤ) = 0 := by
    simp [IsPhysical, electronGauss, positronGauss]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rfl

/-- **For a five-level electric field and two cells the dimension of the physical space is `5²`**,
a perfect power. This is a counterexample to the conjecture for a general `d` in
arXiv:2602.22121, Appendix `app: higher dimensional counting`. -/
theorem finrank_truncatedU1Physical_five :
    Module.finrank ℂ (truncatedU1Physical 5 1) = 5 ^ 2 := by
  rw [finrank_truncatedU1Physical_eq_trace]
  decide

/-- The dimensions `D(n)` for `d = 3`, with `D(0) = 3`. -/
private def dim3 (n : ℕ) : ℕ :=
  ((!![1, 1, 0; 1, 2, 1; 0, 1, 2] : Matrix (Fin 3) (Fin 3) ℕ) ^ n).trace

/-- **The dimension of the physical space** for `d = 3`. -/
theorem finrank_truncatedU1Physical_three (n : ℕ) :
    Module.finrank ℂ (truncatedU1Physical 3 n) =
      ((!![1, 1, 0; 1, 2, 1; 0, 1, 2] : Matrix (Fin 3) (Fin 3) ℕ) ^ (n + 1)).trace := by
  have h : cellMatrix 3 = !![1, 1, 0; 1, 2, 1; 0, 1, 2] := by decide
  rw [finrank_truncatedU1Physical_eq_trace, h]

private lemma dim3_rec (n : ℕ) : dim3 (n + 3) + 6 * dim3 (n + 1) = 5 * dim3 (n + 2) + dim3 n := by
  have h : (!![1, 1, 0; 1, 2, 1; 0, 1, 2] : Matrix (Fin 3) (Fin 3) ℕ) ^ 3 +
      6 • !![1, 1, 0; 1, 2, 1; 0, 1, 2] = 5 • !![1, 1, 0; 1, 2, 1; 0, 1, 2] ^ 2 + 1 := by decide
  have h' := congrArg (fun M ↦ (!![1, 1, 0; 1, 2, 1; 0, 1, 2] ^ n * M).trace) h
  simpa only [dim3, mul_add, mul_smul_comm, trace_add, trace_smul, ← pow_add, ← pow_succ, mul_one,
    smul_eq_mul] using h'

private lemma dim3_zero : dim3 0 = 3 := by decide
private lemma dim3_one : dim3 1 = 5 := by decide
private lemma dim3_two : dim3 2 = 13 := by decide

private lemma dim3_growth (n : ℕ) : 13 ≤ dim3 (n + 2) ∧ 2 * dim3 (n + 2) ≤ dim3 (n + 3) := by
  induction n with
  | zero =>
    have h := dim3_rec 0
    simp only [zero_add] at h ⊢
    rw [dim3_zero, dim3_one, dim3_two] at h
    rw [dim3_two]
    omega
  | succ n ih =>
    have h := dim3_rec (n + 1)
    simp only [add_assoc, Nat.reduceAdd] at h ih ⊢
    omega

/-- One step of the recursion modulo `q`, with `c ≡ -6`. -/
private def step (q c : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.2.1, s.2.2, (s.1 + c * s.2.1 + 5 * s.2.2) % q)

private lemma dim3_mod_sixteen (n : ℕ) :
    (step 16 10)^[n] (3, 5, 13) = (dim3 n % 16, dim3 (n + 1) % 16, dim3 (n + 2) % 16) := by
  induction n with
  | zero => simp [dim3_zero, dim3_one, dim3_two]
  | succ n ih =>
    have h := dim3_rec n
    rw [Function.iterate_succ_apply', ih, step]
    simp only [add_assoc, Nat.reduceAdd, Prod.mk.injEq, true_and]
    omega

private lemma dim3_mod_819 (n : ℕ) :
    (step 819 813)^[n] (3, 5, 13) = (dim3 n % 819, dim3 (n + 1) % 819, dim3 (n + 2) % 819) := by
  induction n with
  | zero => simp [dim3_zero, dim3_one, dim3_two]
  | succ n ih =>
    have h := dim3_rec n
    rw [Function.iterate_succ_apply', ih, step]
    simp only [add_assoc, Nat.reduceAdd, Prod.mk.injEq, true_and]
    omega

private lemma dim3_mod_sixteen_ne_zero (n : ℕ) : dim3 n % 16 ≠ 0 := by
  have hper : Function.IsPeriodicPt (step 16 10) 28 (3, 5, 13) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; decide
  have hall : ∀ r < 28, ((step 16 10)^[r] (3, 5, 13)).1 ≠ 0 := by decide
  have h := hall (n % 28) (Nat.mod_lt _ (by norm_num))
  rwa [hper.iterate_mod_apply, dim3_mod_sixteen] at h

private lemma dim3_mod_ninetyOne (n : ℕ) (h9 : dim3 n % 9 = 0) :
    dim3 n % 91 ∉ ({1, 3, 9, 27, 81, 61} : Finset ℕ) := by
  have hper : Function.IsPeriodicPt (step 819 813) 78 (3, 5, 13) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; decide
  have hall : ∀ r < 78, ((step 819 813)^[r] (3, 5, 13)).1 % 9 = 0 →
      ((step 819 813)^[r] (3, 5, 13)).1 % 91 ∉ ({1, 3, 9, 27, 81, 61} : Finset ℕ) := by decide
  have h := hall (n % 78) (Nat.mod_lt _ (by norm_num))
  rw [hper.iterate_mod_apply, dim3_mod_819] at h
  have h1 : dim3 n % 819 % 9 = dim3 n % 9 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h2 : dim3 n % 819 % 91 = dim3 n % 91 := Nat.mod_mod_of_dvd _ (by norm_num)
  rw [h1, h2] at h
  exact h h9

private lemma five_le_dim3 (n : ℕ) : 5 ≤ dim3 (n + 1) := by
  rcases n with _ | n
  · rw [dim3_one]
  · exact le_trans (by norm_num) (dim3_growth n).1

private lemma three_pow_mod_ninetyOne (k : ℕ) :
    3 ^ k % 91 ∈ ({1, 3, 9, 27, 81, 61} : Finset ℕ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    revert ih
    generalize 3 ^ k % 91 = a
    simp only [mem_insert, mem_singleton]
    rintro (h | h | h | h | h | h) <;> simp [h]

/-- **The dimension of the physical space is not a power of three** for a three-level electric
field on a periodic chain of `n + 1` cells.
Source: expected in arXiv:2602.22121, Appendix `app: higher dimensional counting`. -/
theorem finrank_truncatedU1Physical_ne_three_pow (n k : ℕ) :
    Module.finrank ℂ (truncatedU1Physical 3 n) ≠ 3 ^ k := by
  rw [finrank_truncatedU1Physical_three]
  change dim3 (n + 1) ≠ 3 ^ k
  intro h
  have h5 := five_le_dim3 n
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := by
    refine ⟨k - 2, ?_⟩
    rcases k with _ | _ | k
    · simp [h] at h5
    · simp [h] at h5
    · rfl
  refine dim3_mod_ninetyOne (n + 1) ?_ (h ▸ three_pow_mod_ninetyOne _)
  rw [h, pow_add]
  exact Nat.mul_mod_left _ _

/-- **The dimension of the physical space is not a power of two** for a three-level electric
field on a periodic chain of `n + 1` cells. Source: arXiv:2602.22121, Section
`sec: dim of schwinger`, where similar results are conjectured for `d > 2`. -/
theorem finrank_truncatedU1Physical_ne_two_pow (n k : ℕ) :
    Module.finrank ℂ (truncatedU1Physical 3 n) ≠ 2 ^ k := by
  rw [finrank_truncatedU1Physical_three]
  change dim3 (n + 1) ≠ 2 ^ k
  intro h
  rcases lt_or_ge k 4 with hk | hk
  · rcases n with _ | n
    · rw [zero_add, dim3_one] at h
      interval_cases k <;> simp at h
    · have h13 : 13 ≤ dim3 (n + 1 + 1) := (dim3_growth n).1
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos (by omega)
      omega
  · refine dim3_mod_sixteen_ne_zero (n + 1) ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [h, pow_add]
    exact Nat.mul_mod_right _ _

end LGT
