/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import LGTLean.Net.HoppingGraph

/-!
# Commutators of hopping operators with signs

Let `V` be a finite set of sites; a subset `S ⊆ V` is the set of occupied sites. For distinct sites
`i, j` and a function `m : V → Bool` the real matrix `dressed i j m` on the subsets moves a particle
between `i` and `j`, antisymmetrically, with the sign `∏ (-1)^{m x}` over the occupied sites `x`
other than `i` and `j`. In terms of Pauli matrices it is `σ⁺_i σ⁻_j - σ⁻_i σ⁺_j` times the product
of the `Z_x` with `m x = true`, and for `m = false` it is `ManyBody.Hopping.pairRot i j`.

For three distinct sites the commutator of two such operators with a common site is again one:

`[dressed i j m, dressed j k n] = dressed i k (join i j k m n)`,

where the new function is `m x ⊕ n x` at the other sites and `¬(m k ⊕ n i)` at the intermediate site
`j`. The edge convention is that of arXiv:2610.07173v1 (supplement, single excitations), and the
calculation at the intermediate site generalizes that of arXiv:2605.00979v2 (lie_qc.tex,
lines 221–235) to two operators with signs.

## Main definitions

* `ManyBody.Hopping.phase`: the sign `∏_{x ∈ S} (-1)^{m x}`.
* `ManyBody.Hopping.dressed`: the hopping operator with signs.
* `ManyBody.Hopping.join`: the function of the commutator.

## Main results

* `ManyBody.Hopping.dressed_chain`: the commutator.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

open LGT (oddSign oddSign_xor oddSign_false oddSign_not)

variable {V : Type*}

/-- The sign `∏_{x ∈ S} (-1)^{m x}` of the set `S` of occupied sites. -/
def phase (m : V → Bool) (S : Finset V) : ℝ := ∏ x ∈ S, oddSign (m x)

theorem phase_sq (m : V → Bool) (S : Finset V) : phase m S * phase m S = 1 := by
  simp [phase, ← Finset.prod_mul_distrib, ← oddSign_xor]

/-- The sign is multiplicative: that of `m ⊕ n` is the product of the signs of `m` and `n`. -/
theorem phase_xor (m n : V → Bool) (S : Finset V) :
    phase (fun x ↦ m x ^^ n x) S = phase m S * phase n S := by
  simp [phase, oddSign_xor, Finset.prod_mul_distrib]

variable [DecidableEq V]

theorem phase_insert (m : V → Bool) {i : V} {S : Finset V} (hi : i ∉ S) :
    phase m (insert i S) = oddSign (m i) * phase m S := Finset.prod_insert hi

/-- The matrix on the subsets of `V` whose entry `(S, T)` is nonzero only if `i ∈ S`, `j ∉ S` and
`T` is `S` with `i` replaced by `j`, and then equals the sign of `m` on `S \ {i}`. -/
def move (i j : V) (m : V → Bool) : Matrix (Finset V) (Finset V) ℝ :=
  fun S T ↦ if i ∈ S ∧ j ∉ S ∧ T = insert j (S.erase i) then phase m (S.erase i) else 0

/-- The antisymmetric hopping operator `move i j m - move j i m` between `i` and `j`, with the sign
of `m` on the other occupied sites. -/
def dressed (i j : V) (m : V → Bool) := move i j m - move j i m

theorem dressed_swap (i j : V) (m : V → Bool) : dressed j i m = -dressed i j m :=
  (neg_sub _ _).symm

variable [Fintype V]

/-- Without signs the operator is the rotation `σ⁺_i σ⁻_j - σ⁻_i σ⁺_j` on the pair of sites. -/
theorem dressed_zero {i j : V} (h : i ≠ j) :
    dressed i j (fun _ ↦ false) = pairRot i j := by
  ext S T
  simp only [dressed, Matrix.sub_apply, move, phase, oddSign_false, Finset.prod_const_one,
    pairRot_apply h]
  congr 1 <;> refine if_congr ?_ rfl rfl <;> constructor
  · rintro ⟨_, _, rfl⟩
    grind
  · rintro ⟨_, _, _, _, he⟩
    refine ⟨by assumption, by assumption, ?_⟩
    ext x
    have := Finset.ext_iff.mp he x
    grind
  · rintro ⟨_, _, rfl⟩
    grind
  · rintro ⟨_, _, _, _, he⟩
    refine ⟨by assumption, by assumption, ?_⟩
    ext x
    have := Finset.ext_iff.mp he x
    grind

/-- The function of the sign in `[dressed i j m, dressed j k n]`: `¬(m k ⊕ n i)` at `j`, `false` at
`i` and `k`, and `m x ⊕ n x` at every other site `x`. -/
def join (i j k : V) (m n : V → Bool) (x : V) : Bool :=
  if x = j then !(m k ^^ n i) else if x = i ∨ x = k then false else m x ^^ n x

variable {i j k : V} {m n : V → Bool}

private theorem move_mul (A : Matrix (Finset V) (Finset V) ℝ) (i j : V) (m : V → Bool)
    (S T : Finset V) :
    (move i j m * A) S T = if i ∈ S ∧ j ∉ S then
      phase m (S.erase i) * A (insert j (S.erase i)) T else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert j (S.erase i))]
  · simp [move, ite_mul]
  · intro U _ h
    simp [move, h]
  · simp

private theorem mul_left_zero (h : i ≠ j) (k : V) (m n : V → Bool) :
    move i j m * move i k n = 0 := by
  ext S T
  simp [move_mul, move, h]

private theorem mul_right_zero (i j k : V) (m n : V → Bool) :
    move i j m * move k j n = 0 := by
  ext S T
  simp [move_mul, move]

omit [Fintype V] in
private theorem phase_join {S : Finset V} (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S)
    (m n : V → Bool) : phase (join i j k m n) S = phase m S * phase n S := by
  rw [← phase_xor]
  exact Finset.prod_congr rfl fun x hx ↦ by
    simp [join, show x ≠ i by grind, show x ≠ j by grind, show x ≠ k by grind]

private theorem move_chain (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (m n : V → Bool) : ⁅move i j m, move j k n⁆ = move i k (join i j k m n) := by
  ext S T
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, move_mul, move_mul]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
    simp only [move, Finset.mem_insert, Finset.mem_erase, ne_eq, hi, hj, hk, hij, hjk, hik,
      hij.symm, hjk.symm, hik.symm, not_true_eq_false, not_false_eq_true, and_false, and_self,
      false_and, and_true, true_and, or_true, or_self, or_false, ↓reduceIte, mul_ite, mul_zero,
      zero_sub, sub_zero, sub_self, Finset.erase_insert_eq_erase, Finset.erase_eq_of_notMem,
      Finset.insert_eq_of_mem]
  · let U := (S.erase i).erase j
    have hu : i ∉ U := by simp [U]
    have hv : j ∉ U := by simp [U]
    have hw : k ∉ U := by simp [U, hk]
    have e : S.erase i = insert j U := by unfold U; grind
    have f : S.erase j = insert i U := by unfold U; grind
    have g : (insert k (S.erase j)).erase i = insert k U := by unfold U; grind
    rw [g, f, e, phase_insert _ hw, phase_insert _ hu, phase_insert _ hv, phase_join hu hv hw]
    rw [Finset.insert_comm j k]
    simp only [join, ↓reduceIte, oddSign_not, oddSign_xor]
    split <;> ring
  · rw [phase_join (i := i) (j := j) (k := k) (S := S.erase i) (by simp) (by grind) (by grind)]

/-- For distinct sites `i`, `j`, `k`,
`[dressed i j m, dressed j k n] = dressed i k (join i j k m n)`. -/
theorem dressed_chain (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (m n : V → Bool) :
    ⁅dressed i j m, dressed j k n⁆ = dressed i k (join i j k m n) := by
  have eq : join k j i n m = join i j k m n := by
    funext x
    simp [join, Bool.xor_comm, or_comm]
  unfold dressed
  rw [sub_lie, lie_sub, lie_sub, move_chain hij hjk hik, ← lie_skew (move j i m) (move k j n),
    move_chain hjk.symm hij.symm hik.symm, eq]
  simp only [LieRing.of_associative_ring_bracket, mul_left_zero hij.symm,
    mul_left_zero hjk, mul_right_zero, sub_zero, zero_sub, neg_neg]

end ManyBody.Hopping
