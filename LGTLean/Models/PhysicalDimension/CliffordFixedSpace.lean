/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.UnitaryGroup
import LGTLean.Net.ReorderingSign

/-!
# Basis states fixed by Clifford operators

This file mentions no gauge theory. On qubits labelled by a finite type `ι`, the basis states
`|x⟩` are labelled by `x : ι → ℤ/2`. A Clifford operator is a unitary that maps Pauli operators
to Pauli operators up to a phase.

**The set of the basis states fixed by a Clifford operator is described by quadratic
polynomials.** If `U` fixes `|x₀⟩` and `|x₀ + wᵢ⟩` for every `i`, then for some `b i j ∈ ℤ/2`
```
U |x₀ + Σ_{i ∈ I} wᵢ⟩ = (-1)^{Σ_{i < j ∈ I} b i j} |x₀ + Σ_{i ∈ I} wᵢ⟩
```
for every set `I` (`LGT.IsClifford.exists_mulVec_basisState_sum`). So if every quadratic polynomial
that vanishes on some fixed configurations vanishes on another one, that one is fixed as well. The
file proves one instance, with sixteen configurations in a space of dimension five, which is used
for the Gauss laws of a gauge theory (`LGT.IsClifford.mulVec_basisState_of_fifteen`).

**Proof.** If `U` fixes `|x₀⟩` and `|x₀ + u⟩`, then `U X^u U† = ± X^u Z^v` with the sign
`(-1)^{v · x₀}`. So if `U |y⟩ = θ |y⟩`, then `U |y + u⟩ = θ (-1)^{v · (y - x₀)} |y + u⟩`. Add the
vectors `wᵢ` one after the other.

## Main definitions

* `LGT.pauliMatrix` — the Pauli operator `X^a Z^v`.
* `LGT.IsClifford` — the Clifford operators.

## Main results

* `LGT.IsClifford.exists_mulVec_basisState_sum`, `LGT.IsClifford.mulVec_basisState_of_fifteen`.
-/

open Finset Matrix

namespace LGT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] lemma zsign_zero : paritySign 0 = 1 := rfl

lemma zsign_add (s t : ZMod 2) : paritySign (s + t) = paritySign s * paritySign t := by
  have h : ∀ s t : ZMod 2, (s + t = 0 ↔ (s = 0 ↔ t = 0)) := by decide
  simp only [paritySign, h]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht]

lemma zsign_eq_one_iff {t : ZMod 2} : paritySign t = 1 ↔ t = 0 := by
  unfold paritySign
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    norm_num

/-- The basis state `|x⟩`. -/
def basisState (x : ι → ZMod 2) : (ι → ZMod 2) → ℂ := Pi.single x 1

/-- **The Pauli operator** `X^a Z^v`: `|y⟩ ↦ (-1)^{v · y} |y + a⟩`. -/
def pauliMatrix (a v : ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  of fun x y ↦ if x = y + a then paritySign (v ⬝ᵥ y) else 0

/-- **The Clifford operators**: the unitaries that map every Pauli operator to a Pauli operator up
to a phase. -/
def IsClifford (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  U ∈ unitaryGroup (ι → ZMod 2) ℂ ∧
    ∀ a v, ∃ (c : ℂ) (a' v' : ι → ZMod 2), U * pauliMatrix a v * star U = c • pauliMatrix a' v'

lemma pauliMatrix_mulVec_basisState (a v y : ι → ZMod 2) :
    pauliMatrix a v *ᵥ basisState y = paritySign (v ⬝ᵥ y) • basisState (y + a) := by
  ext x
  simp [basisState, pauliMatrix, Pi.single_apply]

variable {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}

/-- A shift between two fixed basis states changes an eigenvalue by a character. -/
private lemma IsClifford.exists_shift (hU : IsClifford U) {x u : ι → ZMod 2}
    (hx : U *ᵥ basisState x = basisState x)
    (hxu : U *ᵥ basisState (x + u) = basisState (x + u)) :
    ∃ v : ι → ZMod 2, ∀ (y : ι → ZMod 2) (θ : ℂ), U *ᵥ basisState (x + y) = θ • basisState (x + y) →
      U *ᵥ basisState (x + y + u) = (θ * paritySign (v ⬝ᵥ y)) • basisState (x + y + u) := by
  obtain ⟨hunit, hpauli⟩ := hU
  obtain ⟨c, a, v, hc⟩ := hpauli u 0
  have hcomm : U * pauliMatrix u 0 = c • pauliMatrix a v * U := by
    rw [← hc, mul_assoc, mem_unitaryGroup_iff'.1 hunit, mul_one]
  -- the image of a shifted basis state
  have key (y : ι → ZMod 2) (θ : ℂ) (hy : U *ᵥ basisState y = θ • basisState y) :
      U *ᵥ basisState (y + u) = (θ * (c * paritySign (v ⬝ᵥ y))) • basisState (y + a) := by
    have h := congrArg (fun M ↦ M *ᵥ basisState y) hcomm
    simp only [← mulVec_mulVec, pauliMatrix_mulVec_basisState, zero_dotProduct, zsign_zero,
      one_smul, hy, mulVec_smul, smul_mulVec, smul_smul] at h
    exact h
  have h0 := key x 1 (by rw [hx, one_smul])
  rw [hxu, one_mul] at h0
  have h1 : a = u ∧ c * paritySign (v ⬝ᵥ x) = 1 := by
    have h := congrFun h0 (x + u)
    simp only [basisState, Pi.single_eq_same, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      add_right_inj, mul_ite, mul_one, mul_zero] at h
    split_ifs at h with hau
    · exact ⟨hau.symm, h.symm⟩
    · exact absurd h one_ne_zero
  obtain ⟨rfl, h2⟩ := h1
  refine ⟨v, fun y θ hy ↦ ?_⟩
  rw [key _ θ hy, dotProduct_add, zsign_add, ← mul_assoc c, h2, one_mul]

/-- **A Clifford operator acts on the span of fixed basis states by a quadratic sign.** -/
theorem IsClifford.exists_mulVec_basisState_sum (hU : IsClifford U) {m : ℕ} {x : ι → ZMod 2}
    {w : Fin m → ι → ZMod 2} (hx : U *ᵥ basisState x = basisState x)
    (hw : ∀ i, U *ᵥ basisState (x + w i) = basisState (x + w i)) :
    ∃ b : Fin m → Fin m → ZMod 2, ∀ I : Finset (Fin m),
      U *ᵥ basisState (x + ∑ i ∈ I, w i) =
        paritySign (∑ j ∈ I, ∑ i ∈ I with i < j, b i j) • basisState (x + ∑ i ∈ I, w i) := by
  choose v hv using fun i ↦ hU.exists_shift hx (hw i)
  refine ⟨fun i j ↦ v j ⬝ᵥ w i, fun I ↦ ?_⟩
  induction I using Finset.induction_on_max with
  | empty => simp [hx]
  | insert j I hj ih =>
    have hjI : j ∉ I := fun h ↦ (hj j h).false
    have h := hv j _ _ ih
    rw [add_assoc, add_comm _ (w j), ← sum_insert hjI] at h
    have hsum : ∑ j' ∈ insert j I, ∑ i ∈ insert j I with i < j', v j' ⬝ᵥ w i =
        v j ⬝ᵥ ∑ i ∈ I, w i + ∑ j' ∈ I, ∑ i ∈ I with i < j', v j' ⬝ᵥ w i := by
      rw [sum_insert hjI, filter_insert, ite_eq_right (lt_irrefl j), filter_true_of_mem hj,
        dotProduct_sum]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [filter_insert, ite_eq_right (hj k hk).not_gt]
    rw [h, hsum, ← zsign_add, add_comm]

/-- The subsets of `{0, …, 4}` with at least two elements that label the nine configurations of
`IsClifford.mulVec_basisState_of_fifteen` other than `x` and `x + wᵢ`. -/
def fifteenSets : List (Finset (Fin 5)) :=
  [{2, 4}, {0, 2, 3}, {0, 1, 2, 4}, {1, 2, 3, 4}, {0, 1, 4}, {2, 3}, {1, 2, 4}, {0, 4}, {1, 2, 3}]

/-- **Fifteen fixed basis states that force a sixteenth.** A polynomial of degree at most two over
`ℤ/2` that vanishes at `0`, at the five unit vectors and at the nine sums of unit vectors over
`fifteenSets` vanishes at `e₀ + e₃ + e₄`. So a Clifford operator that fixes the corresponding
basis states fixes `|x + w₀ + w₃ + w₄⟩`. -/
theorem IsClifford.mulVec_basisState_of_fifteen (hU : IsClifford U) {x : ι → ZMod 2}
    {w : Fin 5 → ι → ZMod 2} (hx : U *ᵥ basisState x = basisState x)
    (hw : ∀ i, U *ᵥ basisState (x + w i) = basisState (x + w i))
    (hI : ∀ I ∈ fifteenSets,
      U *ᵥ basisState (x + ∑ i ∈ I, w i) = basisState (x + ∑ i ∈ I, w i)) :
    U *ᵥ basisState (x + ∑ i ∈ {0, 3, 4}, w i) = basisState (x + ∑ i ∈ {0, 3, 4}, w i) := by
  obtain ⟨b, hb⟩ := hU.exists_mulVec_basisState_sum hx hw
  have hzero (I : Finset (Fin 5)) (h : I ∈ fifteenSets) :
      ∑ j ∈ I, ∑ i ∈ I with i < j, b i j = 0 := by
    have h1 := congrFun ((hb I).symm.trans (hI I h)) (x + ∑ i ∈ I, w i)
    simpa [basisState, zsign_eq_one_iff] using h1
  have hquad : ∑ j ∈ ({0, 3, 4} : Finset (Fin 5)), ∑ i ∈ ({0, 3, 4} : Finset (Fin 5)) with i < j,
      b i j = 0 := by
    have e (I : Finset (Fin 5)) : ∑ j ∈ I, ∑ i ∈ I with i < j, b i j =
        ∑ j, ∑ i, if i ∈ I ∧ j ∈ I ∧ i < j then b i j else 0 := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ I), eq_comm, add_eq_left.2]
      · refine sum_congr (by ext; simp) fun j hj ↦ ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [mem_filter, mem_univ, true_and]
        tauto
      · refine sum_eq_zero fun j hj ↦ ?_
        simp [(mem_filter.1 hj).2]
    have h := fun I hI ↦ (e I).symm.trans (hzero I hI)
    simp only [fifteenSets, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h
    rw [e]
    simp [Fin.sum_univ_succ] at h ⊢
    grind
  rw [hb, hquad, zsign_zero, one_smul]

end LGT
