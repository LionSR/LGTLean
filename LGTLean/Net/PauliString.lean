/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PauliVector
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Pauli strings

`ManyBody.pauliString v` is the tensor product of the Pauli matrices given by the vector `v` of
`ManyBody.PauliVector`, as a matrix indexed by the bit strings.

* The product of two strings is a string up to a phase (`ManyBody.pauliString_mul`), and the
  phases of the two orders differ by the sign given by the symplectic form
  (`ManyBody.phase_comm`).
* Time reversal multiplies a string by `-1` to its weight (`ManyBody.reversal_pauliString`).
* Every matrix is a combination of Pauli strings (`ManyBody.eq_sum_pauliString`).

The file mentions no gauge theory and is to be moved to QICLean.
-/

open Matrix ManyBody.PauliVector

noncomputable section

namespace ManyBody

/-! ### One qubit -/

/-- The entries of the Pauli matrices as Gaussian integers: `1`, `X`, `Z` and `Y` for `(0,0)`,
`(1,0)`, `(0,1)` and `(1,1)`. -/
def pauliInt (p : ZMod 2 × ZMod 2) (s t : ZMod 2) : GaussianInt :=
  if s = t + p.1 then
    (if p.2 = 1 ∧ t = 1 then -1 else 1) * (if p = pY then ⟨0, 1⟩ else 1) else 0

/-- The phase of the product of two Pauli matrices. -/
def phaseInt (p q : ZMod 2 × ZMod 2) : GaussianInt :=
  ∑ u, pauliInt p (p.1 + q.1) u * pauliInt q u 0 * star (pauliInt (p + q) (p.1 + q.1) 0)

/-- The sign `(-1)^a`. -/
def signInt (a : ZMod 2) : GaussianInt := if a = 1 then -1 else 1

theorem pauliInt_mul : ∀ p q s t, ∑ u, pauliInt p s u * pauliInt q u t =
    phaseInt p q * pauliInt (p + q) s t := by decide

theorem phaseInt_comm : ∀ p q, phaseInt q p = signInt (form₁ p q) * phaseInt p q := by decide

theorem phaseInt_sq : ∀ p q, phaseInt p q * phaseInt p q = signInt (form₁ p q) := by decide

theorem star_pauliInt : ∀ p s t, star (pauliInt p s t) = pauliInt p t s := by decide

/-- Time reversal changes the sign of `X`, `Y` and `Z`. -/
theorem pauliInt_reversal : ∀ p s t, ∑ u, pauliInt pY s u * star (pauliInt p u t) =
    signInt (weight₁ p) * ∑ u, pauliInt p s u * pauliInt pY u t := by decide

theorem pauliInt_complete : ∀ s t s' t', ∑ p, pauliInt p s t * star (pauliInt p s' t') =
    if s = s' ∧ t = t' then 2 else 0 := by decide

theorem pauliInt_trace : ∀ p, ∑ s, pauliInt p s s = if p = 0 then 2 else 0 := by decide

/-- The Pauli matrices. -/
def pauliMatrix (p : ZMod 2 × ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ := fun s t ↦
  GaussianInt.toComplex (pauliInt p s t)

/-! ### Strings -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The Pauli string** of a vector: the tensor product of its Pauli matrices. -/
def pauliString (v : PauliVector J) : Matrix (J → ZMod 2) (J → ZMod 2) ℂ := fun s t ↦
  ∏ j, pauliMatrix (v j) (s j) (t j)

/-- The sign `(-1)^a` as a complex number. -/
def sign (a : ZMod 2) : ℂ := if a = 1 then -1 else 1

theorem toComplex_signInt (a : ZMod 2) : GaussianInt.toComplex (signInt a) = sign a := by
  rw [signInt, sign]
  split_ifs <;> simp

theorem sign_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  classical
  have h : ∀ a b : ZMod 2, sign (a + b) = sign a * sign b := by
    intro a b
    rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases
      Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl <;>
      simp [sign, show (1 : ZMod 2) + 1 = 0 from rfl]
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h, ih]

/-- The phase of the product of two strings. -/
def phase (v w : PauliVector J) : ℂ := ∏ j, GaussianInt.toComplex (phaseInt (v j) (w j))

theorem pauliString_mul (v w : PauliVector J) :
    pauliString v * pauliString w = phase v w • pauliString (v + w) := by
  ext s t
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauliString, phase, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j u ↦ pauliMatrix (v j) (s j) u * pauliMatrix (w j) u (t j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := congrArg GaussianInt.toComplex (pauliInt_mul (v j) (w j) (s j) (t j))
  rw [map_sum, map_mul] at h
  simp only [map_mul] at h
  exact h

omit [DecidableEq J] in
theorem phase_comm (v w : PauliVector J) :
    phase w v = sign ((form J).B v w) * phase v w := by
  rw [phase, phase, B_apply, sign_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [phaseInt_comm, map_mul, toComplex_signInt]

omit [DecidableEq J] in
theorem phase_sq (v w : PauliVector J) : phase v w * phase v w = sign ((form J).B v w) := by
  rw [phase, B_apply, sign_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← map_mul, phaseInt_sq, toComplex_signInt]

omit [DecidableEq J] in
theorem conjTranspose_pauliString (v : PauliVector J) : (pauliString v)ᴴ = pauliString v := by
  ext s t
  rw [conjTranspose_apply, pauliString, pauliString, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := congrArg GaussianInt.toComplex (star_pauliInt (v j) (t j) (s j))
  rw [GaussianInt.toComplex_star] at h
  exact h

/-- The product of `Y` on all qubits: time reversal is `ψ ↦ Y⊗⋯⊗Y ψ̄`. -/
def reversal (J : Type*) [Fintype J] : Matrix (J → ZMod 2) (J → ZMod 2) ℂ :=
  pauliString fun _ ↦ pY

/-- Time reversal multiplies a string by `(-1)` to its weight. -/
theorem reversal_pauliString (v : PauliVector J) :
    reversal J * (pauliString v).map star =
      sign ((form J).Q v) • (pauliString v * reversal J) := by
  ext s t
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Q_apply, sign_sum]
  simp only [reversal, pauliString, Matrix.map_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j u ↦ pauliMatrix pY (s j) u * star (pauliMatrix (v j) u (t j)),
    ← Fintype.prod_sum fun j u ↦ pauliMatrix (v j) (s j) u * pauliMatrix pY u (t j),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := congrArg GaussianInt.toComplex (pauliInt_reversal (v j) (s j) (t j))
  rw [map_mul, map_sum, map_sum, toComplex_signInt] at h
  simp only [map_mul, GaussianInt.toComplex_star] at h
  exact h

theorem trace_pauliString (v : PauliVector J) :
    (pauliString v).trace = if v = 0 then (2 : ℂ) ^ Fintype.card J else 0 := by
  have h : (pauliString v).trace = ∏ j, if v j = 0 then (2 : ℂ) else 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, pauliString]
    rw [← Fintype.prod_sum fun j u ↦ pauliMatrix (v j) u u]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h := congrArg GaussianInt.toComplex (pauliInt_trace (v j))
    rw [map_sum] at h
    refine h.trans ?_
    split_ifs
    · exact map_ofNat _ 2
    · exact map_zero _
  rw [h]
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- **Every matrix is a combination of Pauli strings.** -/
theorem eq_sum_pauliString (A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) :
    A = ((2 : ℂ) ^ Fintype.card J)⁻¹ • ∑ v, (pauliString v * A).trace • pauliString v := by
  have h2 : ((2 : ℂ) ^ Fintype.card J) ≠ 0 := pow_ne_zero _ two_ne_zero
  have key : ∀ s t s' t' : J → ZMod 2,
      ∑ v : PauliVector J, pauliString v s t * star (pauliString v s' t') =
        if s = s' ∧ t = t' then (2 : ℂ) ^ Fintype.card J else 0 := by
    intro s t s' t'
    simp only [pauliString, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun j p ↦ pauliMatrix p (s j) (t j) * star (pauliMatrix p (s' j) (t' j))]
    have h : ∀ j, ∑ p, pauliMatrix p (s j) (t j) * star (pauliMatrix p (s' j) (t' j)) =
        if s j = s' j ∧ t j = t' j then (2 : ℂ) else 0 := by
      intro j
      have h := congrArg GaussianInt.toComplex (pauliInt_complete (s j) (t j) (s' j) (t' j))
      rw [map_sum] at h
      simp only [map_mul, GaussianInt.toComplex_star] at h
      refine h.trans ?_
      split_ifs
      · exact map_ofNat _ 2
      · exact map_zero _
    simp only [h]
    split_ifs with hst
    · obtain ⟨rfl, rfl⟩ := hst
      simp
    · rw [not_and_or] at hst
      rcases hst with hs | ht
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hs
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun h ↦ hj h.1)
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 ht
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun h ↦ hj h.2)
  ext s t
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ h2]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have h3 : ∀ a : J → ZMod 2, (∑ v : PauliVector J, ∑ b, pauliString v a b * A b a *
      pauliString v s t) = ∑ b, A b a * if s = b ∧ t = a then (2 : ℂ) ^ Fintype.card J else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← key s t b a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h4 := congrFun (congrFun (conjTranspose_pauliString v) a) b
    rw [conjTranspose_apply] at h4
    rw [h4]
    ring
  simp only [h3]
  rw [Finset.sum_eq_single t (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha])
    (by simp), Finset.sum_eq_single s (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp [mul_comm]

end ManyBody
