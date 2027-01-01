/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFock
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import QICLean.Algebra.SpinCover.Basic

/-!
# Two static `SU(2)` charges on the Dirac sea

Sala, Shi, Kühn, Bañuls, Demler and Cirac decouple two static charges of spin `1/2` from the
fermions of an `SU(2)` lattice gauge theory by the unitaries
`V₁ = (1 - i σ₁^y σ₂^z P_z)/√2` and `V₂ = (1 - i σ₂^y P_x)/√2`, where `P_a` rotates the colour of
every fermion by `-σ^a = exp(i (π/2) (σ^a + 1))`. The variational states are
`V₁† V₂† |s₁⟩_x |s₂⟩_z ⊗ Ω` with signs `s₁, s₂` and a state `Ω` of the fermions.

This file computes the state for the Dirac sea `Ω`, in which every site of a list is occupied by
both colours. It is an eigenvector of `P_x` and `P_z` with the eigenvalue `p = (-1)^k`, `k` the
number of occupied sites.

**Corrected (false-source, singlet of the static charges):** the source states that the state with
`s₁ = s₂ = -1` is the singlet of the static charges whenever the Dirac sea has the same eigenvalue,
`+1` or `-1`, for every `P_a`. This holds for `p = 1`. For `p = -1`, that is for an odd
number of occupied sites, the state is a vector of the triplet,
and the singlet is the state with `s₁ = 1`, `s₂ = -1`; in general the singlet has `s₁ = -p`. See
`docs/paper-gaps/sskbdc18_static_charge_singlet.tex`.

Source: arXiv:1805.05190v2, Section "Decoupling the static charges", the state `ansatz` and the
sentence after it, and the appendix after `CA`,
whose simplified form of the state is that of `p = 1`.
The transformation `Θ` that removes the gauge field is not part of this file.

## Main definitions

* `LGT.StaticCharges.ansatz` — the state `V₁† V₂† |s₁⟩_x |s₂⟩_z ⊗ Ω`.
* `LGT.StaticCharges.diracSea` — the sites of a list occupied by both colours.

## Main results

* `LGT.StaticCharges.ansatz_eq_singlet` — the state is the singlet for `s₁ = -p`, `s₂ = -1`.
* `LGT.StaticCharges.colourRotation_diracSea` — the eigenvalue `(-1)^k` of the Dirac sea.
* `LGT.StaticCharges.ansatz_diracSea_of_even` — the statement of the source, for an even number of
  occupied sites.
* `LGT.StaticCharges.ansatz_diracSea_of_odd`, `LGT.StaticCharges.ansatz_diracSea_ne_singlet` — for
  an odd number of occupied sites the state with `s₁ = s₂ = -1` is a vector of the triplet, and
  not the singlet.
-/

open Matrix Complex

noncomputable section

namespace LGT

namespace StaticCharges

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The operator `A ⊗ B ⊗ P` on the states of two static charges and the fermions, a state being
the family of its components in the basis of the charges. -/
def op (A B : Matrix (Fin 2) (Fin 2) ℂ) (P : Module.End ℂ F) (ψ : Fin 2 → Fin 2 → F) :
    Fin 2 → Fin 2 → F :=
  fun a b ↦ ∑ a', ∑ b', (A a a' * B b b') • P (ψ a' b')

/-- The state `|s₁⟩_x |s₂⟩_z ⊗ Ω`, up to the normalization `1/√2`: the eigenvector
`(1, s₁)` of `σ^x` and the eigenvector `((1 + s₂)/2, (1 - s₂)/2)` of `σ^z`. -/
def seed (s₁ s₂ : ℂ) (Ω : F) : Fin 2 → Fin 2 → F :=
  fun a b ↦ (![1, s₁] a * ![(1 + s₂) / 2, (1 - s₂) / 2] b) • Ω

/-- `√2 V₂† = 1 + i σ₂^y P_x`. -/
def dressTwo (Px : Module.End ℂ F) (ψ : Fin 2 → Fin 2 → F) : Fin 2 → Fin 2 → F :=
  ψ + I • op 1 (SpinCover.pauli 1) Px ψ

/-- `√2 V₁† = 1 + i σ₁^y σ₂^z P_z`. -/
def dressOne (Pz : Module.End ℂ F) (ψ : Fin 2 → Fin 2 → F) : Fin 2 → Fin 2 → F :=
  ψ + I • op (SpinCover.pauli 1) (SpinCover.pauli 2) Pz ψ

/-- The state `V₁† V₂† |s₁⟩_x |s₂⟩_z ⊗ Ω` of arXiv:1805.05190v2, `ansatz`, with its normalization
`1/(2√2)`. -/
def ansatz (Px Pz : Module.End ℂ F) (s₁ s₂ : ℂ) (Ω : F) : Fin 2 → Fin 2 → F :=
  ((2 * (Real.sqrt 2 : ℂ))⁻¹) • dressOne Pz (dressTwo Px (seed s₁ s₂ Ω))

/-- The singlet `(|↑↓⟩ - |↓↑⟩)/√2` of the static charges. -/
def singlet (Ω : F) : Fin 2 → Fin 2 → F :=
  fun a b ↦ ((Real.sqrt 2 : ℂ)⁻¹ * !![0, 1; -1, 0] a b) • Ω

/-- The symmetric state `(|↑↑⟩ + |↓↓⟩)/√2` of the static charges, a vector of their triplet. -/
def triplet (Ω : F) : Fin 2 → Fin 2 → F :=
  fun a b ↦ ((Real.sqrt 2 : ℂ)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b) • Ω

/-- The components of the state with `s₂ = -1` for a common eigenvector of `P_x` and `P_z`. -/
theorem ansatz_apply {Px Pz : Module.End ℂ F} {Ω : F} {p : ℂ} (hx : Px Ω = p • Ω)
    (hz : Pz Ω = p • Ω) (hp : p * p = 1) (s₁ : ℂ) (a b : Fin 2) :
    ansatz Px Pz s₁ (-1) Ω a b =
      ((2 * (Real.sqrt 2 : ℂ))⁻¹ * !![p + s₁, 1 - p * s₁; p * s₁ - 1, p + s₁] a b) • Ω := by
  have hI (x : ℂ) : I * (I * x) = -x := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  fin_cases a <;> fin_cases b <;>
    simp [ansatz, dressOne, dressTwo, op, seed, SpinCover.pauli_one, SpinCover.pauli_two, hx, hz,
      Matrix.one_apply, smul_smul, hI, -neg_smul, ← add_smul] <;>
    congr 1
  · linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * 2⁻¹ * s₁) * hp
  · ring
  · linear_combination (-(Real.sqrt 2 : ℂ)⁻¹ * 2⁻¹) * hp
  · ring

/-- **The singlet of the static charges** is the state with `s₁ = -p` and `s₂ = -1`, for `p = ±1`
the common eigenvalue of `P_x` and `P_z`. -/
theorem ansatz_eq_singlet {Px Pz : Module.End ℂ F} {Ω : F} {p : ℂ} (hx : Px Ω = p • Ω)
    (hz : Pz Ω = p • Ω) (hp : p * p = 1) : ansatz Px Pz (-p) (-1) Ω = singlet Ω := by
  funext a b
  rw [ansatz_apply hx hz hp, singlet]
  congr 1
  fin_cases a <;> fin_cases b <;> simp [hp] <;> ring

/-- With `s₁ = p` and `s₂ = -1` the state is `p` times a vector of the triplet. -/
theorem ansatz_eq_triplet {Px Pz : Module.End ℂ F} {Ω : F} {p : ℂ} (hx : Px Ω = p • Ω)
    (hz : Pz Ω = p • Ω) (hp : p * p = 1) : ansatz Px Pz p (-1) Ω = p • triplet Ω := by
  funext a b
  rw [ansatz_apply hx hz hp, Pi.smul_apply, Pi.smul_apply, triplet, smul_smul]
  congr 1
  fin_cases a <;> fin_cases b <;> simp [hp] <;> ring

/-! ### The Dirac sea -/

open FermionFock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rotation of the colour of every fermion by the matrix `M`. -/
def colourRotation (M : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (Fock (V × Fin 2)) :=
  secondQ (Matrix.of fun i j ↦ if i.1 = j.1 then M i.2 j.2 else 0)

/-- A fermion at the site `x` with the colour `a`. -/
def mode (x : V) (a : Fin 2) : Fock (V × Fin 2) :=
  ExteriorAlgebra.ι ℂ (Pi.single (x, a) 1)

/-- The state in which the sites of the list are occupied by both colours. -/
def diracSea (l : List V) : Fock (V × Fin 2) :=
  (l.map fun x ↦ mode x 0 * mode x 1).prod

theorem colourRotation_mode (M : Matrix (Fin 2) (Fin 2) ℂ) (x : V) (a : Fin 2) :
    ExteriorAlgebra.map (Matrix.toLin' (Matrix.of fun i j : V × Fin 2 ↦
      if i.1 = j.1 then M i.2 j.2 else 0)) (mode x a) = M 0 a • mode x 0 + M 1 a • mode x 1 := by
  rw [mode, mode, mode, ExteriorAlgebra.map_apply_ι, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext ⟨y, b⟩
  by_cases h : y = x <;> fin_cases b <;> simp [h]

/-- A colour rotation multiplies a site occupied by both colours by its determinant. -/
theorem colourRotation_pair (M : Matrix (Fin 2) (Fin 2) ℂ) (x : V) :
    ExteriorAlgebra.map (Matrix.toLin' (Matrix.of fun i j : V × Fin 2 ↦
      if i.1 = j.1 then M i.2 j.2 else 0)) (mode x 0 * mode x 1) =
      M.det • (mode x 0 * mode x 1) := by
  have h₀ : mode x 0 * mode x 0 = 0 := ExteriorAlgebra.ι_sq_zero _
  have h₁ : mode x 1 * mode x 1 = 0 := ExteriorAlgebra.ι_sq_zero _
  have h₂ : mode x 1 * mode x 0 = -(mode x 0 * mode x 1) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  rw [map_mul, colourRotation_mode, colourRotation_mode]
  simp only [add_mul, mul_add, smul_mul_smul_comm, h₀, h₁, h₂, smul_zero, smul_neg, zero_add,
    add_zero, ← neg_smul, ← add_smul, Matrix.det_fin_two]
  congr 1
  ring

/-- The Dirac sea is an eigenvector of every colour rotation, with the eigenvalue `(det M)^k`, `k`
the number of occupied sites. -/
theorem colourRotation_diracSea (M : Matrix (Fin 2) (Fin 2) ℂ) (l : List V) :
    colourRotation M (diracSea l) = M.det ^ l.length • diracSea l := by
  rw [colourRotation, secondQ_apply]
  induction l with
  | nil => simp [diracSea]
  | cons x l ih =>
    have e : diracSea (x :: l) = mode x 0 * mode x 1 * diracSea l := by simp [diracSea]
    rw [e, map_mul, colourRotation_pair, ih, smul_mul_smul_comm, List.length_cons, pow_succ']

omit [Fintype V] in
theorem c_mode_mul (x y : V) (a b : Fin 2) (ψ : Fock (V × Fin 2)) :
    c (x, a) (mode y b * ψ) =
      (if (x, a) = (y, b) then (1 : ℂ) else 0) • ψ - mode y b * c (x, a) ψ := by
  rw [mode, c_ι_mul, Pi.single_apply]

omit [Fintype V] in
theorem c_diracSea {x : V} {l : List V} (h : x ∉ l) (a : Fin 2) : c (x, a) (diracSea l) = 0 := by
  induction l with
  | nil =>
    simp only [diracSea, List.map_nil, List.prod_nil]
    exact CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℂ (V × Fin 2 → ℂ))) _
  | cons y l ih =>
    have e : diracSea (y :: l) = mode y 0 * (mode y 1 * diracSea l) := by simp [diracSea, mul_assoc]
    rw [List.mem_cons, not_or] at h
    rw [e, c_mode_mul, c_mode_mul, ih h.2]
    simp [h.1]

omit [Fintype V] in
theorem diracSea_ne_zero {l : List V} (h : l.Nodup) : diracSea l ≠ 0 := by
  induction l with
  | nil => simp [diracSea]
  | cons x l ih =>
    have e : diracSea (x :: l) = mode x 0 * (mode x 1 * diracSea l) := by simp [diracSea, mul_assoc]
    rw [List.nodup_cons] at h
    intro h₀
    refine ih h.2 ?_
    have := congrArg (fun ψ ↦ c (x, 1) (c (x, 0) ψ)) h₀
    simpa [e, c_mode_mul, c_diracSea h.1] using this

/-- **For an odd number of occupied sites the state with `s₁ = s₂ = -1` is not the singlet** of the
static charges, but a vector of their triplet. `P_a` is the colour rotation by `-σ^a`. -/
theorem ansatz_diracSea_of_odd {l : List V} (h : Odd l.length) :
    ansatz (colourRotation (-SpinCover.pauli 0)) (colourRotation (-SpinCover.pauli 2)) (-1) (-1)
        (diracSea l) =
      (-1 : ℂ) • triplet (diracSea l) := by
  refine ansatz_eq_triplet ?_ ?_ (by norm_num) <;> rw [colourRotation_diracSea]
  · rw [show (-SpinCover.pauli 0).det = -1 by simp [SpinCover.pauli_zero, Matrix.det_fin_two],
      h.neg_one_pow]
  · rw [show (-SpinCover.pauli 2).det = -1 by simp [SpinCover.pauli_two, Matrix.det_fin_two],
      h.neg_one_pow]

/-- For an odd number of occupied sites the state with `s₁ = 1` and `s₂ = -1` is the singlet. -/
theorem ansatz_diracSea_of_odd_eq_singlet {l : List V} (h : Odd l.length) :
    ansatz (colourRotation (-SpinCover.pauli 0)) (colourRotation (-SpinCover.pauli 2)) 1 (-1)
        (diracSea l) =
      singlet (diracSea l) := by
  rw [← neg_neg (1 : ℂ), neg_neg (-1 : ℂ)]
  refine ansatz_eq_singlet (p := -1) ?_ ?_ (by norm_num) <;> rw [colourRotation_diracSea]
  · rw [show (-SpinCover.pauli 0).det = -1 by simp [SpinCover.pauli_zero, Matrix.det_fin_two],
      h.neg_one_pow]
  · rw [show (-SpinCover.pauli 2).det = -1 by simp [SpinCover.pauli_two, Matrix.det_fin_two],
      h.neg_one_pow]

/-- For an even number of occupied sites the state with `s₁ = s₂ = -1` is the singlet, as the
source states. -/
theorem ansatz_diracSea_of_even {l : List V} (h : Even l.length) :
    ansatz (colourRotation (-SpinCover.pauli 0)) (colourRotation (-SpinCover.pauli 2)) (-1) (-1)
        (diracSea l) =
      singlet (diracSea l) := by
  refine ansatz_eq_singlet (p := 1) ?_ ?_ (by norm_num) <;> rw [colourRotation_diracSea]
  · rw [show (-SpinCover.pauli 0).det = -1 by simp [SpinCover.pauli_zero, Matrix.det_fin_two],
      h.neg_one_pow]
  · rw [show (-SpinCover.pauli 2).det = -1 by simp [SpinCover.pauli_two, Matrix.det_fin_two],
      h.neg_one_pow]

/-- For an odd number of occupied sites the state with `s₁ = s₂ = -1` is not a multiple of the
singlet of the static charges, whatever the state of the fermions beside it. -/
theorem ansatz_diracSea_ne_singlet {l : List V} (hl : l.Nodup) (h : Odd l.length)
    (Ω : Fock (V × Fin 2)) :
    ansatz (colourRotation (-SpinCover.pauli 0)) (colourRotation (-SpinCover.pauli 2)) (-1) (-1)
        (diracSea l) ≠
      singlet Ω := by
  intro e
  rw [ansatz_diracSea_of_odd h] at e
  have := congrFun (congrFun e 0) 0
  simp [triplet, singlet, diracSea_ne_zero hl] at this

end StaticCharges

end LGT
