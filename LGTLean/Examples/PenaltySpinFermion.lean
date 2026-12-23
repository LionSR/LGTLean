/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltySpinSpectrum
import LGTLean.Realization.FermionFockBasis

/-!
# Fermions as the matter of the spin links with a Gauss-law penalty

The matter of `LGTLean.Examples.PenaltySpinSpectrum` is any system with a finite basis of states
with definite charges. This file supplies fermions: modes `a ∈ n`, any number at every vertex,
with position `pos a`, in the occupation basis. The charge in the Gauss law at the vertex `v` is
`ε_v N_v + q_v` with the number `N_v` of fermions at `v`, a sign `ε_v` that alternates along the
hops, and integers `q_v`. A hop `X_e = Σ_{a,b} x_{ab} c†_a c_b` across the link `e`, from modes at
the end with `ε = -1` to modes at the end with `ε = 1`, lowers the Gauss law at both ends, as
`L₋e` does, so that its adjoint is a hop in the sense of `LGT.PenaltySpin.IsHop`, and
`‖X_e‖ ≤ Σ_{a,b} |x_{ab}|`.

For two modes at every vertex of the square lattice, `ε_v = (-1)^{v₁+v₂}` and
`x = i η σ_k`, the effective Hamiltonian `LGT.PenaltySpin.coe_effective_apply` contains
`-(β/λ) (L₊e X_e + L₋e X_e†)`, which is the printed minimal coupling
`H_D = -(i β η/λ) (ψ†_n σ_k ψ_{n+k} L_s - h.c.)` with `s = (-1)^{n₁+n₂}`.

Source: Zohar, Cirac and Reznik, arXiv:1208.4299, lines 85–146.

## Main definitions

* `LGT.PenaltySpin.annihilation` — the matrix of `c_a` in the occupation basis.
* `LGT.PenaltySpin.fermionHop` — the matrix of `Σ_{a,b} x_{ab} c†_a c_b`.
* `LGT.PenaltySpin.fermionCharge` — the charges `ε_v N_v + q_v`.

## Main results

* `LGT.PenaltySpin.isHop_fermionHop`, `LGT.PenaltySpin.norm_fermionHop_le`,
  `LGT.PenaltySpin.norm_conjTranspose_fermionHop_le` — the hypotheses on the matter in
  `LGT.PenaltySpin.coe_effective_apply` and `LGT.PenaltySpin.abs_eigenvalues_sub_le`.
-/

namespace LGT

namespace PenaltySpin

open FermionFock PenaltyLinks

open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The matrix of `c_a` in the occupation basis. -/
noncomputable def annihilation (a : n) : Matrix (Finset n) (Finset n) ℂ :=
  LinearMap.toMatrix (basis n) (basis n) (c a)

/-- The matrix of `c†_a` is the adjoint matrix. -/
theorem conjTranspose_annihilation (a : n) :
    (annihilation a).conjTranspose = LinearMap.toMatrix (basis n) (basis n) (cdag a) := by
  ext o o'
  have h := basisConj_cdag_single_apply a o o'
  rw [basisConj_single, basisConj_single, one_smul, one_smul] at h
  rw [Matrix.conjTranspose_apply, annihilation, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    h]

/-- **The hop `Σ_{a,b} x_{ab} c†_a c_b`** as a matrix in the occupation basis. -/
noncomputable def fermionHop (x : n → n → ℂ) : Matrix (Finset n) (Finset n) ℂ :=
  ∑ a, ∑ b, x a b • ((annihilation a).conjTranspose * annihilation b)

/-- The anticommutation relation of one mode, as matrices. -/
theorem annihilation_anticommutator (a : n) :
    (annihilation a).conjTranspose * annihilation a +
      annihilation a * (annihilation a).conjTranspose = 1 := by
  rw [conjTranspose_annihilation, annihilation, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    ← map_add, add_comm, c_cdag_self, LinearMap.toMatrix_one]

/-- `‖c_a y‖² + ‖c†_a y‖² = ‖y‖²`. -/
theorem norm_sq_annihilation (a : n) (y : EuclideanSpace ℂ (Finset n)) :
    ‖Matrix.toEuclideanLin (annihilation a) y‖ ^ 2 +
      ‖Matrix.toEuclideanLin (annihilation a).conjTranspose y‖ ^ 2 = ‖y‖ ^ 2 := by
  have h1 : ∀ T : Matrix (Finset n) (Finset n) ℂ, (‖Matrix.toEuclideanLin T y‖ ^ 2 : ℂ) =
      ⟪y, Matrix.toEuclideanLin (T.conjTranspose * T) y⟫_ℂ := fun T ↦ by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    rfl
  have h2 := h1 (annihilation a)
  have h3 := h1 (annihilation a).conjTranspose
  rw [Matrix.conjTranspose_conjTranspose] at h3
  have h4 : (‖Matrix.toEuclideanLin (annihilation a) y‖ ^ 2 +
      ‖Matrix.toEuclideanLin (annihilation a).conjTranspose y‖ ^ 2 : ℂ) = (‖y‖ ^ 2 : ℂ) := by
    rw [h2, h3, ← inner_add_right, ← LinearMap.add_apply, ← map_add, annihilation_anticommutator,
      Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    rfl
  exact_mod_cast h4

theorem norm_annihilation_le (a : n) (y : EuclideanSpace ℂ (Finset n)) :
    ‖Matrix.toEuclideanLin (annihilation a) y‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := sq_nonneg ‖Matrix.toEuclideanLin (annihilation a).conjTranspose y‖
  linarith [norm_sq_annihilation a y]

theorem norm_creation_le (a : n) (y : EuclideanSpace ℂ (Finset n)) :
    ‖Matrix.toEuclideanLin (annihilation a).conjTranspose y‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := sq_nonneg ‖Matrix.toEuclideanLin (annihilation a) y‖
  linarith [norm_sq_annihilation a y]

/-- **`‖Σ_{a,b} x_{ab} c†_a c_b‖ ≤ Σ_{a,b} |x_{ab}|`.** -/
theorem norm_fermionHop_le (x : n → n → ℂ) (y : EuclideanSpace ℂ (Finset n)) :
    ‖Matrix.toEuclideanLin (fermionHop x) y‖ ≤ (∑ a, ∑ b, ‖x a b‖) * ‖y‖ := by
  simp only [fermionHop, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ ?_
  rw [norm_smul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact mul_le_mul_of_nonneg_left ((norm_creation_le a _).trans (norm_annihilation_le b y))
    (norm_nonneg _)

theorem norm_conjTranspose_fermionHop_le (x : n → n → ℂ) (y : EuclideanSpace ℂ (Finset n)) :
    ‖Matrix.toEuclideanLin (fermionHop x).conjTranspose y‖ ≤ (∑ a, ∑ b, ‖x a b‖) * ‖y‖ :=
  norm_conjTranspose_le (norm_fermionHop_le x) y

/-- A nonzero matrix element of the hop moves one fermion between modes with `x_{ab} ≠ 0`. -/
theorem exists_of_fermionHop_ne_zero {x : n → n → ℂ} {k k' : Finset n}
    (h : fermionHop x k k' ≠ 0) :
    ∃ a b, x a b ≠ 0 ∧ b ∈ k' ∧ a ∉ k'.erase b ∧ k = insert a (k'.erase b) := by
  rw [fermionHop, Matrix.sum_apply] at h
  obtain ⟨a, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨b, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  have h2 := right_ne_zero_of_mul h
  rw [conjTranspose_annihilation, annihilation, ← LinearMap.toMatrix_mul, LinearMap.toMatrix_apply,
    Module.End.mul_apply] at h2
  refine ⟨a, b, left_ne_zero_of_mul h, ?_⟩
  by_cases hb : b ∈ k'
  · rw [c_basis_of_mem hb, map_smul] at h2
    by_cases ha : a ∈ k'.erase b
    · exact absurd (by rw [cdag_basis_of_mem ha, smul_zero, map_zero, Finsupp.zero_apply]) h2
    · refine ⟨hb, ha, ?_⟩
      by_contra hk
      rw [cdag_basis_of_notMem ha, map_smul, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hk, smul_zero,
        smul_zero] at h2
      exact h2 rfl
  · exact absurd (by rw [c_basis_of_notMem hb, map_zero, map_zero, Finsupp.zero_apply]) h2

variable {V E : Type*} [DecidableEq V]

/-- **The charges of the fermions in the Gauss law**, `ε_v N_v + q_v`, with `N_v` the number of
occupied modes at the vertex `v`. Source: arXiv:1208.4299, lines 93–97 and 119–121, where
`ε_v = (-1)^{v₁+v₂}` and `q_v = -ε_v`, up to the shift of `LGT.PenaltySpin.gaussSpin`. -/
def fermionCharge (pos : n → V) (ε q : V → ℤ) (k : Finset n) (v : V) : ℤ :=
  ε v * ∑ a ∈ k, (if pos a = v then 1 else 0) + q v

/-- **Fermion hops change the charges as the links change the flux**: `X_e = Σ x_{ab} c†_a c_b`
from modes at the end of `e` with `ε = -1` to modes at the end with `ε = 1`; its adjoint raises the
Gauss law with `L₊e`. Source: arXiv:1208.4299, lines 139–143. -/
theorem isHop_fermionHop {Λ : Lattice V E} {pos : n → V} {ε q : V → ℤ} {x : E → n → n → ℂ}
    (hx : ∀ e a b, x e a b ≠ 0 → ε (pos a) = 1 ∧ ε (pos b) = -1 ∧
      s(pos a, pos b) = s(Λ.src e, Λ.dst e)) :
    IsHop Λ (fermionCharge pos ε q) fun e ↦ (fermionHop (x e)).conjTranspose := by
  intro e k k' h v
  dsimp only at h
  rw [Matrix.conjTranspose_apply] at h
  obtain ⟨a, b, hab, hb, ha, rfl⟩ :=
    exists_of_fermionHop_ne_zero (k := k) (k' := k') fun h0 ↦ h (by rw [h0, star_zero])
  obtain ⟨h1, h2, h3⟩ := hx e a b hab
  have h4 : ends Λ e = Pi.single (pos a) 1 + Pi.single (pos b) 1 := by
    rcases Sym2.eq_iff.mp h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [ends, h5, h6]
    · rw [ends, h5, h6, add_comm]
  have h5 := Finset.add_sum_erase k' (fun a ↦ if pos a = v then (1 : ℤ) else 0) hb
  rw [h4, fermionCharge, fermionCharge, Finset.sum_insert ha, ← h5]
  simp only [Pi.add_apply, Pi.single_apply, eq_comm (a := v)]
  by_cases h6 : pos a = v <;> by_cases h7 : pos b = v
  · subst h6
    rw [h7, h1] at h2
    norm_num at h2
  · subst h6
    simp only [h1, h7, ite_true, ite_false]
    push_cast
    ring
  · subst h7
    simp only [h2, h6, ite_true, ite_false]
    push_cast
    ring
  · simp only [h6, h7, ite_false]
    push_cast
    ring

end PenaltySpin

end LGT
