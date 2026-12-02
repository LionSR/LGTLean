/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Realization.GroupElementGauge
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Example: the dihedral gauge group `D₃`

`D₃`, the symmetry group of the triangle, is the smallest nonabelian group. It has three
conjugacy classes and three irreducible representations: the trivial one, the sign, and a
two-dimensional one in which the rotation `r` acts as a rotation by `2π/3` and the reflection
`s` as a reflection. This file takes the link variable in the two-dimensional representation,
in an integral basis (the basis `e₁, e₂` of the hexagonal lattice, with `r e₁ = e₂`); it is
equivalent to the orthonormal form `D^{(2)}` of the source.

In the group-element basis, a plaquette operator multiplies a configuration by the character of
the plaquette holonomy, which takes the values `2` (identity), `-1` (rotations) and `0`
(reflections), one for each conjugacy class.

Sources: Zohar and Burrello, arXiv:1409.3085v2, lines 308–309 and 645–678 (the group, the
matrices `D^{(2)}(ξ_α)`, `D^{(2)}(ξ_α σ)`, and the three conjugacy classes, line 678), and
`discmag`, lines 588–601; Bender, Zohar, Farace and Cirac, arXiv:1804.02082v1, lines 634–1098,
the `D₃` lattice gauge theory.

## Main definitions

* `LGT.D3.rep` — the two-dimensional representation of `D₃`.
* `LGT.D3.couplings` — a Kogut–Susskind Hamiltonian of the pure `D₃` theory on the square torus.

## Main results

* `LGT.D3.card_conjClasses` — `D₃` has three conjugacy classes.
* `LGT.D3.trace_rep` — the character: `2`, `-1` on rotations, `0` on reflections.
* `LGT.D3.commute_rep_iff` — only scalars commute with the representation: it is irreducible.
* `LGT.D3.plaquette_tensorBasis` — a plaquette operator multiplies a configuration by the
  character of the plaquette holonomy, which is `2`, `-1` or `0`.
* `LGT.D3.commute_gauge_hamiltonian` — gauge invariance.
-/

open Matrix DihedralGroup

noncomputable section

namespace LGT

namespace D3

/-- The rotation by `2π/3` in the integral basis of the hexagonal lattice. -/
def R : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

/-- The reflection exchanging the two basis vectors. -/
def S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The matrix of `r i`: `R^i`. -/
def rotMat : ZMod 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | 1 => R
  | 2 => R * R

/-- The integral two-dimensional representation on generators: `r i ↦ R^i`, `s r i ↦ S R^i`. -/
def repZ : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℤ
  | r i => rotMat i
  | sr i => S * rotMat i

theorem repZ_mul (x y : DihedralGroup 3) : repZ (x * y) = repZ x * repZ y := by
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, repZ] <;>
    fin_cases i <;> fin_cases j <;> decide

/-- **The two-dimensional representation of `D₃`**, with complex entries. Source:
arXiv:1409.3085v2, lines 645–649. -/
def rep : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := (Int.castRingHom ℂ).mapMatrix (repZ x)
  map_one' := by
    rw [one_def]
    simp [repZ, rotMat]
  map_mul' x y := by rw [repZ_mul, map_mul]

/-- `D₃` has three conjugacy classes. Source: arXiv:1409.3085v2, line 678. -/
theorem card_conjClasses : Nat.card (ConjClasses (DihedralGroup 3)) = 3 :=
  card_conjClasses_odd (by decide)

theorem trace_rep_eq (x : DihedralGroup 3) : (rep x).trace = ((repZ x).trace : ℂ) := by
  simp [rep, Matrix.trace]

theorem trace_repZ (x : DihedralGroup 3) :
    (repZ x).trace = if x = r 0 then 2 else if ∃ i, x = r i then -1 else 0 := by
  revert x
  decide

/-- **The character of the two-dimensional representation**: `2` at the identity, `-1` at the
rotations by `±2π/3` and `0` at the reflections. -/
theorem trace_rep (x : DihedralGroup 3) :
    (rep x).trace = if x = 1 then 2 else if ∃ i, x = r i then -1 else 0 := by
  rw [trace_rep_eq, trace_repZ, one_def]
  split_ifs <;> simp

/-- The character takes the values `2`, `-1` and `0`. -/
theorem trace_rep_mem (x : DihedralGroup 3) : (rep x).trace = 2 ∨ (rep x).trace = -1 ∨
    (rep x).trace = 0 := by
  rw [trace_rep]
  split_ifs <;> simp

theorem rep_r_one : rep (r 1) = !![0, -1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep, repZ, rotMat, R]

theorem rep_sr_zero : rep (sr 0) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep, repZ, rotMat, S]

/-- **The representation is irreducible**: a matrix commuting with the whole representation is
scalar. -/
theorem commute_rep_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ x, Commute M (rep x)) ↔ ∃ a : ℂ, M = a • 1 := by
  constructor
  · intro h
    have h1 := (h (r 1)).eq
    have h2 := (h (sr 0)).eq
    rw [rep_r_one, Matrix.eta_fin_two M, Matrix.mul_fin_two, Matrix.mul_fin_two] at h1
    rw [rep_sr_zero, Matrix.eta_fin_two M, Matrix.mul_fin_two, Matrix.mul_fin_two] at h2
    have e1 := congrFun (congrFun h1 0) 0
    have e5 := congrFun (congrFun h2 0) 0
    have e6 := congrFun (congrFun h2 0) 1
    have e2 := congrFun (congrFun h1 1) 0
    simp only [Fin.isValue, mul_zero, mul_one, zero_add, mul_neg, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, zero_mul, neg_mul, one_mul, cons_val_one, add_zero]
      at e1 e2 e5 e6
    have hb : M 0 1 = 0 := by
      have : (2 : ℂ) * M 0 1 = 0 := by linear_combination e1 + e5
      simpa using this
    have hc : M 1 0 = 0 := by rw [← e5, hb]
    have hd : M 1 1 = M 0 0 := by linear_combination -e6
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]
  · rintro ⟨a, rfl⟩ x
    exact (Commute.one_left _).smul_left a

variable {L : ℕ} [NeZero L]

/-- The pure `D₃` gauge theory on the `L × L` square torus, links in the group-element basis. -/
abbrev system := GroupElement.pureSystem (𝕜 := ℂ) rep (squareTorus L)

/-- The character of the two-dimensional representation is a class function. -/
theorem trace_rep_conj (g k : DihedralGroup 3) : (rep (k * g * k⁻¹)).trace = (rep g).trace := by
  rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, ← map_mul, inv_mul_cancel, one_mul]

/-- A Kogut–Susskind Hamiltonian of the pure `D₃` theory: on every link the electric operator of
a class function `c`, and at every vertex the plaquette term with coupling `-β`. -/
def couplings (c : DihedralGroup 3 → ℂ) (hc : ∀ g k, c (k * g * k⁻¹) = c g) (β : ℂ) :
    (system (L := L)).KogutSusskind (ZMod L × ZMod L) Empty where
  electric _ := GroupElement.electric ℂ c
  electric_mem _ := GroupElement.electric_mem_invariants rep c hc
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette v := ⟨v, squarePlaquette v⟩
  plaquetteCoupling _ := -β
  hop h := h.elim
  hopCoupling h := h.elim

/-- **The Hamiltonian of the `D₃` theory is gauge invariant.** -/
theorem commute_gauge_hamiltonian (c : DihedralGroup 3 → ℂ) (hc : ∀ g k, c (k * g * k⁻¹) = c g)
    (β : ℂ) (k : ZMod L × ZMod L → DihedralGroup 3) :
    Commute ((system (L := L)).gauge k).val (couplings c hc β).interaction.hamiltonian :=
  (couplings c hc β).commute_gauge_hamiltonian k

omit [NeZero L] in
/-- **A plaquette operator multiplies a configuration by the character of the plaquette
holonomy**, which is `2`, `-1` or `0` according to its conjugacy class. Source:
arXiv:1409.3085v2, `discmag`, lines 588–601. -/
theorem plaquette_tensorBasis (v : ZMod L × ZMod L) (m : ZMod L × ZMod L → Unit)
    (g : (ZMod L × ZMod L) × Bool → DihedralGroup 3) :
    (system (L := L)).wilsonLoop (squarePlaquette v) (tensorBasis ℂ m g) =
      (rep ((squarePlaquette v).holonomy g)).trace • tensorBasis ℂ m g :=
  GroupElement.wilsonLoop_tensorBasis _ _ _ m g

end D3

end LGT

end
