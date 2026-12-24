/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionMatter
import LGTLean.Realization.FermionPairing
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Gauss law of a gauged Gaussian state at an odd vertex

Zohar, Wahl, Burrello and Cirac gauge a Gaussian state of fermions with `SU(2)` symmetry. At an odd
vertex the fiducial operator contains the matter fermion `ψ†` and the virtual fermion `r†` on an
outgoing link through `ψ†_m Ū_{mn} r†_n`, where `U` is the group element on the link. A gauge
transformation by `g` acts on the link as `U ↦ g U` and on the matter by the left transformation
`Θ̃_g ψ†_m Θ̃_g† = D_{mn}(g) ψ†_n` or its adjoint.

**Local fix (matter factor at the odd vertices):** the source prints the gauge transformation at an
odd vertex with the factor `Θ̃_g†` on the matter. With `Θ̃_g` the fiducial state is invariant; with
`Θ̃_g†` it is invariant only if `g² = 1`, which for `SU(2)` means `g = ±1`. The source uses `Θ̃_g`
where it derives the Gauss law (line 966). See `docs/paper-gaps/zwbc16_odd_vertex_gauss_law.tex`.

The state is described by its component for each group element `U` on the link, for an arbitrary
unitary matrix group. The transformation preserves the number of fermions of each kind, so the other
terms of the fiducial operator do not enter.

Source: arXiv:1607.08115 (`SU2PEPS.tex`), lines 187–199 (`Θ̃_g`), lines 866–872 (the gauge
transformation), lines 887–896 (the gauging at odd vertices), line 935 (the transformation of
`Ū`), line 966.

## Main definitions

* `LGT.OddVertexGaussLaw.fiducial` — the state `exp(t Σ ψ†_m Ū_{mn} r†_n) |Ω⟩`.
* `LGT.OddVertexGaussLaw.leftMatter` — the operator `Θ̃_g` on the matter.

## Main results

* `LGT.OddVertexGaussLaw.leftMatter_fiducial` — **the Gauss law with `Θ̃_g`.**
* `LGT.OddVertexGaussLaw.leftMatter_inv_fiducial_iff` — with `Θ̃_g†` it holds if and only if
  `g² = 1`.
* `LGT.OddVertexGaussLaw.exists_leftMatter_inv_fiducial_ne` — it fails for an element of `SU(2)`.
-/

open Matrix

noncomputable section

namespace LGT

namespace OddVertexGaussLaw

open FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The state `exp(t Σ_{mn} ψ†_m Ū_{mn} r†_n) |Ω⟩` of the matter and the virtual fermions, for the
group element `U` on the link. Source: arXiv:1607.08115, lines 887–896. -/
def fiducial (t : ℂ) (U : Matrix n n ℂ) : Fock (n ⊕ n) :=
  pairingState (t • U.map star)

/-- The operator `Θ̃_g` on the matter, with `Θ̃_g ψ†_m Θ̃_g† = D_{mn}(g) ψ†_n`. Source:
arXiv:1607.08115, lines 187–199. -/
def leftMatter (g : Matrix n n ℂ) : Module.End ℂ (Fock (n ⊕ n)) :=
  secondQ (fromBlocks gᵀ 0 0 1)

/-- `Θ̃_g ψ†_m = D_{mn}(g) ψ†_n Θ̃_g`. -/
theorem leftMatter_mul_cdag (g : Matrix n n ℂ) (m : n) :
    leftMatter g * cdag (Sum.inl m) = (∑ k, g m k • cdag (Sum.inl k)) * leftMatter g := by
  rw [leftMatter, secondQ_mul_cdag, Fintype.sum_sum_type]
  simp

omit [DecidableEq n] in
private theorem map_mul_star (A B : Matrix n n ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private theorem transpose_mul_map_star {g : Matrix n n ℂ} (hg : g ∈ unitaryGroup n ℂ) :
    gᵀ * g.map star = 1 := by
  have h := congrArg transpose (mem_unitaryGroup_iff'.mp hg)
  rwa [transpose_mul, transpose_one, star_eq_conjTranspose, conjTranspose_transpose] at h

/-- **The Gauss law at an odd vertex**: the fiducial state is invariant under `U ↦ g U` and `Θ̃_g`.
Source, corrected: arXiv:1607.08115, lines 866–872. -/
theorem leftMatter_fiducial {g : Matrix n n ℂ} (hg : g ∈ unitaryGroup n ℂ) (t : ℂ)
    (U : Matrix n n ℂ) : leftMatter g (fiducial t (g * U)) = fiducial t U := by
  rw [leftMatter, fiducial, secondQ_fromBlocks_pairingState, transpose_one, mul_one,
    Matrix.mul_smul, map_mul_star, ← mul_assoc, transpose_mul_map_star hg, one_mul, fiducial]

/-- **With `Θ̃_g†`, as printed, the fiducial state is invariant if and only if `g² = 1`.** Source,
refuted: arXiv:1607.08115, lines 866–872. -/
theorem leftMatter_inv_fiducial_iff {g U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {t : ℂ} (ht : t ≠ 0) :
    leftMatter (star g) (fiducial t (g * U)) = fiducial t U ↔ g * g = 1 := by
  have h1 : (star g)ᵀ = g.map star := by
    rw [star_eq_conjTranspose, conjTranspose_transpose]
  have hinj : Function.Injective fun A : Matrix n n ℂ ↦ t • A.map star :=
    (smul_right_injective _ ht).comp (Matrix.map_injective star_injective)
  have hP (A B : Matrix n n ℂ) : pairingState A = pairingState B ↔ A = B := by
    simpa using pairingState_eq_smul_iff A B 1
  rw [leftMatter, fiducial, fiducial, secondQ_fromBlocks_pairingState, transpose_one, mul_one, hP,
    h1, Matrix.mul_smul, ← map_mul_star, hinj.eq_iff, ← mul_assoc]
  constructor
  · intro h
    rw [← mul_one (g * g), ← mem_unitaryGroup_iff.mp hU, ← mul_assoc, h]
  · intro h
    rw [h, one_mul]

/-- **The printed Gauss law fails for `SU(2)`**: for `g = diag(i, -i)`, every `U` and every `t ≠ 0`.
Source, refuted: arXiv:1607.08115, lines 866–872. -/
theorem exists_leftMatter_inv_fiducial_ne :
    ∃ g ∈ specialUnitaryGroup (Fin 2) ℂ, ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ, ∀ t : ℂ, t ≠ 0 →
      leftMatter (star g) (fiducial t (g * U)) ≠ fiducial t U := by
  have hg : !![Complex.I, 0; 0, -Complex.I] ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
      simp
  refine ⟨_, hg, fun U hU t ht h ↦ ?_⟩
  have h1 := (leftMatter_inv_fiducial_iff
    (mem_specialUnitaryGroup_iff.mp hU).1 ht).mp h
  have h2 := congrFun (congrFun h1 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num at h2

end OddVertexGaussLaw

end LGT

end
