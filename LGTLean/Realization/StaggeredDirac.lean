/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Net.SchriefferWolff.FoldyWouthuysen
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Staggered fermions in a background gauge field: the exact Foldy–Wouthuysen transformation

One particle with colours `n` hops on a finite lattice whose links carry matrices `U_e`, the values
of the link variables in a representation of the gauge group times the hopping amplitudes. Its
Hamiltonian is

`H = m β + D`, `D = X + X†`, `X = Σ_e |src e⟩ U_e ⟨dst e|`, `β = Σ_v σ_v |v⟩⟨v|`,

with signs `σ_v` that differ at the two ends of every link; such signs exist when the lattice is
bipartite. This is the one-particle operator of staggered fermions with the staggered mass
`LGT.GaugeSystem.staggeredMass`, in a fixed configuration of the gauge field. The kinetic term `D`
is odd, `β D = -D β`, for every choice of the matrices `U_e`, so the general theorem applies:

* `e^S H e^{-S} = β (m² + D²)^{1/2}` with `S = (1 / 2) β arctan (D / m)`, in every background;
* every eigenvalue of `H` is `± (m² + y²)^{1/2}` with `y` an eigenvalue of `D`; none is in
  `(-m, m)`, uniformly in the lattice, the group, the background and the hopping amplitudes;
* `S` is gauge covariant.

No property of the matrices `U_e` is used, so the gauge group may be any compact group and the
representation any one of finite dimension. The operator is that of particles in a fixed background;
the statement is not one about the spectrum of the lattice gauge theory with a dynamical field.

The statements are not taken from a source.

## Main definitions

* `LGT.StaggeredDirac.hopping`, `LGT.StaggeredDirac.kinetic`, `LGT.StaggeredDirac.massSign`.
* `LGT.StaggeredDirac.hamiltonian` — `m β + X + X†`.

## Main results

* `LGT.StaggeredDirac.exp_mul_hamiltonian_mul_exp_neg` — the transformation.
* `LGT.StaggeredDirac.exists_eigenvalues_sq_eq`, `LGT.StaggeredDirac.le_abs_eigenvalues`.
* `LGT.StaggeredDirac.kinetic_gauge`, `LGT.StaggeredDirac.generator_gauge` — covariance.
-/

open Matrix ManyBody
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace StaggeredDirac

variable {V E n : Type*} [DecidableEq V] [Fintype E]
  (Λ : Lattice V E) (U : E → Matrix n n ℂ) (σ : V → ℤˣ) (m : ℝ)

/-- The hopping `X = Σ_e |src e⟩ U_e ⟨dst e|`, on pairs of a colour and a vertex. -/
def hopping : Matrix (n × V) (n × V) ℂ :=
  ∑ e, U e ⊗ₖ single (Λ.src e) (Λ.dst e) 1

/-- **The kinetic term** `D = X + X†` in the background `U`. -/
def kinetic : Matrix (n × V) (n × V) ℂ :=
  hopping Λ U + (hopping Λ U)ᴴ

theorem isSelfAdjoint_kinetic : IsSelfAdjoint (kinetic Λ U) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose, kinetic, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm]

section Gauge

variable [Fintype V] [Fintype n] (u : V → Matrix n n ℂ) (M : Matrix n n ℂ) (v w : V)

omit [Fintype E] in
private theorem blockDiagonal_mul_kronecker_single :
    blockDiagonal u * (M ⊗ₖ single v w (1 : ℂ)) = (u v * M) ⊗ₖ single v w 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, kronecker_apply,
    single_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : v = x
  · subst h; ring
  · simp [h]

omit [Fintype E] in
private theorem kronecker_single_mul_blockDiagonal :
    (M ⊗ₖ single v w (1 : ℂ)) * blockDiagonal u = (M * u w) ⊗ₖ single v w 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, kronecker_apply,
    single_apply]
  by_cases h : v = x <;> by_cases h' : w = y <;> simp [h, h']

/-- **Gauge covariance of the kinetic term**: for matrices `u_v` at the vertices, the background
`u_{src e} U_e u_{dst e}†` has the kinetic term `u D u†`. -/
theorem kinetic_gauge :
    kinetic Λ (fun e ↦ u (Λ.src e) * U e * (u (Λ.dst e))ᴴ) =
      blockDiagonal u * kinetic Λ U * (blockDiagonal u)ᴴ := by
  have h1 : hopping Λ (fun e ↦ u (Λ.src e) * U e * (u (Λ.dst e))ᴴ) =
      blockDiagonal u * hopping Λ U * (blockDiagonal u)ᴴ := by
    rw [hopping, hopping, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [blockDiagonal_mul_kronecker_single, blockDiagonal_conjTranspose,
      kronecker_single_mul_blockDiagonal]
  rw [kinetic, h1, kinetic, mul_add, add_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc _ (hopping Λ U)ᴴ]

end Gauge

variable [DecidableEq n]

variable (n) in
/-- **The staggered mass** `β`: the sign `σ_v` at the vertex `v`. -/
def massSign : Matrix (n × V) (n × V) ℂ :=
  1 ⊗ₖ diagonal fun v ↦ ((σ v : ℤ) : ℂ)

/-- **The one-particle Hamiltonian** `m β + D` of staggered fermions in the background `U`. -/
def hamiltonian : Matrix (n × V) (n × V) ℂ :=
  (m : ℂ) • massSign n σ + kinetic Λ U

omit [Fintype E] in
theorem isSelfAdjoint_massSign : IsSelfAdjoint (massSign n σ) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose, massSign, conjTranspose_kronecker, conjTranspose_one,
    diagonal_conjTranspose]
  exact congrArg _ (congrArg diagonal (funext fun v ↦ map_intCast (starRingEnd ℂ) _))

theorem isSelfAdjoint_hamiltonian : IsSelfAdjoint (hamiltonian Λ U σ m) :=
  (IsSelfAdjoint.smul (Complex.conj_ofReal m) (isSelfAdjoint_massSign σ)).add
    (isSelfAdjoint_kinetic Λ U)

variable [Fintype V] [Fintype n]

omit [Fintype E] in
theorem massSign_mul_self : massSign n σ * massSign n σ = 1 := by
  rw [massSign, ← mul_kronecker_mul, one_mul, diagonal_mul_diagonal]
  have h1 : (fun v ↦ ((σ v : ℤ) : ℂ) * ((σ v : ℤ) : ℂ)) = fun _ ↦ 1 := funext fun v ↦ by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [h1, diagonal_one, one_kronecker_one]

variable {σ}

/-- **The kinetic term is odd** on a bipartite lattice, in every background: `β D = -D β`. -/
theorem massSign_mul_kinetic (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e)) :
    massSign n σ * kinetic Λ U = -(kinetic Λ U * massSign n σ) := by
  have h1 : massSign n σ * hopping Λ U = -(hopping Λ U * massSign n σ) := by
    rw [hopping, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [massSign, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
    ext ⟨a, v⟩ ⟨b, w⟩
    simp only [kronecker_apply, Matrix.neg_apply, diagonal_mul, mul_diagonal, single_apply]
    split_ifs with h
    · rw [← h.1, ← h.2, hσ, Units.val_neg, Int.cast_neg]
      ring
    · ring
  have h2 := congrArg star h1
  rw [star_mul, star_neg, star_mul, (isSelfAdjoint_massSign σ).star_eq, star_eq_conjTranspose] at h2
  rw [kinetic, mul_add, add_mul, h1, h2, neg_add, neg_neg]

variable (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e))
include hσ

/-- **The Foldy–Wouthuysen transformation of staggered fermions**, exact in every background:
`e^S H e^{-S} = β (m² + D²)^{1/2}` with `S = (1 / 2) β arctan (D / m)`. -/
theorem exp_mul_hamiltonian_mul_exp_neg {m : ℝ} (hm : 0 < m) :
    NormedSpace.exp (FoldyWouthuysen.generator (massSign n σ) m (kinetic Λ U)) *
        hamiltonian Λ U σ m *
        NormedSpace.exp (-FoldyWouthuysen.generator (massSign n σ) m (kinetic Λ U)) =
      massSign n σ * FoldyWouthuysen.energy m (kinetic Λ U) :=
  FoldyWouthuysen.exp_mul_mul_exp_neg (isSelfAdjoint_massSign σ) (massSign_mul_self σ)
    (isSelfAdjoint_kinetic Λ U) (massSign_mul_kinetic Λ U hσ) hm

/-- Every eigenvalue `x` of `H` satisfies `x² = m² + y²` with `y` an eigenvalue of `D`. -/
theorem exists_eigenvalues_sq_eq (i : n × V) :
    ∃ j, IsHermitian.eigenvalues (isSelfAdjoint_hamiltonian Λ U σ m) i ^ 2 =
      m ^ 2 + IsHermitian.eigenvalues (isSelfAdjoint_kinetic Λ U) j ^ 2 := by
  obtain ⟨y, hy, h⟩ := FoldyWouthuysen.exists_sq_eq_of_mem_spectrum (isSelfAdjoint_massSign σ)
    (massSign_mul_self σ) (isSelfAdjoint_kinetic Λ U) (massSign_mul_kinetic Λ U hσ)
    (IsHermitian.eigenvalues_mem_spectrum_real (isSelfAdjoint_hamiltonian Λ U σ m) i)
  rw [IsHermitian.spectrum_real_eq_range_eigenvalues (isSelfAdjoint_kinetic Λ U)] at hy
  obtain ⟨j, rfl⟩ := hy
  exact ⟨j, h⟩

/-- **The gap `2 m`**: every eigenvalue of `H` is at least `m` or at most `-m`, whatever the
lattice, the representation, the background and the hopping amplitudes. -/
theorem le_abs_eigenvalues (i : n × V) :
    m ≤ |IsHermitian.eigenvalues (isSelfAdjoint_hamiltonian Λ U σ m) i| :=
  FoldyWouthuysen.le_abs_of_mem_spectrum (isSelfAdjoint_massSign σ) (massSign_mul_self σ)
    (isSelfAdjoint_kinetic Λ U) (massSign_mul_kinetic Λ U hσ)
    (IsHermitian.eigenvalues_mem_spectrum_real (isSelfAdjoint_hamiltonian Λ U σ m) i)

omit hσ

/-- **The generator is gauge covariant**: under a gauge transformation by unitary matrices `u_v`
of the background, `S` goes to `u S u†`. -/
theorem generator_gauge {u : V → Matrix n n ℂ} (hu : ∀ v, u v ∈ unitaryGroup n ℂ) :
    FoldyWouthuysen.generator (massSign n σ) m
        (kinetic Λ fun e ↦ u (Λ.src e) * U e * (u (Λ.dst e))ᴴ) =
      blockDiagonal u * FoldyWouthuysen.generator (massSign n σ) m (kinetic Λ U) *
        (blockDiagonal u)ᴴ := by
  rw [kinetic_gauge]
  refine FoldyWouthuysen.generator_conj (isSelfAdjoint_kinetic Λ U) ?_ ?_
  · refine mem_unitaryGroup_iff.mpr ?_
    rw [star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact (congrArg blockDiagonal (funext fun v ↦ mem_unitaryGroup_iff.mp (hu v))).trans
      blockDiagonal_one
  · ext ⟨a, v⟩ ⟨b, w⟩
    rw [massSign, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, blockDiagonal_apply, kronecker_apply, Matrix.one_apply,
      diagonal_apply]
    by_cases h : v = w <;> simp [h, mul_comm]

end StaggeredDirac

end LGT

end
