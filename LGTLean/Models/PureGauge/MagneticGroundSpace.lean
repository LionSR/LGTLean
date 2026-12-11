/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDouble
import Mathlib.LinearAlgebra.Matrix.PosDef
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# The ground space of the magnetic Kogut–Susskind Hamiltonian of a finite group

For a finite gauge group `G`, a representation `D` of dimension `n` and plaquettes `ℓ_p`, the
magnetic Hamiltonian `H_B = -β Σ_p (W_p + W_p†)`, with `W_p = Tr D(ℓ_p)` the Wilson loop, is
diagonal in the group-element basis: on the configuration `g` its eigenvalue is
`-2β Σ_p Re χ_D(hol_p g)`, with `χ_D = Tr D` the character. For a unitary representation the
real part of the character is at most `n`, with equality exactly where `D(h) = 1`. If, as in the
source, the character attains its maximal value `n` only at the identity, then for `β > 0` the
least eigenvalue of `H_B` is `-2βn|P|`, `|P|` the number of plaquettes, attained exactly at the
flat configurations. The gauge-invariant eigenspace of this eigenvalue is therefore the ground
space of the quantum double, `LGT.GroupElement.quantumDoubleGroundSpace`.

For a unitary representation the condition on the character is equivalent to faithfulness. It
holds for the regular representation, for the two-dimensional representation of `D₃`
(`LGTLean/Examples/D3QuantumDouble.lean`) and for the sign representation of `ℤ₂`, which
recovers the toric code (`LGTLean/Examples/Z2Square/QuantumDouble.lean`).

The Hermitian conjugate `W_p†` is taken with respect to the group-element basis, which is
orthonormal in the source: it is the diagonal operator with the complex conjugate eigenvalues
(`LGT.GroupElement.toMatrix_holonomyOp_star`), the operator of `h ↦ χ_D(h⁻¹)` for a unitary
representation (`LGT.GroupElement.star_trace_eq_trace_inv`), which is the Wilson loop of the
reversed plaquette (`LGT.GroupElement.wilsonLoop_reverse`).

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `HB` and `discmag`
(lines 585–599), lines 600–601 (the identity is the only group element at which the character
attains `dim(j)`, so the ground state has every plaquette at the identity) and lines 603–605
(in the gauge-invariant sector without matter this is the ground state of the quantum double).

## Main definitions

* `LGT.GroupElement.magneticHamiltonian` — `H_B = -β Σ_p (W_p + W_p†)`.
* `LGT.GroupElement.magneticEnergy` — its eigenvalue `-2β Σ_p Re χ_D(hol_p g)` on a
  configuration.

## Main results

* `Matrix.re_trace_le_card_of_mem_unitaryGroup`, `Matrix.re_trace_eq_card_iff_of_mem_unitaryGroup`
  — for a unitary `U`, `Re Tr U ≤ n`, with equality exactly when `U = 1`.
* `LGT.GroupElement.injective_iff_trace_eq_card` — a unitary representation is faithful exactly
  when its character attains the dimension only at the identity.
* `LGT.GroupElement.wilsonLoop_reverse`,
  `LGT.GroupElement.magneticHamiltonian_eq_wilsonLoop_reverse` — for a unitary representation
  `W_p†` is the Wilson loop of the reversed plaquette.
* `LGT.GroupElement.magneticHamiltonian_pureBasis`,
  `LGT.GroupElement.isHermitian_toMatrix_magneticHamiltonian` — `H_B` is diagonal in the
  group-element basis, with real eigenvalues.
* `LGT.GroupElement.magneticEnergy_eq_iff_isFlat` — the configurations of least energy
  `-2βn|P|` are the flat ones.
* `LGT.GroupElement.exists_eq_magneticEnergy_of_hasEigenvalue`,
  `LGT.GroupElement.le_re_of_hasEigenvalue_magneticHamiltonian` — every eigenvalue of `H_B` is
  the energy of a configuration, hence real and at least `-2βn|P|`.
* `LGT.GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian` —
  **the gauge-invariant ground space of `H_B` is that of the quantum double**, for a unitary
  representation whose character attains the dimension only at the identity;
  `..._of_injective` for a faithful one and `..._of_re_trace` for any representation whose
  character has real part at most `n`, with equality only at the identity.
* `LGT.GroupElement.physical_inf_eigenspace_magneticHamiltonian_ne_bot` — the least eigenvalue
  `-2βn|P|` is attained in the gauge-invariant sector.
* `LGT.GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_regularRep` — the
  regular representation.
-/

open scoped TensorProduct ComplexOrder Matrix
open ManyBody

noncomputable section

/-! ### The trace of a unitary matrix

The statements of this section mention no gauge theory; they move to QICLean
(`QICLean/Algebra/Unitary/`). -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}

/-- For a unitary `U`, `Tr((U - 1)† (U - 1)) = 2 (n - Re Tr U)`. -/
theorem trace_conjTranspose_sub_one_mul_sub_one (hU : U ∈ unitaryGroup n ℂ) :
    ((U - 1)ᴴ * (U - 1)).trace = ((2 * (Fintype.card n - U.trace.re) : ℝ) : ℂ) := by
  have hU' : Uᴴ * U = 1 := (mem_unitaryGroup_iff').1 hU
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, hU', mul_one, one_mul,
    mul_one, trace_sub, trace_sub, trace_sub, trace_one, trace_conjTranspose]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.natCast_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re]
    ring
  · simp

/-- **The real part of the trace of a unitary matrix is at most the dimension.** -/
theorem re_trace_le_card_of_mem_unitaryGroup (hU : U ∈ unitaryGroup n ℂ) :
    U.trace.re ≤ Fintype.card n := by
  have h := (posSemidef_conjTranspose_mul_self (U - 1)).trace_nonneg
  rw [trace_conjTranspose_sub_one_mul_sub_one hU, Complex.zero_le_real] at h
  linarith

/-- **The real part of the trace of a unitary matrix is the dimension only at the identity.** -/
theorem re_trace_eq_card_iff_of_mem_unitaryGroup (hU : U ∈ unitaryGroup n ℂ) :
    U.trace.re = Fintype.card n ↔ U = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := trace_conjTranspose_sub_one_mul_sub_one hU
  rw [h, sub_self, mul_zero, Complex.ofReal_zero, trace_conjTranspose_mul_self_eq_zero_iff] at h0
  exact sub_eq_zero.1 h0

/-- The trace of a unitary matrix is the dimension only at the identity. -/
theorem trace_eq_card_iff_of_mem_unitaryGroup (hU : U ∈ unitaryGroup n ℂ) :
    U.trace = Fintype.card n ↔ U = 1 := by
  refine ⟨fun h ↦ (re_trace_eq_card_iff_of_mem_unitaryGroup hU).1 (by simp [h]),
    fun h ↦ by simp [h]⟩

end Matrix

namespace LGT

namespace GroupElement

/-! ### Characters of unitary representations -/

section Character

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- For a unitary representation, `Re χ_D(h) ≤ dim D`. -/
theorem re_trace_le_card (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (h : G) :
    (D h).trace.re ≤ Fintype.card n :=
  Matrix.re_trace_le_card_of_mem_unitaryGroup (hD h)

/-- For a unitary representation whose character attains the dimension only at the identity, as
in arXiv:1409.3085v2, lines 600–601, also the real part of the character attains the dimension
only at the identity. -/
theorem eq_one_of_re_trace_eq_card (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hχ : ∀ h, (D h).trace = Fintype.card n → h = 1) {h : G}
    (hh : (D h).trace.re = Fintype.card n) : h = 1 :=
  hχ h ((Matrix.trace_eq_card_iff_of_mem_unitaryGroup (hD h)).2
    ((Matrix.re_trace_eq_card_iff_of_mem_unitaryGroup (hD h)).1 hh))

/-- **A unitary representation is faithful exactly when its character attains the dimension only
at the identity**, the condition of arXiv:1409.3085v2, lines 600–601. -/
theorem injective_iff_trace_eq_card (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    Function.Injective D ↔ ∀ h, (D h).trace = Fintype.card n → h = 1 := by
  refine ⟨fun hinj h hh ↦ hinj ?_, fun hχ ↦ (injective_iff_map_eq_one D).2 fun h hh ↦ hχ h ?_⟩
  · rw [map_one]
    exact (Matrix.trace_eq_card_iff_of_mem_unitaryGroup (hD h)).1 hh
  · rw [hh, Matrix.trace_one]

/-- For a unitary representation, `χ_D(h)* = χ_D(h⁻¹)`. -/
theorem star_trace_eq_trace_inv (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (h : G) :
    star (D h).trace = (D h⁻¹).trace := by
  have h1 : D h * D h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : star (D h) = D h⁻¹ :=
    calc star (D h) = star (D h) * (D h * D h⁻¹) := by rw [h1, mul_one]
      _ = D h⁻¹ := by rw [← mul_assoc, (Matrix.mem_unitaryGroup_iff').1 (hD h), one_mul]
  rw [← h2, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

end Character

/-! ### The magnetic Hamiltonian -/

section Energy

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (D : G →* Matrix n n ℂ) (β : ℝ)

/-- The energy `-2β Σ_p Re χ_D(hol_p g)` of a configuration `g` of group elements under the
magnetic Hamiltonian. Source: arXiv:1409.3085v2, `discmag`, lines 593–601. -/
def magneticEnergy (g : E → G) : ℝ :=
  -(2 * β) * ∑ i, (D ((plaq i).2.holonomy g)).trace.re

variable {D}

/-- **The energy of a configuration is at least `-2βn|P|`**, for `β ≥ 0` and a representation
whose character has real part at most its dimension `n`. Source: arXiv:1409.3085v2, lines
600–601. -/
theorem le_magneticEnergy (hβ : 0 ≤ β) (hle : ∀ h, (D h).trace.re ≤ Fintype.card n)
    (g : E → G) :
    -(2 * β * Fintype.card n * Fintype.card P) ≤ magneticEnergy plaq D β g := by
  have hsum : ∑ i, (D ((plaq i).2.holonomy g)).trace.re ≤ Fintype.card n * Fintype.card P := by
    calc ∑ i, (D ((plaq i).2.holonomy g)).trace.re ≤ ∑ _i : P, (Fintype.card n : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hle _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [magneticEnergy]
  nlinarith

/-- **The flat configurations are exactly those of least energy `-2βn|P|`**, for `β > 0` and a
representation whose character has real part at most its dimension `n`, with equality only at
the identity. Source: arXiv:1409.3085v2, lines 600–601. -/
theorem magneticEnergy_eq_iff_isFlat (hβ : 0 < β) (hle : ∀ h, (D h).trace.re ≤ Fintype.card n)
    (hone : ∀ h, (D h).trace.re = Fintype.card n → h = 1) (g : E → G) :
    magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) ↔ IsFlat plaq g := by
  have hsum : magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) ↔
      ∑ i, ((Fintype.card n : ℝ) - (D ((plaq i).2.holonomy g)).trace.re) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, magneticEnergy]
    constructor <;> intro h
    · have := mul_left_cancel₀ (by positivity : (2 * β) ≠ 0)
        (show 2 * β * ∑ i, (D ((plaq i).2.holonomy g)).trace.re =
          2 * β * (Fintype.card P * Fintype.card n) by linarith)
      rw [this, sub_self]
    · rw [sub_eq_zero] at h
      rw [← h]
      ring
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.2 (hle _)]
  refine forall_congr' fun i ↦ ⟨fun h ↦ hone _ (sub_eq_zero.1 (h (Finset.mem_univ i))).symm,
    fun h _ ↦ ?_⟩
  rw [h, map_one, Matrix.trace_one, Complex.natCast_re, sub_self]

end Energy

section Hamiltonian

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] {Λ : Lattice V E} {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (D : G →* Matrix n n ℂ) (β : ℝ)

variable [Fintype G] [DecidableEq G] [Fintype V] [Fintype E] in
/-- In the group-element basis, the matrix of the operator of a function of the holonomy is the
diagonal matrix of its values. -/
theorem toMatrix_holonomyOp {x : V} (ℓ : Λ.Path x x) (f : G → ℂ) :
    LinearMap.toMatrix (pureBasis ℂ G V E) (pureBasis ℂ G V E) (holonomyOp ℓ f) =
      Matrix.diagonal fun p ↦ f (ℓ.holonomy p.2) := by
  ext p q
  rw [LinearMap.toMatrix_apply, holonomyOp_pureBasis, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
  split_ifs with h h' h' <;> simp_all [eq_comm]

variable [Fintype G] [DecidableEq G] [Fintype V] [Fintype E] in
/-- **The Hermitian conjugate of the operator of a function of the holonomy** with respect to the
group-element basis, orthonormal in arXiv:1409.3085v2 (lines 585–599), is the operator of its
complex conjugate. -/
theorem toMatrix_holonomyOp_star {x : V} (ℓ : Λ.Path x x) (f : G → ℂ) :
    LinearMap.toMatrix (pureBasis ℂ G V E) (pureBasis ℂ G V E) (holonomyOp ℓ (star f)) =
      (LinearMap.toMatrix (pureBasis ℂ G V E) (pureBasis ℂ G V E) (holonomyOp ℓ f))ᴴ := by
  rw [toMatrix_holonomyOp, toMatrix_holonomyOp, Matrix.diagonal_conjTranspose]
  rfl

variable {D} in
/-- **`W_p†` is the Wilson loop of the reversed plaquette**: for a unitary representation, the
operator of the complex conjugate character, which is the Hermitian conjugate of the Wilson loop
in the group-element basis (`LGT.GroupElement.toMatrix_holonomyOp_star`), is the Wilson loop
around the same closed path followed backwards. In the source the Hermitian conjugate of the
plaquette term `Tr(U₁ U₂ U₃† U₄†)` of `mag` (arXiv:1409.3085v2, lines 387–390) is the trace of
`U₄ U₃ U₂† U₁†`, the plaquette traversed in the opposite direction. -/
theorem wilsonLoop_reverse (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {x : V} (ℓ : Λ.Path x x) :
    (pureSystem (𝕜 := ℂ) D Λ).wilsonLoop ℓ.reverse = holonomyOp ℓ fun h ↦ star (D h).trace := by
  rw [wilsonLoop_eq_holonomyOp, holonomyOp_reverse]
  simp only [star_trace_eq_trace_inv hD]

/-- **The magnetic Kogut–Susskind Hamiltonian** `H_B = -β Σ_p (W_p + W_p†)` of the pure gauge
theory with links in the group-element basis: `W_p` is the Wilson loop of `D` around the
plaquette `p`, and its Hermitian conjugate `W_p†` in the group-element basis is the operator of
the complex conjugate character (`LGT.GroupElement.toMatrix_holonomyOp_star`). The coupling `β`
is `1/(2g²)` of the source. Source: arXiv:1409.3085v2, `mag` (lines 387–390) and `HB`
(lines 585–590). -/
def magneticHamiltonian : Module.End ℂ (PureState ℂ G V E) :=
  -(β : ℂ) • ∑ i, ((pureSystem (𝕜 := ℂ) D Λ).wilsonLoop (plaq i).2 +
    holonomyOp (plaq i).2 fun h ↦ star (D h).trace)

/-- **The magnetic Hamiltonian is diagonal in the group-element basis**, with eigenvalue the
energy `-2β Σ_p Re χ_D(hol_p g)` of the configuration. Source: arXiv:1409.3085v2, `HB` and
`discmag`, lines 585–601. -/
theorem magneticHamiltonian_pureBasis (p : (V → Unit) × (E → G)) :
    magneticHamiltonian plaq D β (pureBasis ℂ G V E p) =
      (magneticEnergy plaq D β p.2 : ℂ) • pureBasis ℂ G V E p := by
  simp only [magneticHamiltonian, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.add_apply, wilsonLoop_eq_holonomyOp, holonomyOp_pureBasis, ← add_smul,
    ← Finset.sum_smul, smul_smul, magneticEnergy]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.add_conj]
  push_cast
  ring

variable {D} in
/-- **The magnetic Hamiltonian as a sum of Wilson loops**: for a unitary representation,
`H_B = -β Σ_p (W_p + W_{p̄})`, with `p̄` the plaquette `p` traversed backwards. Source:
arXiv:1409.3085v2, `mag` (lines 387–390). -/
theorem magneticHamiltonian_eq_wilsonLoop_reverse (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    magneticHamiltonian plaq D β = -(β : ℂ) • ∑ i, ((pureSystem (𝕜 := ℂ) D Λ).wilsonLoop
      (plaq i).2 + (pureSystem (𝕜 := ℂ) D Λ).wilsonLoop (plaq i).2.reverse) := by
  simp only [magneticHamiltonian, wilsonLoop_reverse hD]

variable [Fintype G] [DecidableEq G] [Fintype V] [Fintype E] in
/-- **The magnetic Hamiltonian is Hermitian**: its matrix in the group-element basis is the
diagonal matrix of the real energies of the configurations. -/
theorem isHermitian_toMatrix_magneticHamiltonian :
    (LinearMap.toMatrix (pureBasis ℂ G V E) (pureBasis ℂ G V E)
      (magneticHamiltonian plaq D β)).IsHermitian := by
  have h : LinearMap.toMatrix (pureBasis ℂ G V E) (pureBasis ℂ G V E)
      (magneticHamiltonian plaq D β) =
        Matrix.diagonal fun p ↦ (magneticEnergy plaq D β p.2 : ℂ) := by
    ext p q
    rw [LinearMap.toMatrix_apply, magneticHamiltonian_pureBasis, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    split_ifs with h h' h' <;> simp_all [eq_comm]
  rw [h]
  exact Matrix.isHermitian_diagonal_iff.2 fun p ↦ Complex.conj_ofReal _

theorem repr_magneticHamiltonian (ψ : PureState ℂ G V E) (p : (V → Unit) × (E → G)) :
    (pureBasis ℂ G V E).repr (magneticHamiltonian plaq D β ψ) p =
      magneticEnergy plaq D β p.2 * (pureBasis ℂ G V E).repr ψ p :=
  Module.Basis.repr_apply_eq_mul_of_apply_eq_smul _ _ _
    (magneticHamiltonian_pureBasis plaq D β) ψ p

/-- The eigenvectors of the magnetic Hamiltonian: `H_B ψ = μ ψ` exactly when the wave function
of `ψ` vanishes on the configurations of energy different from `μ`. -/
theorem mem_eigenspace_magneticHamiltonian_iff (μ : ℂ) (ψ : PureState ℂ G V E) :
    ψ ∈ Module.End.eigenspace (magneticHamiltonian plaq D β) μ ↔
      ∀ p, (pureBasis ℂ G V E).repr ψ p ≠ 0 → (magneticEnergy plaq D β p.2 : ℂ) = μ := by
  rw [Module.End.mem_eigenspace_iff, ← (pureBasis ℂ G V E).repr.injective.eq_iff,
    Finsupp.ext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [repr_magneticHamiltonian, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨fun h hp ↦ mul_right_cancel₀ hp h, fun h ↦ by
    by_cases hp : (pureBasis ℂ G V E).repr ψ p = 0
    · simp [hp]
    · rw [h hp]⟩

/-- **Every eigenvalue of the magnetic Hamiltonian is the energy of a configuration.** -/
theorem exists_eq_magneticEnergy_of_hasEigenvalue {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (magneticHamiltonian plaq D β) μ) :
    ∃ g : E → G, μ = magneticEnergy plaq D β g := by
  obtain ⟨ψ, hψ, hne⟩ := hμ.exists_hasEigenvector
  obtain ⟨p, hp⟩ : ∃ p, (pureBasis ℂ G V E).repr ψ p ≠ 0 := by
    by_contra! h
    exact hne ((pureBasis ℂ G V E).repr.injective (Finsupp.ext fun p ↦ by simp [h p]))
  exact ⟨p.2, ((mem_eigenspace_magneticHamiltonian_iff plaq D β μ ψ).1 hψ p hp).symm⟩

variable {D}

/-- **No eigenvalue of the magnetic Hamiltonian lies below `-2βn|P|`**: every eigenvalue is real
and at least `-2βn|P|`, for `β ≥ 0` and a representation whose character has real part at most
its dimension. -/
theorem le_re_of_hasEigenvalue_magneticHamiltonian (hβ : 0 ≤ β)
    (hle : ∀ h, (D h).trace.re ≤ Fintype.card n) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (magneticHamiltonian plaq D β) μ) :
    μ.im = 0 ∧ -(2 * β * Fintype.card n * Fintype.card P) ≤ μ.re := by
  obtain ⟨g, rfl⟩ := exists_eq_magneticEnergy_of_hasEigenvalue plaq D β hμ
  exact ⟨Complex.ofReal_im _, (Complex.ofReal_re _).symm ▸ le_magneticEnergy plaq β hβ hle g⟩

end Hamiltonian

/-! ### The gauge-invariant ground space -/

section GroundSpace

variable {G : Type*} [Group G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) {D : G →* Matrix n n ℂ} (β : ℝ)

/-- **The gauge-invariant ground space of the magnetic Hamiltonian is the ground space of the
quantum double**, for `β > 0` and a representation whose character has real part at most its
dimension `n`, with equality only at the identity: the gauge-invariant eigenspace of `H_B` at
`-2βn|P|` is `LGT.GroupElement.quantumDoubleGroundSpace`. Source: arXiv:1409.3085v2, lines
600–605. -/
theorem quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace (hβ : 0 < β)
    (hle : ∀ h, (D h).trace.re ≤ Fintype.card n)
    (hone : ∀ h, (D h).trace.re = Fintype.card n → h = 1) :
    quantumDoubleGroundSpace ℂ G Λ plaq = (pureSystem (𝕜 := ℂ) D Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq D β)
        (-(2 * β * Fintype.card n * Fintype.card P) : ℝ) := by
  rw [quantumDoubleGroundSpace_eq ℂ plaq D]
  ext ψ
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero, flatProjector_apply_eq_self_iff,
    mem_eigenspace_magneticHamiltonian_iff, Complex.ofReal_inj,
    magneticEnergy_eq_iff_isFlat plaq β hβ hle hone, IsFlat]
  exact and_congr_right fun _ ↦ ⟨fun h p hp i ↦ h i p hp, fun h i p hp ↦ h p hp i⟩

variable (D) in
/-- **The gauge-invariant ground space of the magnetic Hamiltonian is the ground space of the
quantum double**, for `β > 0` and a unitary representation whose character attains the dimension
`n` only at the identity, the condition of arXiv:1409.3085v2, lines 600–601. The eigenvalue
`-2βn|P|` is the least one (`LGT.GroupElement.le_re_of_hasEigenvalue_magneticHamiltonian`), and
it is attained in the gauge-invariant sector
(`LGT.GroupElement.physical_inf_eigenspace_magneticHamiltonian_ne_bot`). Source:
arXiv:1409.3085v2, lines 600–605. -/
theorem quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian (hβ : 0 < β)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hχ : ∀ h, (D h).trace = Fintype.card n → h = 1) :
    quantumDoubleGroundSpace ℂ G Λ plaq = (pureSystem (𝕜 := ℂ) D Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq D β)
        (-(2 * β * Fintype.card n * Fintype.card P) : ℝ) :=
  quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace plaq β hβ
    (re_trace_le_card hD) fun _ ↦ eq_one_of_re_trace_eq_card hD hχ

variable (D) in
/-- **The gauge-invariant ground space of the magnetic Hamiltonian of a faithful unitary
representation is the ground space of the quantum double**, for `β > 0`. Source:
arXiv:1409.3085v2, lines 600–605. -/
theorem quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_injective (hβ : 0 < β)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hinj : Function.Injective D) :
    quantumDoubleGroundSpace ℂ G Λ plaq = (pureSystem (𝕜 := ℂ) D Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq D β)
        (-(2 * β * Fintype.card n * Fintype.card P) : ℝ) :=
  quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian plaq D β hβ hD
    ((injective_iff_trace_eq_card hD).1 hinj)

variable [Finite G]

omit [Fintype P] in
/-- The ground space of the quantum double is not zero: it contains the sum of the configurations
gauge equivalent to the trivial one. -/
theorem quantumDoubleGroundSpace_ne_bot : quantumDoubleGroundSpace ℂ G Λ plaq ≠ ⊥ := by
  classical
  have hflat : IsFlat plaq (1 : E → G) := fun i ↦ Lattice.Path.holonomy_one _
  intro hbot
  have hmem := equivFun_symm_groundCoeff_mem ℂ plaq fun _ : FlatOrbit G Λ plaq ↦ (1 : ℂ)
  rw [hbot, Submodule.mem_bot] at hmem
  have h := congrArg (fun ψ ↦ (pureBasis ℂ G V E).repr ψ (fun _ ↦ (), 1)) hmem
  simp only [pureBasis_repr_equivFun_symm, groundCoeff, hflat, dite_true, map_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h
  exact one_ne_zero h

omit [DecidableEq G] in
/-- **The least eigenvalue `-2βn|P|` of the magnetic Hamiltonian is attained in the
gauge-invariant sector**, under the hypotheses of
`LGT.GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace`. -/
theorem physical_inf_eigenspace_magneticHamiltonian_ne_bot (hβ : 0 < β)
    (hle : ∀ h, (D h).trace.re ≤ Fintype.card n)
    (hone : ∀ h, (D h).trace.re = Fintype.card n → h = 1) :
    (pureSystem (𝕜 := ℂ) D Λ).physical ⊓ Module.End.eigenspace (magneticHamiltonian plaq D β)
      (-(2 * β * Fintype.card n * Fintype.card P) : ℝ) ≠ ⊥ := by
  classical
  rw [← quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace plaq β hβ hle hone]
  exact quantumDoubleGroundSpace_ne_bot plaq

end GroundSpace

/-! ### The regular representation -/

section Regular

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The regular representation is the permutation matrix of left multiplication. -/
theorem regularRep_eq_permMatrix (g : G) :
    regularRep ℂ G g = (Equiv.mulLeft g⁻¹).permMatrix ℂ := by
  ext a b
  simp [regularRep, Equiv.Perm.permMatrix, inv_mul_eq_iff_eq_mul]

/-- The regular representation is unitary. -/
theorem regularRep_mem_unitaryGroup (g : G) : regularRep ℂ G g ∈ Matrix.unitaryGroup G ℂ := by
  rw [regularRep_eq_permMatrix]
  exact Equiv.Perm.permMatrix_mem_unitaryGroup _

/-- **The regular representation is faithful.** Its character `|G| δ_{g,1}` attains the dimension
`|G|` only at the identity. Source: arXiv:1409.3085v2, lines 581–583. -/
theorem regularRep_injective : Function.Injective (regularRep ℂ G) := by
  refine (injective_iff_trace_eq_card (regularRep_mem_unitaryGroup G)).2 fun h hh ↦ ?_
  rw [trace_regularRep] at hh
  by_contra h1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hh
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 hh.symm)

variable {G} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) {β : ℝ}

/-- **The magnetic Hamiltonian of the regular representation**: its gauge-invariant ground space
is the ground space of the quantum double, for `β > 0`. Source: arXiv:1409.3085v2, lines
581–583 and 600–605. -/
theorem quantumDoubleGroundSpace_eq_physical_inf_eigenspace_regularRep (hβ : 0 < β) :
    quantumDoubleGroundSpace ℂ G Λ plaq = (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq (regularRep ℂ G) β)
        (-(2 * β * Fintype.card G * Fintype.card P) : ℝ) :=
  quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_injective plaq _ β hβ
    (regularRep_mem_unitaryGroup G) (regularRep_injective G)

end Regular

end GroupElement

end LGT

end
