/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The link in the representation basis, and its truncations

In the representation basis the link space of a gauge theory is `⊕_J V_J ⊗ V_J^*`, with states
`|J M M'⟩`; it is realized here as families `Ψ = (Ψ_J)_J` of square matrices, one block for
every irreducible representation `J` in a finite set. The left and right translations act on the
block `J` by `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` and `Ψ_J ↦ Ψ_J D_J(g)ᵀ`.

The link variable of a representation `j` is a sum over pairs of blocks, `J → K`, of
operators `Ψ_J ↦ φ^m_{JK} Ψ_J ψ^{m'}_{JK}` built from the Clebsch–Gordan coefficients of
`J ⊗ j → K` (arXiv:1409.3085v2, Proposition 3, `CGS`; arXiv:1503.02312v2, `USum`). The
transformation laws of the link variable hold block by block: each pair `(J, K)` satisfies them on
its own as soon as `φ_{JK}` and `ψ_{JK}` intertwine the representations. Hence any truncation,
which keeps only the blocks `J ≤ J_max`, and any reweighting of the pairs, is again a gauge link.
This is the argument of the sources for the gauge invariance of truncated theories, here proved
for arbitrary intertwiners (`LGT.RepBasis.Coupling`), so it needs no explicit Clebsch–Gordan
coefficients.

The file also computes `Tr(U† U) = Σ_{m m'} U_{m'm}† U_{m'm}` for a coupling whose intertwiners
are orthonormal up to the factors `r_{JK}` (for Clebsch–Gordan coefficients,
`r_{JK} = dim K / dim J` and `|c_{JK}|² = dim J / dim K`): on the block `J` it is
`Σ_K |c_{JK}|² r_{JK}²`, the sum running over the blocks `K` that the coupling keeps. For the
Clebsch–Gordan weights this is `Σ_K dim K / dim J`, which equals `dim j` exactly when no `K` in
`J ⊗ j` is truncated away. For `j ≥ 1` this fails on every block with `J > J_max - j`, not only on
`J = J_max` as the sources state; see `docs/paper-gaps/zb14_truncated_trace.tex`.

## Main definitions

* `LGT.RepBasis.blockOp` — the operator `Ψ ↦ (Σ_J a_{JK} Ψ_J b_{JK})_K`.
* `LGT.RepBasis.Coupling` — intertwiners for the link variable and its reverse.
* `LGT.RepBasis.Coupling.gaugeLink` — the link in the representation basis, a gauge link.
* `LGT.RepBasis.Coupling.restrict` — the truncation to a set of blocks.

## Main results

* `LGT.RepBasis.Coupling.gaugeLink` — every coupling, in particular every truncation, gives a
  gauge link.
* `LGT.RepBasis.Coupling.trace_Urev_mul_U` — the trace `Tr(U† U)` block by block.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)]

variable (d) in
/-- The link space `⊕_J V_J ⊗ V_J^*`: one square matrix for every block. -/
abbrev Space := ∀ J, Matrix (d J) (d J) ℂ

/-- The operator `Ψ ↦ (Σ_J a_{JK} Ψ_J b_{JK})_K`, a sum of maps from the block `J` to the
block `K`. -/
def blockOp (a : ∀ J K, Matrix (d K) (d J) ℂ) (b : ∀ J K, Matrix (d J) (d K) ℂ) :
    Module.End ℂ (Space d) where
  toFun Ψ := fun K ↦ (∑ J, a J K * Ψ J * b J K : Matrix (d K) (d K) ℂ)
  map_add' Ψ Φ := by
    funext K
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z Ψ := by
    funext K
    simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]

omit [∀ J, DecidableEq (d J)] in
@[simp]
theorem blockOp_apply (a : ∀ J K, Matrix (d K) (d J) ℂ) (b : ∀ J K, Matrix (d J) (d K) ℂ)
    (Ψ : Space d) (K : ι) : blockOp a b Ψ K = ∑ J, a J K * Ψ J * b J K :=
  rfl

omit [∀ J, DecidableEq (d J)] in
theorem sum_smul_blockOp_left {n : Type*} [Fintype n] (z : n → ℂ)
    (a : n → ∀ J K, Matrix (d K) (d J) ℂ) (b : ∀ J K, Matrix (d J) (d K) ℂ) :
    ∑ i, z i • blockOp (a i) b = blockOp (fun J K ↦ ∑ i, z i • a i J K) b := by
  refine LinearMap.ext fun Ψ ↦ funext fun K ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    blockOp_apply, Finset.smul_sum, Matrix.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_comm]

omit [∀ J, DecidableEq (d J)] in
theorem sum_smul_blockOp_right {n : Type*} [Fintype n] (z : n → ℂ)
    (a : ∀ J K, Matrix (d K) (d J) ℂ) (b : n → ∀ J K, Matrix (d J) (d K) ℂ) :
    ∑ i, z i • blockOp a (b i) = blockOp a (fun J K ↦ ∑ i, z i • b i J K) := by
  refine LinearMap.ext fun Ψ ↦ funext fun K ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    blockOp_apply, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_comm]

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- The left translations: `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` on every block. -/
def leftHom : G →* Module.End ℂ (Space d) where
  toFun g :=
    { toFun Ψ J := (D J g⁻¹)ᵀ * Ψ J
      map_add' Ψ Φ := by funext J; simp [Matrix.mul_add]
      map_smul' z Ψ := by funext J; simp }
  map_one' := by
    refine LinearMap.ext fun Ψ ↦ funext fun J ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun Ψ ↦ funext fun J ↦ ?_
    simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The right translations: `Ψ_J ↦ Ψ_J D_J(g)ᵀ` on every block. -/
def rightHom : G →* Module.End ℂ (Space d) where
  toFun g :=
    { toFun Ψ J := Ψ J * (D J g)ᵀ
      map_add' Ψ Φ := by funext J; simp [Matrix.add_mul]
      map_smul' z Ψ := by funext J; simp }
  map_one' := by
    refine LinearMap.ext fun Ψ ↦ funext fun J ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun Ψ ↦ funext fun J ↦ ?_
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype ι] in
@[simp]
theorem leftHom_apply (g : G) (Ψ : Space d) (J : ι) : leftHom D g Ψ J = (D J g⁻¹)ᵀ * Ψ J :=
  rfl

omit [Fintype ι] in
@[simp]
theorem rightHom_apply (g : G) (Ψ : Space d) (J : ι) : rightHom D g Ψ J = Ψ J * (D J g)ᵀ :=
  rfl

/-- The left translations move through a block operator when its left factors intertwine. -/
theorem leftHom_mul_blockOp (g : G) {a a' : ∀ J K, Matrix (d K) (d J) ℂ}
    (b : ∀ J K, Matrix (d J) (d K) ℂ)
    (h : ∀ J K, (D K g⁻¹)ᵀ * a J K = a' J K * (D J g⁻¹)ᵀ) :
    leftHom D g * blockOp a b = blockOp a' b * leftHom D g := by
  refine LinearMap.ext fun Ψ ↦ funext fun K ↦ ?_
  simp only [Module.End.mul_apply, leftHom_apply, blockOp_apply, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (a' J K)]

/-- The right translations move through a block operator when its right factors intertwine. -/
theorem rightHom_mul_blockOp (g : G) (a : ∀ J K, Matrix (d K) (d J) ℂ)
    {b b' : ∀ J K, Matrix (d J) (d K) ℂ} (h : ∀ J K, b J K * (D K g)ᵀ = (D J g)ᵀ * b' J K) :
    rightHom D g * blockOp a b = blockOp a b' * rightHom D g := by
  refine LinearMap.ext fun Ψ ↦ funext fun K ↦ ?_
  simp only [Module.End.mul_apply, rightHom_apply, blockOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

omit [Fintype ι] in
theorem commute_leftHom_rightHom (g h : G) : Commute (leftHom D g) (rightHom D h) := by
  refine LinearMap.ext fun Ψ ↦ funext fun J ↦ ?_
  simp [Matrix.mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Intertwiners for the link variable of a representation `Dj`**: for every pair of blocks
`J → K`, maps `φ^m_{JK}` and `ψ^m_{JK}` for the link variable, and `φ'^m_{JK}`, `ψ'^m_{JK}` for the
reverse link variable, with the intertwining relations that make the pair satisfy the
transformation laws on its own. For `SU(2)` they are built from the Clebsch–Gordan coefficients
of `J ⊗ j → K` (arXiv:1409.3085v2, `CGS`). -/
structure Coupling (Dj : G →* Matrix n n ℂ) where
  /-- The left factors of the link variable. -/
  φ : n → ∀ J K, Matrix (d K) (d J) ℂ
  /-- The right factors of the link variable. -/
  ψ : n → ∀ J K, Matrix (d J) (d K) ℂ
  /-- The left factors of the reverse link variable. -/
  φ' : n → ∀ J K, Matrix (d K) (d J) ℂ
  /-- The right factors of the reverse link variable. -/
  ψ' : n → ∀ J K, Matrix (d J) (d K) ℂ
  φ_eq : ∀ g J K m, (D K g⁻¹)ᵀ * φ m J K = (∑ i, Dj g⁻¹ m i • φ i J K) * (D J g⁻¹)ᵀ
  ψ_eq : ∀ g J K m, ψ m J K * (D K g)ᵀ = (D J g)ᵀ * ∑ i, Dj g i m • ψ i J K
  φ'_eq : ∀ g J K m, (D K g⁻¹)ᵀ * φ' m J K = (∑ i, Dj g i m • φ' i J K) * (D J g⁻¹)ᵀ
  ψ'_eq : ∀ g J K m, ψ' m J K * (D K g)ᵀ = (D J g)ᵀ * ∑ i, Dj g⁻¹ m i • ψ' i J K

namespace Coupling

variable {D} {Dj : G →* Matrix n n ℂ} (C : Coupling D Dj)

/-- The link variable `U_{mm'} Ψ = (Σ_J φ^m_{JK} Ψ_J ψ^{m'}_{JK})_K`. -/
def U (m m' : n) : Module.End ℂ (Space d) :=
  blockOp (C.φ m) (C.ψ m')

/-- The reverse link variable `U'_{mm'} Ψ = (Σ_J φ'^{m'}_{JK} Ψ_J ψ'^m_{JK})_K`; for the adjoint
coupling it is `(U_{m'm})†`. -/
def Urev (m m' : n) : Module.End ℂ (Space d) :=
  blockOp (C.φ' m') (C.ψ' m)

/-- **The link in the representation basis is a gauge link**: the transformation laws hold
because they hold for every pair of blocks. Source: arXiv:1409.3085v2, lines 460–493 and
569–573. -/
def gaugeLink : GaugeLink Dj (Module.End ℂ (Space d)) where
  left := (leftHom D).toHomUnits
  right := (rightHom D).toHomUnits
  left_right_commute g h := Units.ext (commute_leftHom_rightHom D g h)
  U := Matrix.of C.U
  Urev := Matrix.of C.Urev
  left_U g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, U]
    rw [leftHom_mul_blockOp D g _ (fun J K ↦ C.φ_eq g J K _), sum_smul_blockOp_left]
  right_U g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, U]
    rw [rightHom_mul_blockOp D g _ (fun J K ↦ C.ψ_eq g J K _), sum_smul_blockOp_right]
  left_Urev g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Urev]
    rw [leftHom_mul_blockOp D g _ (fun J K ↦ C.φ'_eq g J K _), sum_smul_blockOp_left]
  right_Urev g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Urev]
    rw [rightHom_mul_blockOp D g _ (fun J K ↦ C.ψ'_eq g J K _), sum_smul_blockOp_right]

/-- **The truncation of a coupling** to the pairs of blocks in `S`, for instance the pairs with
`J, K ≤ J_max`, with any weights `c_{JK}`: it is again a coupling, so the truncated link is a
gauge link. Source: arXiv:1409.3085v2, lines 569–573; arXiv:1503.02312v2, lines 2238–2245. -/
def restrict (S : ι → ι → Prop) [∀ J K, Decidable (S J K)] (c : ι → ι → ℂ) : Coupling D Dj where
  φ m J K := if S J K then c J K • C.φ m J K else 0
  ψ m J K := if S J K then C.ψ m J K else 0
  φ' m J K := if S J K then c J K • C.φ' m J K else 0
  ψ' m J K := if S J K then C.ψ' m J K else 0
  φ_eq g J K m := by
    split_ifs
    · simp only [Matrix.mul_smul, C.φ_eq, Finset.smul_sum, Matrix.sum_mul, Matrix.smul_mul,
        smul_comm (c J K)]
    · simp
  ψ_eq g J K m := by
    split_ifs
    · exact C.ψ_eq g J K m
    · simp
  φ'_eq g J K m := by
    split_ifs
    · simp only [Matrix.mul_smul, C.φ'_eq, Finset.smul_sum, Matrix.sum_mul, Matrix.smul_mul,
        smul_comm (c J K)]
    · simp
  ψ'_eq g J K m := by
    split_ifs
    · exact C.ψ'_eq g J K m
    · simp

/-- **`Tr(U† U)` block by block.** Let the reverse link variable be the adjoint of the link
variable, `φ'^m_{JK} = (φ^m_{KJ})†` and `ψ'^m_{JK} = (ψ^m_{KJ})†`, and let the intertwiners be
orthonormal up to factors: `Σ_m φ^{m†}_{J'K} φ^m_{JK} = δ_{JJ'} r_{JK}` and
`Σ_m ψ^m_{JK} ψ^{m†}_{JK} = r'_{JK}`. Then `Σ_{m m'} U'_{mm'} U_{m'm}` multiplies the block `J` by
`Σ_K r_{JK} r'_{JK}`, the sum running over all blocks `K` that the coupling keeps. For
Clebsch–Gordan coefficients with the weights `√(dim J / dim K)` of `USum`, `r_{JK} r'_{JK} =
dim K / dim J`. Source: arXiv:1409.3085v2, `trace`, line 720; arXiv:1503.02312v2, line 2248. -/
theorem trace_Urev_mul_U (C : Coupling D Dj)
    (hφ' : ∀ m J K, C.φ' m J K = (C.φ m K J)ᴴ) (hψ' : ∀ m J K, C.ψ' m J K = (C.ψ m K J)ᴴ)
    (r r' : ι → ι → ℂ)
    (hφ : ∀ J K, ∑ m, (C.φ m J K)ᴴ * C.φ m J K = r J K • 1)
    (hφcross : ∀ J J' K, J ≠ J' → ∑ m, (C.φ m J' K)ᴴ * C.φ m J K = 0)
    (hψ : ∀ J K, ∑ m, C.ψ m J K * (C.ψ m J K)ᴴ = r' J K • 1) (Ψ : Space d) (J : ι) :
    (∑ m, ∑ m', C.Urev m m' * C.U m' m) Ψ J = (∑ K, r J K * r' J K) • Ψ J := by
  classical
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, Coupling.U,
    Coupling.Urev, blockOp_apply, hφ', hψ', Matrix.mul_sum, Matrix.sum_mul]
  -- move the sum over `m'` innermost, next to the two factors `φ`
  have key : ∀ m K J', (∑ m', (C.φ m' J K)ᴴ * (C.φ m' J' K * Ψ J' * C.ψ m J' K) *
      (C.ψ m J K)ᴴ) = if J' = J then r J K • (Ψ J * C.ψ m J K * (C.ψ m J K)ᴴ) else 0 := by
    intro m K J'
    have : (∑ m', (C.φ m' J K)ᴴ * (C.φ m' J' K * Ψ J' * C.ψ m J' K) * (C.ψ m J K)ᴴ) =
        (∑ m', (C.φ m' J K)ᴴ * C.φ m' J' K) * Ψ J' * C.ψ m J' K * (C.ψ m J K)ᴴ := by
      simp only [Matrix.sum_mul, Matrix.mul_assoc]
    rw [this]
    split_ifs with h
    · subst h
      rw [hφ, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    · rw [hφcross J' J K h, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  calc ∑ m, ∑ m', ∑ K, ∑ J', (C.φ m' J K)ᴴ * (C.φ m' J' K * Ψ J' * C.ψ m J' K) *
        (C.ψ m J K)ᴴ
      = ∑ m, ∑ K, ∑ J', ∑ m', (C.φ m' J K)ᴴ * (C.φ m' J' K * Ψ J' * C.ψ m J' K) *
        (C.ψ m J K)ᴴ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ K, r J K • (Ψ J * C.ψ m J K * (C.ψ m J K)ᴴ) := by
        simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ K, r J K • (Ψ J * ∑ m, C.ψ m J K * (C.ψ m J K)ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [← Finset.smul_sum, Matrix.mul_sum]
        simp only [Matrix.mul_assoc]
    _ = (∑ K, r J K * r' J K) • Ψ J := by
        simp only [hψ, Matrix.mul_smul, Matrix.mul_one, smul_smul, Finset.sum_smul]

end Coupling

end RepBasis

end LGT

end
