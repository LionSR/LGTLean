/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import LGTLean.Net.BasisInner
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The link in the representation basis, and its truncations

In the representation basis the link space of a gauge theory is `⊕_J V_J ⊗ V_J^*`, with states
`|J M M'⟩`; it is realized here as finitely supported families `Ψ = (Ψ_J)_J` of square matrices,
one block for every irreducible representation `J` of an arbitrary, possibly infinite, index set.
For a compact group such as `SU(2)`, with `J` ranging over all irreducible representations, this
is the untruncated link space, on finitely supported wave functions. The left and right
translations act on the block `J` by `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` and `Ψ_J ↦ Ψ_J D_J(g)ᵀ`.

The link variable of a representation `j` is a sum over pairs of blocks, `J → K`, of
operators `Ψ_J ↦ φ^m_{JK} Ψ_J ψ^{m'}_{JK}` built from the Clebsch–Gordan coefficients of
`J ⊗ j → K` (arXiv:1409.3085v2, Proposition 3, `CGS`; arXiv:1503.02312v2, `USum`). Every block
`J` is coupled to the finitely many blocks `K` that occur in `J ⊗ j`, for `SU(2)` and `j = ½` the
blocks `J ± ½`. The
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

* `LGT.RepBasis.unitBasis` — the matrix units of the blocks, a basis of the link space.
* `LGT.RepBasis.stateBasis` — the product basis of a state space with matter from bases of the
  matter and of the blocks.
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

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

variable (d) in
/-- The link space `⊕_J V_J ⊗ V_J^*`: finitely supported families of square matrices, one block
for every irreducible representation. -/
abbrev Space := Π₀ J, Matrix (d J) (d J) ℂ

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem sum_single_apply (s : Finset ι) (Y : ∀ K, Matrix (d K) (d K) ℂ) (K : ι) :
    (∑ K' ∈ s, DFinsupp.single K' (Y K') : Space d) K = if K ∈ s then Y K else 0 := by
  rw [DFinsupp.finsetSum_apply]
  split_ifs with hK
  · rw [Finset.sum_eq_single_of_mem K hK fun K' _ hK' ↦ DFinsupp.single_eq_of_ne (Ne.symm hK'),
      DFinsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun K' hK' ↦
      DFinsupp.single_eq_of_ne fun h ↦ hK (h ▸ hK')

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem ext_single {X Y : Module.End ℂ (Space d)}
    (h : ∀ J (Ψ : Matrix (d J) (d J) ℂ) K, X (DFinsupp.single J Ψ) K = Y (DFinsupp.single J Ψ) K) :
    X = Y :=
  DFinsupp.lhom_ext fun J Ψ ↦ DFinsupp.ext (h J Ψ)

/-- The map of the block `J` to the blocks `K ∈ nbr J`, `Ψ_J ↦ (a_{JK} Ψ_J b_{JK})_K`. -/
def blockMap (nbr : ι → Finset ι) (a : ∀ J K, Matrix (d K) (d J) ℂ)
    (b : ∀ J K, Matrix (d J) (d K) ℂ) (J : ι) : Matrix (d J) (d J) ℂ →ₗ[ℂ] Space d where
  toFun X := ∑ K ∈ nbr J, DFinsupp.single K (a J K * X * b J K)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, DFinsupp.single_add, Finset.sum_add_distrib]
  map_smul' z X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, DFinsupp.single_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- The operator `Ψ ↦ (Σ_J a_{JK} Ψ_J b_{JK})_K`, a sum of maps from the block `J` to the blocks
`K ∈ nbr J`. -/
def blockOp (nbr : ι → Finset ι) (a : ∀ J K, Matrix (d K) (d J) ℂ)
    (b : ∀ J K, Matrix (d J) (d K) ℂ) : Module.End ℂ (Space d) :=
  DFinsupp.lsum ℕ (blockMap nbr a b)

omit [∀ J, DecidableEq (d J)] in
theorem blockOp_single (nbr : ι → Finset ι) (a : ∀ J K, Matrix (d K) (d J) ℂ)
    (b : ∀ J K, Matrix (d J) (d K) ℂ) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    blockOp nbr a b (DFinsupp.single J X) =
      ∑ K ∈ nbr J, DFinsupp.single K (a J K * X * b J K) := by
  rw [blockOp, DFinsupp.lsum_single]
  rfl

omit [∀ J, DecidableEq (d J)] in
@[simp]
theorem blockOp_single_apply (nbr : ι → Finset ι) (a : ∀ J K, Matrix (d K) (d J) ℂ)
    (b : ∀ J K, Matrix (d J) (d K) ℂ) (J : ι) (X : Matrix (d J) (d J) ℂ) (K : ι) :
    blockOp nbr a b (DFinsupp.single J X) K = if K ∈ nbr J then a J K * X * b J K else 0 := by
  rw [blockOp, DFinsupp.lsum_single]
  exact sum_single_apply _ (fun K ↦ a J K * X * b J K) K

omit [∀ J, DecidableEq (d J)] in
/-- The product of two block operators on one block, through the intermediate blocks `K`. -/
theorem blockOp_mul_blockOp_single_apply (nbr : ι → Finset ι)
    (a a' : ∀ J K, Matrix (d K) (d J) ℂ) (b b' : ∀ J K, Matrix (d J) (d K) ℂ) (J : ι)
    (X : Matrix (d J) (d J) ℂ) (L : ι) :
    (blockOp nbr a b * blockOp nbr a' b') (DFinsupp.single J X) L =
      ∑ K ∈ nbr J, if L ∈ nbr K then a K L * (a' J K * X * b' J K) * b K L else 0 := by
  rw [mul_apply_eq_comp, blockOp_single, map_sum, DFinsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun K _ ↦ blockOp_single_apply nbr a b K _ L

omit [∀ J, DecidableEq (d J)] in
theorem sum_smul_blockOp_left {n : Type*} [Fintype n] (nbr : ι → Finset ι) (z : n → ℂ)
    (a : n → ∀ J K, Matrix (d K) (d J) ℂ) (b : ∀ J K, Matrix (d J) (d K) ℂ) :
    ∑ i, z i • blockOp nbr (a i) b = blockOp nbr (fun J K ↦ ∑ i, z i • a i J K) b := by
  refine ext_single fun J X K ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, DFinsupp.finsetSum_apply,
    DFinsupp.smul_apply, blockOp_single_apply, Matrix.sum_mul, Matrix.smul_mul]
  split_ifs <;> simp

omit [∀ J, DecidableEq (d J)] in
theorem sum_smul_blockOp_right {n : Type*} [Fintype n] (nbr : ι → Finset ι) (z : n → ℂ)
    (a : ∀ J K, Matrix (d K) (d J) ℂ) (b : n → ∀ J K, Matrix (d J) (d K) ℂ) :
    ∑ i, z i • blockOp nbr a (b i) = blockOp nbr a (fun J K ↦ ∑ i, z i • b i J K) := by
  refine ext_single fun J X K ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, DFinsupp.finsetSum_apply,
    DFinsupp.smul_apply, blockOp_single_apply, Matrix.mul_sum, Matrix.mul_smul]
  split_ifs <;> simp

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- The left translations: `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` on every block. -/
def leftHom : G →* Module.End ℂ (Space d) where
  toFun g := DFinsupp.mapRange.linearMap fun J ↦ LinearMap.mulLeft ℂ (D J g⁻¹)ᵀ
  map_one' := by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
    simp [_root_.mul_inv_rev, Matrix.transpose_mul]

/-- The right translations: `Ψ_J ↦ Ψ_J D_J(g)ᵀ` on every block. -/
def rightHom : G →* Module.End ℂ (Space d) where
  toFun g := DFinsupp.mapRange.linearMap fun J ↦ LinearMap.mulRight ℂ (D J g)ᵀ
  map_one' := by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] in
@[simp]
theorem leftHom_apply (g : G) (Ψ : Space d) (J : ι) : leftHom D g Ψ J = (D J g⁻¹)ᵀ * Ψ J := by
  simp [leftHom]

omit [DecidableEq ι] in
@[simp]
theorem rightHom_apply (g : G) (Ψ : Space d) (J : ι) : rightHom D g Ψ J = Ψ J * (D J g)ᵀ := by
  simp [rightHom]

theorem leftHom_single (g : G) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    leftHom D g (DFinsupp.single J X) = DFinsupp.single J ((D J g⁻¹)ᵀ * X) := by
  simp [leftHom, DFinsupp.mapRange_single]

theorem rightHom_single (g : G) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    rightHom D g (DFinsupp.single J X) = DFinsupp.single J (X * (D J g)ᵀ) := by
  simp [rightHom, DFinsupp.mapRange_single]

/-- The left translations move through a block operator when its left factors intertwine. -/
theorem leftHom_mul_blockOp (g : G) (nbr : ι → Finset ι) {a a' : ∀ J K, Matrix (d K) (d J) ℂ}
    (b : ∀ J K, Matrix (d J) (d K) ℂ)
    (h : ∀ J K, (D K g⁻¹)ᵀ * a J K = a' J K * (D J g⁻¹)ᵀ) :
    leftHom D g * blockOp nbr a b = blockOp nbr a' b * leftHom D g := by
  refine ext_single fun J X K ↦ ?_
  simp only [mul_apply_eq_comp, leftHom_single, leftHom_apply, blockOp_single_apply]
  split_ifs
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (a' J K)]
  · simp

/-- The right translations move through a block operator when its right factors intertwine. -/
theorem rightHom_mul_blockOp (g : G) (nbr : ι → Finset ι) (a : ∀ J K, Matrix (d K) (d J) ℂ)
    {b b' : ∀ J K, Matrix (d J) (d K) ℂ} (h : ∀ J K, b J K * (D K g)ᵀ = (D J g)ᵀ * b' J K) :
    rightHom D g * blockOp nbr a b = blockOp nbr a b' * rightHom D g := by
  refine ext_single fun J X K ↦ ?_
  simp only [mul_apply_eq_comp, rightHom_single, rightHom_apply, blockOp_single_apply]
  split_ifs
  · rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  · simp

omit [DecidableEq ι] in
theorem commute_leftHom_rightHom (g h : G) : Commute (leftHom D g) (rightHom D h) := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp [Matrix.mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Intertwiners for the link variable of a representation `Dj`**: for every pair of blocks
`J → K`, maps `φ^m_{JK}` and `ψ^m_{JK}` for the link variable, and `φ'^m_{JK}`, `ψ'^m_{JK}` for the
reverse link variable, with the intertwining relations that make the pair satisfy the
transformation laws on its own. For `SU(2)` they are built from the Clebsch–Gordan coefficients
of `J ⊗ j → K` (arXiv:1409.3085v2, `CGS`). -/
structure Coupling (Dj : G →* Matrix n n ℂ) where
  /-- The finitely many blocks `K` coupled to the block `J`, those occurring in `J ⊗ j`. -/
  nbr : ι → Finset ι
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
  blockOp C.nbr (C.φ m) (C.ψ m')

/-- The reverse link variable `U'_{mm'} Ψ = (Σ_J φ'^{m'}_{JK} Ψ_J ψ'^m_{JK})_K`; for the adjoint
coupling it is `(U_{m'm})†`. -/
def Urev (m m' : n) : Module.End ℂ (Space d) :=
  blockOp C.nbr (C.φ' m') (C.ψ' m)

/-- **The link in the representation basis is a gauge link**: the transformation laws hold
because they hold for every pair of blocks. Source: arXiv:1409.3085v2, lines 458–493 and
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
    rw [leftHom_mul_blockOp D g C.nbr _ (fun J K ↦ C.φ_eq g J K _), sum_smul_blockOp_left]
  right_U g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, U]
    rw [rightHom_mul_blockOp D g C.nbr _ (fun J K ↦ C.ψ_eq g J K _), sum_smul_blockOp_right]
  left_Urev g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Urev]
    rw [leftHom_mul_blockOp D g C.nbr _ (fun J K ↦ C.φ'_eq g J K _), sum_smul_blockOp_left]
  right_Urev g := by
    ext m m' : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [MonoidHom.coe_toHomUnits, Matrix.of_apply, Matrix.mul_apply, liftMatrix_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Urev]
    rw [rightHom_mul_blockOp D g C.nbr _ (fun J K ↦ C.ψ'_eq g J K _), sum_smul_blockOp_right]

/-- The left translation by `g` and the right translation by `h` on a state in the block `J`. -/
theorem gaugeLink_leftRight_single (g h : G) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    (C.gaugeLink.leftRight (g, h) : Module.End ℂ (Space d)) (DFinsupp.single J X) =
      DFinsupp.single J ((D J g⁻¹)ᵀ * (X * (D J h)ᵀ)) := by
  rw [← leftHom_single, ← rightHom_single]
  rfl

/-- **The truncation of a coupling** to the pairs of blocks in `S`, for instance the pairs with
`J, K ≤ J_max`, with any weights `c_{JK}`: it is again a coupling, so the truncated link is a
gauge link. Source: arXiv:1409.3085v2, lines 569–573; arXiv:1503.02312v2, lines 2239–2246. -/
def restrict (S : ι → ι → Prop) [∀ J K, Decidable (S J K)] (c : ι → ι → ℂ) : Coupling D Dj where
  nbr := C.nbr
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
variable, `φ'^m_{JK} = (φ^m_{KJ})†` and `ψ'^m_{JK} = (ψ^m_{KJ})†`, let the coupled blocks be
symmetric (`K` is coupled to `J` exactly when `J` is coupled to `K`), and let the intertwiners be
orthonormal up to factors: `Σ_m φ^{m†}_{J'K} φ^m_{JK} = δ_{JJ'} r_{JK}` and
`Σ_m ψ^m_{JK} ψ^{m†}_{JK} = r'_{JK}`. Then `Σ_{m m'} U'_{mm'} U_{m'm}` multiplies the block `J` by
`Σ_K r_{JK} r'_{JK}`, the sum running over the blocks `K` coupled to `J`. For Clebsch–Gordan
coefficients with the weights `√(dim J / dim K)` of `USum`, `r_{JK} r'_{JK} = dim K / dim J`.
Source: arXiv:1409.3085v2, `trace`, line 720; arXiv:1503.02312v2, line 2248. -/
theorem trace_Urev_mul_U (C : Coupling D Dj)
    (hφ' : ∀ m J K, C.φ' m J K = (C.φ m K J)ᴴ) (hψ' : ∀ m J K, C.ψ' m J K = (C.ψ m K J)ᴴ)
    (hsymm : ∀ J K, K ∈ C.nbr J ↔ J ∈ C.nbr K) (r r' : ι → ι → ℂ)
    (hφ : ∀ J K, ∑ m, (C.φ m J K)ᴴ * C.φ m J K = r J K • 1)
    (hφcross : ∀ J J' K, J ≠ J' → ∑ m, (C.φ m J' K)ᴴ * C.φ m J K = 0)
    (hψ : ∀ J K, ∑ m, C.ψ m J K * (C.ψ m J K)ᴴ = r' J K • 1) (J : ι)
    (X : Matrix (d J) (d J) ℂ) :
    (∑ m, ∑ m', C.Urev m m' * C.U m' m) (DFinsupp.single J X) =
      DFinsupp.single J ((∑ K ∈ C.nbr J, r J K * r' J K) • X) := by
  refine DFinsupp.ext fun J'' ↦ ?_
  have hterm : ∀ m m', (C.Urev m m' * C.U m' m) (DFinsupp.single J X) J'' =
      ∑ K ∈ C.nbr J, if J'' ∈ C.nbr K then (C.φ m' J'' K)ᴴ * (C.φ m' J K * X * C.ψ m J K) *
        (C.ψ m J'' K)ᴴ else 0 := by
    intro m m'
    rw [mul_apply_eq_comp, U, blockOp_single, Urev, map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [blockOp_single_apply, hφ', hψ']
  simp only [LinearMap.sum_apply, DFinsupp.finsetSum_apply, hterm]
  by_cases hJ : J'' = J
  · subst hJ
    rw [DFinsupp.single_eq_same, Finset.sum_smul]
    have hswap : ∀ F : n → n → ι → Matrix (d J'') (d J'') ℂ,
        ∑ m, ∑ m', ∑ K ∈ C.nbr J'', F m m' K = ∑ K ∈ C.nbr J'', ∑ m, ∑ m', F m m' K := by
      intro F
      calc ∑ m, ∑ m', ∑ K ∈ C.nbr J'', F m m' K
          = ∑ m, ∑ K ∈ C.nbr J'', ∑ m', F m m' K :=
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
        _ = ∑ K ∈ C.nbr J'', ∑ m, ∑ m', F m m' K := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hmem : J'' ∈ C.nbr K := (hsymm J'' K).mp hK
    simp only [hmem, ite_true]
    calc ∑ m, ∑ m', (C.φ m' J'' K)ᴴ * (C.φ m' J'' K * X * C.ψ m J'' K) * (C.ψ m J'' K)ᴴ
        = ∑ m, (∑ m', (C.φ m' J'' K)ᴴ * C.φ m' J'' K) * X * (C.ψ m J'' K * (C.ψ m J'' K)ᴴ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Matrix.sum_mul, Matrix.mul_assoc]
      _ = (r J'' K * r' J'' K) • X := by
          simp only [hφ, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_sum, hψ,
            Matrix.mul_smul, Matrix.mul_one, ← Finset.smul_sum, smul_smul]
  · rw [DFinsupp.single_eq_of_ne hJ]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset n))]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    split_ifs
    · calc ∑ m', (C.φ m' J'' K)ᴴ * (C.φ m' J K * X * C.ψ m J K) * (C.ψ m J'' K)ᴴ
          = (∑ m', (C.φ m' J'' K)ᴴ * C.φ m' J K) * X * C.ψ m J K * (C.ψ m J'' K)ᴴ := by
            simp only [Matrix.sum_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hφcross J J'' K (Ne.symm hJ)]; simp
    · simp

end Coupling

/-! ### The basis of matrix units -/

variable (d) in
/-- **The matrix units of the blocks**, `|J, m, n⟩ = E_{mn}` in the block `J`: a basis of the link
space. -/
def unitBasis : Module.Basis (Σ J, d J × d J) ℂ (Space d) :=
  DFinsupp.basis fun J ↦ Matrix.stdBasis ℂ (d J) (d J)

theorem unitBasis_apply (k : Σ J, d J × d J) :
    unitBasis d k = DFinsupp.single k.1 (Matrix.single k.2.1 k.2.2 1) := by
  rw [unitBasis, ManyBody.dfinsuppBasis_apply, Matrix.stdBasis_eq_single]

omit [∀ J, DecidableEq (d J)] in
/-- A block placed in the summand `J` is the combination of the matrix units of that block with
its entries as coefficients. -/
theorem single_eq_sum_unitBasis (J : ι) (X : Matrix (d J) (d J) ℂ) :
    (DFinsupp.single J X : Space d) = ∑ p : d J × d J, X p.1 p.2 • unitBasis d ⟨J, p⟩ := by
  classical
  have h : ∀ Y : Matrix (d J) (d J) ℂ,
      (DFinsupp.single J Y : Space d) = DFinsupp.lsingle (R := ℂ) J Y := fun _ ↦ rfl
  rw [Fintype.sum_prod_type]
  simp only [unitBasis_apply, h, ← map_smul, ← map_sum]
  congr 1
  conv_lhs => rw [matrix_eq_sum_single X]
  simp [Matrix.smul_single]

section StateBasis

open scoped TensorProduct

variable (d) {V E : Type*} (MM : V → Type*) [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

/-- **The product basis of the state space**: the products over the vertices and links of a
basis `bM v` of the matter at every vertex and, on every link, of the union over the blocks `J`
of a basis `bJ J` of the block `V_J ⊗ V_J^*`. For orthonormal `bM v` and `bJ J`,
`ManyBody.basisInner (stateBasis d MM bM bJ)` is the inner product of the state space. -/
def stateBasis [Finite V] [Finite E] {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {κ : ι → Type*} (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ)) :
    Module.Basis ((∀ v, κM v) × (E → Σ J, κ J)) ℂ
      ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :=
  (Basis.piTensorProduct bM).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ DFinsupp.basis bJ)

end StateBasis

end RepBasis

end LGT

end
