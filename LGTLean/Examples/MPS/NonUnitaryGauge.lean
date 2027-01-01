/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BNTExpansion
import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import QICLean.Algebra.Matrix.MatrixReindex
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Algebra.SpinCover.Basic

/-!
# Without canonical form II of the copies the virtual action need not be unitary

Kull, Molnár, Zohar and Cirac write a tensor in canonical form in a basis of normal tensors with a
gauge on every copy (arXiv:1708.00362v2, `eq:BNTexpansion`, lines 430–432),

  `A^i = ⊕_j ⊕_q μ_{j,q} V_{j,q}⁻¹ B_j^i V_{j,q}`,

and state Lemma `thm:InvFieldTensor` (lines 1665–1694) and Theorem `thm:OnlyFieldGaugeGroup`
(line 849, `eq:XStruct1` at line 870) for a tensor in canonical form II (`def:CFII`, lines
404–406), where the transfer map of every normal tensor of the expansion is trace preserving:
the virtual action `X` with `Σ_{i'} 𝓡_{ii'} A^{i'} = A^i X` is then unitary.
`LGTLean/States/BNTExpansionUnitary.lean` proves this when the copies `A_{j,q}` are
left-canonical. This file shows that the hypothesis cannot be dropped: if only the basis tensors
`B_j` are left-canonical (`LGT.MPS.IsLeftCanonicalBNTExpansion`), no unitary `X` need exist.

The example has physical dimension `4`, bond dimension `2`, one basis tensor and one copy:

* `B = ½ (1, σˣ, σᶻ, σᶻσˣ)`, normal (its letters span all `2 × 2` matrices) and left-canonical;
* the copy `C = V⁻¹ B V` with `V = diag(1, 2)`, which is not left-canonical;
* `𝓡` exchanging the letters `0 ↔ 1` and `2 ↔ 3`, and `𝓛` the same with the signs of `σᶻσˣ ↔ σᶻ`
  reversed, so that `𝓡 · B = B σˣ` and `𝓛 · B = σˣ B`; for the group `ℤ₂` the nontrivial
  element acts by `𝓡` and `𝓛`, a unitary representation;
* the matrix product vectors of `C` are invariant under `𝓡 ⊗ 𝓛` on any two neighbouring sites,
  since `𝓡 · C = C X` and `𝓛 · C = X⁻¹ C` with `X = V⁻¹ σˣ V = !![0, 2; 1/2, 0]`.

Since `C^0 = ½ · 1`, any `X'` with `𝓡 · C = C X'` equals `X`, and `X` is not unitary:
`tr(X† X) = 17/4 ≠ 2`. So every hypothesis of
`LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_unitary_of_gauge_invariant` holds except
canonical form II of the copies, and its conclusion fails.

Two auxiliary lemmas mention no gauge theory: `pair_invariant_of_transform` (a transformation law
with `X X' = 1` gives two-site invariance of the matrix product vectors) belongs in TNLean, and
`trace_copyDiagonal` next to `LGT.MPS.copyDiagonal`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `def:CF` (line 396), `def:CFII`
(lines 404–406), `def:BNT` (line 424), `eq:BNTexpansion` (lines 430–432),
`thm:OnlyFieldGaugeGroup` (line 849, `eq:XStruct1` at line 870) and `thm:InvFieldTensor`
(lines 1665–1694).

## Main results

* `LGT.MPS.NonUnitaryGauge.isLeftCanonicalBNTExpansion` — the example is a canonical form in a
  left-canonical basis of normal tensors.
* `LGT.MPS.NonUnitaryGauge.C_not_isLeftCanonical` — its copy is not in canonical form II.
* `LGT.MPS.NonUnitaryGauge.not_mem_unitaryGroup_of_transform` — no virtual action of the copy
  under `𝓡` is unitary.
* `LGT.MPS.NonUnitaryGauge.not_forall_exists_unitary_of_pair_invariant`,
  `LGT.MPS.NonUnitaryGauge.not_forall_exists_unitary_of_gauge_invariant` — the unitarity
  conclusions of `thm:InvFieldTensor` and `thm:OnlyFieldGaugeGroup` fail for canonical forms with
  gauges whose copies are not left-canonical.
-/

open Matrix MPTensor MPSTensor

namespace LGT

namespace MPS

namespace NonUnitaryGauge

/-! ### The basis tensor and its symmetry -/

/-- **The basis tensor** `B = ½ (1, σˣ, σᶻ, σᶻσˣ)`: physical dimension `4`, bond dimension `2`,
the normal tensor `A_j` of `def:BNT` (arXiv:1708.00362v2, line 424). -/
noncomputable def B : MPTensor (Fin 4) (Fin 2) :=
  ![!![1 / 2, 0; 0, 1 / 2], !![0, 1 / 2; 1 / 2, 0], !![1 / 2, 0; 0, -1 / 2],
    !![0, 1 / 2; -1 / 2, 0]]

/-- **The gauge of the copy**, `V = diag(1, 2)`, not a multiple of a unitary: the matrix
`V_{j,q}` of `eq:BNTexpansion` (arXiv:1708.00362v2, lines 430–432). -/
noncomputable def V : GL (Fin 2) ℂ :=
  ⟨!![1, 0; 0, 2], !![1, 0; 0, 1 / 2], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- **The physical action `𝓡`** of the nontrivial element of `ℤ₂`, exchanging the letters
`0 ↔ 1` and `2 ↔ 3` (arXiv:1708.00362v2, `def:BBSymm`, lines 644–651). -/
def R : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- **The physical action `𝓛`** of the nontrivial element of `ℤ₂` on the right neighbour
(arXiv:1708.00362v2, `def:BBSymm`, lines 644–651). -/
def L : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

/-- `B` is left-canonical, `Σ_i (B^i)† B^i = 1`: the trace preservation of canonical form II
(arXiv:1708.00362v2, `def:CFII`, lines 404–406) for the basis tensor. -/
theorem B_isLeftCanonical : IsLeftCanonical B := by
  change ∑ i, (B i)ᴴ * B i = 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [B, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sum_apply,
      map_ofNat]

/-- The letters of `B` span all `2 × 2` matrices. -/
theorem B_isInjective : Kraus.IsInjective B := by
  refine Submodule.eq_top_of_forall_single_mem _ fun a b ↦ ?_
  have h : ∀ k, B k ∈ Submodule.span ℂ (Set.range B) := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  fin_cases a <;> fin_cases b
  · convert Submodule.add_mem _ (h 0) (h 2) using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  · convert Submodule.add_mem _ (h 1) (h 3) using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  · convert Submodule.sub_mem _ (h 1) (h 3) using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  · convert Submodule.sub_mem _ (h 0) (h 2) using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]

/-- `B` is a normal tensor, as the basis tensors of `def:BNT` are (arXiv:1708.00362v2,
line 424). -/
theorem B_isNormalTensor : IsNormalTensor B :=
  isNormalTensor_of_isNormal_leftCanonical B B_isInjective.isNormal B_isLeftCanonical

/-- `𝓡 · B = B σˣ` (arXiv:1708.00362v2, `eq:BLRTransformation`, line 1675). -/
theorem sum_R_smul_B (i : Fin 4) : ∑ j, R i j • B j = B i * SpinCover.pauli 0 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [R, B, SpinCover.pauli_zero, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sum_apply]

/-- `𝓛 · B = (σˣ)⁻¹ B = σˣ B` (arXiv:1708.00362v2, `eq:BLRTransformation`, line 1675). -/
theorem sum_L_smul_B (i : Fin 4) : ∑ j, L i j • B j = SpinCover.pauli 0 * B i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [L, B, SpinCover.pauli_zero, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sum_apply]

/-! ### The canonical form with one gauged copy -/

/-- **The sector decomposition**: one basis tensor `B` with one copy of weight `1`
(arXiv:1708.00362v2, `eq:BNTexpansion`, lines 430–432, with `m = r_1 = 1`). -/
noncomputable abbrev P : SectorDecomposition (Fin 4) where
  basisCount := 1
  basisDim := fun _ ↦ 2
  basis := fun _ ↦ B
  sectors :=
    { copies := fun _ ↦ 1
      copies_pos := fun _ ↦ Nat.one_pos
      weight := fun _ _ ↦ 1
      weight_ne_zero := fun _ _ ↦ one_ne_zero }

/-- **The copy** `C = V⁻¹ B V`, the normal tensor `A_{1,1}` of `eq:BNTexpansion`
(arXiv:1708.00362v2, lines 430–432). -/
noncomputable def C : MPTensor (Fin 4) (Fin 2) :=
  fun i ↦ (↑V⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * B i * (V : Matrix (Fin 2) (Fin 2) ℂ)

/-- The family of copies of `P`: the single copy `C`. -/
noncomputable def A : (p : Σ j, Fin (P.copies j)) → MPTensor (Fin 4) (Fin (P.basisDim p.1)) :=
  fun _ ↦ C

/-- **The example is a canonical form in a left-canonical basis of normal tensors**: `B` is a
normal, left-canonical basis of normal tensors (`def:BNT`, arXiv:1708.00362v2, line 424) of the
copy `C = V⁻¹ B V` (`eq:BNTexpansion`, lines 430–432). -/
theorem isLeftCanonicalBNTExpansion : IsLeftCanonicalBNTExpansion P A where
  basisCount_pos := Nat.one_pos
  isBNT :=
    { basis_normal := fun _ ↦ B_isNormalTensor
      existsUnique := fun _ ↦ ⟨0, ⟨rfl, V⁻¹, 1, by simp, fun i ↦ by rw [one_smul, inv_inv]; rfl⟩,
        fun j _ ↦ Subsingleton.elim j 0⟩ }
  isPhaseGaugeOf := fun _ ↦ ⟨rfl, V⁻¹, 1, by simp, fun i ↦ by rw [one_smul, inv_inv]; rfl⟩
  basis_left_canonical := fun _ ↦ B_isLeftCanonical

/-- **The copy is not in canonical form II**: `Σ_i (C^i)† C^i = diag(5/8, 5/2) ≠ 1`, so the
transfer map of the normal tensor `C` is not trace preserving (arXiv:1708.00362v2, `def:CFII`,
lines 404–406). This is the hypothesis `hA` of
`LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_unitary_of_gauge_invariant`. -/
theorem C_not_isLeftCanonical : ¬ IsLeftCanonical C := by
  intro h
  have h00 := congrFun (congrFun (show ∑ i, (C i)ᴴ * C i = 1 from h) 0) 0
  norm_num [C, B, V, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sum_apply,
    map_ofNat] at h00

/-- **The virtual action of the copy**, `X = V⁻¹ σˣ V`, as the block-diagonal matrix
`⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}` (arXiv:1708.00362v2, `eq:XStruct1`, line 870, in the gauge of
`eq:BNTexpansion`, lines 430–432). -/
noncomputable def X : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ :=
  copyDiagonal P fun _ ↦ (↑V⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * SpinCover.pauli 0 *
      (V : Matrix (Fin 2) (Fin 2) ℂ)

/-- `𝓡 · A = A X` (arXiv:1708.00362v2, `eq:BLRTransformation`, line 1675). -/
theorem sum_R_smul_copySum (i : Fin 4) : ∑ j, R i j • copySum P A j = copySum P A i * X :=
  sum_smul_copySum_eq_mul_copyDiagonal R _ (fun _ i ↦ by
    have h := sum_smul_phase_conj_eq_mul R B (SpinCover.pauli 0) V 1 sum_R_smul_B i
    simp only [one_smul] at h
    exact h) i

/-- `𝓛 · A = X A = X⁻¹ A` (arXiv:1708.00362v2, `eq:BLRTransformation`, line 1675). -/
theorem sum_L_smul_copySum (i : Fin 4) : ∑ j, L i j • copySum P A j = X * copySum P A i :=
  sum_smul_copySum_eq_copyDiagonal_mul L _ (fun _ i ↦ by
    have h := sum_smul_phase_conj_eq_mul_left L B (SpinCover.pauli 0) V 1 sum_L_smul_B i
    simp only [one_smul] at h
    exact h) i

/-- `X² = 1`. -/
theorem X_mul_X : X * X = 1 := by
  rw [X, copyDiagonal_mul]
  convert copyDiagonal_one (P := P) using 2 with p
  have hx : SpinCover.pauli 0 * SpinCover.pauli 0 = 1 := SpinCover.pauli_mul_eq 0 0
  simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  rw [← Matrix.mul_assoc (SpinCover.pauli 0), hx, Matrix.one_mul, Units.inv_mul]

/-- **A transformation law gives two-site invariance.** If `Σ_{i'} 𝓡_{ii'} T^{i'} = T^i Z` and
`Σ_{i'} 𝓛_{ii'} T^{i'} = Z' T^i` with `Z Z' = 1`, then `𝓡 ⊗ 𝓛` on the first two sites fixes the
matrix product vectors of `T` at every length: the converse direction of
arXiv:1708.00362v2, `thm:InvFieldTensor` (lines 1665–1694). -/
theorem pair_invariant_of_transform {α : Type*} [Fintype α] {D : ℕ} (T : MPTensor α (Fin D))
    (R L : Matrix α α ℂ) (Z Z' : Matrix (Fin D) (Fin D) ℂ)
    (hR : ∀ i, ∑ j, R i j • T j = T i * Z) (hL : ∀ i, ∑ j, L i j • T j = Z' * T i)
    (hZ : Z * Z' = 1) (n : ℕ) (i k : α) (w : Fin n → α) :
    ∑ j, ∑ l, R i j * L k l * mpv T (Fin.cons j (Fin.cons l w)) =
      mpv T (Fin.cons i (Fin.cons k w)) := by
  simp only [mpv_eq, coeff_eq, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    Kraus.evalWord_cons]
  set E := Kraus.evalWord T (List.ofFn w)
  calc ∑ j, ∑ l, R i j * L k l * trace (T j * (T l * E))
      = trace ((∑ j, R i j • T j) * ((∑ l, L k l • T l) * E)) := by
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ = trace (T i * (T k * E)) := by
        rw [hR, hL]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Z, hZ, Matrix.one_mul]

/-- **The matrix product vectors of the example are invariant under `𝓡 ⊗ 𝓛`** on the first two
sites, at every length (arXiv:1708.00362v2, `def:BBSymm`, lines 644–651, and the hypothesis of
`thm:InvFieldTensor`, lines 1665–1694). -/
theorem pair_invariant (n : ℕ) (i k : Fin 4) (w : Fin n → Fin 4) :
    ∑ j, ∑ l, R i j * L k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
      mpv (copySum P A) (Fin.cons i (Fin.cons k w)) :=
  pair_invariant_of_transform _ R L X X sum_R_smul_copySum sum_L_smul_copySum X_mul_X n i k w

/-! ### No virtual action is unitary -/

/-- `tr(⊕_j ⊕_q Y_{j,q}) = Σ_{j,q} tr Y_{j,q}`, over the flattened copies (arXiv:1708.00362v2,
`eq:BNTexpansion`, lines 430–432). -/
theorem trace_copyDiagonal {α : Type*} (P : SectorDecomposition α)
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ) :
    trace (copyDiagonal P Y) = ∑ s, trace (Y (P.flatIndexEquiv.symm s)) := by
  rw [copyDiagonal, trace_reindex]
  exact trace_blockDiagonal' _

/-- `C^0 = ½ · 1`: the first letter of the copy is scalar in every gauge. -/
theorem C_zero : C 0 = (1 / 2 : ℂ) • 1 := by
  have hB : B 0 = (1 / 2 : ℂ) • 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [B]
  rw [C, hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.inv_mul]

/-- `A^0 = ½ · 1`. -/
theorem copySum_zero : copySum P A 0 = (1 / 2 : ℂ) • 1 := by
  change copyDiagonal P (fun _ ↦ (1 : ℂ) • C 0) = _
  simp only [one_smul, C_zero]
  rw [copyDiagonal_smul, copyDiagonal_one]

/-- **The virtual action is unique**: any `Z` with `𝓡 · A = A Z` is `X`, by the transformation
law at the scalar letter `A^0` (arXiv:1708.00362v2, `eq:BLRTransformation`, line 1675). -/
theorem eq_X_of_transform (Z : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)
    (hZ : ∀ i, ∑ j, R i j • copySum P A j = copySum P A i * Z) : Z = X := by
  have h := (hZ 0).symm.trans (sum_R_smul_copySum 0)
  rw [copySum_zero, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h
  exact smul_right_injective _ (by norm_num) h

/-- **`X = V⁻¹ σˣ V` is not unitary**: `X = !![0, 2; 1/2, 0]` has `tr(X† X) = 17/4 ≠ 2`, against
"`X` is a unitary matrix" in arXiv:1708.00362v2, `thm:InvFieldTensor` (lines 1665–1694). -/
theorem X_not_mem_unitaryGroup : X ∉ unitaryGroup (Fin P.totalDim) ℂ := by
  intro h
  have h1 : star X * X = 1 := mem_unitaryGroup_iff'.mp h
  rw [star_eq_conjTranspose, X, copyDiagonal_conjTranspose, copyDiagonal_mul,
    ← copyDiagonal_one] at h1
  have h2 := congrArg trace h1
  rw [trace_copyDiagonal, trace_copyDiagonal] at h2
  have hM : ((↑V⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * SpinCover.pauli 0 * (V : Matrix (Fin 2) (Fin 2)
      ℂ))ᴴ *
      ((↑V⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * SpinCover.pauli 0 * (V : Matrix (Fin 2) (Fin 2) ℂ)) =
      !![1 / 4, 0; 0, 4] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [V, SpinCover.pauli_zero, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  have h3 : ∑ _s : Fin P.totalCopies, trace (!![1 / 4, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ _s : Fin P.totalCopies, trace (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hM]
    exact h2
  have hc : P.totalCopies = 1 := rfl
  norm_num [hc, trace_fin_two] at h3

/-- **No virtual action of the copy under `𝓡` is unitary**: every `Z` with `𝓡 · A = A Z` fails
to be unitary, although `B` is a normal left-canonical basis tensor and `𝓡` is unitary
(arXiv:1708.00362v2, `thm:InvFieldTensor`, lines 1665–1694, without canonical form II of the
copy, `def:CFII`, lines 404–406). -/
theorem not_mem_unitaryGroup_of_transform (Z : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)
    (hZ : ∀ i, ∑ j, R i j • copySum P A j = copySum P A i * Z) :
    Z ∉ unitaryGroup (Fin P.totalDim) ℂ := by
  rw [eq_X_of_transform Z hZ]
  exact X_not_mem_unitaryGroup

/-! ### The group `ℤ₂` -/

/-- `𝓡² = 1`. -/
theorem R_mul_R : R * R = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [R, Matrix.mul_apply, Fin.sum_univ_four]

/-- `𝓡` is unitary. -/
theorem R_mem_unitaryGroup : R ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [R, Matrix.mul_apply, Fin.sum_univ_four]

/-- **The physical representation `𝓡(g)`** of `ℤ₂ = Multiplicative (ZMod 2)`: `1` at the unit
and `𝓡` at the nontrivial element (arXiv:1708.00362v2, `def:BBSymm`, lines 644–651). -/
noncomputable def Rg (g : Multiplicative (ZMod 2)) : Matrix (Fin 4) (Fin 4) ℂ :=
  if g = 1 then 1 else R

/-- **The physical representation `𝓛(g)`** of `ℤ₂` on the right neighbour (arXiv:1708.00362v2,
`def:BBSymm`, lines 644–651). -/
noncomputable def Lg (g : Multiplicative (ZMod 2)) : Matrix (Fin 4) (Fin 4) ℂ :=
  if g = 1 then 1 else L

/-- The trivial multiplier of `ℤ₂`. -/
def γ : ScalarCocycle (Multiplicative (ZMod 2)) := fun _ ↦ 1

/-- `𝓡` is a representation of `ℤ₂`: a projective representation with the trivial multiplier
(arXiv:1708.00362v2, lines 459–463). -/
theorem Rg_mul (g h : Multiplicative (ZMod 2)) : Rg g * Rg h = (γ (g, h) : ℂ) • Rg (g * h) := by
  have hgh : ∀ g h : Multiplicative (ZMod 2), g ≠ 1 → h ≠ 1 → g * h = 1 := by decide
  simp only [γ, Units.val_one, one_smul, Rg]
  by_cases hg : g = 1
  · simp [hg]
  · by_cases hh : h = 1
    · simp [hh]
    · simp [hg, hh, hgh g h hg hh, R_mul_R]

/-- `𝓡(g)` is unitary. -/
theorem Rg_mem_unitaryGroup (g : Multiplicative (ZMod 2)) : Rg g ∈ unitaryGroup (Fin 4) ℂ := by
  unfold Rg
  split_ifs
  · exact one_mem _
  · exact R_mem_unitaryGroup

/-- **The matrix product vectors of the example have the local `ℤ₂` symmetry**
`𝓡(g) ⊗ 𝓛(g)` on the first two sites (arXiv:1708.00362v2, `def:BBSymm`, lines 644–651). -/
theorem gauge_invariant (g : Multiplicative (ZMod 2)) (n : ℕ) (i k : Fin 4) (w : Fin n → Fin 4) :
    ∑ j, ∑ l, Rg g i j * Lg g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
      mpv (copySum P A) (Fin.cons i (Fin.cons k w)) := by
  by_cases hg : g = 1
  · simp [Rg, Lg, hg, Matrix.one_apply]
  · simp only [Rg, Lg, hg, ↓reduceIte]
    exact pair_invariant n i k w

/-! ### The refutations -/

/-- **Lemma `thm:InvFieldTensor` with gauges needs canonical form II of the copies.** The
statement of `LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_unitary_of_pair_invariant`
without its hypothesis `hA` (the copies left-canonical, arXiv:1708.00362v2, `def:CFII`, lines
404–406), even with only the existence of a unitary virtual action as its conclusion, is false:
the example is a canonical form `eq:BNTexpansion` (lines 430–432) in a left-canonical basis of
normal tensors, `𝓡` is unitary and `𝓡 ⊗ 𝓛` fixes its matrix product vectors, but no `X` with
`𝓡 · A = A X` is unitary ("`X` is a unitary matrix", `thm:InvFieldTensor`, lines 1665–1694). -/
theorem not_forall_exists_unitary_of_pair_invariant :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (P : SectorDecomposition α)
      (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1)))
      (R L : Matrix α α ℂ), IsLeftCanonicalBNTExpansion P A → R ∈ unitaryGroup α ℂ →
      (∀ (n : ℕ) (i k : α) (w : Fin n → α),
        ∑ j, ∑ l, R i j * L k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
          mpv (copySum P A) (Fin.cons i (Fin.cons k w))) →
      ∃ Z : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ,
        (∀ i, ∑ j, R i j • copySum P A j = copySum P A i * Z) ∧
          Z ∈ unitaryGroup (Fin P.totalDim) ℂ := by
  intro h
  obtain ⟨Z, hZ, hZu⟩ :=
    h (Fin 4) P A R L isLeftCanonicalBNTExpansion R_mem_unitaryGroup pair_invariant
  exact not_mem_unitaryGroup_of_transform Z hZ hZu

/-- **Theorem `thm:OnlyFieldGaugeGroup` with gauges needs canonical form II of the copies.** The
statement of `LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_unitary_of_gauge_invariant`
without its hypothesis `hA` (the copies left-canonical, arXiv:1708.00362v2, `def:CFII`, lines
404–406), even with only the existence of unitary virtual actions `X(g)` as its conclusion, is
false: for the canonical form of the example (`eq:BNTexpansion`, lines 430–432), the unitary
representation `𝓡` of `ℤ₂` and the local symmetry `𝓡(g) ⊗ 𝓛(g)` (`def:BBSymm`, lines 644–651),
no `X(g)` with `𝓡(g) · A = A X(g)` is unitary at the nontrivial `g`, against
`thm:OnlyFieldGaugeGroup` (line 849, `eq:XStruct1` at line 870, unitary by lines 459–463). -/
theorem not_forall_exists_unitary_of_gauge_invariant :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (P : SectorDecomposition α)
      (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1)))
      (G : Type) [Group G] (γ : ScalarCocycle G) (R L : G → Matrix α α ℂ),
      IsLeftCanonicalBNTExpansion P A →
      (∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h)) → (∀ g, R g ∈ unitaryGroup α ℂ) →
      (∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
        ∑ j, ∑ l, R g i j * L g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
          mpv (copySum P A) (Fin.cons i (Fin.cons k w))) →
      ∃ Z : G → Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ,
        (∀ g i, ∑ j, R g i j • copySum P A j = copySum P A i * Z g) ∧
          ∀ g, Z g ∈ unitaryGroup (Fin P.totalDim) ℂ := by
  intro h
  obtain ⟨Z, hZ, hZu⟩ := h (Fin 4) P A (Multiplicative (ZMod 2)) γ Rg Lg
    isLeftCanonicalBNTExpansion Rg_mul Rg_mem_unitaryGroup gauge_invariant
  have hg : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  refine not_mem_unitaryGroup_of_transform (Z (Multiplicative.ofAdd 1)) (fun i ↦ ?_)
    (hZu _)
  simpa only [Rg, hg, ↓reduceIte] using hZ (Multiplicative.ofAdd 1) i

end NonUnitaryGauge

end MPS

end LGT
