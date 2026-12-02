/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MPS.ClebschGordan
import LGTLean.States.GaussLaw
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Example: a local symmetry without a global one, for the dihedral group of order ten

The dihedral group `D₁₀ = ⟨r, s | r⁵ = s² = (sr)² = e⟩` (Mathlib's `DihedralGroup 5`) has the
two-dimensional representations `ρ₁` and `ρ₂` with `r ↦ diag(ζ, ζ⁻¹)`, `r ↦ diag(ζ², ζ⁻²)`, and
`s ↦` the swap, where `ζ = e^{2πi/5}`. The source builds from the Clebsch–Gordan coefficients of
`ρ̄₁ ⊗ ρ₂ ≅ ρ₁ ⊕ ρ₂` the tensor `A¹ = |1⟩⟨1|`, `A² = |2⟩⟨2|`, and takes `B^{mn} = |m⟩⟨n|`. This
file proves the facts the source states about them:

* `A` carries `ρ₁` on its physical leg into `ρ₁(g)⁻¹ · ρ₂(g)` on its virtual legs (`eq:ex2A`);
* `B` carries `ρ₁` on its second physical index into `ρ₁(g)` on its right virtual leg, and
  `ρ̄₂` on its first physical index into `ρ₂(g)⁻¹` on its left virtual leg (`eq:ex2B`);
* `ρ₁` is not a global symmetry of the matrix product vector of `A`, already at length one;
* `ρ̄₂ ⊗ ρ₁` is not a symmetry of the matrix product vector of `B` at length two.

Together with the general construction of the source (Definition 4), the first two items give
the local symmetry of `ψ_{AB}`; the last two show that neither `ψ_A` nor `ψ_B` has the
corresponding global or local symmetry, which is the content of Proposition 11.

The representations are built for any `n` and any multiplicative function `χ` on `ℤ_n`
(`LGT.D10.dihedralRep`).

Source: Kull, Molnar, Zohar and Cirac, arXiv:1708.00362, Proposition 11 (`ex:locSymNotGlob`,
line 1234) and the example at lines 2419–2571.

## Main results

* `LGT.D10.physical_A` — `eq:ex2A`.
* `LGT.D10.physical_B_right`, `LGT.D10.physical_B_left` — `eq:ex2B`.
* `LGT.D10.not_global_A` — `ρ₁` is not a symmetry of `ψ¹_A`, even up to a scalar.
* `LGT.D10.not_symmetric_B` — `ρ̄₂ ⊗ ρ₁` does not fix `ψ²_B`.
* `LGT.D10.trace_rho₁_ne_trace_rho₂` — `ρ₁` and `ρ₂` are inequivalent.
* `LGT.D10.local_symmetry` — the local symmetry of `ψ_{AB}`: `𝓡(g) ⊗ ρ₁(g) ⊗ 𝓛(g)` on three
  consecutive sites fixes every coefficient of the state.
-/

open Matrix DihedralGroup Complex Kronecker

noncomputable section

namespace LGT

namespace D10

/-! ### Two-dimensional representations of a dihedral group -/

section Rep

variable {n : ℕ} (χ : ZMod n → ℂ)

/-- The two-dimensional representation of `DihedralGroup n` induced by a multiplicative
function `χ` on `ℤ_n`: `r^i ↦ diag(χ i, χ (-i))` and `s r^i ↦ S diag(χ i, χ (-i))`. -/
def repFun : DihedralGroup n → Matrix (Fin 2) (Fin 2) ℂ
  | r i => !![χ i, 0; 0, χ (-i)]
  | sr i => !![0, χ (-i); χ i, 0]

variable (h0 : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)

/-- The representation `repFun χ` as a homomorphism. -/
def dihedralRep : DihedralGroup n →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := repFun χ
  map_one' := by
    rw [one_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [repFun, h0]
  map_mul' g h := by
    cases g <;> cases h <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, repFun] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, neg_add_rev, hχ] <;> ring

@[simp]
theorem dihedralRep_r (i : ZMod n) : dihedralRep χ h0 hχ (r i) = !![χ i, 0; 0, χ (-i)] :=
  rfl

@[simp]
theorem dihedralRep_sr (i : ZMod n) : dihedralRep χ h0 hχ (sr i) = !![0, χ (-i); χ i, 0] :=
  rfl

end Rep

/-! ### The two representations of `D₁₀` -/

/-- `ζ = e^{2πi/5}`. -/
def ζ : ℂ := exp (2 * Real.pi * I / 5)

theorem isPrimitiveRoot_ζ : IsPrimitiveRoot ζ 5 := by
  have := isPrimitiveRoot_exp 5 (by norm_num)
  simpa [ζ] using this

theorem pow_val_add {ω : ℂ} (hω : ω ^ 5 = 1) (a b : ZMod 5) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 5, pow_add, pow_mul, hω, one_pow, mul_one]

theorem pow_val_neg_mul {ω : ℂ} (hω : ω ^ 5 = 1) (a : ZMod 5) : ω ^ (-a).val * ω ^ a.val = 1 := by
  rw [← pow_val_add hω, neg_add_cancel, ZMod.val_zero, pow_zero]

theorem ζ_pow_five : ζ ^ 5 = 1 :=
  isPrimitiveRoot_ζ.pow_eq_one

theorem ζ_sq_pow_five : (ζ ^ 2) ^ 5 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, ζ_pow_five, one_pow]

/-- `ρ₁ : r ↦ diag(ζ, ζ⁻¹)`, `s ↦ S`. Source: arXiv:1708.00362, lines 2421–2440. -/
def rho₁ : DihedralGroup 5 →* Matrix (Fin 2) (Fin 2) ℂ :=
  dihedralRep (fun i ↦ ζ ^ i.val) (by simp) (fun _ _ ↦ pow_val_add ζ_pow_five _ _)

/-- `ρ₂ : r ↦ diag(ζ², ζ⁻²)`, `s ↦ S`. Source: arXiv:1708.00362, lines 2441–2458. -/
def rho₂ : DihedralGroup 5 →* Matrix (Fin 2) (Fin 2) ℂ :=
  dihedralRep (fun i ↦ (ζ ^ 2) ^ i.val) (by simp) (fun _ _ ↦ pow_val_add ζ_sq_pow_five _ _)

/-- `ρ₁(r) = diag(ζ, ζ⁻¹)`, with `ζ⁻¹ = ζ⁴`. -/
theorem rho₁_r_one : rho₁ (r 1) = !![ζ, 0; 0, ζ ^ 4] := by
  have hval1 : (1 : ZMod 5).val = 1 := rfl
  have hval4 : (-1 : ZMod 5).val = 4 := rfl
  simp [rho₁, hval1, hval4]

/-- **`ρ₁` and `ρ₂` are inequivalent**: their characters differ at `r`, since
`ζ + ζ⁴ - ζ² - ζ³ = ζ (1 - ζ) (1 - ζ²) ≠ 0`. -/
theorem trace_rho₁_ne_trace_rho₂ : (rho₁ (r 1)).trace ≠ (rho₂ (r 1)).trace := by
  have h1 : ζ ≠ 1 := isPrimitiveRoot_ζ.ne_one (by norm_num)
  have h2 : ζ ^ 2 ≠ 1 := fun h ↦ by
    have := isPrimitiveRoot_ζ.pow_eq_one_iff_dvd 2
    norm_num [h] at this
  have h0 : ζ ≠ 0 := isPrimitiveRoot_ζ.ne_zero (by norm_num)
  simp only [rho₁, rho₂, dihedralRep_r, Matrix.trace_fin_two_of]
  intro h
  have hval1 : (1 : ZMod 5).val = 1 := rfl
  have hval4 : (-1 : ZMod 5).val = 4 := rfl
  rw [hval1, hval4] at h
  have : ζ * (1 - ζ) * (1 - ζ ^ 2) = 0 := by linear_combination h + ζ ^ 3 * ζ_pow_five
  rcases mul_eq_zero.mp this with h' | h'
  · rcases mul_eq_zero.mp h' with h' | h'
    · exact h0 h'
    · exact h1 (sub_eq_zero.mp h').symm
  · exact h2 (sub_eq_zero.mp h').symm

/-! ### The tensors -/

/-- The tensor `A¹ = |1⟩⟨1|`, `A² = |2⟩⟨2|`. Source: arXiv:1708.00362, lines 2491–2504. -/
def A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i ↦ Matrix.single i i 1

/-- The tensor `B^{mn} = |m⟩⟨n|`. Source: arXiv:1708.00362, lines 2521–2547. -/
def B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun m n ↦ Matrix.single m n 1

theorem rho₁_inv_mul_rho₂_val (i : ZMod 5) :
    ζ ^ (-i).val * (ζ ^ 2) ^ i.val = ζ ^ i.val := by
  have h : (ζ ^ 2) ^ i.val = ζ ^ i.val * ζ ^ i.val := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
  rw [h]
  linear_combination (ζ ^ i.val) * pow_val_neg_mul ζ_pow_five i

theorem rho₁_mul_rho₂_inv_val (i : ZMod 5) :
    ζ ^ i.val * (ζ ^ 2) ^ (-i).val = ζ ^ (-i).val := by
  have := rho₁_inv_mul_rho₂_val (-i)
  rwa [neg_neg] at this

/-- **`eq:ex2A`**: `Σ_j ρ₁(g)_{ij} A^j = ρ₁(g)⁻¹ A^i ρ₂(g)`. Source: arXiv:1708.00362, lines
2505–2514. -/
theorem physical_A (g : DihedralGroup 5) (i : Fin 2) :
    ∑ j, rho₁ g i j • A j = rho₁ g⁻¹ * A i * rho₂ g := by
  cases g with
  | r k =>
    simp only [inv_r, rho₁, rho₂, dihedralRep_r, neg_neg]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.vecMul,
        dotProduct, rho₁_inv_mul_rho₂_val, rho₁_mul_rho₂_inv_val]
  | sr k =>
    simp only [inv_sr, rho₁, rho₂, dihedralRep_sr]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.vecMul,
        dotProduct, rho₁_inv_mul_rho₂_val, rho₁_mul_rho₂_inv_val]

/-- **`eq:ex2B`, right**: `ρ₁(g)` on the second physical index of `B` is `ρ₁(g)` on its right
virtual leg, `Σ_k ρ₁(g)_{nk} B^{mk} = B^{mn} ρ₁(g)`. Source: arXiv:1708.00362, lines 2548–2560. -/
theorem physical_B_right (g : DihedralGroup 5) (m n : Fin 2) :
    ∑ k, rho₁ g n k • B m k = B m n * rho₁ g := by
  ext a b
  fin_cases m <;> fin_cases n <;> fin_cases a <;> fin_cases b <;>
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- **`eq:ex2B`, left**: `ρ̄₂(g)` on the first physical index of `B` is `ρ₂(g)⁻¹` on its left
virtual leg, `Σ_k conj(ρ₂(g)_{mk}) B^{kn} = ρ₂(g)⁻¹ B^{mn}`. Source: arXiv:1708.00362,
lines 2561–2567. -/
theorem physical_B_left (g : DihedralGroup 5) (m n : Fin 2) :
    ∑ k, starRingEnd ℂ (rho₂ g m k) • B k n = rho₂ g⁻¹ * B m n := by
  have hconj : ∀ i : ZMod 5, starRingEnd ℂ ((ζ ^ 2) ^ i.val) = (ζ ^ 2) ^ (-i).val := by
    intro i
    have hu : ‖(ζ ^ 2) ^ i.val‖ = 1 := by
      rw [norm_pow, norm_pow, ζ, Complex.norm_exp]
      simp
    have hinv := pow_val_neg_mul ζ_sq_pow_five i
    have hne : (ζ ^ 2) ^ i.val ≠ 0 := by
      intro h
      rw [h, mul_zero] at hinv
      exact zero_ne_one hinv
    rw [← Complex.inv_eq_conj hu, eq_comm, ← mul_eq_one_iff_eq_inv₀ hne, hinv]
  cases g with
  | r k =>
    simp only [inv_r, rho₂, dihedralRep_r]
    ext a b
    fin_cases m <;> fin_cases n <;> fin_cases a <;> fin_cases b <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, hconj]
  | sr k =>
    simp only [inv_sr, rho₂, dihedralRep_sr]
    ext a b
    fin_cases m <;> fin_cases n <;> fin_cases a <;> fin_cases b <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, hconj]

/-! ### No global symmetry -/

/-- The matrix product vector of `A` at length one: `ψ¹_A(i) = tr A^i`. -/
def psiA₁ : Fin 2 → ℂ :=
  fun i ↦ (A i).trace

/-- **`ρ₁` is not a global symmetry of `ψ_A`**, already at length one and even up to a scalar:
`ψ¹_A = (1, 1)` and `ρ₁(r) ψ¹_A = (ζ, ζ⁴)` is not proportional to it. Source:
arXiv:1708.00362, lines 2569–2570. -/
theorem not_global_A : ¬ ∃ c : ℂ, rho₁ (r 1) *ᵥ psiA₁ = c • psiA₁ := by
  rintro ⟨c, hc⟩
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [mulVec, dotProduct, Fin.isValue, rho₁_r_one, of_apply, cons_val', cons_val_fin_one,
    cons_val_zero, psiA₁, A, trace_single_eq_same, mul_one, Fin.sum_univ_two, cons_val_one,
    add_zero, Pi.smul_apply, smul_eq_mul, zero_add] at h0 h1
  have h4 : ζ ^ 4 = ζ := h1.trans h0.symm
  have h3 : ζ ^ 3 = 1 := by
    have h0' : ζ ≠ 0 := isPrimitiveRoot_ζ.ne_zero (by norm_num)
    have : ζ * (ζ ^ 3 - 1) = 0 := by linear_combination h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0')
  have := isPrimitiveRoot_ζ.pow_eq_one_iff_dvd 3
  norm_num [h3] at this

/-- The matrix product vector of `B` at length two:
`ψ²_B(m₁ n₁, m₂ n₂) = tr(B^{m₁n₁} B^{m₂n₂})`. -/
def psiB₂ (m₁ n₁ m₂ n₂ : Fin 2) : ℂ :=
  (B m₁ n₁ * B m₂ n₂).trace

/-- **`ρ̄₂ ⊗ ρ₁` is not a symmetry of `ψ_B`**: at `g = r` the operator acting on both sites is
diagonal, with eigenvalue `ζ⁻² ≠ 1` on the configuration `(11, 11)` where `ψ²_B = 1`. Source:
arXiv:1708.00362, line 2571. -/
theorem not_symmetric_B :
    starRingEnd ℂ (rho₂ (r 1) 0 0) * rho₁ (r 1) 0 0 * starRingEnd ℂ (rho₂ (r 1) 0 0) *
      rho₁ (r 1) 0 0 * psiB₂ 0 0 0 0 ≠ psiB₂ 0 0 0 0 := by
  have hu : ‖ζ‖ = 1 := by
    rw [ζ, Complex.norm_exp]
    simp
  have hconj : starRingEnd ℂ (ζ ^ 2) = (ζ ^ 2)⁻¹ := by
    rw [← Complex.inv_eq_conj (by rw [norm_pow, hu, one_pow])]
  have hψ : psiB₂ 0 0 0 0 = 1 := by
    simp [psiB₂, B]
  have h0 : ζ ≠ 0 := isPrimitiveRoot_ζ.ne_zero (by norm_num)
  have hval1 : (1 : ZMod 5).val = 1 := rfl
  have h1 : rho₁ (r 1) 0 0 = ζ := by simp [rho₁, hval1]
  have h2 : rho₂ (r 1) 0 0 = ζ ^ 2 := by simp [rho₂, hval1]
  rw [h1, h2, hconj, hψ, mul_one]
  have hz : ζ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have key : (ζ ^ 2)⁻¹ * ζ * (ζ ^ 2)⁻¹ * ζ = (ζ ^ 2)⁻¹ := by
    field_simp
  rw [key]
  intro h
  have hsq : ζ ^ 2 = 1 := inv_eq_one.mp h
  have := isPrimitiveRoot_ζ.pow_eq_one_iff_dvd 2
  norm_num [hsq] at this

/-! ### The local symmetry of `ψ_{AB}` -/

/-- The tensor `B` on its pair index. -/
def Bp (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  B p.1 p.2

theorem Bp_eq_tensor_one (p : Fin 2 × Fin 2) :
    Bp p = ClebschGordan.tensor (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p := by
  rw [ClebschGordan.tensor_one, Bp, B]

theorem sum_right_Bp (g : DihedralGroup 5) (p : Fin 2 × Fin 2) :
    ∑ p', ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ ⊗ₖ rho₁ g) p p' • Bp p' = Bp p * rho₁ g := by
  simp only [Bp_eq_tensor_one]
  rw [ClebschGordan.sum_smul_tensor, Matrix.mul_one, ClebschGordan.tensor_kronecker,
    Matrix.one_mul, ← ClebschGordan.tensor_one]

theorem sum_left_Bp (g : DihedralGroup 5) (q : Fin 2 × Fin 2) :
    ∑ q', ((rho₂ g⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) q q' • Bp q' = rho₂ g⁻¹ * Bp q := by
  simp only [Bp_eq_tensor_one]
  rw [ClebschGordan.sum_smul_tensor, Matrix.mul_one, ClebschGordan.tensor_kronecker,
    Matrix.mul_one, ← ClebschGordan.tensor_one]

/-- **The local symmetry of `ψ_{AB}`**: the gauge transformation at a matter site, with
`𝓡(g) = 1 ⊗ ρ₁(g)` on the gauge field to its left, `ρ₁(g)` on the matter and
`𝓛(g) = ρ₂(g⁻¹)ᵀ ⊗ 1` (which is `ρ̄₂(g) ⊗ 1`, `physical_B_left`) on the gauge field to its right,
fixes every coefficient `tr(P B^p A^i B^q Q)` of the state. Source: arXiv:1708.00362,
lines 2566–2568. -/
theorem local_symmetry {e : Type*} [Fintype e] (g : DihedralGroup 5)
    (P : Matrix e (Fin 2) ℂ) (Q : Matrix (Fin 2) e ℂ) (p : Fin 2 × Fin 2) (i : Fin 2)
    (q : Fin 2 × Fin 2) :
    ∑ q', ∑ i', ∑ p', ((rho₂ g⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) q q' * rho₁ g i i' *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ ⊗ₖ rho₁ g) p p' * (P * Bp p' * A i' * Bp q' * Q).trace =
      (P * Bp p * A i * Bp q * Q).trace :=
  MPS.trace_triple_invariant Bp A Bp _ _ _ P Q
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, mul_inv_cancel, map_one])
    (sum_right_Bp g) (physical_A g) (sum_left_Bp g) p i q

end D10

end LGT

end
