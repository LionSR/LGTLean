/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.QuaternionicDet
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The sector without fermions of supersymmetric Yang–Mills quantum mechanics

K. Steinhauer and U. Wenger, arXiv:1410.0235, put the `𝒩 = 4` supersymmetric Yang–Mills quantum
mechanics with gauge group `SU(N)` on a Euclidean time lattice and expand the fermion determinant in
sectors of fixed fermion number `n_f`. For `n_f = 0` the canonical determinant is `∏_t det Φ(t)`
with the Yukawa matrix

  `Φ^{ab}_{αβ}(t) = δ_{αβ} δ^{ab} - 2 ∑_i (σ_i)_{αβ} Tr(T^a [X_i(t), T^b])`,

and they write that it "seems" to be positive, "although we do not have any proof". **It is
nonnegative for every configuration of the Hermitian fields `X_i(t)`**
(`LGT.SYMQuantumMechanics.exists_prod_det_yukawa_eq_ofReal`).

For Hermitian `T^a` and `X` the number `Tr(T^a [X, T^b])` is imaginary, and `σ₂ σ_i σ₂ = -conj σ_i`.
So `Φ` commutes with the antiunitary map `σ₂` followed by complex conjugation, of square `-1`, and
the statement follows from `LGT.MirrorFermion.exists_det_fromBlocks_eq_ofReal`. The matrices `T^a`
are arbitrary Hermitian matrices here. Zeros are not excluded.

## Reference

* K. Steinhauer, U. Wenger, arXiv:1410.0235v1, `lfoSYMQM.tex`: `Φ`, line 256; the sector `n_f = 0`,
  equation `canonical determinant in nf0 sector`; the claim, line 1027.
-/

open Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace SYMQuantumMechanics

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]

/-- The Pauli matrices `σ_1, σ_2, σ_3`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- **The Yukawa matrix** `Φ^{ab}_{αβ} = δ_{αβ} δ^{ab} - 2 ∑_i (σ_i)_{αβ} Tr(T^a [X_i, T^b])` on a
time slice. -/
def yukawa (T : ι → Matrix n n ℂ) (X : Fin 3 → Matrix n n ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  of fun p q ↦ (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) -
    2 * ∑ i, pauli i p.1 q.1 * (T p.2 * (X i * T q.2 - T q.2 * X i)).trace

/-- `Tr(T^a [X, T^b])` is imaginary for Hermitian matrices. -/
theorem conj_trace_mul_commutator {A X B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hX : X.IsHermitian) (hB : B.IsHermitian) :
    conj (A * (X * B - B * X)).trace = -(A * (X * B - B * X)).trace := by
  have h := trace_conjTranspose (A * (X * B - B * X))
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hX.eq,
    hB.eq, trace_mul_comm] at h
  rw [← neg_sub (X * B), mul_neg, trace_neg] at h
  exact h.symm

/-- The spin index as the block index. -/
private def spinEquiv (ι : Type*) : ι ⊕ ι ≃ Fin 2 × ι where
  toFun := Sum.elim (fun a ↦ (0, a)) fun a ↦ (1, a)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv := by rintro (a | a) <;> simp
  right_inv := by
    rintro ⟨s, a⟩
    fin_cases s <;> simp

/-- The determinant of the Yukawa matrix of a time slice is nonnegative. -/
theorem exists_det_yukawa_eq_ofReal {T : ι → Matrix n n ℂ} {X : Fin 3 → Matrix n n ℂ}
    (hT : ∀ a, (T a).IsHermitian) (hX : ∀ i, (X i).IsHermitian) :
    ∃ r : ℝ, 0 ≤ r ∧ (yukawa T X).det = r := by
  let s : Fin 3 → Matrix ι ι ℂ := fun i ↦ of fun a b ↦ (T a * (X i * T b - T b * X i)).trace
  have hs : ∀ i a b, conj (s i a b) = -s i a b := fun i a b ↦
    conj_trace_mul_commutator (hT a) (hX i) (hT b)
  obtain ⟨r, hr, h⟩ := MirrorFermion.exists_det_fromBlocks_eq_ofReal
    (1 - (2 : ℂ) • s 2) (-(2 : ℂ) • (s 0 - Complex.I • s 1))
  refine ⟨r, hr, ?_⟩
  rw [← h, ← det_submatrix_equiv_self (spinEquiv ι)]
  congr 1
  have hv : ∀ p q, yukawa T X p q = (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) -
      2 * ∑ i, pauli i p.1 q.1 * s i p.2 q.2 := fun p q ↦ rfl
  ext p q
  rcases p with a | a <;> rcases q with b | b <;>
    simp only [submatrix_apply, hv, spinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Fin.sum_univ_three, pauli, Matrix.neg_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, map_mul, map_neg, hs,
      Complex.conj_I, map_ofNat, apply_ite conj, map_one, map_zero] <;>
    simp <;> ring

/-- **The canonical determinant of the sector `n_f = 0` is nonnegative**: `∏_t det Φ(t) ≥ 0` for
every configuration of the Hermitian fields `X_i(t)`. This proves the observation of
arXiv:1410.0235v1, `lfoSYMQM.tex`, line 1027. -/
theorem exists_prod_det_yukawa_eq_ofReal {L : ℕ} {T : ι → Matrix n n ℂ}
    {X : Fin L → Fin 3 → Matrix n n ℂ} (hT : ∀ a, (T a).IsHermitian)
    (hX : ∀ t i, (X t i).IsHermitian) :
    ∃ r : ℝ, 0 ≤ r ∧ ∏ t, (yukawa T (X t)).det = r := by
  choose r hr h using fun t ↦ exists_det_yukawa_eq_ofReal hT (hX t)
  exact ⟨∏ t, r t, Finset.prod_nonneg fun t _ ↦ hr t, by simp [h]⟩

end SYMQuantumMechanics

end LGT

end
