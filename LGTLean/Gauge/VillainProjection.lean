/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VillainSpinWave

/-!
# The real filling of least energy

For the boundary of an integer sheet, the spin-wave projection in
Garban and Sepúlveda, arXiv:2107.04021v2, lines 1895–1901, is the real
filling of least energy. We allow a positive definite quadratic form
on the faces. The optimizing link field need not be unique. The real
filling is unique, and the Wilson expectation reaches the Gaussian
bound precisely when this filling is integral.
-/

open Matrix ManyBody.IntegerGaussian
open scoped Real

noncomputable section

namespace LGT.Villain

variable {E F : Type*} [Fintype E] [Fintype F] {D : Matrix E F ℤ}
    {A : Matrix F F ℝ} {J : E → ℤ} {d : F → ℝ}

/-- The real face field fills the current and its energy gradient
is the curl of a link field. This characterizes the weighted projection
used in the Gaussian factor of arXiv:2107.04021v2, lines 1895–1901. -/
def IsSpinWave (D : Matrix E F ℤ) (A : Matrix F F ℝ) (J : E → ℤ) (d : F → ℝ) : Prop :=
  realBoundary D *ᵥ d = embed J ∧ ∃ y, A *ᵥ d = (realBoundary D)ᵀ *ᵥ y

private theorem range_boundary [DecidableEq F] (D : Matrix E F ℤ) (hA : A.PosDef) :
    let R := realBoundary D
    (R * (A⁻¹ * Rᵀ)).mulVecLin.range = R.mulVecLin.range := by
  intro R
  let L := (R * (A⁻¹ * Rᵀ)).mulVecLin
  have hk : L.ker = Rᵀ.mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker, L, mulVecLin_apply, ← mulVec_mulVec]
    constructor
    · intro hx
      by_contra hn
      have hp := hA.inv.dotProduct_mulVec_pos hn
      rw [star_trivial, ← vecMul_transpose Rᵀ, ← dotProduct_mulVec,
        vecMul_transpose Rᵀ, transpose_transpose, hx, dotProduct_zero] at hp
      exact lt_irrefl _ hp
    · intro hx
      rw [hx, mulVec_zero, mulVec_zero]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · have hh := L.finrank_range_add_finrank_ker
    rw [hk, ← Rᵀ.mulVecLin.finrank_range_add_finrank_ker] at hh
    have hr := Nat.add_right_cancel hh
    rw [finrank_range_mulVecLin Rᵀ, rank_transpose] at hr
    rw [finrank_range_mulVecLin R]
    exact hr.ge

/-- A real filling always has a projection of least energy, including
when the link equations are dependent. -/
theorem exists_isSpinWave (hA : A.PosDef) {v : F → ℝ}
    (hv : realBoundary D *ᵥ v = embed J) : ∃ d, IsSpinWave D A J d := by
  classical
  have hr : embed J ∈ (realBoundary D).mulVecLin.range := ⟨v, hv⟩
  rw [← range_boundary D hA] at hr
  obtain ⟨y, hy⟩ := hr
  rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec] at hy
  refine ⟨_, hy, y, ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]

theorem exists_isSpinWave_boundary (D : Matrix E F ℤ) (hA : A.PosDef) (z : F → ℤ) :
    ∃ d, IsSpinWave D A (D *ᵥ z) d :=
  exists_isSpinWave hA (realBoundary_embed D z)

/-- The energy excess over the real minimum is the energy of the
difference. -/
theorem IsSpinWave.pythagoras (hd : IsSpinWave D A J d) (hA : A.PosDef)
    {v : F → ℝ} (hv : realBoundary D *ᵥ v = embed J) :
    v ⬝ᵥ A *ᵥ v = d ⬝ᵥ A *ᵥ d + (v - d) ⬝ᵥ A *ᵥ (v - d) := by
  obtain ⟨hr, y, hy⟩ := hd
  have he : v ⬝ᵥ A *ᵥ d = d ⬝ᵥ A *ᵥ d := by
    rw [hy, dotProduct_mulVec, dotProduct_mulVec d, vecMul_transpose, vecMul_transpose,
      hv, hr]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, swap hA d v, he]
  ring

theorem IsSpinWave.minimal (hd : IsSpinWave D A J d) (hA : A.PosDef)
    {v : F → ℝ} (hv : realBoundary D *ᵥ v = embed J) :
    d ⬝ᵥ A *ᵥ d ≤ v ⬝ᵥ A *ᵥ v := by
  rw [hd.pythagoras hA hv]
  apply le_add_of_nonneg_right
  simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (v - d)

theorem IsSpinWave.unique (hd : IsSpinWave D A J d) (hA : A.PosDef)
    {v : F → ℝ} (hv : IsSpinWave D A J v) : v = d := by
  by_contra hn
  have hp := hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hn)
  rw [star_trivial] at hp
  exact (not_lt.mpr (hv.minimal hA hd.1)) ((hd.pythagoras hA hv.1).symm ▸
    lt_add_of_pos_right _ hp)

private theorem energy_of_filling (h : realBoundary D *ᵥ d = embed J)
    {y : E → ℝ} (hy : A *ᵥ d = (realBoundary D)ᵀ *ᵥ y) :
    2 * (embed J ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d = d ⬝ᵥ A *ᵥ d := by
  rw [hy, dotProduct_mulVec, vecMul_transpose, h]
  ring

/-- The finite spin-wave estimate with the energy of the optimal
real filling. See arXiv:2107.04021v2, lines 1895–1901. -/
theorem IsSpinWave.wilson_le (hd : IsSpinWave D A J d) (hA : A.PosDef) :
    wilson D A J ≤ Real.exp (-π * (d ⬝ᵥ A *ᵥ d)) := by
  obtain ⟨hr, y, hy⟩ := hd
  simpa only [energy_of_filling hr hy] using wilson_le_exp D hA J hy

private theorem embed_inj {ι : Type*} : Function.Injective (embed (ι := ι)) := by
  intro k l he
  ext i
  exact Int.cast_injective (α := ℝ) (congrFun he i)

/-- Equality in the finite Gaussian bound holds precisely when
the real minimizer is itself an integer sheet. -/
theorem IsSpinWave.wilson_eq_iff (hd : IsSpinWave D A J d) (hA : A.PosDef) :
    wilson D A J = Real.exp (-π * (d ⬝ᵥ A *ᵥ d)) ↔ ∃ z, embed z = d := by
  classical
  constructor
  · intro he
    by_contra hn
    have hu : ∃ i, ∀ n : ℤ, (n : ℝ) ≠ d i := by
      by_contra! h
      choose z hz using h
      exact hn ⟨z, funext hz⟩
    obtain ⟨hr, y, hy⟩ := hd
    have ht := wilson_lt_exp D hA J hy hu
    rw [energy_of_filling hr hy] at ht
    exact ht.ne he
  · rintro ⟨z, rfl⟩
    have hz : D *ᵥ z = J := embed_inj ((realBoundary_embed D z).symm.trans hd.1)
    exact le_antisymm (hd.wilson_le hA) (hz ▸ wt_le_wilson D hA z)

/-- No nonzero current has Wilson expectation one. -/
theorem wilson_lt_one (D : Matrix E F ℤ) (hA : A.PosDef) (hJ : J ≠ 0) :
    wilson D A J < 1 := by
  by_cases h : ∃ z, D *ᵥ z = J
  case neg => rw [wilson_eq_zero D hA h]; exact zero_lt_one
  obtain ⟨z, rfl⟩ := h
  obtain ⟨d, hd⟩ := exists_isSpinWave_boundary D hA z
  have hn : d ≠ 0 := by
    intro he
    apply hJ
    apply embed_inj
    rw [← hd.1, he, mulVec_zero]
    ext
    simp [embed]
  have hp := hA.dotProduct_mulVec_pos hn
  rw [star_trivial] at hp
  exact lt_of_le_of_lt (hd.wilson_le hA) (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hp))

end LGT.Villain
