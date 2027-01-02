/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProbeCoordinates
import LGTLean.Reduction.PacketWeights

/-!
# Every energy level is visible to the original cell of probes

At almost every momentum sum the spectral weights of the projected
local states in a single cell. At every level the result lies between
the two Riesz bounds. This includes crossings, where the definition
shares the weight of an eigenspace equally among its repeated indices.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- The packet weight written in the Hermitian eigenbasis at the given
momentum. Only the sum within each eigenspace will be used. -/
theorem packetWeight_eq_of_isHermitian {t : UnitAddTorus (Fin D)}
    (ht : (R.matrix t).IsHermitian) (x : R.space) (i : Fin (Fintype.card Q)) :
    R.packetWeight E x t i = levelWeight (E (physicalMomentum t))
      (fun j ↦ ht.spectralWeight (R.fourier x t).ofLp
        (Fintype.equivOfCardEq (Fintype.card_fin _) j)) i := by
  classical
  change levelWeight _ (fun j ↦ if h : (R.matrix t).IsHermitian then
    h.spectralWeight (R.fourier x t).ofLp (Fintype.equivOfCardEq (Fintype.card_fin _) j)
    else 0) _ = _
  simp only [dite_eq_left ht]

theorem fourier_probePacket :
    ∀ᵐ t ∂momentumMeasure D, ∀ q,
      (R.fourier (R.probePacket (0, q)) t).ofLp = (R.change t).col q := by
  refine ae_all_iff.mpr fun q ↦ ?_
  filter_upwards [R.coordinates.change (R.probePacket (0, q)),
    BlochSpace.wave_ae (D := D) (0, q)] with t ht he
  rw [ht, R.coefficients_probePacket, he]
  simp [mFourier_zero, EuclideanSpace.single]

private theorem column_norm_one (U : unitaryGroup Q ℂ) (i : Q) :
    ‖WithLp.toLp 2 (U.val.col i)‖ ^ 2 = 1 := by
  have he : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.prop
  have hi := congrArg (fun M ↦ M i i) he
  rw [EuclideanSpace.norm_sq_eq]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_one, Complex.ofReal_sum, Complex.sq_norm, WithLp.ofLp_toLp,
    Complex.normSq_eq_conj_mul_self, Matrix.mul_apply, one_apply_eq,
    col_apply, conjTranspose_apply, Complex.star_def] using hi

private theorem sum_column_weight {B P : Matrix Q Q ℂ} (hB : B.IsHermitian) (i : Q) :
    ∑ q, hB.spectralWeight (P.col q) i =
      ‖toEuclideanCLM (n := Q) (𝕜 := ℂ) Pᴴ (WithLp.toLp 2
        ((hB.eigenvectorUnitary : Matrix Q Q ℂ).col i))‖ ^ 2 := by
  let U : Matrix Q Q ℂ := hB.eigenvectorUnitary
  rw [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h : (Pᴴ *ᵥ U.col i) q = star ((Uᴴ *ᵥ P.col q) i) := by
    change (Pᴴ * U) q i = star ((Uᴴ * P) i q)
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  change Complex.normSq ((Uᴴ *ᵥ P.col q) i) = ‖(Pᴴ *ᵥ U.col i) q‖ ^ 2
  rw [h, norm_star, Complex.sq_norm]

omit [DecidableEq Q] in
private theorem sum_levelWeight_bounds {ι : Type*} [Fintype ι] (L : ι → ℝ)
    (w : Q → ι → ℝ) (hw : ∀ i, ∑ q, w q i ∈ Icc c C) (i : ι) :
    ∑ q, levelWeight L (w q) i ∈ Icc c C := by
  let d := ∑ j, if L j = L i then (1 : ℝ) else 0
  have hd : 0 < d := Finset.sum_pos' (fun j _ ↦ by split <;> simp)
    ⟨i, Finset.mem_univ _, by simp⟩
  simp only [levelWeight, ← Finset.sum_div]
  rw [Finset.sum_comm, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : L j = L i
    · simpa only [h, ↓reduceIte, mul_one] using (hw j).1
    simp [h]
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : L j = L i
    · simpa only [h, ↓reduceIte, mul_one] using (hw j).2
    simp [h]

/-- Every energy level has weight between `c` and `C` when all the
projected local excitations of one cell are used. -/
theorem sum_probePacket_weight (i : Fin (Fintype.card Q)) :
    ∀ᵐ t ∂momentumMeasure D, ∑ q, R.packetWeight E (R.probePacket (0, q)) t i ∈ Icc c C := by
  filter_upwards [R.hermitian, R.fourier_probePacket, R.adjoint_change_bounds] with t ht he hb
  simp only [R.packetWeight_eq_of_isHermitian ht, he]
  refine sum_levelWeight_bounds (E (physicalMomentum t)) _ (fun j ↦ ?_) i
  let k := Fintype.equivOfCardEq (Fintype.card_fin _) j
  rw [sum_column_weight]
  have h := hb (WithLp.toLp 2 (ht.eigenvectorUnitary.val.col k))
  rw [column_norm_one, mul_one, mul_one] at h
  exact h

end LGT.OneParticleBand
