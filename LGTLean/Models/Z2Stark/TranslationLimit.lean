/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.Defs
import LGTLean.Net.Leakage.OddObservable

/-!
# Periodic weights do not conserve the sectors for indefinite times

On the ring with an even number `L` of sites let the weights of the protection `V Σ_j c_j (W_j - 1)`
satisfy `c_{j+s} = c_j` with `s = L / 2`. Then the translation `T` by `s` sites commutes with the
faulty theory for every `V` and `λ`. It maps the sector with the eigenvalues `w` of the `W_j` to the
sector with the translated eigenvalues `w'`.

If `w' ≠ w`, then the probability to find a state in the sector `w`, averaged over the time, is at
most `1/2 + C / T`, for **every** normalized initial state and every value of `V`
(`LGT.Z2Stark.exists_mean_sectorProb_le`). So a state that starts in the sector `w` leaves it with
a probability of at least `1/2` on average over infinite time, however large `V` is.

The condition is that the projection `P_w` has no matrix element between eigenvectors with one
energy that are even and odd under `T`, for instance because no energy occurs for both parities at
the same number of bosons. It is a condition on the levels at the given `V`, and it cannot be
omitted: for `J = λ = 0` every sector is conserved.

The theorem gives no time scale. The energies of an even state and its odd partner differ only by
the amplitude of the transition from `w` to `w'`, so that the time can be a high power of `V`, or
exponentially long in the distance of the changes. The theorem agrees with the bound of
`LGTLean/Models/Z2Stark/PeriodicWeights.lean` for times that are small against `V²`. The sectors
that are invariant under `T`, such as the target sector `W_j = 1` for all `j`, are not affected.

## Main definitions

* `LGT.Z2Stark.translate`, `LGT.Z2Stark.translateMatrix`, `LGT.Z2Stark.sectorProb`.

## Main results

* `LGT.Z2Stark.commute_translateMatrix_faulty`.
* `LGT.Z2Stark.exists_mean_sectorProb_le`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

variable {L : ℕ} [NeZero L] {c : Fin L → ℝ} {p : Couplings}

/-- The translation of a configuration by `s` sites. -/
def translate (s : Fin L) : Config L ≃ Config L where
  toFun b := (fun l ↦ b.1 (l - s), fun j ↦ b.2 (j - s))
  invFun b := (fun l ↦ b.1 (l + s), fun j ↦ b.2 (j + s))
  left_inv b := by simp
  right_inv b := by simp

/-- The translation by `s` sites as a matrix. -/
def translateMatrix (s : Fin L) : Matrix (Config L) (Config L) ℂ :=
  of fun a b ↦ if a = translate s b then 1 else 0

theorem translateMatrix_mul (s : Fin L) (M : Matrix (Config L) (Config L) ℂ) (a b : Config L) :
    (translateMatrix s * M) (translate s a) b = M a b := by
  rw [Matrix.mul_apply, sum_eq_single a]
  · simp [translateMatrix]
  · intro k _ hk
    simp [translateMatrix, hk.symm]
  · simp

theorem mul_translateMatrix (s : Fin L) (M : Matrix (Config L) (Config L) ℂ) (a b : Config L) :
    (M * translateMatrix s) a b = M a (translate s b) := by
  rw [Matrix.mul_apply, sum_eq_single (translate s b)]
  · simp [translateMatrix]
  · intro k _ hk
    simp [translateMatrix, hk]
  · simp

/-- Matrices whose elements correspond under the translation. -/
theorem translateMatrix_mul_eq (s : Fin L) {M M' : Matrix (Config L) (Config L) ℂ}
    (h : ∀ a b, M' (translate s a) (translate s b) = M a b) :
    translateMatrix s * M = M' * translateMatrix s := by
  ext a b
  obtain ⟨a, rfl⟩ := (translate s).surjective a
  rw [translateMatrix_mul, mul_translateMatrix, h]

theorem translateMatrix_mem_unitary (s : Fin L) :
    translateMatrix s ∈ unitary (Matrix (Config L) (Config L) ℂ) := by
  have h1 : star (translateMatrix s) * translateMatrix s = 1 := by
    ext a b
    rw [mul_translateMatrix, star_eq_conjTranspose, conjTranspose_apply, translateMatrix, of_apply,
      Matrix.one_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  exact Unitary.mem_iff.mpr ⟨h1, mul_eq_one_comm.mp h1⟩

/-! ### The symmetry of the faulty theory -/

theorem pseudoVal_translate (s j : Fin L) (b : Config L) :
    pseudoVal j (translate s b) = pseudoVal (j - s) b := by
  simp only [pseudoVal, linkPair, translate, Equiv.coe_fn_mk, sub_right_comm]

theorem protection_translate {s : Fin L} (hc : ∀ j, c (j + s) = c j) (b : Config L) :
    protection c (translate s b) = protection c b := by
  rw [protection, protection, ← Equiv.sum_comp (Equiv.addRight s)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.coe_addRight, pseudoVal_translate, hc, add_sub_cancel_right]

private theorem flipLink_translate (s l : Fin L) (b : Config L) :
    flipLink (l + s) (translate s b) = translate s (flipLink l b) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases h : j = l + s
  · subst h
    simp [flipLink, translate]
  · have h' : j - s ≠ l := fun e ↦ h (sub_eq_iff_eq_add.mp e)
    simp [flipLink, translate, h, h']

private theorem swapSites_translate (hL : 2 ≤ L) (s l : Fin L) (b : Config L) :
    swapSites (l + s) (translate s b) = translate s (swapSites l b) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change _ = (swapSites l b).2 (j - s)
  have hs : ∀ (l : Fin L) (b : Config L) (j : Fin L), (swapSites l b).2 j =
      if j = l ∨ j = l + 1 then !b.2 j else b.2 j := fun l b j ↦ by
    have h1 := add_one_ne_self hL l
    by_cases e2 : j = l + 1
    · subst e2
      simp [swapSites]
    by_cases e1 : j = l
    · subst e1
      simp [swapSites, Function.update_of_ne h1.symm]
    · simp [swapSites, e1, e2]
  rw [hs, hs]
  simp only [sub_eq_iff_eq_add, add_right_comm l 1 s]
  rfl

/-- The matrix elements of `H₀ + λ H₁` on the ring are invariant under translations. -/
theorem amp_translate (hL : 2 ≤ L) (s : Fin L) (a b : Config L) :
    amp (ringBonds L) p (translate s a) (translate s b) = amp (ringBonds L) p a b := by
  have h1 : linkEnergy p (translate s a) = linkEnergy p a := by
    rw [linkEnergy, linkEnergy, ← Equiv.sum_comp (Equiv.addRight s)]
    simp [translate]
  rw [amp, amp, h1, ringBonds, ← Equiv.sum_comp (Equiv.addRight s)]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  have e0 : (translate s a).1 (l + s) = a.1 l := by simp [translate]
  have e1 : (translate s a).2 (l + s) = a.2 l := by simp [translate]
  have e2 : (translate s a).2 (l + s + 1) = a.2 (l + 1) := by
    rw [add_right_comm]
    simp [translate]
  simp only [entry, hopAmp, Equiv.coe_addRight, swapSites_translate hL, flipLink_translate,
    EmbeddingLike.apply_eq_iff_eq, e0, e1, e2]

/-- **The translation commutes with the faulty theory** on the ring, for every strength of the
protection, if the weights are invariant under it. -/
theorem commute_translateMatrix_faulty (hL : 2 ≤ L) {s : Fin L} (hc : ∀ j, c (j + s) = c j)
    (V : ℝ) : Commute (translateMatrix s) (faulty (ringBonds L) c p V) := by
  refine translateMatrix_mul_eq s fun a b ↦ ?_
  rw [faulty, Matrix.add_apply, Matrix.add_apply, total_apply hL, total_apply hL, amp_translate hL]
  congr 1
  simp only [Matrix.smul_apply, diagonalReal, diagonal_apply, EmbeddingLike.apply_eq_iff_eq,
    protection_translate hc]

/-! ### The mean probability of a sector -/

/-- The probability to find the state at the time `t` in the sector with the eigenvalues `w`. -/
def sectorProb (H : Matrix (Config L) (Config L) ℂ) (w : Fin L → ℤ) (ψ : Config L → ℂ) (t : ℝ) :
    ℝ := ∑ b : Config L, if (fun j ↦ pseudoVal j b) = w then
      ‖(exp ((-t) • (Complex.I • H)) *ᵥ ψ) b‖ ^ 2 else 0

theorem isHermitian_sectorProj (w : Fin L → ℤ) : (sectorProj w).IsHermitian := by
  rw [Matrix.IsHermitian, sectorProj, diagonal_conjTranspose]
  congr 1
  funext b
  rw [Pi.star_apply]
  split_ifs <;> simp

private theorem sectorProb_eq {H : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian)
    (w : Fin L → ℤ) (ψ : Config L → ℂ) (t : ℝ) :
    sectorProb H w ψ t = (star ψ ⬝ᵥ flow H t (sectorProj w) *ᵥ ψ).re := by
  have h1 : star (exp ((-t) • (Complex.I • H))) = exp (t • (Complex.I • H)) := by
    let _ : NormedAlgebra ℚ (Matrix (Config L) (Config L) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hU := exp_smul_I_smul_mem_unitary (A := Matrix (Config L) (Config L) ℂ) hH (-t)
    have h := exp_smul_mul_exp_neg_smul (Complex.I • H) t
    calc _ = exp (t • (Complex.I • H)) * exp ((-t) • (Complex.I • H)) *
          star (exp ((-t) • (Complex.I • H))) := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, (Unitary.mem_iff.mp hU).2, mul_one]
  set U := exp ((-t) • (Complex.I • H)) with hU
  have h2 : star ψ ⬝ᵥ flow H t (sectorProj w) *ᵥ ψ =
      star (U *ᵥ ψ) ⬝ᵥ sectorProj w *ᵥ (U *ᵥ ψ) := by
    rw [flow, ← h1, ← hU, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      star_eq_conjTranspose]
  rw [h2, sectorProj_mulVec, dotProduct, Complex.re_sum, sectorProb]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sectorPart]
  split_ifs
  · rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · simp

/-- **No sector that is not invariant under the translation is conserved for indefinite times.** On
the ring let the weights of the protection be invariant under the translation by `s = L / 2` sites,
`s + s = 0`, and let the eigenvalues `w` not be invariant. Suppose that the projection `P_w` has no
matrix element between an even and an odd eigenvector of the faulty theory with one energy. Then
there is `C` such that for every normalized state `ψ` the mean over `[0, T]` of the probability of
the sector `w` is at most `1/2 + C / T`, for all `T > 0`. -/
theorem exists_mean_sectorProb_le (hL : 2 ≤ L) {s : Fin L} (hs : s + s = 0)
    (hc : ∀ j, c (j + s) = c j) (p : Couplings) (V : ℝ) {w : Fin L → ℤ}
    (hw : (fun j ↦ w (j - s)) ≠ w)
    (hsep : ∀ (v v' : Config L → ℂ) (e : ℂ), faulty (ringBonds L) c p V *ᵥ v = e • v →
      faulty (ringBonds L) c p V *ᵥ v' = e • v' → translateMatrix s *ᵥ v = v →
      translateMatrix s *ᵥ v' = -v' → star v' ⬝ᵥ sectorProj w *ᵥ v = 0) :
    ∃ C, 0 ≤ C ∧ ∀ ψ : Config L → ℂ, ‖toLp 2 ψ‖ = 1 → ∀ T : ℝ, 0 < T →
      (1 / T) * ∫ t in (0 : ℝ)..T, sectorProb (faulty (ringBonds L) c p V) w ψ t ≤
        1 / 2 + C / T := by
  set H := faulty (ringBonds L) c p V
  set S := translateMatrix s
  set w' : Fin L → ℤ := fun j ↦ w (j - s) with hw'
  have hH : H.IsHermitian := by
    refine (isHermitian_total _ p).add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]
  have hss : ∀ j : Fin L, j - s - s = j := fun j ↦ by rw [sub_sub, hs, sub_zero]
  have hSu := translateMatrix_mem_unitary (L := L) s
  -- the translation is an involution
  have hS2 : S * S = 1 := by
    ext a b
    have hb : translate s (translate s b) = b := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> simp [translate, hss]
    rw [mul_translateMatrix]
    simp only [S, translateMatrix, of_apply, hb, Matrix.one_apply]
  have hSh : S.IsHermitian := by
    have h := (Unitary.mem_iff.mp hSu).1
    calc Sᴴ = star S * (S * S) := by rw [hS2, mul_one, star_eq_conjTranspose]
      _ = S := by rw [← mul_assoc, h, one_mul]
  -- it exchanges the two sectors
  have hSP : ∀ {u u' : Fin L → ℤ}, (∀ j, u' j = u (j - s)) →
      S * sectorProj u = sectorProj u' * S := fun {u u'} hu ↦ by
    refine translateMatrix_mul_eq s fun a b ↦ ?_
    have h : ((fun j ↦ pseudoVal j (translate s a)) = u') ↔ ((fun j ↦ pseudoVal j a) = u) := by
      constructor
      · intro e
        funext j
        have e1 := congrFun e (j + s)
        simp only [pseudoVal_translate, add_sub_cancel_right, hu] at e1
        exact e1
      · rintro rfl
        funext j
        rw [pseudoVal_translate, hu]
    simp only [sectorProj, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, h]
  have h1 : S * sectorProj w = sectorProj w' * S := hSP fun j ↦ rfl
  have h2 : S * sectorProj w' = sectorProj w * S := hSP fun j ↦ by simp only [hw', hss]
  set M := sectorProj w - sectorProj w' with hM
  have hMh : M.IsHermitian := (isHermitian_sectorProj w).sub (isHermitian_sectorProj w')
  have hodd : S * M = -(M * S) := by rw [hM, mul_sub, sub_mul, h1, h2, neg_sub]
  have hsepM : ∀ (v v' : Config L → ℂ) (e z : ℂ), H *ᵥ v = e • v → S *ᵥ v = z • v →
      H *ᵥ v' = e • v' → S *ᵥ v' = (-z) • v' → star v' ⬝ᵥ M *ᵥ v = 0 := by
    -- the matrix element of the second projection follows from the first
    have a1 : ∀ (v v' : Config L → ℂ) (e : ℂ), H *ᵥ v = e • v → H *ᵥ v' = e • v' →
        S *ᵥ v = v → S *ᵥ v' = -v' → star v' ⬝ᵥ M *ᵥ v = 0 := fun v v' e k1 k2 k3 k4 ↦ by
      have k5 : star v' ⬝ᵥ sectorProj w' *ᵥ v = 0 := by
        have k6 : sectorProj w' *ᵥ v = S *ᵥ (sectorProj w *ᵥ v) := by
          rw [mulVec_mulVec, h1, ← mulVec_mulVec, k3]
        rw [k6, star_dotProduct_mulVec_of_isHermitian hSh, k4, star_neg, neg_dotProduct,
          hsep v v' e k1 k2 k3 k4, neg_zero]
      rw [hM, sub_mulVec, dotProduct_sub, hsep v v' e k1 k2 k3 k4, k5, sub_zero]
    intro v v' e z k1 k2 k3 k4
    by_cases hv : v = 0
    · simp [hv]
    have hz : z = 1 ∨ z = -1 := by
      have e1 : (z * z) • v = v := by
        conv_rhs => rw [← one_mulVec v, ← hS2, ← mulVec_mulVec, k2, mulVec_smul, k2, smul_smul]
      obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
      have e2 := congrFun e1 b
      rw [Pi.smul_apply, smul_eq_mul] at e2
      exact mul_self_eq_one_iff.mp (mul_right_cancel₀ hb (e2.trans (one_mul _).symm))
    rcases hz with rfl | rfl
    · exact a1 v v' e k1 k3 (by rw [k2, one_smul]) (by rw [k4, neg_smul, one_smul])
    · have k5 := a1 v' v e k3 k1 (by rw [k4, neg_neg, one_smul]) (by rw [k2, neg_smul, one_smul])
      have k6 : star v' ⬝ᵥ M *ᵥ v = star (star v ⬝ᵥ M *ᵥ v') := by
        rw [star_dotProduct_mulVec_of_isHermitian hMh, star_dotProduct]
      rw [k6, k5, star_zero]
  obtain ⟨C, hC, hmean⟩ := exists_norm_mean_flow_le hH hSu
    (commute_translateMatrix_faulty hL hc V) hMh hodd hsepM
  refine ⟨C / 2, by positivity, fun ψ hψ T hT ↦ ?_⟩
  -- the expectation value as a linear functional
  let φ : Matrix (Config L) (Config L) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (star ψ ⬝ᵥ X *ᵥ ψ).re
      map_add' := fun X Y ↦ by rw [add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun c X ↦ by
        rw [smul_mulVec, dotProduct_smul, Complex.smul_re, RingHom.id_apply] }
  have hφ : ∀ X, φ X = (star ψ ⬝ᵥ X *ᵥ ψ).re := fun _ ↦ rfl
  have hφn : ∀ X, φ X ≤ ‖X‖ := fun X ↦ by
    rw [hφ]
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_star_dotProduct_le _ _).trans ?_))
    rw [hψ, one_mul]
    simpa [hψ] using norm_toLp_mulVec_le X ψ
  have hle : ∀ t, sectorProb H w ψ t ≤ 1 / 2 + 1 / 2 * φ (flow H t M) := fun t ↦ by
    have b1 : φ (flow H t M) = sectorProb H w ψ t - sectorProb H w' ψ t := by
      rw [sectorProb_eq hH, sectorProb_eq hH, hφ, hM, flow, mul_sub, sub_mul, sub_mulVec,
        dotProduct_sub, Complex.sub_re]
      rfl
    have b2 : sectorProb H w ψ t + sectorProb H w' ψ t ≤ 1 := by
      have b3 : ‖toLp 2 (exp ((-t) • (Complex.I • H)) *ᵥ ψ)‖ = 1 := by
        rw [norm_toLp_mulVec_of_mem_unitary (exp_smul_I_smul_mem_unitary hH (-t)), hψ]
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at b3
      rw [sectorProb, sectorProb, ← sum_add_distrib, ← b3]
      refine sum_le_sum fun b _ ↦ ?_
      by_cases e1 : (fun j ↦ pseudoVal j b) = w
      · have e2 : ¬ (fun j ↦ pseudoVal j b) = w' := fun e ↦ hw (e.symm.trans e1)
        rw [ite_eq_left e1, ite_eq_right e2, add_zero]
      · rw [ite_eq_right e1, zero_add]
        split_ifs
        · exact le_rfl
        · positivity
    rw [b1]
    linarith
  have hcont : Continuous fun t ↦ φ (flow H t M) := φ.continuous.comp (continuous_flow H M)
  have hcont' : Continuous fun t ↦ sectorProb H w ψ t := by
    simp only [sectorProb_eq hH, ← hφ]
    exact φ.continuous.comp (continuous_flow H _)
  have hint := (continuous_flow H M).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  have hint' : IntervalIntegrable (fun t ↦ 1 / 2 * φ (flow H t M)) MeasureTheory.volume 0 T :=
    (continuous_const.mul hcont).intervalIntegrable _ _
  have h3 : ∫ t in (0 : ℝ)..T, sectorProb H w ψ t ≤
      ∫ t in (0 : ℝ)..T, (1 / 2 + 1 / 2 * φ (flow H t M)) :=
    intervalIntegral.integral_mono_on hT.le (hcont'.intervalIntegrable _ _)
      (intervalIntegrable_const.add hint') fun t _ ↦ hle t
  rw [intervalIntegral.integral_add intervalIntegrable_const hint', intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul,
    φ.intervalIntegral_comp_comm hint] at h3
  have h4 := (hφn _).trans (hmean T hT)
  rw [map_smul, smul_eq_mul] at h4
  calc (1 / T) * ∫ t in (0 : ℝ)..T, sectorProb H w ψ t
      ≤ (1 / T) * (T * (1 / 2) + 1 / 2 * φ (∫ t in (0 : ℝ)..T, flow H t M)) := by gcongr
    _ = 1 / 2 + 1 / 2 * (1 / T * φ (∫ t in (0 : ℝ)..T, flow H t M)) := by
        field_simp
    _ ≤ 1 / 2 + 1 / 2 * (C / T) := by gcongr
    _ = 1 / 2 + C / 2 / T := by ring

end Z2Stark

end LGT

end
