/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroProfile
import LGTLean.Models.SU3Vertex.SeventhSpectrum

/-!
# One observation for the entire Casimir

In the full basis we still use the endpoint of the shorter
chain with smaller residual sum. The same component separates
every level over the complex numbers, now including zero.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem assemble_eigen_iff (v : Fin (n + 2) → ℂ) (z : ℂ) :
    seventhCasimir (Q.assemble s n t v) = (z / Q.totalScale n t) • Q.assemble s n t v ↔
      Q.longMat n t *ᵥ v = z • v := by
  rw [← (smul_right_injective _ (Q.totalScale_ne_zero n t)).eq_iff, ← assemble_action,
    smul_smul, mul_div_cancel₀ _ (Q.totalScale_ne_zero n t), ← map_smul,
    (Q.assemble_injective s n t).eq_iff]

theorem longMat_nonneg {z : ℂ} {v : Fin (n + 2) → ℂ} (hv : v ≠ 0)
    (h : Q.longMat n t *ᵥ v = z • v) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have h₀ : Q.assemble false n t v ≠ 0 :=
    fun e ↦ hv (Q.assemble_injective false n t (e.trans (map_zero _).symm))
  obtain ⟨r, hr, he⟩ := nonneg_of_seventhCasimir_eq_smul
    (sector_le_harmonic _ (Q.assemble_mem false n t v)) h₀
    ((Q.assemble_eigen_iff false n t v z).mpr h)
  refine ⟨r * Q.totalScale n t, mul_nonneg hr (Q.totalScale_pos n t).le, ?_⟩
  rw [Complex.ofReal_mul]
  exact ((div_eq_iff (Q.totalScale_ne_zero n t)).mp he).trans
    (congrArg ((r : ℂ) * ·) (Q.map_totalScale n t Complex.ofRealHom).symm)

theorem longMat_detect {z : ℂ} {v : Fin (n + 2) → ℂ} (h : Q.longMat n t *ᵥ v = z • v)
    (hj : v (Q.sampleEnd n).castSucc = 0) : v = 0 := by
  by_cases hz : z = 0
  · rw [hz, zero_smul] at h
    exact Q.zeroProfile_detect n t v h _ hj
  by_contra hv
  obtain ⟨r, hr, rfl⟩ := Q.longMat_nonneg n t hv h
  have hp := lt_of_le_of_ne hr (fun he ↦ hz (by rw [← he, Complex.ofReal_zero]))
  have hh := congrFun h (Fin.last (n + 1))
  rw [longMat_last, Pi.smul_apply, smul_eq_mul] at hh
  have hl := (mul_eq_zero.mp hh.symm).resolve_left hz
  have hi := Q.longMat_init n t v
  rw [h, hl, zero_smul, add_zero, mulVec_mulVec] at hi
  have hm := Q.sample_zero n t (perronFor _) hp (v := v ∘ Fin.castSucc)
    (by rw [map_product]; exact hi.symm) hj
  apply hv
  funext i
  cases i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrFun hm i

/-- The distinguished coordinate in the final matrix. -/
def probe : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Q.sampleEnd n).castSucc

theorem fullPencil_detect (z : ℂ) (v : Fin (n + 2) → ℂ)
    (hv : Q.fullPencil n t z *ᵥ v = 0) (hh : Q.probe n v = 0) : v = 0 := by
  let x := Q.restore (n + 1) v
  have hu : Q.encode (n + 1) x = v := Q.encode_restore (n + 1) v
  rw [← hu, fullPencil_encode] at hv
  have he := Q.longMat_detect n t hv (by
    change v (Q.sampleEnd n).castSucc / _ = 0
    rw [show v (Q.sampleEnd n).castSucc = 0 from hh, zero_div])
  rw [← hu, he, map_zero]

theorem localDet_nonneg {z : ℂ} (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  obtain ⟨v, hv, he⟩ := (Q.fullPencil_singular n t z).mp h
  rw [← Q.encode_restore (n + 1) v, fullPencil_encode] at he
  exact Q.longMat_nonneg n t (fun e ↦ hv (by rw [← Q.encode_restore (n + 1) v, e, map_zero])) he

end LGT.SU3Vertex.LoopChart.LoopChain

end
