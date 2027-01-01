/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ZeroField
import LGTLean.Net.SpectralFlow.BandPath

/-!
# From a band gap along a ray to macroscopic local order

For the full finite abelian gauge model we only need a uniform gap above the low band on
the **open** ray and at the terminal point. The conclusion controls every operator whose
support leaves a buffer around two cuts. The region need not be a square or connected. The
error is measured on the whole band, with prefactor linear in `L`, independent of the dimension
of the operator algebra on the region.
-/

open Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {M s a b J h : ℝ} {p : ℕ}

/-- Uniform scalar compression for any region at distance at least `r` from a winding cross. -/
def HasBufferedOrder (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (z : ZMod L × ZMod L) (r : ℕ) (R : Finset (TorusLink L L)),
    (∀ e ∈ R, r ≤ clearance z e) → ∀ O ∈ (linkNet G L).region R,
      ScalarCompression W O (A * L * Real.exp (-(c * (r : ℝ) ^ α)) * ‖O‖)

/-- The price of the two cuts and the unit-length path. -/
def orderPrefactor (s M : ℝ) : ℝ := 8 * Real.exp (2 * generatorStrength s 8 2 M)

theorem orderPrefactor_pos (s M : ℝ) : 0 < orderPrefactor s M := by
  unfold orderPrefactor
  positivity

/-- A band at the endpoint and a gap along the open segment. Intermediate bases and
energy offsets can be chosen separately at every point. -/
def HasRayGap (w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G))
    (a b J h s : ℝ) : Prop :=
  (∃ e, IsGappedVacua (twoFieldMatrix G L a b J h) w e s (4 * s)) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (v : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)) (e : ℝ),
      IsGappedVacua (twoFieldMatrix G L (t * a) b J (t * h)) v e s (4 * s)

variable {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}

/-- Transport from a specified bottom energy at zero field. In particular the starting
space can be chosen once for every circuit scale. -/
theorem HasRayGap.exists_transport_from {e : ℝ} (hgap : HasRayGap w a b J h s)
    (hp : 1 ≤ p) (hs : 0 < s) (hM : |a| + |b| + |J| + |h| ≤ M)
    (he : ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (twoFieldMatrix G L 0 b J 0) x⟫_ℂ).re) :
    ∃ (H : ℝ → LinkMatrix G L) (B U : LinkMatrix G L),
      (∀ t, (H t).IsHermitian) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (linkNet G L) (linkGeometry L) M (H t)) ∧
      HasTerms (linkNet G L) (linkGeometry L) M B ∧ IsTransport p s H B U ∧
      groundSpace (twoFieldMatrix G L 0 b J 0) e ≤
        (Submodule.span ℂ (Set.range w)).comap (toEuclideanLin U) := by
  obtain ⟨⟨e', hw⟩, hgap⟩ := hgap
  let H := fun t : ℝ ↦ twoFieldMatrix G L (t * a) b J (t * h)
  let B := twoFieldMatrix G L a 0 0 h
  have hH (t) : (H t).IsHermitian := twoFieldMatrix_hermitian G L ..
  have hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (linkNet G L) (linkGeometry L) M (H t) := by
    rintro t ⟨ht, ht'⟩
    refine (twoFieldMatrix_hasTerms G L ..).mono (le_trans ?_ hM)
    rw [abs_mul, abs_mul, abs_of_nonneg ht]
    have h1 (u : ℝ) := mul_le_of_le_one_left (abs_nonneg u) ht'.le
    linarith [h1 a, h1 h]
  have hB : HasTerms (linkNet G L) (linkGeometry L) M B := by
    refine (twoFieldMatrix_hasTerms G L ..).mono (le_trans ?_ hM)
    rw [abs_zero]
    linarith [abs_nonneg b, abs_nonneg J]
  obtain ⟨U, hU⟩ := ManyBody.SpectralFlow.exists_transport p s hH hB.selfAdjoint
  have hmin : ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (H 0) x⟫_ℂ).re := by simpa [H] using he
  have h1 : IsGappedVacua (H 1) w e' s (4 * s) := by simpa [H] using hw
  have hmap := hU.mapsTo_band hp hs hH hB.selfAdjoint (twoFieldMatrix_path G L a b J h)
    hmin hgap h1
  exact ⟨H, B, U, hH, hT, hB, hU, by simpa [H] using hmap⟩

/-- The unitary transport used in both directions of the code-distance estimate. -/
theorem HasRayGap.exists_transport (hgap : HasRayGap w a b J h s)
    (hp : 1 ≤ p) (hs : 0 < s) (hM : |a| + |b| + |J| + |h| ≤ M) :
    ∃ (H : ℝ → LinkMatrix G L) (B U : LinkMatrix G L) (e : ℝ)
      (x : EuclideanSpace ℂ (TorusLink L L → G)),
      (∀ t, (H t).IsHermitian) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (linkNet G L) (linkGeometry L) M (H t)) ∧
      HasTerms (linkNet G L) (linkGeometry L) M B ∧ IsTransport p s H B U ∧
      x ∈ groundSpace (twoFieldMatrix G L 0 b J 0) e ∧ ‖x‖ = 1 ∧
      groundSpace (twoFieldMatrix G L 0 b J 0) e ≤
        (Submodule.span ℂ (Set.range w)).comap (toEuclideanLin U) := by
  obtain ⟨e, he, x, hx, hxe⟩ :=
    IsGappedVacua.exists_lowest (twoFieldMatrix_hermitian G L 0 b J 0)
  obtain ⟨H, B, U, hH, hT, hB, hU, hm⟩ := hgap.exists_transport_from hp hs hM he
  exact ⟨H, B, U, e, x, hH, hT, hB, hU, (mem_groundSpace_iff.2 hxe), hx, hm⟩

/-- **A local order criterion for both fields.** A gap above a band of `|G|²` states along
the ray gives scalar compression with exponent `p/(p+1)` for any positive integer `p`.
The constants depend on the local interaction bound, the gap scale and `p` alone. -/
theorem HasRayGap.bufferedOrder (hgap : HasRayGap w a b J h s)
    (hp : 1 ≤ p) (hs : 0 < s) (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasBufferedOrder (Submodule.span ℂ (Set.range w)) (orderPrefactor s M)
      (rate p s 8 2 M) (kernelExponent p) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  obtain ⟨H, B, U, e, x, hH, hT, hB, hU, hx0, hx, hmap⟩ := hgap.exists_transport hp hs hM
  obtain ⟨e', hw⟩ := hgap.1
  intro z r R hR O hO
  obtain ⟨v, hv, hv0, hc⟩ := exists_zeroField_orbit z hx0
    (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))
  have hspan := map_span_eq_of_card hU.1 hv hw.orthonormal
    (by simp [Fintype.card_prod, sq]) (fun i ↦ hmap (hv0 i))
  rw [← hspan]
  have h2 := hU.scalarCompression hp hs (by norm_num) hM0 hH hT hB (isDistance_clearance z r)
    (R := R) (fun e he ↦ Nat.sub_eq_zero_of_le (hR e he)) (Nat.cast_nonneg r)
    (Z := windingCuts z) (fun e he ↦ by simp [clearance_eq_zero he]) hc hO
  refine h2.mono ?_
  have h3 : ((windingCuts z).card : ℝ) ≤ 4 * L := by exact_mod_cast card_windingCuts_le z
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by unfold orderPrefactor; ring)

end LGT.AbelianFields

end
