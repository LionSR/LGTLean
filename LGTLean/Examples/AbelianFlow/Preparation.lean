/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LoopPacking
import LGTLean.Net.SpectralFlow.Circuit

/-!
# Preparation bounds for a two-field band

The squared overlap of a state of correlation range `d` with the band is bounded by
a geometric term in the number of separated strips, plus a stretched exponential in
the strip width. The test includes all normalized superpositions in the band and all
states prepared from product inputs by finite-depth local circuits. The argument uses
only the gap along the ray, without a gap assumption at its starting point.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {A c α : ℝ}

/-- The tradeoff between the number of strips, the buffer and the correlation length.
The additive `5 η` permits an initial uniform correlation error. -/
def HasPreparationBound (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℂ (TorusLink L L → G)), ‖x‖ = 1 → ∀ (d : ℕ) (η : ℝ), 0 ≤ η →
    ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d η →
    ∀ (r k : ℕ), k * (d + 2 * r + 1) ≤ L → ∀ y ∈ W, ‖y‖ = 1 →
      ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 *
        ((9 / 10 : ℝ) ^ k + 5 * η + A * L ^ 2 * Real.exp (-(c * (r : ℝ) ^ α)))

theorem HasPreparationBound.mono (h : HasPreparationBound W A c α)
    {A' : ℝ} (hA : A ≤ A') : HasPreparationBound W A' c α := by
  intro x hx d η hη hcl r k hk y hy hy'
  refine (h x hx d η hη hcl r k hk y hy hy').trans ?_
  gcongr

/-- The same preparation test with one separation and accuracy per level. -/
def HasDyadicPreparation (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℂ (TorusLink L L → G)), ‖x‖ = 1 → ∀ (d : ℕ) (η : ℝ),
    ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d η →
    ∀ (l : ℕ) (r : ℕ → ℕ), 2 * dyadicWidth (fun n ↦ d + 2 * r n) l ≤ L →
      (∀ n < l, η + A * L ^ 2 * Real.exp (-(c * (r n : ℝ) ^ α)) ≤ dyadicError n) →
      ∀ y ∈ W, ‖y‖ = 1 → ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 * dyadicLoss l

theorem HasDyadicPreparation.mono (h : HasDyadicPreparation W A c α)
    {A' : ℝ} (hA : A ≤ A') : HasDyadicPreparation W A' c α := by
  intro x hx d η hcl l r hL hr
  refine h x hx d η hcl l r hL fun n hn ↦ le_trans ?_ (hr n hn)
  gcongr

private theorem inverse_apply {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hu : U ∈ unitary (Matrix n n ℂ)) (x : EuclideanSpace ℂ n) :
    toEuclideanLin (star U) (toEuclideanLin U x) = x := by
  rw [← toEuclideanLin_mul_apply, Unitary.star_mul_self_of_mem hu]
  apply WithLp.ofLp_injective 2
  exact one_mulVec _

/-- The inverse transport takes every vector of the specified band into one
zero-field eigenspace. The dimension is counted on the original links. -/
theorem HasRayGap.exists_inverse_transport [CommGroup G] [Nontrivial G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    ∃ (H : ℝ → LinkMatrix G L) (B U : LinkMatrix G L) (e : ℝ),
      (∀ t, (H t).IsHermitian) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (linkNet G L) (linkGeometry L) M (H t)) ∧
      HasTerms (linkNet G L) (linkGeometry L) M B ∧ IsTransport p s H B U ∧
      (∀ y ∈ Submodule.span ℂ (Set.range w), toEuclideanLin (star U) y ∈
        groundSpace (twoFieldMatrix G L 0 b J 0) e) ∧
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) = Fintype.card G ^ 2 := by
  obtain ⟨H, B, U, e, u, hH, hT, hB, hU, hu0, hu, hmap⟩ := hgap.exists_transport hp hs hM
  obtain ⟨e', hw⟩ := hgap.1
  obtain ⟨v, hv, hv0, -⟩ := exists_zeroField_orbit (0, 0) hu0
    (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero))
  have hspan := map_span_eq_of_card hU.1 hv hw.orthonormal
    (by simp [Fintype.card_prod, sq]) (fun i ↦ hmap (hv0 i))
  let S := groundSpace (twoFieldMatrix G L 0 b J 0) e
  have hS : Submodule.span ℂ (Set.range v) ≤ S := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hv0 i)
  have hinv (y) (hy : y ∈ Submodule.span ℂ (Set.range w)) :
      toEuclideanLin (star U) y ∈ Submodule.span ℂ (Set.range v) := by
    rw [← hspan] at hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    rwa [inverse_apply hU.1]
  have heq : S = Submodule.span ℂ (Set.range v) := by
    refine le_antisymm (fun z hz ↦ ?_) hS
    simpa only [inverse_apply hU.1] using hinv _ (hmap hz)
  have hdim : Module.finrank ℂ S = Fintype.card G ^ 2 := by
    rw [heq, finrank_span_eq_card hv.linearIndependent, Fintype.card_prod, sq]
  exact ⟨H, B, U, e, hH, hT, hB, hU, fun y hy ↦ hS (hinv y hy), hdim⟩

/-- **Many parallel strips obstruct short-range preparation throughout the gapped region.**
The dimension factor is the number of low levels, uniform in the volume. -/
theorem HasRayGap.preparation [CommGroup G] [Nontrivial G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasPreparationBound (Submodule.span ℂ (Set.range w)) (40 * localizationCost p s 8 2 M)
      (rate p s 8 2 M / 2) (kernelExponent p) ∧
    HasDyadicPreparation (Submodule.span ℂ (Set.range w)) (8 * localizationCost p s 8 2 M)
      (rate p s 8 2 M / 2) (kernelExponent p) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hl : 0 < localizationCost p s 8 2 M := mul_pos (by positivity)
    (weightMass_pos (by norm_num) _ (half_pos (rate_pos hp hs 8 2 hM0)) (kernelExponent_pos hp))
  obtain ⟨H, B, U, e, hH, hT, hB, hU, hinv, hdim⟩ :=
    hgap.exists_inverse_transport hp hs hM
  have hcard : (Fintype.card (TorusLink L L) : ℝ) = L * L * (2 : ℝ) := by
    simp [TorusLink, Fintype.card_prod, ZMod.card]
  constructor
  · intro x hx d η hη hcl r k hk y hy hy'
    have hc := hU.clustersAt hp hs (by norm_num) hM0 hH hT hB hx hcl r
    have h1 := zeroField_overlap ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU.1) x).trans
        hx)
      (hinv y hy) ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU.1) y).trans hy') hc
          (by positivity) hk
    rw [inner_unitary (Unitary.star_mem hU.1), hdim] at h1
    refine h1.trans_eq ?_
    rw [Nat.cast_pow, hcard]
    ring
  · intro x hx d η hcl l r hL hr y hy hy'
    have hc (n : ℕ) (hn : n < l) : ClustersAt (X := fun _ ↦ G) (linkGeometry L)
        (toEuclideanLin (star U) x) (d + 2 * r n) (dyadicError n) := by
      intro R S hsep O hO X hX hO' hX'
      refine (hU.clustersAt hp hs (by norm_num) hM0 hH hT hB hx hcl (r n)
        R S hsep O hO X hX hO' hX').trans (le_trans (le_of_eq ?_) (hr n hn))
      rw [hcard]
      ring
    have h1 := zeroField_dyadic ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU.1) x).trans
        hx)
      (hinv y hy) ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU.1) y).trans hy') hc hL
    rw [inner_unitary (Unitary.star_mem hU.1), hdim, Nat.cast_pow] at h1
    exact h1

/-- **Depth, gate diameter and fidelity.** The input may be any product vector in the
sense of QICLean's unitary circuit model. -/
theorem HasPreparationBound.circuit {G : Type} [Fintype G] [DecidableEq G]
    {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
    (h : HasPreparationBound W A c α) {Γ : QuantumCircuit.Geometry (TorusLink L L)}
    [Finite Γ.Cell] (hpos : ∀ b, 0 < Γ.cost b) {s t k r : ℕ}
    (hd : CellDiameterLE (linkGeometry L) Γ s)
    {x y : EuclideanSpace ℂ (TorusLink L L → G)}
    (hp : QuantumCircuit.IsPreparedInDepth (X := fun _ ↦ G) Γ t x.ofLp)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1) (hk : k * (2 * (t * s) + 2 * r + 1) ≤ L) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 *
      ((9 / 10 : ℝ) ^ k + A * L ^ 2 * Real.exp (-(c * (r : ℝ) ^ α))) := by
  simpa only [mul_zero, add_zero] using h x hx _ 0 le_rfl (clustersAt_of_prepared hd hpos hp hx)
    r k hk y hy hy'

end LGT.AbelianFields

end
