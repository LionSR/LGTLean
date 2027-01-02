/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LoopPacking
import LGTLean.Net.SpectralFlow.Circuit

/-!
# Short-range correlated states have small overlap with a low-energy band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main result. `HasRayGap w a b J h s` means that
`twoFieldMatrix G L a b J h` has the low-energy band spanned by the `|G| ^ 2` orthonormal vectors
`w i`, and that for `0 < t < 1` the Hamiltonian with the couplings `(t a, b, J, t h)` has some band
of `|G| ^ 2` levels. Each band is contained in an interval `[e, e + s]`, and the energies on its
orthogonal complement are at least `e + 4 s`. Nothing is assumed about a gap at `t = 0`. Assume this
with `s > 0` and `|a| + |b| + |J| + |h| ≤ M`, let `p ≥ 1`, and let `W` be the span of the `w i`.

`ClustersAt (linkGeometry L) x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all
contractions `A`, `B` supported in regions at distance more than `d`. Let `x` be a unit vector with
`ClustersAt (linkGeometry L) x d η`, `η ≥ 0`, and let `k (d + 2 r + 1) ≤ L`. Then for every unit
vector `y ∈ W`

    |⟨x, y⟩| ^ 2 ≤ |G| ^ 2 ((9 / 10) ^ k + 5 η + A L ^ 2 exp (-κ r ^ (p / (p + 1)))),

with `A = 40 · localizationCost p s 8 2 M` and `κ = rate p s 8 2 M / 2` (`HasPreparationBound`). A
second bound (`HasDyadicPreparation`) uses a hierarchy of separations `d + 2 r_n` in place of `k`
equally spaced strips. In particular these are bounds on the fidelity with which a circuit of finite
depth can prepare a state of `W` from a product state.

For the proof, the inverse of the spectral flow maps `W` into an eigenspace at zero fields and
enlarges the correlation range of `x` by `2 r`, up to the last term of the bound. Then the results
of `LGT.AbelianFields.zeroField_overlap` apply.

## Main definitions

* `LGT.AbelianFields.HasPreparationBound`, `LGT.AbelianFields.HasDyadicPreparation`: the two bounds,
  for given constants.

## Main results

* `LGT.AbelianFields.HasRayGap.preparation`: both bounds for a band with a gap along the ray.
* `LGT.AbelianFields.HasPreparationBound.circuit`: the bound for states prepared by circuits.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {A c α : ℝ}

/-- For every unit vector `x` with correlations at most `η ≥ 0` beyond distance `d`, all `r`, `k`
with `k (d + 2 r + 1) ≤ L`, and every unit vector `y ∈ W`,
`|⟨x, y⟩| ^ 2 ≤ |G| ^ 2 ((9 / 10) ^ k + 5 η + A L ^ 2 exp (-c r ^ α))`. -/
def HasPreparationBound (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℂ (TorusLink L L → G)), ‖x‖ = 1 → ∀ (d : ℕ) (η : ℝ), 0 ≤ η →
    ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d η →
    ∀ (r k : ℕ), k * (d + 2 * r + 1) ≤ L → ∀ y ∈ W, ‖y‖ = 1 →
      ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 *
        ((9 / 10 : ℝ) ^ k + 5 * η + A * L ^ 2 * Real.exp (-(c * (r : ℝ) ^ α)))

/-- The constant `A` in the bound may be increased. -/
theorem HasPreparationBound.mono (h : HasPreparationBound W A c α)
    {A' : ℝ} (hA : A ≤ A') : HasPreparationBound W A' c α := by
  intro x hx d η hη hcl r k hk y hy hy'
  refine (h x hx d η hη hcl r k hk y hy hy').trans ?_
  gcongr

/-- For every unit vector `x` with correlations at most `η` beyond distance `d`, and every level `l`
with distances `r n` such that the hierarchy with the separations `d + 2 r n` fits twice into `L`
and `η + A L ^ 2 exp (-c (r n) ^ α) ≤ dyadicError n` for `n < l`, every unit vector `y ∈ W`
satisfies `|⟨x, y⟩| ^ 2 ≤ |G| ^ 2 · dyadicLoss l`. -/
def HasDyadicPreparation (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℂ (TorusLink L L → G)), ‖x‖ = 1 → ∀ (d : ℕ) (η : ℝ),
    ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d η →
    ∀ (l : ℕ) (r : ℕ → ℕ), 2 * dyadicWidth (fun n ↦ d + 2 * r n) l ≤ L →
      (∀ n < l, η + A * L ^ 2 * Real.exp (-(c * (r n : ℝ) ^ α)) ≤ dyadicError n) →
      ∀ y ∈ W, ‖y‖ = 1 → ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 * dyadicLoss l

/-- The constant `A` in the bound may be increased. -/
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

/-- Let `G` be nontrivial, `HasRayGap w a b J h s` with `s > 0`, `|a| + |b| + |J| + |h| ≤ M` and
`p ≥ 1`. There are a transport `U` of the spectral flow, along Hamiltonians with terms of range one
and norm at most `M`, and an eigenspace of dimension `|G| ^ 2` at zero fields such that `U*` maps
the span of the `w i` into it. -/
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

/-- **Bounds on the overlap with short-range correlated states.** Let `G` be nontrivial,
`HasRayGap w a b J h s` with `s > 0`, `|a| + |b| + |J| + |h| ≤ M` and `p ≥ 1`. The span of the `w i`
satisfies `HasPreparationBound` with the prefactor `40 · localizationCost p s 8 2 M` and
`HasDyadicPreparation` with the prefactor `8 · localizationCost p s 8 2 M`, both with the rate
`rate p s 8 2 M / 2` and the exponent `p / (p + 1)`. -/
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

/-- **Fidelity of states prepared by a circuit.** Let the gates have diameter at most `s` and
positive cost, and let the unit vector `x` be prepared from a product vector by a unitary circuit of
depth at most `t`. If `k (2 t s + 2 r + 1) ≤ L`, then every unit vector `y ∈ W` satisfies
`|⟨x, y⟩| ^ 2 ≤ |G| ^ 2 ((9 / 10) ^ k + A L ^ 2 exp (-c r ^ α))`. -/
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
