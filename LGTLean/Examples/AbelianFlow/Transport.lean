/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ZeroField
import LGTLean.Net.SpectralFlow.BandPath

/-!
# Local indistinguishability of the states of a band with a gap along a ray

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. The Hamiltonian is `twoFieldMatrix G L a b J h = a ∑ e, (1 - P_e) + b ∑ v, (1 - Q_v) + J ∑
v, (1 - R_v) + h ∑ e, (1 - S_e)`. Here `P_e` averages over the group element on the link `e`, `Q_v`
projects onto trivial flux through the plaquette at `v`, `R_v` averages over the gauge
transformations at the vertex `v`, and `S_e` projects onto `g e = 1`. `HasRayGap w a b J h s` means
that `twoFieldMatrix G L a b J h` has the low-energy band spanned by the `|G| ^ 2` orthonormal
vectors `w i`, and that for `0 < t < 1` the Hamiltonian with the couplings `(t a, b, J, t h)` has
some band of `|G| ^ 2` levels. Each band is contained in an interval `[e, e + s]`, and the energies
on its orthogonal complement are at least `e + 4 s`. Nothing is assumed about a gap at `t = 0`.

The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in the row
`z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of the base
point of `e` from that column and that row. `ScalarCompression W O ε` means that there is a number
`m` with `|⟨x, O y⟩ - m ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖` for all `x, y ∈ W`.

Assume `HasRayGap w a b J h s` with `s > 0` and `|a| + |b| + |J| + |h| ≤ M`, and let `W` be the span
of the `w i`. Then for every `p ≥ 1`, every `z`, and every operator `O` supported on links with
clearance at least `r` from `z`,

    ScalarCompression W O (A L exp (-κ r ^ (p / (p + 1))) ‖O‖)

with `A = orderPrefactor s M` and `κ = rate p s 8 2 M > 0`, where `8` and `2` are the growth
constants of the torus: a ball of radius `r` has at most `8 (1 + r) ^ 2` links. The constants do not
depend on `L` or on the region. The factor `L` comes from the number of links of the cross.

For the proof, the spectral flow along the ray gives a unitary `U` mapping the lowest eigenspace at
`t = 0` into `W`. There the states with different windings cannot be distinguished away from the
cross (`exists_zeroField_orbit`), and `U* O U` is nearly supported away from the cross.

## Main definitions

* `LGT.AbelianFields.HasRayGap`: the spectral hypothesis.
* `LGT.AbelianFields.HasBufferedOrder`: the conclusion, for given constants.

## Main results

* `LGT.AbelianFields.HasRayGap.exists_transport`: the spectral flow for this path.
* `LGT.AbelianFields.HasRayGap.bufferedOrder`: local indistinguishability.
-/

open Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {M s a b J h : ℝ} {p : ℕ}

/-- For every cross `z`, every `r` and every operator `O` supported on links with clearance at least
`r` from `z`, there is a number `m` with `|⟨x, O y⟩ - m ⟨x, y⟩| ≤ A L exp (-c r ^ α) ‖O‖ ‖x‖ ‖y‖`
for all `x, y ∈ W`. -/
def HasBufferedOrder (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (z : ZMod L × ZMod L) (r : ℕ) (R : Finset (TorusLink L L)),
    (∀ e ∈ R, r ≤ clearance z e) → ∀ O ∈ (linkNet G L).region R,
      ScalarCompression W O (A * L * Real.exp (-(c * (r : ℝ) ^ α)) * ‖O‖)

/-- The constant `8 exp (2 · generatorStrength s 8 2 M)`. A cross has at most `4 L` links, which
accounts for a factor four. -/
def orderPrefactor (s M : ℝ) : ℝ := 8 * Real.exp (2 * generatorStrength s 8 2 M)

theorem orderPrefactor_pos (s M : ℝ) : 0 < orderPrefactor s M := by
  unfold orderPrefactor
  positivity

/-- The vectors `w i` span a band of `|G| ^ 2` levels of `twoFieldMatrix G L a b J h` with energies
in some interval `[e, e + s]` and the other energies at least `e + 4 s`, and for every `0 < t < 1`
the Hamiltonian with the couplings `(t a, b, J, t h)` has a band of `|G| ^ 2` levels with the same
constants. -/
def HasRayGap (w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G))
    (a b J h s : ℝ) : Prop :=
  (∃ e, IsGappedVacua (twoFieldMatrix G L a b J h) w e s (4 * s)) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (v : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)) (e : ℝ),
      IsGappedVacua (twoFieldMatrix G L (t * a) b J (t * h)) v e s (4 * s)

variable {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}

/-- Let `HasRayGap w a b J h s` hold with `s > 0` and `|a| + |b| + |J| + |h| ≤ M`, let `p ≥ 1`, and
let `e` be a lower bound for the spectrum at zero fields. There is a transport `U` of the spectral
flow, along Hamiltonians with terms of range one and norm at most `M`, that maps the eigenspace at
`e` of `twoFieldMatrix G L 0 b J 0` into the span of the `w i`. -/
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

/-- Under the same hypotheses there are a transport `U` and a real `e` such that the eigenspace at
`e` of `twoFieldMatrix G L 0 b J 0` contains a unit vector and is mapped by `U` into the span of the
`w i`. -/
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

/-- **Local indistinguishability from a gap along the ray.** Let `HasRayGap w a b J h s` hold with
`s > 0` and `|a| + |b| + |J| + |h| ≤ M`, and let `p ≥ 1`. Every operator `O` supported on links with
clearance at least `r` from some cross is scalar on the span of the `w i`, up to the error
`A L exp (-κ r ^ (p / (p + 1))) ‖O‖`, with `A = orderPrefactor s M` and `κ = rate p s 8 2 M`. -/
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
