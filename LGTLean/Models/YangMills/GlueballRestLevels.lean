/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballGrid
import LGTLean.Models.YangMills.GlueballPlaneWaves
import LGTLean.Models.YangMills.GlueballTorusMass
import LGTLean.Net.RayleighBounds
import LGTLean.Reduction.BlochSign

/-!
# The levels of the glueball band above the least energy at rest

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`. Here the coupling `β` may
depend on the plane of the plaquette. The numbers `orderedLevels k j` are the eigenvalues of
`t(k) - E_0` in nonincreasing order (`GlueballGrid.lean`).

Every one of them, at a momentum of the torus, is `E_j - E_0` for a level of the band with a
gauge-invariant eigenstate of this momentum. For signs `s_i = ±1`, `signedMatrix s A` is the matrix
`s_i s_j A_ij`, and `HasRayleighBounds A l u δ` says that
`Re ⟨v, A v⟩ ≥ l ‖v‖² + δ ∑_{i,j} |v_i - v_j|²` for every vector `v` and `Re ⟨1, A 1⟩ ≤ u |Q|` for
the constant vector. If, for signs `s` and some `δ ≥ 0`, the matrices `s_i s_j t_ij(k)` have the
Rayleigh bounds `r + f(k)` and `r + u(k)`, with `f(0) = u(0) = 0`, then the least level at rest is
`r - E_0`, and all levels at `k` are at least `r - E_0 + f(k)`. If the least level at rest is the
least of all levels, then it is the mass on the torus (`IsTorusMass`), for `a, c, g > 0`,
`K (θ / a) (4 c + g) ≤ g / 2` and `4 K θ ≤ a min (4 c, g / 2)`.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_momentum_orderedLevels`: levels and eigenstates.
* `LGT.YangMills.IsLinkBasis.IsCovariantBand.orderedLevels_at_signed_rest`: the least level at rest.
* `LGT.YangMills.IsLinkBasis.IsCovariantBand.isTorusMass_of_orderedLevels`: the mass.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]
  {dir : Q → Plane D} {ori : Q → Bool}
  {β : Plane D → ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable [DecidableEq Q]

/-- The number `r + E_0` is an eigenvalue of `t(k)` if and only if `r` is one of the ordered levels
at `k`. -/
theorem IsLinkBasis.IsCovariantBand.mem_spectrum_iff_orderedLevels
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) (r : ℝ) :
    ((r + E 0 : ℝ) : ℂ) ∈ spectrum ℂ (blochMatrix t fun μ ↦ k μ) ↔
      ∃ j, h.orderedLevels k j = r := by
  rw [Complex.ofReal_add, spectrum.add_mem_iff, Algebra.algebraMap_eq_smul_one,
    neg_add_eq_sub, Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    (h.isHermitian_excitation k).roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
  simp [IsLinkBasis.IsCovariantBand.orderedLevels]

/-- At a momentum `k` of the torus every ordered level is `E_j - E_0` for a level `E_j` of the band
with a normalized gauge-invariant eigenstate of this momentum. -/
theorem IsLinkBasis.IsCovariantBand.exists_momentum_orderedLevels
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (i : Fin (Fintype.card Q)) :
    ∃ j : Fin m, E j.succ - E 0 = h.orderedLevels k i ∧
      hb.HasMomentumLevel β a Ψ lam χ (E j.succ) := by
  obtain ⟨w, e, hw, hs, hm, he, hj, hroot⟩ := h.exists_momentum_basis hk
  have hh := (h.mem_spectrum_iff_orderedLevels k _).2 ⟨i, rfl⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, hroot, Multiset.mem_map] at hh
  obtain ⟨q, _, hq⟩ := hh
  obtain ⟨j, hj⟩ := hj q
  obtain ⟨hx, hy⟩ := (hs (w q)).1 (Submodule.subset_span (Set.mem_range_self q))
  refine ⟨j, ?_, ?_⟩
  · rw [← hj, Complex.ofReal_injective hq, add_sub_cancel_right]
  · rw [← hj]
    exact ⟨w q, hw.1 q, hm q, hx, hy, he q⟩

/-- Let the matrices `s_i s_j t_ij(k)`, `s_i = ±1`, have the Rayleigh bounds `r + f(k)` and
`r + u(k)`, `f(0) = u(0) = 0`, at all momenta of the torus. Then the least level at rest, that of
the last index `j`, is `r - E_0`, and every level at a momentum `k` of the torus is larger by at
least `f(k)`. -/
theorem IsLinkBasis.IsCovariantBand.orderedLevels_at_signed_rest [Nonempty Q]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) {r δ : ℝ}
    {s : Q → ℝ} (hs : ∀ i, s i * s i = 1)
    {f u : (Fin D → ℝ) → ℝ} (hδ : 0 ≤ δ) (hf : f 0 = 0) (hu : u 0 = 0)
    (hA : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ)) (r + f k) (r + u k) δ)
    {j : Fin (Fintype.card Q)} (hj : ∀ k, k ≤ j) :
    h.orderedLevels 0 j = r - E 0 ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ i,
        h.orderedLevels 0 j + f k ≤ h.orderedLevels k i := by
  have hsp (k : Fin D → ℝ) :
      spectrum ℂ (signedMatrix s (blochMatrix t fun μ ↦ k μ)) =
        spectrum ℂ (blochMatrix t fun μ ↦ k μ) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_signedMatrix hs,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hl (k : Fin D → ℝ) (hk : IsTorusMomentum L (fun μ ↦ k μ)) (i) :
      r - E 0 + f k ≤ h.orderedLevels k i := by
    have H := (h.mem_spectrum_iff_orderedLevels k _).2 ⟨i, rfl⟩
    rw [← hsp k] at H
    replace H := (hA k hk).le_re hδ H
    rw [Complex.ofReal_re] at H
    linarith
  have ht : IsTorusMomentum L (fun μ ↦ (((0 : Fin D → ℝ) μ : ℝ) : ℂ)) :=
    ⟨1, fun μ ↦ by simp⟩
  have he : h.orderedLevels 0 j = r - E 0 := by
    refine le_antisymm ?_ (by simpa only [hf, add_zero] using hl 0 ht j)
    obtain ⟨x, hx, hx'⟩ := (hA 0 ht).exists_le
      (isHermitian_signedMatrix s
        (isHermitian_blochMatrix h.isHermitian h.shift_matrix fun _ ↦ Complex.ofReal_im _))
    rw [hsp 0] at hx
    obtain ⟨i, hi⟩ := (h.mem_spectrum_iff_orderedLevels 0 (x - E 0)).1
      (by rw [sub_add_cancel]; exact hx)
    have ho : h.orderedLevels 0 j ≤ h.orderedLevels 0 i :=
      (h.isHermitian_excitation 0).eigenvalues₀_antitone (hj i)
    rw [hu] at hx'
    linarith
  exact ⟨he, by rw [he]; exact hl⟩

/-- The case `s = 1` of the previous theorem: if the matrices `t(k)` have the Rayleigh bounds
`r + f(k)` and `r + u(k)`, `f(0) = u(0) = 0`, then the least level at rest is `r - E_0`, and every
level at `k` is larger by at least `f(k)`. -/
theorem IsLinkBasis.IsCovariantBand.orderedLevels_at_rest [Nonempty Q]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) {r δ : ℝ}
    {f u : (Fin D → ℝ) → ℝ} (hδ : 0 ≤ δ) (hf : f 0 = 0) (hu : u 0 = 0)
    (hA : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (blochMatrix t fun μ ↦ k μ) (r + f k) (r + u k) δ)
    {j : Fin (Fintype.card Q)} (hj : ∀ k, k ≤ j) :
    h.orderedLevels 0 j = r - E 0 ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ i,
        h.orderedLevels 0 j + f k ≤ h.orderedLevels k i := by
  exact h.orderedLevels_at_signed_rest (s := fun _ ↦ 1) (fun _ ↦ one_mul 1) hδ hf hu
    (fun k hk ↦ by rw [signedMatrix_const_one]; exact hA k hk) hj

/-- Under the smallness conditions on `K θ` of the module docstring, if the least level at rest is
at most every level at every momentum of the torus, then it is the mass on the torus: the least
energy above the vacuum in the whole gauge-invariant space orthogonal to the vacuum. -/
theorem IsLinkBasis.IsCovariantBand.isTorusMass_of_orderedLevels [Nonempty Q]
    {β : ℂ} (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g)
    {j : Fin (Fintype.card Q)}
    (hl : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ i,
      h.orderedLevels 0 j ≤ h.orderedLevels k i) :
    hb.IsTorusMass L D a β (h.orderedLevels 0 j) := by
  obtain ⟨p, _, _, hm, _, hmass⟩ := h.exists_isTorusMass ha hc hg hsm hsmall
  have he : IsLeast (Set.range fun i : Fin m ↦ E i.succ - E 0) (h.orderedLevels 0 j) := by
    constructor
    · obtain ⟨i, hi, -⟩ := h.exists_momentum_orderedLevels (k := 0)
        (χ := 1) (fun _ ↦ by simp) j
      exact ⟨i, hi⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨χ, k, hk, hs⟩ := h.exists_mem_spectrum i
      obtain ⟨q, hq⟩ := (h.mem_spectrum_iff_orderedLevels k (E i.succ - E 0)).1
        (by rw [sub_add_cancel]; exact hs)
      exact (hl k ⟨χ, hk⟩ q).trans_eq hq
  rwa [he.unique hm]

end LGT.YangMills
