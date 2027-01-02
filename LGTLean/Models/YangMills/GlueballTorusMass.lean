/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.TorusMassPair

/-!
# The mass on a torus is attained in the glueball band

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`.

The mass is the least energy above the vacuum of the normalized gauge-invariant vectors orthogonal
to the vacuum. Assume `a, c, g > 0`, `Q` nonempty, `K (θ / a) (4 c + g) ≤ g / 2` and
`4 K θ ≤ a min (4 c, g / 2)` (`bandGap a c g`). Then the levels of the band lie strictly above `E_0`
and not above the lower bound for the other states, and the mass is `min_{k ≥ 1} E_k - E_0 > 0`,
attained at an eigenvector of the band. This number does not depend on the choice of the bases.

## Main definitions

* `LGT.YangMills.IsLinkBasis.IsTorusMass`: the number `r` is the mass on the torus.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.window`: the position of the levels of the band.
* `LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_isTorusMass`: the mass is the least level of the
  band.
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
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The vectors `Ψ`, the basis `Φ` and the matrix `t` of a covariant band form an isolated band of
`H` on the gauge-invariant functions of the links, below the energy
`E_0 + (1 - K θ / a) a (4 c + g)`. -/
theorem IsLinkBasis.IsCovariantBand.isolatedOnLinks
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    PatternGap.IsIsolatedBand (invariantLinks b (hypercubicTorus L D))
      (fun x ↦ ∑ e, a * ev (x e))
      (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      Ψ E Φ t (E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))) := by
  refine ⟨h.mem_invariantLinks, h.orthonormal, h.eigen, fun w hw hp z hz ↦ h.gap w hw z hz hp,
    ?_, h.basis_orthonormal, h.span_eq, h.basis_eigen, h.isHermitian⟩
  have hs : Submodule.span ℂ (Set.range Φ) ≤ invariantLinks b (hypercubicTorus L D) := by
    rw [h.span_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h.mem_invariantLinks j.succ)
  exact fun i ↦ hs (Submodule.subset_span (Set.mem_range_self i))

/-- Under the smallness conditions of the module docstring every level `E_k`, `k ≠ 0`, of the band
satisfies `E_0 < E_k ≤ E_0 + (1 - K θ / a) a (4 c + g)`. -/
theorem IsLinkBasis.IsCovariantBand.window
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g)
    {k : Fin (m + 1)} (hk : k ≠ 0) :
    E 0 < E k ∧ E k ≤ E 0 + (1 - K * (θ / a)) * (a * (4 * c + g)) := by
  rw [bandGap, mul_min_of_nonneg _ _ ha.le, le_min_iff] at hsmall
  obtain ⟨h1, h2⟩ := hsmall
  obtain ⟨h3, h4⟩ := abs_le.1 (h.energy k hk)
  have h5 := mul_le_mul_of_nonneg_left hsm ha.le
  have h6 : a * (K * (θ / a) * (4 * c + g)) = K * θ * (4 * c + g) := by field_simp
  have h7 : (1 - K * (θ / a)) * (a * (4 * c + g)) =
      a * (4 * c + g) - K * θ * (4 * c + g) := by field_simp
  rw [h6] at h5
  rw [h7]
  constructor <;> nlinarith [mul_pos ha hc, mul_pos ha hg]

/-- If the set `Q` of internal labels is nonempty, then the band has at least one level, `m > 0`. -/
theorem IsLinkBasis.IsCovariantBand.pos_dim [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) : 0 < m := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  by_contra! h0
  have h1 := Nat.eq_zero_of_le_zero h0
  subst m
  have hh : Φ (0, q) ∈ Submodule.span ℂ (Set.range Φ) :=
    Submodule.subset_span (Set.mem_range_self _)
  rw [h.span_eq, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hh
  exact h.basis_orthonormal.ne_zero _ hh

/-- Under the smallness conditions there is a least level `E_k`, `k ≠ 0`, of the band, and
`E_k - E_0` is the least energy above `E_0` of the normalized gauge-invariant vectors orthogonal to
the vacuum `Ψ_0`. -/
theorem IsLinkBasis.IsCovariantBand.exists_mass [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g) :
    ∃ k : Fin (m + 1), k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      IsLeast (Set.range fun j : Fin m ↦ E j.succ - E 0) (E k - E 0) ∧
      IsLeast (PatternGap.IsIsolatedBand.excitationEnergies
        (invariantLinks b (hypercubicTorus L D)) (fun y ↦ ∑ e, a * ev (y e))
        (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
        (Ψ 0) (E 0)) (E k - E 0) := by
  let i : Fin m := ⟨0, h.pos_dim⟩
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase (0 : Fin (m + 1))) E
    ⟨i.succ, by simp⟩
  have hk0 := (Finset.mem_erase.1 hk).1
  have hle : ∀ j, j ≠ 0 → E k ≤ E j := fun j hj ↦ hk' j (by simp [hj])
  refine ⟨k, hk0, hle, ⟨?_, ?_⟩, h.isolatedOnLinks.isLeast_excitationEnergies
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hk0 hle
    (h.window ha hc hg hsm hsmall hk0).2⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk0
    exact ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    simpa only [sub_le_sub_iff_right] using hle _ (Fin.succ_ne_zero j)

variable (hb) in
/-- `r` is the mass on the torus: `r > 0`, and there are normalized, orthogonal, gauge-invariant
eigenvectors with the energies `e` and `e + r` such that `r` is the least value of `⟨w, H w⟩ - e`
over the normalized gauge-invariant vectors `w` in the domain of `H` orthogonal to the first of
them. -/
def IsLinkBasis.IsTorusMass (L D : ℕ) [NeZero L] (a : ℝ) (β : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (e : ℝ) (Ω φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
    hb.IsTorusMassPair L D a β r e Ω φ

/-- **The mass on a torus is the least level of the glueball band**: under the smallness conditions
there is a least level `E_k`, `k ≠ 0`, and `E_k - E_0` is the mass and at most
`(1 - K θ / a) a (4 c + g)`. -/
theorem IsLinkBasis.IsCovariantBand.exists_isTorusMass [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g) :
    ∃ k : Fin (m + 1), k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      IsLeast (Set.range fun j : Fin m ↦ E j.succ - E 0) (E k - E 0) ∧
      E k - E 0 ≤ (1 - K * (θ / a)) * (a * (4 * c + g)) ∧
      hb.IsTorusMass L D a β (E k - E 0) := by
  obtain ⟨k, hk, hle, hm, hv⟩ := h.exists_mass ha hc hg hsm hsmall
  obtain ⟨h0, h1⟩ := h.window ha hc hg hsm hsmall hk
  refine ⟨k, hk, hle, hm, by linarith, sub_pos.2 h0, E 0, Ψ 0, Ψ k,
    h.mem_invariantLinks 0, h.mem_invariantLinks k, h.orthonormal.norm_eq_one 0,
    h.orthonormal.norm_eq_one k, h.orthonormal.2 hk.symm, h.eigen 0, ?_, hv⟩
  rw [add_sub_cancel]
  exact h.eigen k

end LGT.YangMills
