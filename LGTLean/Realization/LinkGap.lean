/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLieAlgebra
import LGTLean.Realization.RepresentativeFunctionsSpectrum

/-!
# The gap of the electric energy of a link

The electric energy `E² = Σ_a E_a²` of one link annihilates the constant functions on the gauge
group. It has a **gap `c > 0`** (`LGT.RepFunctions.HasLinkGap`) if every eigenfunction that is not
constant has an eigenvalue at least `c`. For a compact group this is the Poincaré inequality

`⟨f, E² f⟩ ≥ c ‖f - ∫ f‖²`

in `L²(G)` (`LGT.RepFunctions.HasLinkGap.mul_integral_le`), and it is the one property of the gauge
group that enters the strong-coupling theorems on the mass gap and on confinement
(`LGTLean/Models/YangMills/MassGap.lean`). The gap of `SU(N)` is `(N² - 1)/(2N)`
(`LGT.RepFunctions.hasLinkGap_specialUnitary`), that of `U(N)` is `N/2`
(`LGT.RepFunctions.hasLinkGap_unitary`), that of `SO(N)` is `(N - 1)/4`
(`LGT.RepFunctions.hasLinkGap_specialOrthogonal`) and that of `Sp(N)` is `(2N + 1)/4`
(`LGT.RepFunctions.hasLinkGap_compactSymplectic`).

**Groups without a gap.** The operator `E²` only sees the Lie algebra. For a finite group the Lie
algebra is zero, so `E² = 0` and every function is an eigenfunction with the eigenvalue zero:
unless the representation is trivial, `HasLinkGap T c` is false for every `c`, and the electric term
of such a model has to be another one. For a compact group with several components, such as `O(N)`,
the functions that are constant on the components, such as the determinant, have no electric energy,
so `HasLinkGap T c` is false as well: there are excitations of a link that cost no energy.

## Main definitions

* `LGT.RepFunctions.HasLinkGap` — the gap of the electric energy of a link.

## Main results

* `LGT.RepFunctions.HasLinkGap.exists_eigenbasis` — the spectral decomposition of `E²`.
* `LGT.RepFunctions.HasLinkGap.mul_integral_le` — the Poincaré inequality.
* `LGT.RepFunctions.HasLinkGap.isLeast` — sharpness from one eigenfunction.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {c : ℝ}

/-- **The electric energy of a link has a gap `c > 0` above the constant functions**: every
eigenfunction of `E²` with a real eigenvalue is constant or has an eigenvalue at least `c`. For
`SU(N)`, `N ≥ 2`, `c = (N² - 1)/(2N)` (`LGT.RepFunctions.hasLinkGap_specialUnitary`); for `U(N)`,
`N ≥ 1`, `c = N/2` (`LGT.RepFunctions.hasLinkGap_unitary`). It fails for finite groups and for
groups with several components, see the head of this file. -/
structure HasLinkGap (T : ι → lieAlgebra D) (c : ℝ) : Prop where
  pos : 0 < c
  le_of_apply_eq : ∀ (f : Space D) (t : ℝ), casimir T f = (t : ℂ) • f →
    (∃ r, f = algebraMap ℂ (Space D) r) ∨ c ≤ t

namespace HasLinkGap

/-- The gap from the two properties of `E²` that are proved separately: only the constants have no
electric energy, and a nonzero eigenvalue is at least `c`. -/
theorem of_eigenvalue (hc : 0 < c)
    (h0 : ∀ f : Space D, casimir T f = 0 → ∃ r, f = algebraMap ℂ (Space D) r)
    (h : ∀ f : Space D, f ≠ 0 → ∀ t : ℝ, casimir T f = (t : ℂ) • f → t = 0 ∨ c ≤ t) :
    HasLinkGap T c where
  pos := hc
  le_of_apply_eq f t hf := by
    by_cases hf0 : f = 0
    · exact Or.inl ⟨0, by rw [hf0, map_zero]⟩
    · exact (h f hf0 t hf).imp_left fun ht ↦ h0 f (by rw [hf, ht, Complex.ofReal_zero, zero_smul])

/-- Only the constant functions have no electric energy. -/
theorem casimir_eq_zero_iff (h : HasLinkGap T c) {f : Space D} :
    casimir T f = 0 ↔ ∃ r, f = algebraMap ℂ (Space D) r := by
  refine ⟨fun hf ↦ (h.le_of_apply_eq f 0 (by rw [hf]; simp)).resolve_right h.pos.not_ge, ?_⟩
  rintro ⟨r, rfl⟩
  exact casimir_algebraMap T r

/-- **Sharpness**: if a function that is not constant has the eigenvalue `c`, then `c` is the least
nonzero eigenvalue of `E²`. -/
theorem isLeast (h : HasLinkGap T c) {f : Space D} (hf : f ≠ 0)
    (hc : casimir T f = (c : ℂ) • f) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ f : Space D, f ≠ 0 ∧ casimir T f = (t : ℂ) • f} c := by
  refine ⟨⟨h.pos.ne', f, hf, hc⟩, ?_⟩
  rintro t ⟨ht, f, hf, hft⟩
  refine (h.le_of_apply_eq f t hft).resolve_left ?_
  rintro ⟨r, rfl⟩
  rw [casimir_algebraMap] at hft
  exact (smul_ne_zero (Complex.ofReal_ne_zero.2 ht) hf) hft.symm

/-- The gap depends on the generators through `E²` only. -/
theorem of_casimir_eq {ι' : Type*} [Fintype ι'] {T' : ι' → lieAlgebra D} (h : HasLinkGap T c)
    (hT : casimir T = casimir T') : HasLinkGap T' c :=
  ⟨h.pos, fun f t hf ↦ h.le_of_apply_eq f t (by rw [hT, hf])⟩

/-- **The link gap is at most the Casimir number of the defining representation**, if the latter is
not trivial: the matrix entries of `D` have the eigenvalue `C`, and one of them is not constant. -/
theorem le_of_sum_mul_self {C : ℝ} (h : HasLinkGap T c)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (h1 : ∃ g, D g ≠ 1) : c ≤ C := by
  obtain ⟨g, hg⟩ := h1
  by_contra hlt
  refine hg (Matrix.ext fun a b ↦ ?_)
  obtain ⟨r, hr⟩ := (h.le_of_apply_eq _ _ (casimir_coeff_of_eq_smul hC a b)).resolve_right hlt
  have h2 : ∀ x, D x a b = r := fun x ↦ congrArg (fun f : Space D ↦ f.val x) hr
  rw [h2, ← h2 1, map_one]

end HasLinkGap

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- **The Poincaré inequality in an eigenbasis** of `E²` whose eigenvalues vanish only for constant
functions and are otherwise at least `c`: `⟨f, E² f⟩ ≥ c ‖f - ∫ f‖²`. -/
theorem mul_integral_le_of_eigenbasis [IsProbabilityMeasure μ] (hT : ∀ a, (T a).val.IsHermitian)
    {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ r, b k = algebraMap ℂ (Space D) r)
    (hgap : ∀ k, ev k = 0 ∨ c ≤ ev k) (f : Space D) :
    c * ∫ g, ‖f.val g - ∫ h, f.val h ∂μ‖ ^ 2 ∂μ ≤ (haarInner μ hD hU f (casimir T f)).re := by
  set I := haarInner μ hD hU with hI
  have hsym : ∀ f f', I (casimir T f) f' = I f (casimir T f') := haarInner_casimir_comm μ _ _ hT
  set m := ∫ h, f.val h ∂μ with hc
  set g : Space D := f - algebraMap ℂ _ m with hg
  have hCg : casimir T g = casimir T f := by rw [hg, map_sub, casimir_algebraMap, sub_zero]
  have h1 : I f (casimir T f) = I g (casimir T g) := by
    have hf : f = g + algebraMap ℂ _ m := by rw [hg, sub_add_cancel]
    have h0 : I (algebraMap ℂ _ m) (casimir T g) = 0 := by
      rw [← hsym, casimir_algebraMap, hb, map_zero, LinearMap.zero_apply]
    rw [← hCg]
    conv_lhs => rw [hf]
    rw [hb, map_add, LinearMap.add_apply, ← hb, ← hb, h0, add_zero]
  have h2 : ((∫ x, ‖f.val x - m‖ ^ 2 ∂μ : ℝ) : ℂ) = I g g := by
    rw [hI, haarInner_self]
    rfl
  -- the coefficients of `g` on the constants vanish
  have h3 : ∀ k, ev k = 0 → b.repr g k = 0 := fun k hk ↦ by
    classical
    obtain ⟨r, hr⟩ := hev0 k hk
    have h4 : b.repr g k = I (b k) g := by
      rw [hb, basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp)]
      simp
    have h5 : ∫ x, g.val x ∂μ = 0 := by
      have h6 := integral_sub (integrable μ hD f)
        (integrable_const (μ := μ) m)
      rw [integral_const, probReal_univ, one_smul, ← hc, sub_self] at h6
      exact h6
    rw [h4, hr, hI, haarInner_eq]
    refine (integral_const_mul (star r) g.val).trans ?_
    rw [h5, mul_zero]
  have h4 : (∫ x, ‖f.val x - m‖ ^ 2 ∂μ : ℝ) = ∑ k ∈ (b.repr g).support, ‖b.repr g k‖ ^ 2 := by
    rw [hb, basisInner_self_eq_sum] at h2
    exact_mod_cast h2
  rw [h1, h4, hb, basisInner_apply_of_eigenbasis b hev, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (hgap k).resolve_left fun h ↦ Finsupp.mem_support_iff.1 hk (h3 k h)

namespace HasLinkGap

variable [μ.IsOpenPosMeasure] [DecidableEq ι]

/-- **The spectrum of the electric energy of a link with a gap `c`**: an algebraic basis of
representative functions, orthonormal in `L²(G)`, of eigenfunctions of `E²`; the eigenvalue vanishes
exactly for the constant functions and is otherwise at least `c`. -/
theorem exists_eigenbasis (h : HasLinkGap T c) (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧
      (∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ _ r) ∧ ∀ k, ev k = 0 ∨ c ≤ ev k := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  rw [casimir_eq_casimir hT hT'] at hev
  have h0 : ∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ _ r := fun k ↦ by
    rw [← h.casimir_eq_zero_iff, hev]
    simp [b.ne_zero k]
  exact ⟨κ, b, ev, hb, hev, h0, fun k ↦ (h.le_of_apply_eq _ _ (hev k)).imp_left (h0 k).2⟩

/-- **The Poincaré inequality on a compact group**: for the normalized Haar measure and a
representative function `f`, `⟨f, E² f⟩ ≥ c ‖f - ∫ f‖²`. -/
theorem mul_integral_le [IsProbabilityMeasure μ] (h : HasLinkGap T c)
    (hT : IsColourBasis T) (f : Space D) :
    c * ∫ g, ‖f.val g - ∫ h, f.val h ∂μ‖ ^ 2 ∂μ ≤ (haarInner μ hD hU f (casimir T f)).re := by
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := h.exists_eigenbasis μ hD hU hT
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [← casimir_eq_casimir hT hT'] at hev ⊢
  exact mul_integral_le_of_eigenbasis μ hD hU hTh hb hev (fun k ↦ (hev0 k).1) hgap f

end HasLinkGap

end RepFunctions

end LGT

end
