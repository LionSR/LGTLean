/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoundedPerturbation
import LGTLean.Net.Leakage.Configurations

/-!
# Min–max values are eigenvalues: a diagonal operator plus bounded terms

Let `M` have a basis `b`, let `H` act on `M` as a real diagonal operator `ω` plus finitely many
symmetric terms bounded in the `ℓ²` norm (`ManyBody.IsDiagonalAddTerms`), and let finitely many
`ω k` lie below every level. Let `L` be a subspace of `M` invariant under `H` and under the sum of
the terms. The Hilbert space of `L` is its closure in `ℓ²` (`ManyBody.L2Closure`).

Then `H`, defined on `L`, is essentially self-adjoint
(`ManyBody.IsDiagonalAddTerms.isSelfAdjoint_closure_restrict`), its closure has an orthonormal basis
of eigenvectors, and the `k`-th eigenvalue is the min–max value `ManyBody.minMaxValueOn b H L k`,
which is defined by vectors of `L` only
(`ManyBody.IsDiagonalAddTerms.exists_hilbertBasis_minMaxValueOn`). In particular the value at level
zero is the least point of the spectrum, and a lower bound on the value at level one is a gap above
a simple eigenvalue.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace lp
open LGT

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- **The Hilbert space of a subspace `L`**: its closure in the square-summable coefficients. -/
abbrev L2Closure (L : Submodule ℂ M) : Type _ := (L.map (toL2 b)).topologicalClosure

/-- The embedding of a subspace in its Hilbert space. -/
def toL2Closure (L : Submodule ℂ M) : L →ₗ[ℂ] L2Closure b L :=
  ((toL2 b).domRestrict L).codRestrict _ fun x ↦
    Submodule.le_topologicalClosure _ ⟨x, x.property, rfl⟩

@[simp]
theorem coe_toL2Closure (L : Submodule ℂ M) (x : L) :
    (toL2Closure b L x : ℓ²(κ, ℂ)) = toL2 b x := rfl

theorem inner_toL2Closure (L : Submodule ℂ M) (x y : L) :
    ⟪toL2Closure b L x, toL2Closure b L y⟫_ℂ = basisInner b (x : M) y :=
  inner_toL2 b _ _

theorem denseRange_toL2Closure (L : Submodule ℂ M) : DenseRange (toL2Closure b L) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Metric.mem_closure_iff.1 y.property ε hε
  exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, h⟩

variable {b} in
/-- The Rayleigh bounds of an operator with a compact resolvent are bounded below. -/
theorem IsCompactResolvent.bddBelow_ritzBounds {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}
    (h : IsCompactResolvent J T s R) (hJ : Function.Injective J) (k : ℕ) :
    BddBelow (ritzBounds J T k) := by
  refine ⟨-s, fun e he ↦ ?_⟩
  obtain ⟨W, hW, hWe⟩ := ritzBounds_anti k.zero_le he
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by
    rintro rfl
    simp at hW)
  have h1 := hWe x hx
  rw [h.inner_eq] at h1
  have h2 := h.re_inner_nonneg (J (T x) + (s : ℂ) • J x)
  rw [← h.inner_apply] at h2
  have h3 : 0 < ‖J x‖ ^ 2 := by
    have := norm_pos_iff.2 ((map_ne_zero_iff J hJ).2 hx0)
    positivity
  by_contra! h4
  nlinarith

namespace IsDiagonalAddTerms

variable {b} {τ : Type*} [Fintype τ] {H : Module.End ℂ M} {ω : κ → ℝ} {T : τ → Module.End ℂ M}
  {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c) (hfin : ∀ e, {k | ω k ≤ e}.Finite)
  {L : Submodule ℂ M} (hH : ∀ x ∈ L, H x ∈ L) (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L)

include h hfin hT

/-- **The restriction to `L` has a compact resolvent.** -/
theorem exists_isCompactResolvent :
    ∃ s R, IsCompactResolvent (M := L) (toL2Closure b L) (H.restrict hH) s R := by
  have hD : ∀ k, (H - ∑ a, T a) (b k) = (ω k : ℂ) • b k := fun k ↦ by
    rw [LinearMap.sub_apply, h.apply_basis, LinearMap.sum_apply, add_sub_cancel_right]
  have hbd : IsL2Bounded b (∑ a, T a) (∑ a, c a) :=
    IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a
  have hsym : IsAdjoint b (∑ a, T a) (∑ a, T a) := .sum _ fun a _ x y ↦ h.symm a x y
  obtain ⟨s, R, hR⟩ := exists_isCompactResolvent_restrict (b := b) (inner_toL2Closure b L)
    (denseRange_toL2Closure b L) hD hfin hsym (fun x hx ↦ L.sub_mem (hH x hx) (hT x hx)) hT
    fun x ↦ hbd x
  refine ⟨s, R, ?_⟩
  convert hR using 2
  exact (sub_add_cancel _ _).symm

/-- **The operator is essentially self-adjoint on `L`.** -/
theorem isSelfAdjoint_closure_restrict :
    IsSelfAdjoint (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure := by
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  exact hR.isSelfAdjoint_closure

/-- **The min–max values are the eigenvalues**: the Hilbert space of `L` has an orthonormal basis of
eigenvectors of the self-adjoint operator, the `k`-th with the `k`-th min–max value on `L` as its
eigenvalue, and finitely many of them lie below every level. -/
theorem exists_hilbertBasis_minMaxValueOn :
    ∃ v : HilbertBasis {k | (minMaxBoundsOn b H L k).Nonempty} ℂ (L2Closure b L),
      (∀ k, (v k, (minMaxValueOn b H L k : ℂ) • v k) ∈
        (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) ∧
      ∀ e, {k : {k | (minMaxBoundsOn b H L k).Nonempty} | minMaxValueOn b H L k ≤ e}.Finite := by
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  have key := hR.exists_hilbertBasis_ritzValue
    (injective_of_inner_eq_basisInner (inner_toL2Closure b L))
  simp only [ritzValue] at key
  rw [funext (ritzBounds_restrict (inner_toL2Closure b L) hH)] at key
  exact key

/-- **The spectrum is the set of the min–max values.** -/
theorem spectrumSet_closure_restrict :
    spectrumSet (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure =
      (fun k ↦ (minMaxValueOn b H L k : ℂ)) '' {k | (minMaxBoundsOn b H L k).Nonempty} := by
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  have key := hR.spectrumSet_eq (injective_of_inner_eq_basisInner (inner_toL2Closure b L))
  simp only [ritzValue] at key
  rw [funext (ritzBounds_restrict (inner_toL2Closure b L) hH)] at key
  exact key

/-- **The value at level zero is the least point of the spectrum**, for `L ≠ 0`. -/
theorem isGroundEnergy_minMaxValueOn (hL : L ≠ ⊥) :
    IsGroundEnergy (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure
      (minMaxValueOn b H L 0) := by
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hL
  have key := hR.isGroundEnergy (injective_of_inner_eq_basisInner (inner_toL2Closure b L)) (by
    rw [ritzBounds_restrict (inner_toL2Closure b L) hH]
    exact minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      (finrank_span_singleton hx0))
  rwa [ritzValue, ritzBounds_restrict (inner_toL2Closure b L) hH] at key

/-- **A gap between the values at levels zero and one is a gap in the spectrum** above a simple
lowest eigenvalue. -/
theorem isGappedOperator_minMaxValueOn (hL : L ≠ ⊥) {Δ : ℝ} (hΔ : 0 < Δ)
    (h1 : minMaxValueOn b H L 0 + Δ ≤ minMaxValueOn b H L 1) :
    IsGappedOperator (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure
      (minMaxValueOn b H L 0) Δ := by
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  have hinj := injective_of_inner_eq_basisInner (inner_toL2Closure b L)
  have hritz := ritzBounds_restrict (inner_toL2Closure b L) hH
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hL
  have hval : ritzValue (toL2Closure b L) (H.restrict hH) 0 = minMaxValueOn b H L 0 := by
    rw [ritzValue, hritz, minMaxValueOn]
  rw [← hval]
  refine hR.isGappedOperator hinj ?_ hΔ fun e he ↦ ?_
  · rw [hritz]
    exact minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      (finrank_span_singleton hx0)
  · rw [hval]
    refine h1.trans ?_
    have h2 := csInf_le (hR.bddBelow_ritzBounds hinj 1) he
    rwa [hritz] at h2

end IsDiagonalAddTerms

end ManyBody

end
