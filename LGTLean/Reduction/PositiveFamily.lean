/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Reduction.PositiveGroundState

/-!
# Unique ground states in the span of an orthogonal family

Let `φ_i` be finitely many orthogonal vectors, not normalized, whose span is invariant under a
self-adjoint operator `H`. If the elements `⟨φ_i, H φ_j⟩` for `i ≠ j` are nonpositive after
multiplication of the vectors by phases and connect all vectors, then the lowest eigenvalue of `H`
in the span is simple, is separated from the others by a gap, and its eigenvector can
be chosen with positive overlaps, up to the phases, with all `φ_i`
(`LGT.exists_unique_groundState_of_family`).

The signs are a hypothesis on the family. For the states of an interacting system the family
consists of common eigenvectors of the diagonal terms, for instance of the numbers and of the
electric energies of a gauge theory in one dimension.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

variable {ι κ M : Type*} [Finite ι] [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {φ : ι → M} {H : Module.End ℂ M}

/-- Eigenvectors of a self-adjoint operator with different real eigenvalues are orthogonal. -/
theorem _root_.ManyBody.IsAdjoint.basisInner_eq_zero {A : Module.End ℂ M} (hA : IsAdjoint b A A)
    {x y : M} {α β : ℝ}
    (hx : A x = (α : ℂ) • x) (hy : A y = (β : ℂ) • y) (hne : α ≠ β) : basisInner b x y = 0 := by
  have h1 := hA x y
  rw [hx, hy, map_smulₛₗ, LinearMap.smul_apply, map_smul, Complex.conj_ofReal, smul_eq_mul,
    smul_eq_mul, ← sub_eq_zero, ← sub_mul, ← Complex.ofReal_sub] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hne))

/-- The theorem of `LGT.exists_unique_groundState_of_family` for an orthonormal family. -/
private theorem exists_unique_groundState_of_orthonormal [Nonempty ι] [DecidableEq ι]
    (horth : ∀ i j, basisInner b (φ i) (φ j) = if i = j then 1 else 0) (hH : IsAdjoint b H H)
    (hspan : ∀ i, H (φ i) ∈ Submodule.span ℂ (Set.range φ)) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hneg : ∀ i j, i ≠ j → z i * basisInner b (φ i) (H (φ j)) * conj (z j) =
      -(‖basisInner b (φ i) (H (φ j))‖ : ℂ))
    (hconn : ∀ Z : Set ι, Z.Nonempty →
      (∀ i ∈ Z, ∀ j, basisInner b (φ i) (H (φ j)) ≠ 0 → j ∈ Z) → Z = Set.univ) :
    ∃ (E Δ : ℝ) (Φ : M), 0 < Δ ∧ Φ ∈ Submodule.span ℂ (Set.range φ) ∧ Φ ≠ 0 ∧
      H Φ = (E : ℂ) • Φ ∧ (∀ i, 0 < z i * basisInner b (φ i) Φ) ∧
      ∀ Ψ ∈ Submodule.span ℂ (Set.range φ), ∀ μ : ℂ, Ψ ≠ 0 → H Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  have := Fintype.ofFinite ι
  set A : Matrix ι ι ℂ := .of fun i j ↦ basisInner b (φ i) (H (φ j)) with hA
  have hAh : A.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    rw [hA, of_apply, of_apply, star_basisInner, hH]
  obtain ⟨E, Δ, u, hΔ, hu, hgap, hspace, hne⟩ :=
    FluxPotential.exists_isGapped_of_connected hAh hz hneg hconn
  set U : (ι → ℂ) →ₗ[ℂ] M := Fintype.linearCombination ℂ φ with hU
  have hUapp : ∀ v, U v = ∑ i, v i • φ i := fun v ↦ rfl
  have hcoef : ∀ v i, basisInner b (φ i) (U v) = v i := fun v i ↦ by
    rw [hUapp, map_sum]
    simp [horth]
  have hrange : ∀ {Ψ}, Ψ ∈ Submodule.span ℂ (Set.range φ) → ∃ v, U v = Ψ := fun {Ψ} h ↦ by
    rwa [← Fintype.range_linearCombination ℂ φ, LinearMap.mem_range] at h
  have hmem : ∀ v, U v ∈ Submodule.span ℂ (Set.range φ) := fun v ↦ by
    rw [← Fintype.range_linearCombination ℂ φ]
    exact ⟨v, rfl⟩
  have hinj : Function.Injective U := fun v w h ↦ funext fun i ↦ by rw [← hcoef v, h, hcoef]
  have hHU : ∀ v, H (U v) = U (A *ᵥ v) := fun v ↦ by
    have h1 : ∀ j, H (φ j) = ∑ i, A i j • φ i := fun j ↦ by
      obtain ⟨w, hw⟩ := hrange (hspan j)
      rw [← hw, hUapp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA, of_apply, ← hw, hcoef]
    rw [hUapp, hUapp, map_sum]
    simp only [map_smul, h1, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have heig : ∀ v (μ : ℂ), H (U v) = μ • U v ↔
      toEuclideanLin A (WithLp.toLp 2 v) = μ • WithLp.toLp 2 v := fun v μ ↦ by
    rw [hHU, ← map_smul, hinj.eq_iff, ← (WithLp.ofLp_injective 2).eq_iff]
    simp [toLpLin_apply]
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have huE : u ∈ groundSpace A E := by
    rw [hspace]
    exact Submodule.mem_span_singleton_self u
  refine ⟨E, Δ, U u.ofLp, hΔ, hmem _, fun h ↦ hu0 ?_, ?_, fun i ↦ ?_, fun Ψ hΨ μ h0 hμ ↦ ?_⟩
  · exact (WithLp.ofLp_injective 2) (hinj (h.trans (map_zero U).symm))
  · exact (heig _ _).2 (mem_groundSpace_iff.1 huE)
  · rw [hcoef]
    exact hne i
  · obtain ⟨v, rfl⟩ := hrange hΨ
    have h1 := (heig _ _).1 hμ
    have h2 : (WithLp.toLp 2 v : EuclideanSpace ℂ ι) ≠ 0 := fun h ↦ h0 (by
      have : v = 0 := congrArg WithLp.ofLp h
      rw [this, map_zero])
    rcases hgap.2 μ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 h1, h2⟩) with h3 | h3
    · refine Or.inl ⟨h3, ?_⟩
      have h4 : (WithLp.toLp 2 v : EuclideanSpace ℂ ι) ∈ groundSpace A E :=
        mem_groundSpace_iff.2 (h3 ▸ h1)
      rw [hspace] at h4
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h4
      refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
      rw [← map_smul]
      exact congrArg U (congrArg WithLp.ofLp hc)
    · exact Or.inr h3

/-- **The ground state in the span of an orthogonal family is unique** if the operator has
nonpositive elements between different vectors of the family, up to phases, and connects all of
them. The vectors need not be normalized. -/
theorem exists_unique_groundState_of_family [Nonempty ι] (h0 : ∀ i, φ i ≠ 0)
    (horth : ∀ i j, i ≠ j → basisInner b (φ i) (φ j) = 0) (hH : IsAdjoint b H H)
    (hspan : ∀ i, H (φ i) ∈ Submodule.span ℂ (Set.range φ)) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hneg : ∀ i j, i ≠ j → z i * basisInner b (φ i) (H (φ j)) * conj (z j) =
      -(‖basisInner b (φ i) (H (φ j))‖ : ℂ))
    (hconn : ∀ Z : Set ι, Z.Nonempty →
      (∀ i ∈ Z, ∀ j, basisInner b (φ i) (H (φ j)) ≠ 0 → j ∈ Z) → Z = Set.univ) :
    ∃ (E Δ : ℝ) (Φ : M), 0 < Δ ∧ Φ ∈ Submodule.span ℂ (Set.range φ) ∧ Φ ≠ 0 ∧
      H Φ = (E : ℂ) • Φ ∧ (∀ i, 0 < z i * basisInner b (φ i) Φ) ∧
      ∀ Ψ ∈ Submodule.span ℂ (Set.range φ), ∀ μ : ℂ, Ψ ≠ 0 → H Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  classical
  have hpos : ∀ i, 0 < (basisInner b (φ i) (φ i)).re := fun i ↦ by
    have h1 := basisInner_self_nonneg b (φ i)
    have h2 := (basisInner_self_eq_zero_iff b (u := φ i)).not.2 (h0 i)
    exact (Complex.pos_iff.1 (lt_of_le_of_ne h1 (Ne.symm h2))).1
  have hself : ∀ i, basisInner b (φ i) (φ i) = ((basisInner b (φ i) (φ i)).re : ℂ) := fun i ↦
    (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using basisInner_self_nonneg b (φ i)))
  set c : ι → ℝ := fun i ↦ (√(basisInner b (φ i) (φ i)).re)⁻¹ with hc
  have hc0 : ∀ i, 0 < c i := fun i ↦ inv_pos.2 (Real.sqrt_pos.2 (hpos i))
  have hc0' : ∀ i, (c i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.2 (hc0 i).ne'
  set ψ : ι → M := fun i ↦ (c i : ℂ) • φ i with hψ
  have hin : ∀ i v, basisInner b (ψ i) v = c i * basisInner b (φ i) v := fun i v ↦ by
    simp only [hψ, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal]
  have hel : ∀ i j, basisInner b (ψ i) (H (ψ j)) =
      ((c i * c j : ℝ) : ℂ) * basisInner b (φ i) (H (φ j)) := fun i j ↦ by
    rw [hin]
    simp only [hψ, map_smul, smul_eq_mul]
    push_cast
    ring
  have hsp : Submodule.span ℂ (Set.range ψ) = Submodule.span ℂ (Set.range φ) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact (Submodule.smul_mem_iff _ (hc0' i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have hm : ∀ i j, ((c i * c j : ℝ) : ℂ) ≠ 0 := fun i j ↦
    Complex.ofReal_ne_zero.2 (mul_pos (hc0 i) (hc0 j)).ne'
  have key := exists_unique_groundState_of_orthonormal (b := b) (φ := ψ) (H := H) (z := z)
  rw [hsp] at key
  have k1 : ∀ i j, basisInner b (ψ i) (ψ j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [hin]
    simp only [hψ, map_smul, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [hself, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hc]
      simp only
      rw [← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne',
        Complex.ofReal_one]
    · rw [horth i j hij, mul_zero, mul_zero]
  have k2 : ∀ i, H (ψ i) ∈ Submodule.span ℂ (Set.range φ) := fun i ↦ by
    simp only [hψ, map_smul]
    exact Submodule.smul_mem _ _ (hspan i)
  have k3 : ∀ i j, i ≠ j → z i * basisInner b (ψ i) (H (ψ j)) * conj (z j) =
      -(‖basisInner b (ψ i) (H (ψ j))‖ : ℂ) := fun i j hij ↦ by
    have h1 := hneg i j hij
    rw [hel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos (hc0 i) (hc0 j)).le,
      Complex.ofReal_mul (c i * c j), ← mul_neg, ← h1]
    ring
  obtain ⟨E, Δ, Φ, h1, h2, h3, h4, h5, h6⟩ := key k1 hH k2 hz k3 fun Z hZ hZ' ↦
    hconn Z hZ fun i hi j hj ↦ hZ' i hi j (by
      rw [hel]
      exact mul_ne_zero (hm i j) hj)
  refine ⟨E, Δ, Φ, h1, h2, h3, h4, fun i ↦ ?_, h6⟩
  have h7 := h5 i
  rw [hin, mul_left_comm] at h7
  exact (mul_pos_iff_of_pos_left (Complex.zero_lt_real.2 (hc0 i))).1 h7

end LGT

end
