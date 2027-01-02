/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SilentBand
import LGTLean.Reduction.CouplingPhase

/-!
# The least excitation energy of an isolated band

Let `H = d + T` on `ℓ²(X)`, with `d` the multiplication by a real function, possibly unbounded, and
`T` bounded and self-adjoint. `IsIsolatedBand F d T Ψ E Φ t γ` (`LGTLean/Reduction/SilentBand.lean`)
says that `Ψ 0, …, Ψ m` are orthonormal eigenvectors of `H` in the subspace `F` with the eigenvalues
`E k`, that `H ≥ γ` on the vectors of `F` orthogonal to all of them, and that `Φ` is another
orthonormal basis of the span of `Ψ 1, …, Ψ m` (the band), in which `H` has the matrix `t`.

This file shows that the energies of the band do not depend on the choices in this description. Two
orthonormal families of eigenvectors with the same span have the same set of eigenvalues. If the
least level `E k`, `k ≠ 0`, is at most `γ`, then `E k - E 0` is the minimum of `⟪w, H w⟫ - E 0` over
the unit vectors `w ∈ F` in the domain of `H` orthogonal to `Ψ 0`. Two isolated bands of the same
`H` on the same `F`, possibly with different numbers of levels and different `γ`, therefore have the
same ground state energy and the same least excited energy, if in both `E 0` is strictly below the
other levels and the least of these is at most `γ`.

## Main definitions

* `LGT.PatternGap.IsIsolatedBand.excitationEnergies`.

## Main results

* `LGT.PatternGap.IsIsolatedBand.isLeast_excitationEnergies`.
* `LGT.PatternGap.IsIsolatedBand.compare_minima`.
-/

open Matrix ManyBody LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.PatternGap

variable {X I J : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- Eigenvectors of `d + T` with different real eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_energy_ne (hT : IsSelfAdjoint T)
    {ψ φ : ℓ²(X, ℂ)} {e e' : ℝ} (hne : e ≠ e')
    (hψ : ∀ x, (d x : ℂ) * ψ x + T ψ x = e * ψ x)
    (hφ : ∀ x, (d x : ℂ) * φ x + T φ x = e' * φ x) : ⟪ψ, φ⟫_ℂ = 0 := by
  have h := inner_energy_comm hT (d := d) (v := ψ) (w := φ) (z := (e : ℂ) • ψ)
    (z' := (e' : ℂ) • φ) (fun x ↦ (hψ x).symm) (fun x ↦ (hφ x).symm)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.2 (Complex.ofReal_injective.ne hne))

/-- An eigenvector in the span of eigenvectors `Φ i` with the eigenvalues `E i` has one of these
eigenvalues. -/
theorem energy_mem_range_of_mem_span (hT : IsSelfAdjoint T)
    {ψ : ℓ²(X, ℂ)} {e : ℝ} (hne : ψ ≠ 0) (hψ : ∀ x, (d x : ℂ) * ψ x + T ψ x = e * ψ x)
    {Φ : I → ℓ²(X, ℂ)} {E : I → ℝ}
    (hΦ : ∀ i x, (d x : ℂ) * Φ i x + T (Φ i) x = E i * Φ i x)
    (hm : ψ ∈ Submodule.span ℂ (Set.range Φ)) : e ∈ Set.range E := by
  by_contra hn
  have ho : ∀ v ∈ Submodule.span ℂ (Set.range Φ), ⟪ψ, v⟫_ℂ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact inner_eq_zero_of_energy_ne hT (fun he ↦ hn ⟨i, he.symm⟩) hψ (hΦ i)
    | zero => exact inner_zero_right _
    | add v w _ _ hv hw => rw [inner_add_right, hv, hw, add_zero]
    | smul z v _ hv => rw [inner_smul_right, hv, mul_zero]
  exact hne (inner_self_eq_zero.1 (ho ψ hm))

/-- Two orthonormal families of eigenvectors of `d + T` with the same span have the same set of
eigenvalues. -/
theorem range_energy_eq_of_span_eq (hT : IsSelfAdjoint T)
    {ψ : I → ℓ²(X, ℂ)} {φ : J → ℓ²(X, ℂ)} {e : I → ℝ} {e' : J → ℝ}
    (hψ : Orthonormal ℂ ψ) (hφ : Orthonormal ℂ φ)
    (he : ∀ i x, (d x : ℂ) * ψ i x + T (ψ i) x = e i * ψ i x)
    (he' : ∀ j x, (d x : ℂ) * φ j x + T (φ j) x = e' j * φ j x)
    (hs : Submodule.span ℂ (Set.range ψ) = Submodule.span ℂ (Set.range φ)) :
    Set.range e = Set.range e' := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact energy_mem_range_of_mem_span hT (hψ.ne_zero i) (he i) he'
      (hs ▸ Submodule.subset_span (R := ℂ) ⟨i, rfl⟩)
  · rintro ⟨j, rfl⟩
    exact energy_mem_range_of_mem_span hT (hφ.ne_zero j) (he' j) he
      (hs.symm ▸ Submodule.subset_span (R := ℂ) ⟨j, rfl⟩)

namespace IsIsolatedBand

variable {F : Submodule ℂ ℓ²(X, ℂ)} [Fintype I] [Fintype J] {m n : ℕ}
    {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ} {Φ : I → ℓ²(X, ℂ)}
    {t : Matrix I I ℂ} {γ : ℝ} {Ψ' : Fin (n + 1) → ℓ²(X, ℂ)} {E' : Fin (n + 1) → ℝ}
    {Φ' : J → ℓ²(X, ℂ)} {t' : Matrix J J ℂ} {γ' : ℝ}

/-- The numbers `⟪w, H w⟫ - e` for the unit vectors `w ∈ F` in the domain of `H = d + T` orthogonal
to `Ω`. -/
def excitationEnergies (F : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ω : ℓ²(X, ℂ)) (e : ℝ) : Set ℝ :=
  {u | ∃ w ∈ F, ‖w‖ = 1 ∧ ⟪Ω, w⟫_ℂ = 0 ∧ ∃ z : ℓ²(X, ℂ),
    (∀ x, z x = (d x : ℂ) * w x + T w x) ∧ u = (⟪w, z⟫_ℂ).re - e}

/-- If `E k` is the least of the levels with a nonzero index and `E k ≤ γ`, then `E k - E 0` is the
least excitation energy, and it is attained. -/
theorem isLeast_excitationEnergies (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) {k : Fin (m + 1)} (hk : k ≠ 0)
    (hle : ∀ l, l ≠ 0 → E k ≤ E l) (hγ : E k ≤ γ) :
    IsLeast (excitationEnergies F d T (Ψ 0) (E 0)) (E k - E 0) := by
  constructor
  · refine ⟨Ψ k, h.mem k, h.orthonormal.norm_eq_one k, h.orthonormal.2 hk.symm,
      (E k : ℂ) • Ψ k, fun x ↦ (h.eigen k x).symm, ?_⟩
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h.orthonormal.norm_eq_one]
    simp
  rintro _ ⟨w, hw, hw1, hw0, z, hz, rfl⟩
  have he := le_inner_of_orthogonal_zero hT h.mem h.orthonormal h.eigen hle
    (fun v hv y hy hp ↦ (mul_le_mul_of_nonneg_right hγ (sq_nonneg _)).trans (h.gap v hv hp y hy))
    hw hw0 hz
  gcongr
  simpa [hw1] using he

/-- The eigenvalue of a unit eigenvector in `F` is one of the levels `E k`, or it is at least `γ`.
-/
theorem mem_range_or_le (h : IsIsolatedBand F d T Ψ E Φ t γ) (hT : IsSelfAdjoint T)
    {ψ : ℓ²(X, ℂ)} {e : ℝ} (hm : ψ ∈ F) (hn : ‖ψ‖ = 1)
    (he : ∀ x, (d x : ℂ) * ψ x + T ψ x = e * ψ x) : e ∈ Set.range E ∨ γ ≤ e := by
  by_cases hh : e ∈ Set.range E
  · exact .inl hh
  have h1 := h.gap ψ hm
    (fun k ↦ inner_eq_zero_of_energy_ne hT (fun he ↦ hh ⟨k, he⟩) (h.eigen k) he)
    ((e : ℂ) • ψ) fun x ↦ (he x).symm
  right
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  simpa [hn] using h1

/-- If `E 0` is the least level and `E 0 ≤ γ`, every eigenvalue of `H` in `F` is at least `E 0`. -/
theorem ground_le (h : IsIsolatedBand F d T Ψ E Φ t γ) (hT : IsSelfAdjoint T)
    (hE : ∀ k, E 0 ≤ E k) (hγ : E 0 ≤ γ) {ψ : ℓ²(X, ℂ)} {e : ℝ}
    (hm : ψ ∈ F) (hn : ‖ψ‖ = 1)
    (he : ∀ x, (d x : ℂ) * ψ x + T ψ x = e * ψ x) : E 0 ≤ e := by
  rcases h.mem_range_or_le hT hm hn he with ⟨k, rfl⟩ | he'
  · exact hE k
  · exact hγ.trans he'

/-- If `E k` is the least of the levels with a nonzero index and `E k ≤ γ`, every eigenvalue of `H`
in `F` other than `E 0` is at least `E k`. -/
theorem first_le (h : IsIsolatedBand F d T Ψ E Φ t γ) (hT : IsSelfAdjoint T)
    {k : Fin (m + 1)} (hle : ∀ l, l ≠ 0 → E k ≤ E l) (hγ : E k ≤ γ)
    {ψ : ℓ²(X, ℂ)} {e : ℝ} (hm : ψ ∈ F) (hn : ‖ψ‖ = 1)
    (he : ∀ x, (d x : ℂ) * ψ x + T ψ x = e * ψ x) (h0 : e ≠ E 0) : E k ≤ e := by
  rcases h.mem_range_or_le hT hm hn he with ⟨l, rfl⟩ | he'
  · exact hle l (fun h ↦ h0 (congrArg E h))
  · exact hγ.trans he'

/-- **Two isolated bands of the same operator** on the same subspace `F` have the same lowest level
and the same least excited level, if in both the lowest level is strictly below the others and the
least excited level is at most the bound of the complement. The numbers of levels and the bounds
`γ`, `γ'` may differ. -/
theorem compare_minima (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (h' : IsIsolatedBand F d T Ψ' E' Φ' t' γ') (hT : IsSelfAdjoint T)
    (he : ∀ j, j ≠ 0 → E 0 < E j) (he' : ∀ j, j ≠ 0 → E' 0 < E' j)
    {k : Fin (m + 1)} {k' : Fin (n + 1)} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hγ : E k ≤ γ) (hγ' : E' k' ≤ γ')
    (hle : ∀ j, j ≠ 0 → E k ≤ E j) (hle' : ∀ j, j ≠ 0 → E' k' ≤ E' j) :
    E 0 = E' 0 ∧ E k = E' k' := by
  have h0 : E 0 = E' 0 := by
    refine le_antisymm (h.ground_le hT ?_ ((he k hk).le.trans hγ)
      (h'.mem 0) (h'.orthonormal.norm_eq_one 0) (h'.eigen 0))
      (h'.ground_le hT ?_ ((he' k' hk').le.trans hγ')
        (h.mem 0) (h.orthonormal.norm_eq_one 0) (h.eigen 0))
    · intro i
      by_cases hi : i = 0
      · exact le_of_eq (congrArg E hi.symm)
      · exact (he i hi).le
    · intro i
      by_cases hi : i = 0
      · exact le_of_eq (congrArg E' hi.symm)
      · exact (he' i hi).le
  refine ⟨h0, le_antisymm (h.first_le hT hle hγ (h'.mem k')
    (h'.orthonormal.norm_eq_one k') (h'.eigen k') ?_)
    (h'.first_le hT hle' hγ' (h.mem k) (h.orthonormal.norm_eq_one k) (h.eigen k) ?_)⟩
  · rw [h0]
    exact (he' k' hk').ne'
  · rw [← h0]
    exact (he k hk).ne'

end IsIsolatedBand

end LGT.PatternGap
