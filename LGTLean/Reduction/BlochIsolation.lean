/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochComponent
import LGTLean.Reduction.BlochFirstMomentum
import LGTLean.Reduction.BlochRestVector
import LGTLean.Reduction.SignedRayleigh

/-!
# Lower bounds on eigenvalues above the state at momentum zero

Let `Φ (x, q)`, `x ∈ (ℤ/L)^D`, `q ∈ Q`, be orthonormal vectors of `ℓ²(X)` on which `H = d + T` acts
by a Hermitian translation invariant matrix `t`, and let `s : Q → {1, -1}` and `δ ≥ 0`. Suppose that
at every torus momentum `k` the form of the matrix with the entries `s i s j (blochMatrix t k) i j`
is at least `(e + δ momentumWeight k) ‖v‖² + δ ∑_{i,j} |v_i - v_j|²`, where
`momentumWeight k = ∑_μ (1 - cos k_μ)`. Let `w` be an eigenvector of `H` in the span of `Φ` with the
eigenvalue `e'`.

* If `w` is orthogonal to `∑_{x,i} s i • Φ (x, i)`, then `e' ≥ e + δ (1 - cos (2π/L))`.
* If for every character the signed sum of the components of `w` vanishes, then `e' ≥ e + 2 |Q| δ`.
  This holds if `U w = -a w` for a symmetry with `U Φ (x, i) = Φ (x, ρ i)` and `s i a = s (ρ i)`.

At a nonzero momentum the first bound follows from `momentumWeight k ≥ 1 - cos (2π/L)`, and at zero
from the sum of squares and `1 - cos (2π/L) ≤ 2 ≤ 2 |Q|`.

## Main results

* `LGT.bloch_eigenvalue_separation`, `LGT.sum_blochComponent_eq_zero`.
-/

open Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {A Q X : Type*} [Fintype Q] [AddCommGroup A] [Fintype A]

/-- The signed sum of the components of `w` at the trivial character is the scalar product with the
vector `∑_{x,i} s i • Φ (x, i)`. -/
theorem sum_blochComponent_one (Φ : A × Q → ℓ²(X, ℂ)) (s : Q → ℝ) (w : ℓ²(X, ℂ)) :
    ∑ i, (s i : ℂ) * blochComponent Φ 1 w i =
      ⟪restVector Φ (fun i ↦ (s i : ℂ)), w⟫_ℂ := by
  simp only [restVector, blochComponent, _root_.one_apply, one_smul, sum_inner,
    inner_smul_left, Complex.conj_ofReal, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_comm

/-- Let the isometry `U` permute the internal indices of `Φ` by `ρ`, with `s i a = s (ρ i)`. If
`U w = -a w`, the signed sum of the components of `w` vanishes at every character. -/
theorem sum_blochComponent_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A × Q → H} {U : H →L[ℂ] H} (hU : ∀ v w, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ)
    (ρ : Equiv.Perm Q) (hΦ : ∀ x i, U (Φ (x, i)) = Φ (x, ρ i))
    {s : Q → ℝ} {a : ℝ} (hs : ∀ i, s i * a = s (ρ i))
    {w : H} (hw : U w = -(a : ℂ) • w) (χ : AddChar A ℂ) :
    ∑ i, (s i : ℂ) * blochComponent Φ χ w i = 0 := by
  let f := fun i ↦ (s i : ℂ) * blochComponent Φ χ w i
  have he (i : Q) : f i = -f (ρ i) := by
    unfold f blochComponent
    rw [← hU, hw, map_sum, inner_smul_right, ← hs]
    simp only [map_smul, hΦ, Complex.ofReal_mul]
    ring
  have hz : (∑ i, f i) = -∑ i, f i := by
    calc
      _ = ∑ i, -f (ρ i) := Finset.sum_congr rfl fun i _ ↦ he _
      _ = _ := by rw [Finset.sum_neg_distrib, Equiv.sum_comp ρ f]
  have h2 : (2 : ℂ) * ∑ i, f i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero, hz.symm]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

variable {L D : ℕ} [NeZero L]

/-- **Lower bounds on the eigenvalues in the span of a translated basis.** Under the bounds
`HasRayleighBounds` of the signed Bloch matrices with the constants `e + δ * momentumWeight k` and
`δ ≥ 0`, an eigenvalue `e'` of `H` is at least `e + δ * firstMomentumWeight L` if its eigenvector is
orthogonal to the signed sum of the basis, and at least `e + 2 |Q| δ` if the signed sum of its
components vanishes at every character. -/
theorem bloch_eigenvalue_separation
    {Φ : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hT : IsSelfAdjoint T) (ho : Orthonormal ℂ Φ)
    (hΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : t.IsHermitian) (hshift : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q'))
    {s : Q → ℝ} (hs : ∀ i, s i * s i = 1) {δ e e' : ℝ} (hδ : 0 ≤ δ)
    {u : (Fin D → ℝ) → ℝ}
    (hform : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
        (e + δ * momentumWeight k) (u k) δ)
    {w : ℓ²(X, ℂ)} (hmem : w ∈ Submodule.span ℂ (Set.range Φ)) (hne : w ≠ 0)
    (hw : ∀ x, (d x : ℂ) * w x + T w x = e' * w x) :
    (⟪restVector Φ (fun i ↦ (s i : ℂ)), w⟫_ℂ = 0 → e + δ * firstMomentumWeight L ≤ e') ∧
    ((∀ χ, ∑ i, (s i : ℂ) * blochComponent Φ χ w i = 0) →
      e + 2 * Fintype.card Q * δ ≤ e') := by
  obtain ⟨χ, hχ⟩ := exists_blochComponent_ne_zero ho hmem hne
  obtain ⟨k, hk⟩ := exists_momentum_of_addChar χ
  have hv := mulVec_blochComponent hT hΦ ht hshift hw hk
  obtain ⟨hl, hh⟩ := (hform k ⟨χ, hk⟩).signed_eigenvalue hs hδ hv hχ
  have hhigh (hz : ∑ i, (s i : ℂ) * blochComponent Φ χ w i = 0) :
      e + 2 * Fintype.card Q * δ ≤ e' := by
    linarith only [hh hz, mul_nonneg hδ (momentumWeight_nonneg k)]
  refine ⟨fun horth ↦ ?_, fun h ↦ hhigh (h χ)⟩
  by_cases hχ₀ : χ = 1
  · have hsum : ∑ i, (s i : ℂ) * blochComponent Φ χ w i = 0 := by
      rw [hχ₀, sum_blochComponent_one, horth]
    have hQ : Nonempty Q := not_isEmpty_iff.mp fun _ ↦ hχ (Subsingleton.elim _ _)
    have hcard : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos
    have hle : firstMomentumWeight L ≤ 2 * Fintype.card Q := by
      linarith only [firstMomentumWeight_le_two L, hcard]
    rw [mul_comm δ]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hle hδ) e).trans (hhigh hsum)
  exact (add_le_add_right
    (mul_le_mul_of_nonneg_left (firstMomentumWeight_le_of_ne_one hk hχ₀) hδ) e).trans hl

end LGT
