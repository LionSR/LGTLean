/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import LGTLean.Reduction.BlochMatrix

/-!
# The Fourier components of a band eigenvector

Take scalar products with the plane waves of a covariant basis. Each nonzero
component gives an eigenvector of the Bloch matrix with the original energy.
The argument applies even to a superposition of several momenta at this energy.
-/

open Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

section Components

variable {A Q H : Type*} [AddCommGroup A] [Fintype A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The coefficients against the unnormalised plane waves with character `χ`. -/
def blochComponent (Φ : A × Q → H) (χ : AddChar A ℂ) (w : H) (q : Q) : ℂ :=
  ⟪∑ y, χ y • Φ (y, q), w⟫_ℂ

theorem exists_blochComponent_ne_zero [Finite Q] {Φ : A × Q → H}
    (hΦ : Orthonormal ℂ Φ) {w : H} (hw : w ∈ Submodule.span ℂ (Set.range Φ))
    (hne : w ≠ 0) : ∃ χ, blochComponent Φ χ w ≠ 0 := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  by_contra! h
  have h₀ (χ : AddChar A ℂ) (q : Q) : ∑ y, χ (-y) * v (y, q) = 0 := by
    have hc := congrFun (h χ) q
    simpa only [blochComponent, sum_inner, inner_smul_left, hΦ.inner_right_fintype,
      AddChar.map_neg_eq_conj, Pi.zero_apply] using hc
  have hv (x : A) (q : Q) : v (x, q) = 0 := by
    have he : ∑ χ : AddChar A ℂ, χ x * ∑ y, χ (-y) * v (y, q) = 0 :=
      Finset.sum_eq_zero fun χ _ ↦ by rw [h₀, mul_zero]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul] at he
    rw [Finset.sum_comm] at he
    simp_rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
    exact (mul_eq_zero.1 he).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact hne (Finset.sum_eq_zero fun ⟨x, q⟩ _ ↦ by rw [hv, zero_smul])

end Components

variable {L D : ℕ} [NeZero L] {Q X : Type*} [Fintype Q]
  {Φ : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
  {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem exists_momentum_of_addChar (χ : AddChar (Fin D → ZMod L) ℂ) :
    ∃ k : Fin D → ℝ, ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ) := by
  refine ⟨fun μ ↦ (χ (Pi.single μ 1)).arg, fun μ ↦ ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single μ 1))
  rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h
  rw [mul_comm, h]

/-- Project the eigenvalue equation onto a character. No momentum assumption on
the eigenvector, nor any upper bound on the real diagonal term, is required. -/
theorem mulVec_blochComponent (hT : IsSelfAdjoint T)
    (hΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : t.IsHermitian) (hs : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q'))
    {w : ℓ²(X, ℂ)} {e : ℝ} (hw : ∀ x, (d x : ℂ) * w x + T w x = e * w x)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) :
    blochMatrix t (fun μ ↦ k μ) *ᵥ blochComponent Φ χ w = (e : ℂ) • blochComponent Φ χ w := by
  let M := blochMatrix t (fun μ ↦ (k μ : ℂ))
  have hM : M.IsHermitian := isHermitian_blochMatrix ht hs fun μ ↦ Complex.ofReal_im _
  funext q
  have h₁ := energy_planeWave hΦ hs χ q
  have h₂ := inner_energy_comm (d := d) hT (v := ∑ y, χ y • Φ (y, q)) (w := w)
    (z := ∑ p, M p q • ∑ y, χ y • Φ (y, p)) (z' := (e : ℂ) • w) (fun x ↦ by
      rw [h₁ x, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← blochMatrix_eq_of_addChar t hk p q]
      rfl) fun x ↦ (hw x).symm
  rw [sum_inner, inner_smul_right] at h₂
  change _ = (e : ℂ) * ⟪∑ y, χ y • Φ (y, q), w⟫_ℂ
  rw [← h₂]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change M q p * blochComponent Φ χ w p = _
  rw [inner_smul_left, ← hM.apply q p]
  rfl

end LGT
