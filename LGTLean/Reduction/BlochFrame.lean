/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandCovariance
import LGTLean.Reduction.BlochMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Hamiltonian at a momentum in a basis that is not orthonormal

Let `Φ_{(x, q)}`, `x` in a finite abelian group and `q` in a finite set `Q`, be an orthonormal basis
of a band of `H = d + T`, with a hopping matrix that is invariant under translations, and let `ε(χ)`
be the matrix of `H` in the plane waves `W_q = ∑_x χ(x) Φ_{(x, q)}`. Let `g_{(x, q)}` be other
vectors of the band that the translations permute in the same way, and let `y = (H - e) g`. If the
plane waves `∑_x χ(x) g_{(x, q)}` are linearly independent, then `H - e` has in them the matrix
`A⁻¹ (ε(χ) - e) A` for an invertible matrix `A` (`LGT.exists_frame_matrix`).

The use is that `g` and `y` can be controlled in the limit of infinite volume, while the orthonormal
basis is not unique.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset ManyBody Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {A Q : Type*} [AddCommGroup A] [Fintype A] [Fintype Q]

/-- The plane waves of vectors that are given by an invariant expansion. -/
theorem sum_addChar_smul_expansion {H : Type*} [AddCommGroup H] [Module ℂ H] {Φ g : A × Q → H}
    {c : A → Matrix Q Q ℂ} (hg : ∀ x q', g (x, q') = ∑ z, ∑ q, c z q q' • Φ (z + x, q))
    (χ : AddChar A ℂ) (q' : Q) : ∑ x, χ x • g (x, q') =
      ∑ q, (∑ z, χ (-z) * c z q q') • ∑ y, χ y • Φ (y, q) := by
  have h0 : ∀ q, (∑ z, χ (-z) * c z q q') • ∑ y, χ y • Φ (y, q) =
      ∑ z, ∑ y, (χ (-z) * c z q q') • χ y • Φ (y, q) := fun q ↦ by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.smul_sum
  simp_rw [h0, hg, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Q))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft z) fun y ↦ (χ (-z) * c z q q') • χ y • Φ (y, q)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : χ (-z) * χ z = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [Equiv.coe_addLeft, smul_smul, smul_smul, AddChar.map_add_eq_mul]
  congr 1
  linear_combination -(c z q q' * χ x) * h

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The operator `d + T` on a linear combination. -/
theorem energy_sum_smul {J : Type*} [Fintype J] {v u : J → ℓ²(X, ℂ)}
    (h : ∀ j x, u j x = (d x : ℂ) * v j x + T (v j) x) (r : J → ℂ) (x : X) :
    (∑ j, r j • u j) x = (d x : ℂ) * (∑ j, r j • v j) x + T (∑ j, r j • v j) x := by
  have h1 : ∀ f : J → ℓ²(X, ℂ), (∑ j, r j • f j) x = ∑ j, r j * f j x := fun f ↦ by
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [map_sum]
  simp_rw [map_smul]
  rw [h1, h1, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h]; ring

/-- The vectors `(d + T - e) g` have an invariant expansion, if the vectors `g` do. -/
theorem exists_expansion_energy {Φ g y : A × Q → ℓ²(X, ℂ)} {t : Matrix (A × Q) (A × Q) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')) {c : A → Matrix Q Q ℂ}
    (hg : ∀ x q', g (x, q') = ∑ z, ∑ q, c z q q' • Φ (z + x, q)) {e : ℂ}
    (hy : ∀ p x, y p x = (d x : ℂ) * g p x + T (g p) x - e * g p x) :
    ∃ c' : A → Matrix Q Q ℂ, ∀ x q', y (x, q') = ∑ z, ∑ q, c' z q q' • Φ (z + x, q) := by
  refine ⟨fun w ↦ .of fun p q' ↦ ∑ j : A × Q, c j.1 j.2 q' * t (w, p) j - e * c w p q',
    fun x q' ↦ ?_⟩
  have h1 : ∀ j : A × Q, ∀ s, (∑ i, t i j • Φ i) s = (d s : ℂ) * Φ j s + T (Φ j) s := fun j s ↦ by
    rw [hHΦ, lp.coeFn_sum, Finset.sum_apply]
    rfl
  have h2 : g (x, q') = ∑ j : A × Q, c j.1 j.2 q' • Φ (j.1 + x, j.2) := by
    rw [hg, Fintype.sum_prod_type]
  have h3 : y (x, q') = ∑ j : A × Q, c j.1 j.2 q' • ∑ i, t i (j.1 + x, j.2) • Φ i -
      e • g (x, q') := by
    refine lp.ext (funext fun s ↦ ?_)
    change _ = (∑ j : A × Q, c j.1 j.2 q' • ∑ i, t i (j.1 + x, j.2) • Φ i) s - e * g (x, q') s
    rw [energy_sum_smul (v := fun j : A × Q ↦ Φ (j.1 + x, j.2)) (fun j s ↦ h1 _ s), ← h2, hy]
  rw [h3, h2, Finset.smul_sum]
  simp_rw [Matrix.of_apply, sub_smul, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm, Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.addRight x)]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.coe_addRight, ht, smul_smul]
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun p _ ↦ smul_smul _ _ _

/-- The scalar products of vectors with invariant expansions are invariant under translations. -/
theorem inner_expansion_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ f g : A × Q → H} (hΦ : Orthonormal ℂ Φ) {c c' : A → Matrix Q Q ℂ}
    (hf : ∀ x q', f (x, q') = ∑ z, ∑ q, c z q q' • Φ (z + x, q))
    (hg : ∀ x q', g (x, q') = ∑ z, ∑ q, c' z q q' • Φ (z + x, q)) (v x x' : A) (q q' : Q) :
    ⟪f (x + v, q), g (x' + v, q')⟫_ℂ = ⟪f (x, q), g (x', q')⟫_ℂ := by
  classical
  simp only [hf, hg, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.1 hΦ, Prod.mk.injEq, ← add_assoc, add_left_inj]

variable [DecidableEq Q]

/-- **The matrix of `H - e` in the plane waves of other vectors of the band.** -/
theorem exists_frame_matrix {Φ g y : A × Q → ℓ²(X, ℂ)} {t : Matrix (A × Q) (A × Q) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')) {c : A → Matrix Q Q ℂ}
    (hg : ∀ x q', g (x, q') = ∑ z, ∑ q, c z q q' • Φ (z + x, q)) {e : ℂ}
    (hy : ∀ p x, y p x = (d x : ℂ) * g p x + T (g p) x - e * g p x) (χ : AddChar A ℂ)
    (hind : ∀ u : Q → ℂ, ∑ q, u q • ∑ x, χ x • g (x, q) = 0 → u = 0) :
    ∃ B : Matrix Q Q ℂ, IsUnit B.det ∧ ∀ q', ∑ x, χ x • y (x, q') =
      ∑ q, (B⁻¹ * (.of (fun q q' ↦ ∑ z, χ (-z) * t (z, q) (0, q')) - e • 1) * B) q q' •
        ∑ x, χ x • g (x, q) := by
  set W : Q → ℓ²(X, ℂ) := fun q ↦ ∑ y, χ y • Φ (y, q) with hW
  set ε : Matrix Q Q ℂ := .of fun q q' ↦ ∑ z, χ (-z) * t (z, q) (0, q') with hε
  set B : Matrix Q Q ℂ := .of fun q q' ↦ ∑ z, χ (-z) * c z q q' with hB
  have h1 : ∀ q', ∑ x, χ x • g (x, q') = ∑ q, B q q' • W q := fun q' ↦
    sum_addChar_smul_expansion hg χ q'
  have hcomb : ∀ N : Matrix Q Q ℂ, ∀ q', ∑ q, N q q' • ∑ x, χ x • g (x, q) =
      ∑ q, (B * N) q q' • W q := fun N q' ↦ by
    simp_rw [h1, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hunit : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hu (hind u ?_)
    simp_rw [h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [← Finset.sum_smul]
    have h2 : ∑ q', u q' * B q q' = 0 := by
      refine Eq.trans ?_ (congrFun hu0 q)
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h2, zero_smul]
  refine ⟨B, hunit, fun q' ↦ ?_⟩
  rw [hcomb, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hunit]
  -- the energies of the plane waves
  have h2 : ∀ q x, (∑ p, ε p q • W p) x = (d x : ℂ) * W q x + T (W q) x := fun q x ↦ by
    rw [energy_planeWave hHΦ ht χ q x, lp.coeFn_sum, Finset.sum_apply]
    rfl
  have h3 : ∀ x' x, (y (x', q') + e • g (x', q')) x =
      (d x : ℂ) * g (x', q') x + T (g (x', q')) x := fun x' x ↦ by
    change y (x', q') x + e * g (x', q') x = _
    rw [hy, sub_add_cancel]
  have h4 : ∑ x', χ x' • (y (x', q') + e • g (x', q')) = ∑ q, B q q' • ∑ p, ε p q • W p := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [energy_sum_smul h3, energy_sum_smul h2, h1]
  have h5 : ∑ x', χ x' • y (x', q') =
      ∑ q, B q q' • ∑ p, ε p q • W p - e • ∑ q, B q q' • W q := by
    rw [← h4, ← h1, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_add, smul_comm e, add_sub_cancel_right]
  rw [h5]
  simp_rw [Matrix.sub_mul, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- The same on the torus, with the matrix `LGT.blochMatrix`. -/
theorem exists_frame_blochMatrix {D L : ℕ} [NeZero L] {Φ g y : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q'))
    {c : (Fin D → ZMod L) → Matrix Q Q ℂ}
    (hg : ∀ x q', g (x, q') = ∑ z, ∑ q, c z q q' • Φ (z + x, q)) {e : ℂ}
    (hy : ∀ p x, y p x = (d x : ℂ) * g p x + T (g p) x - e * g p x)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (hind : ∀ u : Q → ℂ, ∑ q, u q • ∑ x, χ x • g (x, q) = 0 → u = 0) :
    ∃ B : Matrix Q Q ℂ, IsUnit B.det ∧ ∀ q', ∑ x, χ x • y (x, q') =
      ∑ q, (B⁻¹ * (blochMatrix t k - e • 1) * B) q q' • ∑ x, χ x • g (x, q) := by
  have h1 : blochMatrix t k = .of fun q q' ↦ ∑ z, χ (-z) * t (z, q) (0, q') := by
    ext q q'
    exact blochMatrix_eq_of_addChar t hk q q'
  rw [h1]
  exact exists_frame_matrix hHΦ ht hg hy χ hind

end LGT

end
