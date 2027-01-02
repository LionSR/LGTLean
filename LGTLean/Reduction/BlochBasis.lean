/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrix
import LGTLean.Reduction.BandMatching

/-!
# The eigenvectors of a band at a fixed momentum

Let `Φ (x, q)`, `x` in a finite abelian group `A` and `q ∈ Q`, be orthonormal vectors, and let
isometries `U v` translate them up to a phase, `U v Φ (x, q) = lam v • Φ (x + v, q)`. For a
character `χ` of `A` the plane waves are the vectors `∑_x χ(x) Φ (x, q)`. Their span is the set of
the vectors `w` in the span of `Φ` with `U v w = lam v χ(-v) w` for all `v`. If `H = d + T`, where
`d` may be unbounded, acts on the plane waves by a Hermitian matrix, diagonalizing this matrix gives
an orthonormal eigenbasis of their span, with all eigenvalues and multiplicities at the given
momentum.

Two elementary facts on lists of eigenvalues are added: the trace is the sum of the roots of the
characteristic polynomial, and if the sum of `|Q|` numbers rises by `s`, one of them rises by at
least `s / |Q|`.

## Main results

* `LGT.mem_span_planeWave_iff`, `LGT.exists_eigenbasis_of_planeWaves`.
-/

open Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

section Waves

variable {A Q H : Type*} [AddCommGroup A] [Fintype A] [Finite Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A × Q → H} {U : A → H →L[ℂ] H} {lam : A → ℂ}

/-- A vector is in the span of the plane waves of the character `χ` if and only if it is in the span
of `Φ` and every translation `U v` multiplies it by `lam v * χ (-v)`. -/
theorem mem_span_planeWave_iff (hΦ : Orthonormal ℂ Φ)
    (hU : ∀ v w z, ⟪U v w, U v z⟫_ℂ = ⟪w, z⟫_ℂ)
    (hl : ∀ v, ‖lam v‖ = 1) (hs : ∀ v x q, U v (Φ (x, q)) = lam v • Φ (x + v, q))
    (χ : AddChar A ℂ) (w : H) :
    w ∈ Submodule.span ℂ (Set.range fun q ↦ ∑ x, χ x • Φ (x, q)) ↔
      w ∈ Submodule.span ℂ (Set.range Φ) ∧ ∀ v, U v w = (lam v * χ (-v)) • w := by
  let := Fintype.ofFinite Q
  constructor
  · intro hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
    refine ⟨Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self _))), fun v ↦ ?_⟩
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_comm (lam v * χ (-v))]
    congr 1
    rw [map_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight v)
      (fun x ↦ (lam v * χ (-v)) • χ x • Φ (x, q))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.coe_addRight, map_smul, hs, smul_smul, smul_smul, mul_assoc,
      ← AddChar.map_add_eq_mul, show -v + (x + v) = x by abel, mul_comm]
  · rintro ⟨hw, hshift⟩
    have hc (x : A) (q : Q) : ⟪Φ (x, q), w⟫_ℂ = χ x * ⟪Φ (0, q), w⟫_ℂ := by
      rw [← hU (-x), hs, hshift, neg_neg, add_neg_cancel, inner_smul_left, inner_smul_right,
        ← mul_assoc, ← mul_assoc, Complex.conj_mul', hl]
      simp
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun q ↦ ⟪Φ (0, q), w⟫_ℂ, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
    simp only [hΦ.inner_right_fintype] at hc ⊢
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hc x, smul_smul, mul_comm]

end Waves

section Energies

variable {Q X : Type*} [Fintype Q] [DecidableEq Q] {d : X → ℝ}
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A : Matrix Q Q ℂ}

/-- Let `W i` be orthogonal vectors of the same squared norm `V > 0` on which `d + T` acts by the
Hermitian matrix `A`. Their span has an orthonormal basis of eigenvectors of `d + T` with the
eigenvalues of `A`. -/
theorem exists_eigenbasis_of_planeWaves (hA : A.IsHermitian) {W : Q → ℓ²(X, ℂ)}
    {V : ℝ} (hV : 0 < V) (hW : ∀ i j, ⟪W i, W j⟫_ℂ = if i = j then (V : ℂ) else 0)
    (he : ∀ j x, (d x : ℂ) * W j x + T (W j) x = ∑ i, A i j * W i x) :
    ∃ w : Q → ℓ²(X, ℂ), Orthonormal ℂ w ∧
      Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range W) ∧
      ∀ i x, (d x : ℂ) * w i x + T (w i) x = hA.eigenvalues i * w i x := by
  let r := (((Real.sqrt V)⁻¹ : ℝ) : ℂ)
  have hr : starRingEnd ℂ r * r * V = 1 := by
    unfold r
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hV.le]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hV.ne')
  let P := fun i ↦ r • W i
  have hp : Orthonormal ℂ P := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    unfold P
    rw [inner_smul_left, inner_smul_right, hW]
    split_ifs
    · rw [← mul_assoc, hr]
    · simp
  have hep (j : Q) (x : X) :
      (d x : ℂ) * P j x + T (P j) x = ∑ i, A i j * P i x := by
    unfold P
    rw [map_smul]
    change (d x : ℂ) * (r * W j x) + r * T (W j) x = ∑ i, A i j * (r * W i x)
    rw [mul_left_comm, ← mul_add, he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  obtain ⟨w, hw, hspan, hwe⟩ := YangMills.exists_eigenstates hp hep hA.eigenvectorBasis
    hA.mulVec_eigenvectorBasis
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range W)
  refine ⟨w, hw, hspan.trans (Submodule.eq_of_le_of_finrank_le ?_ ?_), hwe⟩
  · apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · rw [finrank_span_eq_card hp.linearIndependent]
    exact finrank_range_le_card W

end Energies

/-- For two families `a`, `b` of real numbers indexed by `Q`, some index `i` satisfies
`∑_j b j - ∑_j a j ≤ |Q| (b i - a i)`. -/
theorem exists_le_card_mul_sub {Q : Type*} [Fintype Q] [Nonempty Q] {a b : Q → ℝ} :
    ∃ i : Q, ∑ j, b j - ∑ j, a j ≤ Fintype.card Q * (b i - a i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset Q)
    (fun j ↦ b j - a j) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  rw [← Finset.sum_sub_distrib]
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using Finset.sum_le_sum hi

/-- If the real numbers `e q` are the roots of the characteristic polynomial of `A` with
multiplicity, then the real part of the trace of `A` is `∑_q e q`. -/
theorem trace_re_eq_sum_of_roots {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    {A : Matrix Q Q ℂ} {e : I → ℝ}
    (h : A.charpoly.roots = Multiset.map (fun q ↦ (e q : ℂ)) Finset.univ.val) :
    A.trace.re = ∑ q, e q := by
  rw [trace_eq_sum_roots_charpoly, h]
  change (∑ q, (e q : ℂ)).re = _
  rw [Complex.re_sum]
  rfl

end LGT
