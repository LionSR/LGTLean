/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Counting eigenvectors in the span of finitely many eigenvectors

Let `H = d + T` on `ℓ²(X)`, with the multiplication by a function `d`, possibly unbounded, and a
bounded operator `T`, and let `Ψ i` be a finite orthonormal family of eigenvectors with the
eigenvalues `E i`. An eigenvector of `H` in the span of `Ψ` with the eigenvalue `ε` is a linear
combination of the `Ψ i` with `E i = ε`. So an orthonormal family of eigenvectors in this span, all
with eigenvalues in a given set, has at most as many elements as there are indices `i` with `E i` in
the set.

## Main results

* `LGT.mem_span_of_eigen_eq`, `LGT.card_le_of_mem_span_eigen`.
-/

open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {X I : Type*} [Finite I] {d : X → ℂ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Ψ : I → ℓ²(X, ℂ)} {E : I → ℂ}

/-- An eigenvector of `d + T` with the eigenvalue `ε` in the span of the eigenvectors `Ψ i` lies in
the span of those with `E i = ε`, and of any larger set `s` of indices. -/
theorem mem_span_of_eigen_eq (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ i x, d x * Ψ i x + T (Ψ i) x = E i * Ψ i x) {w : ℓ²(X, ℂ)} {ε : ℂ}
    (hw : w ∈ Submodule.span ℂ (Set.range Ψ))
    (hε : ∀ x, d x * w x + T w x = ε * w x)
    {s : Set I} (hs : ∀ i, E i = ε → i ∈ s) :
    w ∈ Submodule.span ℂ (Set.range fun i : s ↦ Ψ i) := by
  cases nonempty_fintype I
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have h1 : ∑ i, (c i * (E i - ε)) • Ψ i = 0 := by
    refine lp.ext (funext fun x ↦ ?_)
    have h2 := hε x
    have h3 : ∀ (e : I → ℂ), (∑ i, e i • Ψ i : ℓ²(X, ℂ)) x = ∑ i, e i * Ψ i x := fun e ↦ by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h4 : T (∑ i, c i • Ψ i) x = ∑ i, c i * T (Ψ i) x := by
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    rw [h3, h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h2
    rw [h3]
    change _ = (0 : ℂ)
    rw [← sub_eq_zero.2 h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination -(c i) * hE i x
  have h5 := Fintype.linearIndependent_iff.1 hΨ.linearIndependent _ h1
  apply Submodule.sum_mem
  intro i _
  by_cases hi : E i = ε
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hs i hi⟩, rfl⟩)
  · rw [(mul_eq_zero.1 (h5 i)).resolve_right (sub_ne_zero.2 hi), zero_smul]
    exact Submodule.zero_mem _

/-- Let `w j` be orthonormal eigenvectors in the span of the `Ψ i` with the eigenvalues `ε j`. If
the set `s` contains every index `i` whose eigenvalue `E i` is equal to some `ε j`, the number of
the `w j` is at most the number of elements of `s`. -/
theorem card_le_of_mem_span_eigen (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ i x, d x * Ψ i x + T (Ψ i) x = E i * Ψ i x)
    {J : Type*} [Fintype J] {w : J → ℓ²(X, ℂ)} {ε : J → ℂ} (ho : Orthonormal ℂ w)
    (hw : ∀ j, w j ∈ Submodule.span ℂ (Set.range Ψ))
    (hε : ∀ j x, d x * w j x + T (w j) x = ε j * w j x)
    {s : Set I} [Fintype s] (hs : ∀ j i, E i = ε j → i ∈ s) :
    Fintype.card J ≤ Fintype.card s := by
  let V := Submodule.span ℂ (Set.range fun i : s ↦ Ψ i)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h : Submodule.span ℂ (Set.range w) ≤ V := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact mem_span_of_eigen_eq hΨ hE (hw j) (hε j) (hs j)
  have hV : Module.finrank ℂ V = Fintype.card s :=
    finrank_span_eq_card (hΨ.linearIndependent.comp (fun i : s ↦ i.val) Subtype.val_injective)
  rw [← finrank_span_eq_card ho.linearIndependent, ← hV]
  exact Submodule.finrank_mono h

end LGT
