/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EigenstateCount
import LGTLean.Reduction.BlochLevels

/-!
# Lists of eigenvalues on a finite-dimensional span

Let `H = d + T` on `ℓ²(X)`, with the multiplication by a function `d`, possibly unbounded, and a
bounded operator `T`. If two orthonormal families of eigenvectors of `H` have the same number of
elements, and the second lies in the span of the first, then their eigenvalues agree as multisets.
The second statement of this file concerns matrices: if the numbers `e i` list the roots of the
characteristic polynomial of `A`, and `A - r` is Hermitian, then the numbers `e i - r` are the
eigenvalues of `A - r` with multiplicity.

## Main results

* `LGT.energies_eq_of_mem_span_eigen`, `LGT.sum_shifted_of_roots`.
-/

open Matrix Polynomial
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

/-- Two orthonormal families `Ψ`, `w` of eigenvectors of `d + T`, of the same finite size and with
every `w j` in the span of `Ψ`, have the same multiset of eigenvalues. -/
theorem energies_eq_of_mem_span_eigen {X I J : Type*} [Fintype I] [Fintype J]
    {d : X → ℂ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Ψ : I → ℓ²(X, ℂ)} {E : I → ℝ} {w : J → ℓ²(X, ℂ)} {e : J → ℝ}
    (hc : Fintype.card I = Fintype.card J)
    (hΨ : Orthonormal ℂ Ψ) (hE : ∀ i x, d x * Ψ i x + T (Ψ i) x = E i * Ψ i x)
    (ho : Orthonormal ℂ w) (hw : ∀ j, w j ∈ Submodule.span ℂ (Set.range Ψ))
    (he : ∀ j x, d x * w j x + T (w j) x = e j * w j x) :
    Multiset.map E Finset.univ.val = Multiset.map e Finset.univ.val := by
  classical
  have h (p : ℝ → Prop) [DecidablePred p] :
      Fintype.card {j // p (e j)} ≤ Fintype.card {i // p (E i)} := by
    refine card_le_of_mem_span_eigen (s := {i | p (E i)}) (E := fun i ↦ (E i : ℂ))
      (ε := fun j : {j // p (e j)} ↦ (e j : ℂ)) hΨ hE (ho.comp _ Subtype.val_injective)
      (fun j ↦ hw j) (fun j ↦ he j) (fun j i hi ↦ ?_)
    change p (E i)
    rw [Complex.ofReal_injective hi]
    exact j.property
  refine Multiset.ext.mpr fun b ↦ ?_
  have h₁ := h (b = ·)
  have h₂ := h (fun x ↦ ¬ b = x)
  rw [Fintype.card_subtype_compl (fun j ↦ b = e j),
    Fintype.card_subtype_compl (fun i ↦ b = E i)] at h₂
  have hi := Fintype.card_subtype_le (fun i ↦ b = E i)
  have hj := Fintype.card_subtype_le (fun j ↦ b = e j)
  have h₃ : Fintype.card {i // b = E i} = Fintype.card {j // b = e j} := by omega
  rw [Fintype.card_subtype, Fintype.card_subtype] at h₃
  rw [Multiset.count_map, Multiset.count_map]
  exact h₃

/-- If the numbers `e i` are the roots of the characteristic polynomial of `A` with multiplicity,
and `A - r` is Hermitian, then `∑_i f (e i - r)` is the sum of `f` over the eigenvalues of `A - r`,
for every function `f`. -/
theorem sum_shifted_of_roots {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    {A : Matrix Q Q ℂ} {e : I → ℝ}
    (he : A.charpoly.roots = Multiset.map (fun q ↦ (e q : ℂ)) Finset.univ.val)
    {r : ℝ} (hA : (A - (r : ℂ) • 1).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (e i - r) = ∑ i, f (hA.eigenvalues₀ i) := by
  have hp : A.charpoly = ∏ i, (X - C (e i : ℂ)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic, he, Multiset.map_map]
    rfl
  have h : (A - (r : ℂ) • 1).charpoly = ∏ i, (X - C ((e i - r : ℝ) : ℂ)) := by
    rw [smul_one_eq_diagonal, ← Matrix.scalar_apply, Matrix.charpoly_sub_scalar, hp, prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_comp, X_comp, C_comp, Complex.ofReal_sub, map_sub]
    ring
  have ht := hA.roots_charpoly_eq_eigenvalues₀
  rw [h, Polynomial.roots_prod] at ht
  · simp only [roots_X_sub_C, Multiset.bind_singleton] at ht
    have hu := congrArg (Multiset.map (fun z : ℂ ↦ f z.re)) ht
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hu
    exact congrArg Multiset.sum hu
  · exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ Polynomial.X_sub_C_ne_zero _

end LGT
