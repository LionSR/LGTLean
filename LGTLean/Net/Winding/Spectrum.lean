/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Counting
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# From the counting inequality to eigenstates of a Hamiltonian

Let `H` be a symmetric operator on `ℓ²(Ω)`, `Ω` a finite set of spin configurations, which
commutes with the global flip `U` and has a simple lowest eigenvalue `E` with eigenvector `ψ`,
`ψ ∘ U = ψ`. Suppose that for every function `f`

`Re ⟨f ψ, H f ψ⟩ - E ‖f ψ‖² ≤ b flipForm ψ τ f`,

with `flipForm ψ τ f = ∑_{a,x} |ψ(x)| |ψ(τ_a x)| |f(τ_a x) - f(x)|²` and the single spin flips
`τ_a`. These properties are the structure `IsFlipHamiltonian H ψ U τ b E`.

Restrict `H` to the vectors invariant under `U` and take an orthonormal basis of eigenvectors.
Those with eigenvalue at most `E + u` satisfy the estimate `LGT.Winding.WindowTest`, for which
lower bounds on the number of vectors are available. Only one of them can be the ground state.
Thus every lower bound `C` on the number of vectors in such a family gives at least `C - 1`
orthonormal eigenvectors, invariant under `U`, with eigenvalues in `(E, E + u]`. Eigenvalues are
counted with multiplicity.

## Main definitions

* `LGT.Winding.IsFlipHamiltonian`: the hypotheses on `H`.

## Main results

* `LGT.Winding.IsFlipHamiltonian.exists_window`: the eigenvectors up to `E + u`.
* `LGT.Winding.IsFlipHamiltonian.exists_excitations`: the excited eigenvectors.
-/

open Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {b E u : ℝ}

/-- A symmetric operator `H` on `ℓ²(Ω)` that preserves the vectors invariant under the global flip
`U`, with simple lowest eigenvalue `E` and eigenvector `ψ` invariant under `U`, such that
`Re ⟨f ψ, H f ψ⟩ - E ‖f ψ‖² ≤ b flipForm ψ τ f` for every function `f`. For a transverse field of
strength `h`, `b = h/2`, because the form sums over both directions of a flip. -/
structure IsFlipHamiltonian (H : Module.End ℂ (EuclideanSpace ℂ Ω))
    (ψ : EuclideanSpace ℂ Ω) (U : Ω → Ω) (τ : ι → Ω → Ω) (b E : ℝ) : Prop where
  /-- The operator `H` is symmetric. -/
  symmetric : H.IsSymmetric
  /-- The operator `H` preserves the vectors invariant under the global flip. -/
  invariant : ∀ y : EuclideanSpace ℂ Ω, (∀ x, y (U x) = y x) → ∀ x, H y (U x) = H y x
  /-- The vector `ψ` is invariant under the global flip. -/
  even : ∀ x, ψ (U x) = ψ x
  /-- The vector `ψ` is an eigenvector with eigenvalue `E`. -/
  ground : H ψ = (E : ℂ) • ψ
  /-- No eigenvalue is below `E`. -/
  minimum : ∀ (y : EuclideanSpace ℂ Ω) (e : ℝ), y ≠ 0 → H y = (e : ℂ) • y → E ≤ e
  /-- The eigenvalue `E` is simple. -/
  simple : ∀ y, H y = (E : ℂ) • y → ∃ c : ℂ, y = c • ψ
  /-- The energy of `f ψ` above `E` is bounded by `b flipForm ψ τ f`. -/
  form : ∀ f, (⟪trial ψ f, H (trial ψ f)⟫_ℂ).re - E * ‖trial ψ f‖ ^ 2 ≤ b * flipForm ψ τ f

/-- For a symmetric operator `A` with orthonormal eigenbasis `v_i` and eigenvalues `e_i`,
`Re ⟨x, A x⟩ = ∑_i e_i |⟨v_i, x⟩|²`. -/
theorem spectral_expectation {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype J] {A : Module.End ℂ V} (hA : A.IsSymmetric) (v : OrthonormalBasis J ℂ V)
    (e : J → ℝ) (hv : ∀ i, A (v i) = (e i : ℂ) • v i) (x : V) :
    (⟪x, A x⟫_ℂ).re = ∑ i, e i * ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  rw [← v.sum_inner_mul_inner x (A x), Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← hA, hv, inner_smul_left, ← inner_conj_symm x (v i)]
  change (conj ⟪v i, x⟫_ℂ * (conj (e i : ℂ) * ⟪v i, x⟫_ℂ)).re = _
  rw [Complex.conj_ofReal, mul_left_comm, mul_comm (conj _), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem spectral_estimate {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype J] {A : Module.End ℂ V} (hA : A.IsSymmetric) (v : OrthonormalBasis J ℂ V)
    (e : J → ℝ) (hv : ∀ i, A (v i) = (e i : ℂ) • v i) (hmin : ∀ i, E ≤ e i)
    (x : V) (u : ℝ) :
    u * (‖x‖ ^ 2 - ∑ i ∈ univ.filter (fun i ↦ e i ≤ E + u), ‖⟪v i, x⟫_ℂ‖ ^ 2)
      ≤ (⟪x, A x⟫_ℂ).re - E * ‖x‖ ^ 2 := by
  have he := spectral_expectation hA v e hv x
  rw [he, ← v.sum_sq_norm_inner_right x, sum_filter, ← sum_sub_distrib, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  split_ifs with h
  · rw [sub_self, mul_zero]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _))
  rw [sub_zero, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

namespace IsFlipHamiltonian

variable (A : IsFlipHamiltonian H ψ U τ b E)

include A in
/-- For every real `u` there is an orthonormal family of eigenvectors of `H`, invariant under `U`,
with eigenvalues in `[E, E + u]`, that satisfies the estimate `WindowTest` at the width `u`. -/
theorem exists_window (u : ℝ) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ),
      WindowTest ψ U τ b u v ∧ Orthonormal ℂ v ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E ≤ e i ∧ e i ≤ E + u ∧
        H (v i) = (e i : ℂ) • v i := by
  let V : Submodule ℂ (EuclideanSpace ℂ Ω) :=
    { carrier := {y | ∀ x, y (U x) = y x}
      add_mem' := fun {y z} hy hz x ↦ by
        change ∀ x, y (U x) = y x at hy
        change ∀ x, z (U x) = z x at hz
        simp [hy, hz]
      zero_mem' := by simp
      smul_mem' := fun c y hy x ↦ by
        change ∀ x, y (U x) = y x at hy
        simp [hy] }
  have hV : ∀ y ∈ V, H y ∈ V := A.invariant
  have hR := A.symmetric.restrict_invariant hV
  let n := Module.finrank ℂ V
  let w : OrthonormalBasis (Fin n) ℂ V := hR.eigenvectorBasis rfl
  let e : Fin n → ℝ := hR.eigenvalues rfl
  have he (i) : H (w i) = (e i : ℂ) • (w i : EuclideanSpace ℂ Ω) :=
    congrArg (fun y : V ↦ (y : EuclideanSpace ℂ Ω)) (hR.apply_eigenvectorBasis rfl i)
  have ho : Orthonormal ℂ (fun i ↦ (w i : EuclideanSpace ℂ Ω)) := by
    exact ⟨fun i ↦ w.norm_eq_one i, fun _ _ h ↦ w.orthonormal.2 h⟩
  have hmin (i) : E ≤ e i := A.minimum _ _ (ho.ne_zero i) (he i)
  let S := univ.filter fun i ↦ e i ≤ E + u
  let j : Fin S.card → Fin n := fun i ↦ S.equivFin.symm i
  have hj : Function.Injective j :=
    Subtype.val_injective.comp S.equivFin.symm.injective
  let v (i) := (w (j i) : EuclideanSpace ℂ Ω)
  refine ⟨S.card, v, e ∘ j, ⟨ho.comp j hj, ?_⟩, ho.comp j hj, fun i ↦
    ⟨(w (j i)).property, hmin _, (mem_filter.mp (S.equivFin.symm i).property).2, he _⟩⟩
  intro f hf
  let x : V := ⟨trial ψ f, fun y ↦ by simp [hf, A.even]⟩
  refine le_trans ?_ (A.form f)
  have hs : ∑ i, ‖⟪v i, trial ψ f⟫_ℂ‖ ^ 2 = ∑ i ∈ S, ‖⟪w i, x⟫_ℂ‖ ^ 2 := by
    rw [← sum_coe_sort S]
    exact Fintype.sum_equiv S.equivFin.symm
      (fun i ↦ ‖⟪v i, trial ψ f⟫_ℂ‖ ^ 2) (fun i : S ↦ ‖⟪w i, x⟫_ℂ‖ ^ 2) fun i ↦ rfl
  rw [hs]
  exact spectral_estimate hR w e (hR.apply_eigenvectorBasis rfl) hmin x u


include A in
/-- If every family satisfying `WindowTest` at the width `u` has at least `C` members, then `H`
has `m ≥ C - 1` orthonormal eigenvectors, invariant under `U`, with eigenvalues in the half-open
interval `(E, E + u]`. -/
theorem exists_excitations {C : ℝ} (hn : ‖ψ‖ = 1)
    (hc : ∀ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω), WindowTest ψ U τ b u v → C ≤ m) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ),
      C ≤ m + 1 ∧ Orthonormal ℂ v ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧ e i ≤ E + u ∧
        H (v i) = (e i : ℂ) • v i := by
  obtain ⟨m, v, e, W, ho, he⟩ := A.exists_window u
  let S := univ.filter fun i ↦ E < e i
  have hcard : (univ.filter fun i ↦ ¬ E < e i).card ≤ 1 := by
    have hg (i) (hi : ¬ E < e i) : ∃ c : ℂ, c ≠ 0 ∧ v i = c • ψ := by
      have h := (he i).2.2.2
      rw [le_antisymm (not_lt.mp hi) (he i).2.1] at h
      obtain ⟨c, hc⟩ := A.simple _ h
      exact ⟨c, fun h' ↦ ho.ne_zero i (by simp [hc, h']), hc⟩
    refine card_le_one.mpr fun i hi j hj ↦ ?_
    by_contra hij
    obtain ⟨a, ha, ha'⟩ := hg i (mem_filter.mp hi).2
    obtain ⟨c, hc', hc''⟩ := hg j (mem_filter.mp hj).2
    have h : ⟪v i, v j⟫_ℂ = 0 := ho.2 hij
    rw [ha', hc'', inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at h
    simp [ha, hc'] at h
  have hs : C ≤ (S.card : ℝ) + 1 := by
    apply (hc _ _ W).trans
    have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ E < e i)
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast show m ≤ S.card + 1 by unfold S; omega
  let j : Fin S.card → Fin m := fun i ↦ S.equivFin.symm i
  have hj : Function.Injective j :=
    Subtype.val_injective.comp S.equivFin.symm.injective
  exact ⟨S.card, v ∘ j, e ∘ j, hs, ho.comp j hj, fun i ↦
    ⟨(he (j i)).1, (mem_filter.mp (S.equivFin.symm i).property).2, (he (j i)).2.2⟩⟩

end IsFlipHamiltonian

end LGT.Winding
