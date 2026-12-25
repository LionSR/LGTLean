/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LGTLean.Net.CutoffProjection

/-!
# Cutoffs on every site at once

The cutoffs of a lattice gauge theory restrict every link: `|E_e| ≤ M`, `j_e ≤ J`, `E_e² ≤ Λ`.
Such a cutoff is the simultaneous cutoff of a finite family of functions of the basis vectors, and
equally the cutoff of their maximum.

## Main statements

* `ManyBody.IsHeight.sup`: the maximum of a finite family of heights is a height.
* `ManyBody.cutoffEnd_forall_mem`: a subspace compatible with each of finitely many cutoffs is
  compatible with all of them at once.
* `ManyBody.IsDiagonalAddTerms.tendsto_pow_mul_gap_sub`: the difference of two min–max values, in
  particular the gap, of the theory with cutoff `n` converges faster than every geometric sequence.
-/

open Filter
open scoped Topology

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **The maximum of finitely many heights is a height.** -/
theorem IsHeight.sup {τ σ : Type*} [Fintype σ] [Fintype τ] {T : τ → Module.End ℂ M}
    {f : σ → κ → ℕ} {s : σ → Finset τ} (h : ∀ i, IsHeight b T (f i) (s i)) :
    IsHeight b T (fun k ↦ Finset.univ.sup fun i ↦ f i k) Finset.univ where
  le_of_notMem a ha := absurd (Finset.mem_univ a) ha
  le_of_mem a _ k j hj := by
    classical
    refine Finset.sup_le fun i _ ↦ ?_
    have h1 : f i k ≤ Finset.univ.sup fun i ↦ f i k :=
      Finset.le_sup (f := fun i ↦ f i k) (Finset.mem_univ i)
    by_cases ha : a ∈ s i
    · exact ((h i).le_of_mem a ha k j hj).trans (Nat.add_le_add_right h1 1)
    · exact (((h i).le_of_notMem a ha k j hj).trans h1).trans (Nat.le_succ _)

/-- **A subspace compatible with finitely many cutoffs is compatible with all of them at once.** -/
theorem cutoffEnd_forall_mem {σ : Type*} [Finite σ] {L : Submodule ℂ M} {p : σ → κ → Prop}
    [∀ i, DecidablePred (p i)] [DecidablePred fun k ↦ ∀ i, p i k]
    (h : ∀ i, ∀ x ∈ L, cutoffEnd b (p i) x ∈ L) :
    ∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i, p i k) x ∈ L := by
  classical
  have := Fintype.ofFinite σ
  have key : ∀ s : Finset σ, ∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i ∈ s, p i k) x ∈ L := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      rwa [cutoffEnd_eq_self (mem_cutoffSpan.2 fun k _ ↦ by simp)]
    | insert i s _ ih =>
      intro x hx
      rw [LinearMap.congr_fun (cutoffEnd_congr fun k ↦ Finset.forall_mem_insert ..) x,
        ← cutoffEnd_mul_cutoffEnd (p i) (fun k ↦ ∀ j ∈ s, p j k), mul_apply_eq_comp]
      exact h i _ (ih x hx)
  intro x hx
  have h1 := key Finset.univ x hx
  rwa [LinearMap.congr_fun (cutoffEnd_congr fun k ↦ (by simp :
    (∀ i ∈ Finset.univ, p i k) ↔ ∀ i, p i k)) x] at h1

/-- **A subspace preserved by finitely many operators that are diagonal in the basis is compatible
with every cutoff in terms of their eigenvalues.** -/
theorem cutoffEnd_forall_mem_of_diagonal {σ : Type*} [Finite σ] {L : Submodule ℂ M}
    {D : σ → Module.End ℂ M} {ω : σ → κ → ℝ} (hD : ∀ i k, D i (b k) = (ω i k : ℂ) • b k)
    (hDL : ∀ i, ∀ x ∈ L, D i x ∈ L) (q : σ → ℝ → Prop) [DecidablePred fun k ↦ ∀ i, q i (ω i k)] :
    ∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i, q i (ω i k)) x ∈ L := by
  classical
  exact cutoffEnd_forall_mem fun i ↦ cutoffEnd_mem_of_diagonal (hD i) (hDL i) (q i)

/-- The span of the basis vectors of a cutoff is compatible with every cutoff. -/
theorem cutoffEnd_mem_cutoffSpan {p q : κ → Prop} [DecidablePred p] {x : M}
    (hx : x ∈ cutoffSpan b q) : cutoffEnd b p x ∈ cutoffSpan b q :=
  mem_cutoffSpan.2 fun k hk ↦ mem_cutoffSpan.1 hx k fun h ↦ hk (by rw [repr_cutoffEnd, h, ite_self])

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {H : Module.End ℂ M} {ω : κ → ℝ} {T : τ → Module.End ℂ M}
  {c : τ → ℝ} {L : Submodule ℂ M}

/-- **The gap of the theory with cutoff `n` converges to the gap faster than every geometric
sequence**, for hopping terms and energies that grow with the height, whatever the size of the
terms. -/
theorem tendsto_pow_mul_gap_sub (h : IsDiagonalAddTerms b H ω T c) {f : κ → ℕ} {s : Finset τ}
    (hf : IsHeight b T f s) (hfin : ∀ e, {k | ω k ≤ e}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
    (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L) {Λ : ℕ → ℝ} (hΛ : ∀ n k, n < f k → Λ n ≤ ω k)
    (hΛt : Tendsto Λ atTop atTop)
    (hPL : ∀ n, ∀ x ∈ L, cutoffEnd b (fun k ↦ f k ≤ n) x ∈ L) (i j : ℕ) (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ ρ ^ n *
      ((minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) j -
        minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) i) -
        (minMaxValueOn b H L j - minMaxValueOn b H L i))) atTop (𝓝 0) := by
  have h1 := (h.tendsto_pow_mul_minMaxValueOn_sub (k := j) hf hfin hH hT hΛ hΛt hPL ρ).sub
    (h.tendsto_pow_mul_minMaxValueOn_sub (k := i) hf hfin hH hT hΛ hΛt hPL ρ)
  rw [sub_zero] at h1
  exact h1.congr fun n ↦ by ring

end IsDiagonalAddTerms

end ManyBody

end
