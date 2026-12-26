/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fragments without ground states

Let `M` be a real symmetric matrix whose entries off the diagonal are not positive, and `G` the
graph of its nonzero entries. Suppose that a map `σ` of the indices is injective on every connected
component of `G`, and does not increase the entries of `M` between two indices of the same
component. Then the least eigenvalue on the component of `σ i` is at most that on the component of
`i`. If in addition the component of `σ i` has an index that is not of the form `σ j` with `j` in
the component of `i`, then **no eigenvector for the least eigenvalue of `M` has a component at `i`**
(`ManyBody.eq_zero_of_isLowestEigenvector`).

The proof moves the absolute value of the eigenvector along `σ`. The result is a vector `≥ 0` with
at most the same energy, so it is again an eigenvector for the least eigenvalue. Such a vector
vanishes on a whole component as soon as it vanishes at one index of it.

The file mentions no gauge theory and is to be moved to QICLean.
-/

open Finset Matrix

namespace ManyBody

variable {C : Type*} [Fintype C]

/-- `f` is an eigenvector of `M` for the eigenvalue `E`, and no eigenvalue is smaller. The zero
vector is allowed. -/
def IsLowestEigenvector (M : Matrix C C ℝ) (E : ℝ) (f : C → ℝ) : Prop :=
  M *ᵥ f = E • f ∧ ∀ (E' : ℝ) (g : C → ℝ), g ≠ 0 → M *ᵥ g = E' • g → E ≤ E'

variable {M : Matrix C C ℝ} {E : ℝ} {f : C → ℝ}

/-- The least eigenvalue is a lower bound of the energy. -/
theorem IsLowestEigenvector.posSemidef [DecidableEq C] (hM : M.IsHermitian)
    (h : IsLowestEigenvector M E f) : (M - E • (1 : Matrix C C ℝ)).PosSemidef := by
  have hA : (M - E • (1 : Matrix C C ℝ)).IsHermitian :=
    hM.sub (isHermitian_one.smul (IsSelfAdjoint.all E))
  refine hA.posSemidef_iff_eigenvalues_nonneg.2 fun i ↦ ?_
  have h1 := hA.mulVec_eigenvectorBasis i
  have h2 : (⇑(hA.eigenvectorBasis i) : C → ℝ) ≠ 0 := by
    intro h0
    apply hA.eigenvectorBasis.toBasis.ne_zero i
    ext j
    simpa using congrFun h0 j
  have h3 := h.2 (E + hA.eigenvalues i) _ h2 (by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at h1
    rw [h1, add_smul, add_comm])
  simpa using h3

/-- A vector with at most the least energy is an eigenvector. -/
theorem IsLowestEigenvector.mulVec_eq (hM : M.IsHermitian) (h : IsLowestEigenvector M E f)
    {g : C → ℝ} (hg : g ⬝ᵥ (M *ᵥ g) ≤ E * (g ⬝ᵥ g)) : M *ᵥ g = E • g := by
  classical
  have h1 := h.posSemidef hM
  have h2 := h1.dotProduct_mulVec_nonneg g
  have e : star g ⬝ᵥ ((M - E • (1 : Matrix C C ℝ)) *ᵥ g) = g ⬝ᵥ (M *ᵥ g) - E * (g ⬝ᵥ g) := by
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  rw [e] at h2
  have h3 := h1.dotProduct_mulVec_zero_iff.1 (by rw [e]; linarith)
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h3

/-- An eigenvector with entries `≥ 0` that vanishes at one index vanishes on its component. -/
theorem eq_zero_of_reachable {G : SimpleGraph C} (h0 : ∀ i j, i ≠ j → M i j ≤ 0)
    (hG : ∀ i j, G.Adj i j → M i j < 0) {g : C → ℝ} (hg : ∀ i, 0 ≤ g i) (h : M *ᵥ g = E • g)
    {i j : C} (hij : G.Reachable i j) (hi : g i = 0) : g j = 0 := by
  obtain ⟨p⟩ := hij
  induction p with
  | nil => exact hi
  | cons hadj _ ih =>
    rename_i u v w _
    refine ih ?_
    have h1 : ∑ k, M u k * g k = 0 := by
      have := congrFun h u
      simpa [mulVec, dotProduct, hi] using this
    have h2 : ∀ k ∈ univ, M u k * g k ≤ 0 := by
      intro k _
      by_cases hk : u = k
      · rw [← hk, hi, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (h0 u k hk) (hg k)
    have h3 := (sum_eq_zero_iff_of_nonpos h2).1 h1 v (mem_univ _)
    exact (mul_eq_zero.1 h3).resolve_left (hG u v hadj).ne

/-- **A component whose image under `σ` is a proper part of a component carries no ground state.**
-/
theorem eq_zero_of_isLowestEigenvector {G : SimpleGraph C} (hM : M.IsHermitian)
    (h0 : ∀ i j, i ≠ j → M i j ≤ 0) (hG : ∀ i j, i ≠ j → (G.Adj i j ↔ M i j < 0)) (σ : C → C)
    {i : C} (hinj : ∀ j k, G.Reachable i j → G.Reachable i k → σ j = σ k → j = k)
    (hσ : ∀ j k, G.Reachable i j → G.Reachable i k → M (σ j) (σ k) ≤ M j k) {k : C}
    (hk : G.Reachable (σ i) k) (hk' : ∀ j, G.Reachable i j → σ j ≠ k)
    (hf : IsLowestEigenvector M E f) : f i = 0 := by
  classical
  let F : Finset C := univ.filter fun j ↦ G.Reachable i j
  have hF {j : C} : j ∈ F ↔ G.Reachable i j := by simp [F]
  let g : C → ℝ := fun c ↦ ∑ j ∈ F, if σ j = c then |f j| else 0
  have hg0 (c : C) : 0 ≤ g c := sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  have hgσ {j : C} (hj : j ∈ F) : g (σ j) = |f j| := by
    refine (sum_eq_single_of_mem j hj fun l hl hlj ↦ ite_eq_right fun h ↦ hlj ?_).trans
      (ite_eq_left rfl)
    exact hinj l j (hF.1 hl) (hF.1 hj) h
  -- sums with the new vector
  have hsum (φ : C → ℝ) : ∑ c, g c * φ c = ∑ j ∈ F, |f j| * φ (σ j) := by
    simp only [g, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_eq_single (σ j)] <;> simp +contextual [eq_comm]
  have hnorm : g ⬝ᵥ g = ∑ j ∈ F, f j ^ 2 := by
    rw [dotProduct, hsum]
    exact sum_congr rfl fun j hj ↦ by rw [hgσ hj, ← sq, sq_abs]
  have henergy : g ⬝ᵥ (M *ᵥ g) ≤ E * (g ⬝ᵥ g) := by
    rw [hnorm, mul_sum, dotProduct, hsum]
    refine sum_le_sum fun j hj ↦ ?_
    have h1 : (M *ᵥ g) (σ j) = ∑ l ∈ F, |f l| * M (σ j) (σ l) := by
      rw [mulVec, dotProduct, ← hsum fun c ↦ M (σ j) c]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : E * f j ^ 2 = ∑ l ∈ F, f j * (M j l * f l) := by
      have h3 : ∑ l, M j l * f l = E * f j := congrFun hf.1 j
      rw [← mul_sum, sum_subset (subset_univ F), h3]
      · ring
      · intro l _ hl
        have h4 : ¬ G.Adj j l := fun h ↦ hl (hF.2 ((hF.1 hj).trans h.reachable))
        have hjl : j ≠ l := fun h ↦ hl (h ▸ hj)
        rw [hG j l hjl, not_lt] at h4
        rw [le_antisymm (h0 j l hjl) h4, zero_mul]
    rw [h1, h2, mul_sum]
    refine sum_le_sum fun l hl ↦ ?_
    have h5 := hσ j l (hF.1 hj) (hF.1 hl)
    have h6 : 0 ≤ |f j| * |f l| := by positivity
    calc |f j| * (|f l| * M (σ j) (σ l)) = |f j| * |f l| * M (σ j) (σ l) := by ring
      _ ≤ |f j| * |f l| * M j l := by gcongr
      _ ≤ f j * (M j l * f l) := by
        by_cases hjl : j = l
        · subst hjl
          rw [abs_mul_abs_self]
          exact le_of_eq (by ring)
        · have h7 : f j * f l ≤ |f j| * |f l| := by rw [← abs_mul]; exact le_abs_self _
          nlinarith [h0 j l hjl]
  have hgE := hf.mulVec_eq hM henergy
  have hgk : g k = 0 := sum_eq_zero fun j hj ↦ ite_eq_right (hk' j (hF.1 hj))
  have h8 := eq_zero_of_reachable h0 (fun a b h ↦ (hG a b h.ne).1 h) hg0 hgE hk.symm hgk
  rw [hgσ (hF.2 (.refl _))] at h8
  exact abs_eq_zero.1 h8

end ManyBody
