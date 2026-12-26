/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexCrystal

/-!
# Functions of the numbers of fermions in nearly localized states

* `LGT.YangMills.MatterSites.commute_of_numberFunction`: the multiplication by a function of the
  numbers of the fermions on a set `S` of vertices commutes with the local operators of the sets
  that do not meet `S`.
* `LGT.YangMills.MatterSites.norm_inner_numberFunction_sub_le`: **if the matrix elements of two
  states `φ₀, φ₁` are near those of two configurations `p₀ ≠ p₁`, the function `f` has in every
  normalized combination `w` of them a mean near the common value `f(p₀) = f(p₁)`**, with twice the
  error. For a product of two functions of two vertices this is an order that does not decay with
  the distance, for every state `w`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Commute

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {Ji m₀ : ℝ} {s : V → Bool}

/-- **Functions of the numbers of fermions are local**: on the vertices in `S` they commute with
the local operators on the sets that do not meet `S`. -/
theorem commute_of_numberFunction (r : V ↪ ℕ) {S : Finset V} {f : (V → ℕ) → ℝ}
    (hf : ∀ k k' : V → ℕ, (∀ v ∈ S, k v = k' v) → f k = f k')
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ ψ x, A ψ x = (f fun v ↦ (x (.inr v)).2.card : ℂ) * ψ x) {X : Finset (E ⊕ V)}
    (hX : ¬(X ∩ S.map .inr).Nonempty)
    {B : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hB : B ∈ freeSpace b Λ o u Ji m₀ s r X) : Commute B A := by
  classical
  let _ := rankOrder r
  refine ext_ketL2_apply fun x y ↦ ?_
  have h1 : A (ketL2 y) = (f fun v ↦ (y (.inr v)).2.card : ℂ) • ketL2 y :=
    lp.ext (funext fun k ↦ by
      rw [hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hk : k = y
      · rw [hk]
      · rw [ite_eq_right hk, mul_zero, mul_zero])
  change B (A (ketL2 y)) x = A (B (ketL2 y)) x
  rw [h1, map_smul, hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : B (ketL2 y) x = 0
  · rw [h0, mul_zero, mul_zero]
  · refine congrArg (fun a : ℝ ↦ (a : ℂ) * B (ketL2 y) x) (hf _ _ fun v hv ↦ ?_)
    by_contra h2
    exact h0 (apply_eq_zero_of_mem_fermionRegion ((mem_freeSpace r).1 hB).1
      ⟨.inr v, fun h ↦ hX ⟨.inr v, Finset.mem_inter.2 ⟨h, Finset.mem_map_of_mem _ hv⟩⟩,
        fun h ↦ h2 (by rw [h])⟩)

end Commute

/-- The matrix elements of a function of the configuration between two configurations. -/
theorem inner_ketL2_mul {X : Type*} [DecidableEq X] {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {f : X → ℝ}
    (hA : ∀ ψ x, A ψ x = (f x : ℂ) * ψ x) (x y : X) :
    ⟪ketL2 x, A (ketL2 y)⟫_ℂ = if x = y then (f x : ℂ) else 0 := by
  rw [inner_ketL2, hA, ketL2_apply]
  split_ifs <;> simp

/-- **A quantity with the same value in both configurations** has nearly this value in every
combination of the two states. -/
theorem norm_inner_numberFunction_sub_le {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {φ : Fin 2 → 𝓗} (hφ : Orthonormal ℂ φ) {A : 𝓗 →L[ℂ] 𝓗} {m : ℂ}
    {δ : ℝ} (h : ∀ i j, ‖⟪φ i, A (φ j)⟫_ℂ - if i = j then m else 0‖ ≤ δ) {w : 𝓗}
    (hw : w ∈ Submodule.span ℂ (Set.range φ)) (hw1 : ‖w‖ = 1) : ‖⟪w, A w⟫_ℂ - m‖ ≤ 2 * δ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have h1 : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 = 1 := by
    have h2 := norm_sq_sum_smul_of_orthonormal hφ c
    rw [hw1, Fin.sum_univ_two] at h2
    linarith
  have h2 : ⟪∑ i, c i • φ i, A (∑ i, c i • φ i)⟫_ℂ - m =
      ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * (⟪φ i, A (φ j)⟫_ℂ - if i = j then m else 0) := by
    have h3 : (starRingEnd ℂ (c 0) * c 0 + starRingEnd ℂ (c 1) * c 1) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, h1,
        Complex.ofReal_one]
    simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, zero_ne_one, one_ne_zero, ite_true, ite_false, sub_zero]
    linear_combination m * h3
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0 0)
  have h4 : ∀ i j, ‖starRingEnd ℂ (c i) * c j *
      (⟪φ i, A (φ j)⟫_ℂ - if i = j then m else 0)‖ ≤ ‖c i‖ * ‖c j‖ * δ := fun i j ↦ by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (h i j) (by positivity)
  rw [h2]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ h4 i j)).trans ?_)
  simp only [Fin.sum_univ_two]
  nlinarith [mul_nonneg hδ (sq_nonneg (‖c 0‖ - ‖c 1‖))]

end MatterSites

end YangMills

end LGT

end
