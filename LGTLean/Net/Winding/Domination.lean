/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.FieldReflection

/-!
# Gaussian domination for the ground state energy

Let `score ψ f` be the expectation in a real wave function `ψ` of minus the Hamiltonian of a spin
system on a finite graph, `b ∑_v k_v - (a/2) ∑_e (s_{src e} - s_{dst e} - f_e)²`, with a real
field `f` on the links (`LGT.Winding.score`). Suppose that for every link there is a reflection of
the graph that exchanges the ends of this link. For `a ≥ 0`, every real `b`, every `ψ` and every
`f` there is a wave function `φ` of the same norm with

`score ψ f ≤ score φ 0`.

In other words, the ground state energy is smallest for the field zero. No condition on `f` is
imposed, in particular none on its divergence.

Consider the finitely many fields with values in the set consisting of `0` and `±f_e`. Among the
pairs of a wave function of the given norm and such a field, choose one with maximal score and,
among these, with minimal `∑_e f_e²`. If the field were not zero, a reflection at a link on which
it is nonzero would contradict this choice (`LGT.Winding.reflect_score`).

## Main results

* `LGT.Winding.score_le_zero_field`: Gaussian domination.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype S]
  {src dst : E → V}

private theorem score_max (s : S → ℝ) (k : S → S) (a b : ℝ)
    (ψ : (V → S) → ℝ) (f : E → ℝ) :
    ∃ (φ : (V → S) → ℝ), (∑ x, φ x ^ 2 = ∑ x, ψ x ^ 2) ∧
      ∀ χ, (∑ x, χ x ^ 2 = ∑ x, ψ x ^ 2) →
        score src dst s k a b χ f ≤ score src dst s k a b φ f := by
  let X := EuclideanSpace ℝ (V → S)
  let z : ((V → S) → ℝ) → X := WithLp.toLp 2
  let F : X → ℝ := fun w ↦ score src dst s k a b w.ofLp f
  have hc : Continuous F := by
    unfold F score bondCost flipScore X
    fun_prop
  have hz (χ : (V → S) → ℝ) : z χ ∈ Metric.sphere (0 : X) ‖z ψ‖ ↔
      (∑ x, χ x ^ 2 = ∑ x, ψ x ^ 2) := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [z, Real.norm_eq_abs, sq_abs]
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : X) ‖z ψ‖).exists_isMaxOn
    ⟨z ψ, (hz _).mpr rfl⟩ hc.continuousOn
  exact ⟨w.ofLp, (hz _).mp hw, fun χ hχ ↦ hmax ((hz χ).mpr hχ)⟩

/-- **Gaussian domination.** Suppose that every link of the graph joins the two halves of some
link reflection. For `a ≥ 0`, every real `b`, every real wave function `ψ` and every field `f`
there is a wave function `φ` with the norm of `ψ` and `score ψ f ≤ score φ 0`. -/
theorem score_le_zero_field
    (href : ∀ e, ∃ (R : Equiv.Perm V) (ρ : Equiv.Perm E) (H : V → Prop),
      IsLinkReflection src dst R ρ H ∧ ¬ (H (src e) ↔ H (dst e)))
    (s : S → ℝ) (k : S → S) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (ψ : (V → S) → ℝ) (f : E → ℝ) :
    ∃ φ, (∑ x, φ x ^ 2 = ∑ x, ψ x ^ 2) ∧
      score src dst s k a b ψ f ≤ score src dst s k a b φ 0 := by
  classical
  let B : Finset ℝ := insert 0 ((univ.image f) ∪ (univ.image fun i ↦ -f i))
  have hz : (0 : ℝ) ∈ B := mem_insert_self _ _
  have hn {t : ℝ} (ht : t ∈ B) : -t ∈ B := by
    simp only [B, mem_insert, mem_union, mem_image, mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact .inl neg_zero
    · exact .inr (.inr ⟨i, rfl⟩)
    exact .inr (.inl ⟨i, (neg_neg _).symm⟩)
  let A := Fintype.piFinset (fun _ : E ↦ B)
  have hf : f ∈ A := Fintype.mem_piFinset.mpr fun i ↦ mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem f (mem_univ i)))
  choose φ hnorm hmax using score_max (src := src) (dst := dst) s k a b ψ
  let U (g : E → ℝ) := score src dst s k a b (φ g) g
  obtain ⟨g, hg, hu⟩ := exists_max_image A U ⟨f, hf⟩
  let D := A.filter (fun j ↦ U g ≤ U j)
  have hd : g ∈ D := mem_filter.mpr ⟨hg, le_rfl⟩
  obtain ⟨j, hj, hminimal⟩ := exists_min_image D (fun j ↦ ∑ e, j e ^ 2) ⟨g, hd⟩
  obtain ⟨hj', huj⟩ := mem_filter.mp hj
  have hj₀ : j = 0 := by
    by_contra hj₀
    obtain ⟨e, he⟩ := Function.ne_iff.mp hj₀
    obtain ⟨R, ρ, H, hR, hcut⟩ := href e
    obtain ⟨χ, l, hχ, hl, hor⟩ := reflect_score hR s k ha b (φ j) j ⟨e, hcut, he⟩
    have hl' : l ∈ A := by
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      rcases hl i with h | ⟨u, h | h⟩
      · rw [h]; exact hz
      · rw [h]; exact Fintype.mem_piFinset.mp hj' u
      rw [h]
      exact hn (Fintype.mem_piFinset.mp hj' u)
    have h₁ : score src dst s k a b χ l ≤ U l := hmax _ _ (hχ.trans (hnorm _))
    rcases hor with h | ⟨h, h'⟩
    · exact h.not_ge (h₁.trans ((hu l hl').trans huj))
    exact h'.not_ge (hminimal _ (mem_filter.mpr ⟨hl', huj.trans (h.trans h₁)⟩))
  refine ⟨φ j, hnorm j, ?_⟩
  have hstart : score src dst s k a b ψ f ≤ U j :=
    (hmax _ _ rfl).trans ((hu _ hf).trans huj)
  change _ ≤ score src dst s k a b (φ j) j at hstart
  simpa only [hj₀] using hstart

end LGT.Winding
