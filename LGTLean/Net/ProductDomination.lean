/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PathBound
import LGTLean.Net.ShellComparison

/-!
# Domination of random clusters by a product law

The elements of the random clusters of `LGTLean/Net/SpinClusters.lean` are divided into a set `K`
and the others; in a gauge theory with a field `K` are the links and the others are the plaquettes.
Let `F` be a function that increases in the open elements of `K` and decreases in the other open
elements.

* `LGT.SpinClusters.mean_le_product` — **the mean of `F` is at most its mean when the elements of
  `K` are open independently, and the others have, independently of `K`, the law of the random
  clusters with all elements of `K` closed.** For the others smaller probabilities `q ≤ p` are
  allowed too, in particular `q = 0` outside a box. This is a joint form of (B1) and (B2) in
  `LGTLean/Net/SpinClusters.lean`. It holds for `p` with the values `0` and `1`, so for all
  conditional laws given the elements outside a box.
* `LGT.SpinClusters.sum_bernoulli_mul_inter` — a mean over independent elements of a function of the
  elements of a set `A`, as a sum over the subsets of `A` with the weight
  `LGT.Clusters.oddsWeight`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {p q : E → ℝ}

/-- The random clusters are dominated by independent elements. -/
theorem mean_le_sum_bernoulli (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F : Finset E → ℝ}
    (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) : mean S p F ≤ ∑ O, bernoulli p O * F O :=
  FactorClusters.mean_le_sum_bernoulli (f := rankFactor S) hp hp1 hF0 hF

/-- **Domination by a product law.** See the module docstring. -/
theorem mean_le_product (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    (hq : ∀ e, 0 ≤ q e) (hqK : ∀ e ∈ K, q e = 0) (hqp : ∀ e, q e ≤ p e)
    {F : Finset E → Finset E → ℝ} (hF0 : ∀ A B, 0 ≤ F A B)
    (hF₁ : ∀ B, Monotone fun A ↦ F A B) (hF₂ : ∀ A, Antitone (F A)) :
    mean S p (fun O ↦ F (O ∩ K) (O \ K)) ≤
      ∑ A, bernoulli p A * mean S q fun B ↦ F (A ∩ K) (B \ K) :=
  FactorClusters.mean_le_product (f := rankFactor S) hp hp1 K hq hqK hqp hF0 hF₁ hF₂

omit [Fintype V] [DecidableEq V] in
/-- **Independent elements in a set.** -/
theorem sum_bernoulli_mul_inter (A : Finset E) (hpA : ∀ e ∈ A, p e < 1) (f : Finset E → ℝ) :
    (∑ O, bernoulli p O * f (O ∩ A)) *
        ∑ X ∈ A.powerset, Clusters.oddsWeight (fun e ↦ p e / (1 - p e)) X =
      ∑ X ∈ A.powerset, Clusters.oddsWeight (fun e ↦ p e / (1 - p e)) X * f X := by
  set a : E → ℝ := fun e ↦ p e / (1 - p e) with ha
  set c : ℝ := ∏ e ∈ A, (1 - p e) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun e he ↦ by linarith [hpA e he]
  -- the part in `A`
  have hin : ∀ X ⊆ A, ∏ e ∈ A, (if e ∈ X then p e else 1 - p e) = c * Clusters.oddsWeight a X :=
    fun X hX ↦ by
      rw [prod_ite, hc, Clusters.oddsWeight, ← prod_sdiff hX,
        (by ext e; simp only [mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hX h, h⟩⟩ :
          A.filter (· ∈ X) = X), (by ext e; simp : A.filter (· ∉ X) = A \ X), mul_assoc,
        ← prod_mul_distrib, mul_comm]
      congr 1
      refine prod_congr rfl fun e he ↦ ?_
      have : 1 - p e ≠ 0 := by linarith [hpA e (hX he)]
      simp only [ha]
      field_simp
  have h1 : ∀ f : Finset E → ℝ, ∑ O, bernoulli p O * f (O ∩ A) =
      c * ∑ X ∈ A.powerset, Clusters.oddsWeight a X * f X := fun f ↦ by
    have h2 : ∑ O, bernoulli p O * f (O ∩ A) = ∑ X ∈ A.powerset, ∑ Y ∈ Aᶜ.powerset,
        (∏ e ∈ A, if e ∈ X then p e else 1 - p e) *
          (∏ e ∈ Aᶜ, if e ∈ Y then p e else 1 - p e) * f X := by
      rw [← sum_product']
      refine sum_bij' (fun O _ ↦ (O ∩ A, O \ A)) (fun x _ ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
      · intro O _
        refine mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 fun e he ↦ ?_⟩
        exact mem_compl.2 (Finset.mem_sdiff.1 he).2
      · exact fun _ _ ↦ mem_univ _
      · intro O _
        ext e
        simp only [mem_union, mem_inter, Finset.mem_sdiff]
        tauto
      · rintro ⟨X, Y⟩ h
        obtain ⟨h3, h4⟩ := mem_product.1 h
        have h3' := mem_powerset.1 h3
        have h4' := mem_powerset.1 h4
        refine Prod.ext ?_ ?_
        · ext e
          simp only [mem_union, mem_inter]
          exact ⟨fun h5 ↦ h5.1.resolve_right fun h6 ↦ mem_compl.1 (h4' h6) h5.2,
            fun h5 ↦ ⟨.inl h5, h3' h5⟩⟩
        · ext e
          simp only [mem_union, Finset.mem_sdiff]
          exact ⟨fun h5 ↦ h5.1.resolve_left fun h6 ↦ h5.2 (h3' h6),
            fun h5 ↦ ⟨.inr h5, mem_compl.1 (h4' h5)⟩⟩
      · intro O _
        rw [bernoulli, ← prod_mul_prod_compl A]
        congr 2
        · exact prod_congr rfl fun e he ↦ by simp [he]
        · exact prod_congr rfl fun e he ↦ by simp [mem_compl.1 he]
    have h3 : ∑ Y ∈ Aᶜ.powerset, ∏ e ∈ Aᶜ, (if e ∈ Y then p e else 1 - p e) = 1 := by
      have h4 := (prod_add p (fun e ↦ 1 - p e) Aᶜ).symm
      rw [prod_congr rfl fun e _ ↦ add_sub_cancel (p e) 1, prod_const_one] at h4
      refine (sum_congr rfl fun Y hY ↦ ?_).trans h4
      have hY' := mem_powerset.1 hY
      rw [prod_ite, (by ext e; simp only [mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hY' h, h⟩⟩ :
        Aᶜ.filter (· ∈ Y) = Y), (by ext e; simp : Aᶜ.filter (· ∉ Y) = Aᶜ \ Y)]
    rw [h2, mul_sum]
    refine sum_congr rfl fun X hX ↦ ?_
    rw [← sum_mul, ← mul_sum, h3, mul_one, hin X (mem_powerset.1 hX), mul_assoc]
  have h2 := h1 fun _ ↦ 1
  simp only [mul_one] at h2
  rw [sum_bernoulli] at h2
  rw [h1 f, mul_right_comm, ← h2, one_mul]

end LGT.SpinClusters

end
