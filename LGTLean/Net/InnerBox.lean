/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxMeans
import LGTLean.Net.DualSum
import LGTLean.Net.OuterChains

/-!
# Random clusters of a system inside of another one

A system `S'` inside of `S` (`LGT.SpinClusters.IsBox`), by maps `ι` of the spins and `j` of the
elements.

* `LGT.SpinClusters.innerPart`: the elements of the inner system in a set of elements.
* `LGT.SpinClusters.IsBox.mean_comp`: a mean if only elements of the inner system can be open.
* `LGT.SpinClusters.sum_bernoulli_innerPart`: a function of the elements of the inner system for
  independent elements.
* `LGT.SpinClusters.IsBox.outerChains_le`: the chains that the outside spans on a set `L` of
  spins of the inner system, if the elements outside of the inner system only touch spins in a set
  `B`: they are bounded by those in the inner system with all spins in `B` fixed.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Linking

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E V' E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E'] {S : E → Finset V}
  {S' : E' → Finset V'} {ι : V' ↪ V} {j : E' ↪ E}

/-- The elements of the inner system in a set of elements. -/
def innerPart (j : E' ↪ E) (O : Finset E) : Finset E' := univ.filter fun e ↦ j e ∈ O

@[simp]
theorem mem_innerPart {O : Finset E} {e : E'} : e ∈ innerPart j O ↔ j e ∈ O := by simp [innerPart]

theorem innerPart_mono {O O' : Finset E} (h : O ⊆ O') : innerPart j O ⊆ innerPart j O' :=
  fun _ he ↦ mem_innerPart.2 (h (mem_innerPart.1 he))

theorem innerPart_map (O : Finset E') : innerPart j (O.map j) = O := by
  ext e
  rw [mem_innerPart, mem_map']

theorem innerPart_refl (O : Finset E) : innerPart (.refl E) O = O := by
  ext e
  exact mem_innerPart

/-- The conditional probabilities seen from the inner system. -/
theorem outerValues_map_comp (K : Finset E') (p : E → ℝ) (η : Finset E) :
    outerValues (K.map j) p η ∘ j = outerValues K (p ∘ j) (innerPart j η) := by
  funext e
  simp only [Function.comp_apply, outerValues, mem_map', mem_innerPart]

/-! ### Chains -/

/-- A chain of the inner system, continued by zero. -/
def extendChain (ι : V' ↪ V) : (V' → ZMod 2) →ₗ[ZMod 2] V → ZMod 2 where
  toFun f v := ∑ v', if ι v' = v then f v' else 0
  map_add' f g := by
    funext v
    rw [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun v' _ ↦ by rw [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by
    funext v
    rw [Pi.smul_apply, smul_sum]
    exact sum_congr rfl fun v' _ ↦ by rw [Pi.smul_apply]; split_ifs <;> simp

theorem extendChain_apply (f : V' → ZMod 2) (v' : V') : extendChain ι f (ι v') = f v' := by
  change ∑ w, (if ι w = ι v' then f w else 0) = f v'
  simp only [ι.injective.eq_iff, sum_ite_eq', mem_univ, ite_true]

theorem extendChain_of_notMem (f : V' → ZMod 2) {v : V} (h : ∀ v', ι v' ≠ v) :
    extendChain ι f v = 0 := sum_eq_zero fun v' _ ↦ ite_eq_right (h v')

theorem extendChain_indicatorTwo (A : Finset V') :
    extendChain ι (indicatorTwo A) = indicatorTwo (A.map ι) := by
  funext v
  by_cases h : ∃ v', ι v' = v
  · obtain ⟨v', rfl⟩ := h
    simp only [extendChain_apply, indicatorTwo, mem_map']
  · push Not at h
    rw [extendChain_of_notMem _ h, indicatorTwo, ite_eq_right fun h1 ↦ ?_]
    obtain ⟨v', -, h2⟩ := mem_map.1 h1
    exact h v' h2

theorem extendChain_injective : Function.Injective (extendChain ι) := fun f g h ↦ funext fun v ↦ by
  rw [← extendChain_apply (ι := ι) f, h, extendChain_apply]

namespace IsBox

variable (hbox : IsBox S' S ι j)
include hbox

theorem map_openSpan (O : Finset E') :
    (openSpan S' O).map (extendChain ι) = openSpan S (O.map j) := by
  rw [openSpan, openSpan, Submodule.map_span, coe_map, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun e _ ↦ by rw [extendChain_indicatorTwo, hbox.map_eq]

/-- The rank does not depend on the system. -/
theorem rank_eq (O : Finset E') : rank S (O.map j) = rank S' O := by
  rw [rank, rank, ← hbox.map_openSpan]
  exact (Submodule.equivMapOfInjective _ extendChain_injective _).finrank_eq.symm

/-- **Only elements of the inner system can be open.** -/
theorem mean_comp (q : E' → ℝ) (G : Finset E' → ℝ) :
    mean (fun e ↦ S (j e)) q G = mean S' q G := by
  have h1 : ∀ O, weight (fun e ↦ S (j e)) q O = weight S' q O := fun O ↦ by
    rw [weight, weight, rank_map S j, hbox.rank_eq]
  simp only [mean, h1]

/-- **The chains that the outside spans on `L`.** All elements outside of the inner system touch
only spins of the inner system in `B`, and every spin in `B` is fixed by an element outside of `K`
in `F`. -/
theorem outerChains_le {B : Set V'} (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ v', ι v' ∈ S e → v' ∈ B)
    {F : Finset E'} (hF : ∀ v' ∈ B, ∃ e' ∈ F, S' e' = {v'}) (K : Finset E') (L : Set V')
    (η : Finset E) :
    outerChains S (K.map j) (ι '' L) η ≤
      (openSpan S' (innerPart j η \ K ∪ F) ⊓ supportedOn (ZMod 2) L).map (extendChain ι) := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  let pull : (V → ZMod 2) →ₗ[ZMod 2] V' → ZMod 2 := LinearMap.funLeft (ZMod 2) (ZMod 2) ι
  have hpull : ∀ f v', pull f v' = f (ι v') := fun _ _ ↦ rfl
  refine ⟨pull z, Submodule.mem_inf.2 ⟨?_, fun v' hv' ↦ ?_⟩, funext fun v ↦ ?_⟩
  · -- the generators
    have h1 : (openSpan S (η \ K.map j)).map pull ≤ openSpan S' (innerPart j η \ K ∪ F) := by
      rw [openSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 he)
      by_cases h : ∃ e', j e' = e
      · obtain ⟨e', rfl⟩ := h
        have h2 : pull (indicatorTwo (S (j e'))) = indicatorTwo (S' e') := funext fun v' ↦ by
          simp only [hpull, hbox.map_eq, indicatorTwo, mem_map']
        change pull (indicatorTwo (S (j e'))) ∈ _
        rw [h2]
        exact Submodule.subset_span ⟨e', Finset.mem_coe.2 (mem_union_left _ (Finset.mem_sdiff.2
          ⟨mem_innerPart.2 he1, fun h3 ↦ he2 (mem_map_of_mem j h3)⟩)), rfl⟩
      · push Not at h
        change pull (indicatorTwo (S e)) ∈ _
        have h2 : pull (indicatorTwo (S e)) =
            ∑ v', pull (indicatorTwo (S e)) v' • (Pi.single v' 1 : V' → ZMod 2) := by
          funext w
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        rw [h2]
        refine Submodule.sum_mem _ fun v' _ ↦ ?_
        by_cases h3 : ι v' ∈ S e
        · obtain ⟨e', he', h4⟩ := hF v' (hout e h v' h3)
          refine Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨e', Finset.mem_coe.2 (mem_union_right _ he'), ?_⟩)
          change indicatorTwo (S' e') = _
          rw [h4, indicatorTwo_singleton]
        · rw [hpull, indicatorTwo, ite_eq_right h3, zero_smul]
          exact Submodule.zero_mem _
    exact h1 ⟨z, hz1, rfl⟩
  · exact hz2 _ fun ⟨w, hw, h⟩ ↦ hv' (ι.injective h ▸ hw)
  · by_cases h : ∃ v', ι v' = v
    · obtain ⟨v', rfl⟩ := h
      rw [extendChain_apply]
      rfl
    · push Not at h
      rw [extendChain_of_notMem _ h]
      exact (hz2 v fun ⟨w, _, h1⟩ ↦ h w h1).symm

/-- Chains spanned in the inner system are spanned in the outer one. -/
theorem le_outerChains (K : Finset E') (L : Set V') (η : Finset E) :
    (openSpan S' (innerPart j η \ K) ⊓ supportedOn (ZMod 2) L).map (extendChain ι) ≤
      outerChains S (K.map j) (ι '' L) η := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  refine Submodule.mem_inf.2 ⟨openSpan_mono S (O := (innerPart j η \ K).map j) (fun e he ↦ ?_)
    (hbox.map_openSpan _ ▸ ⟨z, hz1, rfl⟩), fun v hv ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := mem_map.1 he
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he'
    exact Finset.mem_sdiff.2 ⟨mem_innerPart.1 h1, fun h3 ↦ h2 ((mem_map' j).1 h3)⟩
  · by_cases h : ∃ v', ι v' = v
    · obtain ⟨v', rfl⟩ := h
      rw [extendChain_apply]
      exact hz2 v' fun h1 ↦ hv ⟨v', h1, rfl⟩
    · push Not at h
      exact extendChain_of_notMem _ h

end IsBox

/-- **Independent elements**, a function of those of the inner system. -/
theorem sum_bernoulli_innerPart (j : E' ↪ E) (p : E → ℝ) (f : Finset E' → ℝ) :
    ∑ A, bernoulli p A * f (innerPart j A) = ∑ A', bernoulli (p ∘ j) A' * f A' := by
  classical
  rw [← sum_fiberwise univ (innerPart j)]
  refine sum_congr rfl fun A' _ ↦ ?_
  -- the other elements, with the given values in the inner system
  set q : E → ℝ := fun e ↦ if e ∈ univ.map j then (if e ∈ A'.map j then 1 else 0) else p e with hq
  have h1 : ∀ A, innerPart j A = A' → bernoulli p A = bernoulli (p ∘ j) A' * bernoulli q A :=
    fun A hA ↦ by
      have hmem : ∀ e', j e' ∈ A ↔ e' ∈ A' := fun e' ↦ by rw [← hA, mem_innerPart]
      have h2 : ∏ e', (if j e' ∈ A then q (j e') else 1 - q (j e')) = 1 :=
        prod_eq_one fun e' _ ↦ by
          simp only [hq, mem_map', mem_univ, ite_true, hmem]
          split_ifs <;> norm_num
      rw [bernoulli, bernoulli, bernoulli, prod_eq_mul_prod_compl j, prod_eq_mul_prod_compl j
        (fun e ↦ if e ∈ A then q e else 1 - q e), h2, one_mul]
      congr 1
      · exact prod_congr rfl fun e' _ ↦ by simp only [hmem, Function.comp_apply]
      · exact prod_congr rfl fun e he ↦ by simp only [hq, mem_compl.1 he, ite_false]
  have h2 : ∀ A, innerPart j A ≠ A' → bernoulli q A = 0 := fun A hA ↦ by
    obtain ⟨e', he'⟩ : ∃ e', ¬(j e' ∈ A ↔ e' ∈ A') := by
      by_contra! h3
      exact hA (Finset.ext fun e' ↦ mem_innerPart.trans (h3 e'))
    refine prod_eq_zero (mem_univ (j e')) ?_
    simp only [hq, mem_map', mem_univ, ite_true]
    by_cases h3 : e' ∈ A' <;> by_cases h4 : j e' ∈ A <;> simp_all
  calc ∑ A with innerPart j A = A', bernoulli p A * f (innerPart j A)
      = ∑ A with innerPart j A = A', bernoulli (p ∘ j) A' * f A' * bernoulli q A :=
        sum_congr rfl fun A hA ↦ by
          have h3 := (mem_filter.1 hA).2
          rw [h1 A h3, h3]
          ring
    _ = bernoulli (p ∘ j) A' * f A' * ∑ A, bernoulli q A := by
        rw [← mul_sum, sum_filter_of_ne fun A _ hA ↦ by_contra fun h3 ↦ hA (h2 A h3)]
    _ = _ := by rw [sum_bernoulli, mul_one]

end LGT.SpinClusters

end
