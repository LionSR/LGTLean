/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterLinking
import LGTLean.Net.SpinClusters

/-!
# The weights of the random clusters factorize

The random cluster representation of `LGTLean/Net/SpinClusters.lean` for the sets of links of the
plaquettes and for the single links, with the linking theorem of `LGTLean/Net/ClusterLinking.lean`.

* `LGT.Linking.rank_eq`: the rank of the open sets is that of the open plaquettes and links.
* `LGT.Linking.weight_mul_eq`: **the weight is a product** of a factor for each of two parts, if the
  parts have no common vertex and are not linked. The factor of a part depends only on the
  probabilities and on the open elements in this part.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace Linking

local notation "𝔽" => ZMod 2

variable {K Q W V : Type*} [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q] [Fintype W]
  {S : Q ⊕ K → Finset K} {d : (Q → 𝔽) →ₗ[𝔽] (K → 𝔽)}
  (hS : ∀ l, S (.inr l) = {l}) (hd : ∀ p, d (Pi.single p 1) = indicatorTwo (S (.inl p)))

/-- The open elements, if the plaquettes in `ω` are closed and the links in `E` are open. -/
def openCells (ω : Finset Q) (E : Finset K) : Finset (Q ⊕ K) := ωᶜ.disjSum E

omit [Fintype K] [DecidableEq K] in
theorem inl_mem_openCells {ω : Finset Q} {E : Finset K} {p : Q} :
    .inl p ∈ openCells ω E ↔ p ∉ ω := by rw [openCells, inl_mem_disjSum, mem_compl]

omit [Fintype K] [DecidableEq K] in
theorem inr_mem_openCells {ω : Finset Q} {E : Finset K} {l : K} :
    .inr l ∈ openCells ω E ↔ l ∈ E := inr_mem_disjSum

theorem supportedOn_eq_span {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
    (A : Set ι) : supportedOn k A = Submodule.span k ((fun i ↦ Pi.single i 1) '' A) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ A
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, ?_⟩)
      funext j
      simp [Pi.single_apply]
    · rw [hf i hi, zero_smul]
      exact zero_mem _
  · rintro _ ⟨i, hi, rfl⟩ j hj
    exact Pi.single_eq_of_ne (fun g ↦ hj (by rwa [g])) _

include hS hd

/-- The span of the open sets. -/
theorem openSpan_eq (ω : Finset Q) (E : Finset K) :
    SpinClusters.openSpan S (openCells ω E) = openSpan d (ω : Set Q)ᶜ (E : Set K) := by
  rw [openSpan, supportedOn_eq_span, supportedOn_eq_span, Submodule.map_span,
    ← Submodule.span_union, SpinClusters.openSpan]
  congr 1
  ext f
  have h1 : ∀ l : K, indicatorTwo ({l} : Finset K) = Pi.single l 1 := fun l ↦ funext fun j ↦ by
    rw [indicatorTwo, Pi.single_apply]
    simp only [mem_singleton]
  constructor
  · rintro ⟨p | l, he, rfl⟩
    · exact .inl ⟨_, ⟨p, fun h ↦ inl_mem_openCells.1 he h, rfl⟩, hd p⟩
    · exact .inr ⟨l, inr_mem_openCells.1 he, by dsimp only; rw [hS, h1]⟩
  · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨.inl p, inl_mem_openCells.2 fun h ↦ hp h, (hd p).symm⟩
    · exact ⟨.inr l, inr_mem_openCells.2 hl, by dsimp only; rw [hS, h1]⟩

/-- The rank of the open sets. -/
theorem rank_eq (ω : Finset Q) (E : Finset K) : SpinClusters.rank S (openCells ω E) =
    Module.finrank 𝔽 (openSpan d (ω : Set Q)ᶜ (E : Set K)) := by
  rw [SpinClusters.rank, openSpan_eq hS hd]

omit hS hd in
/-- The factor of the elements in `R`. -/
def partWeight (S : Q ⊕ K → Finset K) (p : Q ⊕ K → ℝ) (R O : Finset (Q ⊕ K)) : ℝ :=
  (∏ e ∈ R, if e ∈ O then p e else 1 - p e) * (1 / 2) ^ SpinClusters.rank S O

variable {a b : Q → W} {s t : K → V} (hker : LinearMap.ker d = LinearMap.range (diff (k := 𝔽) a b))
  (hrange : LinearMap.range d = cycles 𝔽 s t (Set.univ : Set K))
include hker hrange

/-- **The factorization.** Let `R` and its complement be two parts of the elements, `ω₁`, `E₁` the
closed plaquettes and the open links in `R`, and `ω₂`, `E₂` those outside. If they have no common
vertex and are not linked, the weight is the product of a function of `ω₁`, `E₁` and the
probabilities in `R`, and one of `ω₂`, `E₂` and the probabilities outside of `R`. -/
theorem weight_mul_eq (p : Q ⊕ K → ℝ) (R : Finset (Q ⊕ K)) {ω₁ ω₂ : Finset Q} {E₁ E₂ : Finset K}
    (h₁ : ∀ x ∈ ω₁, .inl x ∈ R) (h₂ : ∀ x ∈ ω₂, .inl x ∉ R) (g₁ : ∀ x ∈ E₁, .inr x ∈ R)
    (g₂ : ∀ x ∈ E₂, .inr x ∉ R) (hω : Disjoint (ends a b (ω₁ : Set Q)) (ends a b ω₂))
    (hE : Disjoint (ends s t (E₁ : Set K)) (ends s t E₂))
    (h₁₂ : cycles 𝔽 s t (E₁ : Set K) ≤ unlinked d a b ω₂)
    (h₂₁ : cycles 𝔽 s t (E₂ : Set K) ≤ unlinked d a b ω₁) :
    SpinClusters.weight S p (openCells (ω₁ ∪ ω₂) (E₁ ∪ E₂)) *
        (1 / 2) ^ SpinClusters.rank S (openCells ∅ ∅) =
      partWeight S p R (openCells ω₁ E₁) * partWeight S p Rᶜ (openCells ω₂ E₂) := by
  have hr := finrank_openSpan_union hker hrange hω hE h₁₂ h₂₁
  have hr₀ : SpinClusters.rank S (openCells ∅ ∅) =
      Module.finrank 𝔽 (openSpan d Set.univ (∅ : Set K)) := by
    rw [rank_eq hS hd, coe_empty, Set.compl_empty, coe_empty]
  rw [← hr₀, ← rank_eq hS hd, ← rank_eq hS hd, ← rank_eq hS hd] at hr
  have hb : SpinClusters.bernoulli p (openCells (ω₁ ∪ ω₂) (E₁ ∪ E₂)) =
      (∏ e ∈ R, if e ∈ openCells ω₁ E₁ then p e else 1 - p e) *
        ∏ e ∈ Rᶜ, if e ∈ openCells ω₂ E₂ then p e else 1 - p e := by
    rw [SpinClusters.bernoulli, ← prod_mul_prod_compl R]
    refine congrArg₂ _ (prod_congr rfl fun e he ↦ if_congr ?_ rfl rfl)
      (prod_congr rfl fun e he ↦ if_congr ?_ rfl rfl)
    · rcases e with x | x
      · rw [inl_mem_openCells, inl_mem_openCells, mem_union, not_or]
        exact and_iff_left fun h ↦ h₂ x h he
      · rw [inr_mem_openCells, inr_mem_openCells, mem_union]
        exact or_iff_left fun h ↦ g₂ x h he
    · rw [mem_compl] at he
      rcases e with x | x
      · rw [inl_mem_openCells, inl_mem_openCells, mem_union, not_or]
        exact and_iff_right fun h ↦ he (h₁ x h)
      · rw [inr_mem_openCells, inr_mem_openCells, mem_union]
        exact or_iff_right fun h ↦ he (g₁ x h)
  rw [SpinClusters.weight, hb, partWeight, partWeight, mul_assoc, ← pow_add, hr, pow_add]
  ring

omit hS hd hker hrange [Fintype W] [Fintype Q] in
/-- The factor of a part depends only on the probabilities in this part. -/
theorem partWeight_congr {p p' : Q ⊕ K → ℝ} {R : Finset (Q ⊕ K)} (h : ∀ e ∈ R, p e = p' e)
    (O : Finset (Q ⊕ K)) : partWeight S p R O = partWeight S p' R O := by
  rw [partWeight, partWeight]
  exact congrArg (· * _) (prod_congr rfl fun e he ↦ by rw [h e he])

/-- **A link outside of `R` is in the span** if and only if it is in the span of the open elements
outside of `R`. -/
theorem indicatorTwo_mem_openSpan_iff {ω₁ ω₂ : Finset Q} {E₁ E₂ : Finset K} {e : K} (he : e ∉ E₂)
    (hω : Disjoint (ends a b (ω₁ : Set Q)) (ends a b ω₂))
    (hE : Disjoint (ends s t (E₁ : Set K)) (ends s t (insert e (E₂ : Set K))))
    (h₁₂ : cycles 𝔽 s t (E₁ : Set K) ≤ unlinked d a b ω₂)
    (h₂₁ : cycles 𝔽 s t (insert e (E₂ : Set K)) ≤ unlinked d a b ω₁) :
    indicatorTwo {e} ∈ SpinClusters.openSpan S (openCells (ω₁ ∪ ω₂) (E₁ ∪ E₂)) ↔
      indicatorTwo {e} ∈ SpinClusters.openSpan S (openCells ω₂ E₂) := by
  have h1 : indicatorTwo ({e} : Finset K) = Pi.single e 1 := funext fun j ↦ by
    rw [indicatorTwo, Pi.single_apply]
    simp only [mem_singleton]
  rw [openSpan_eq hS hd, openSpan_eq hS hd, h1, coe_union, coe_union]
  exact single_mem_openSpan_union_iff hker hrange (fun h ↦ he (mem_coe.1 h)) hω hE h₁₂ h₂₁

end Linking

end LGT
