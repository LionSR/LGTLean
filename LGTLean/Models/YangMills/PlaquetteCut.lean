/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FillingCoupling
import LGTLean.Models.YangMills.PlaquetteProducts
import LGTLean.Reduction.CutProducts

/-!
# A plaquette in the trace norm across a cut of the links

Let `β tr W + β̄ tr W†` be the magnetic energy of a plaquette with four different links, for a
representation of dimension `N` of a compact group, between finitely many states of the links. Let
`A` be a set of links. In the norm `Σ_I ‖P_I f‖_1` of the functions of the configurations, with the
trace norm across the cut along `A` and `P_I f` the part with the set `I` of excited links, this
operator has norm at most `8 N² |β|`
(`LGT.YangMills.IsLinkBasis.excNorm_cut_cutoffInteraction_le`). **The number of states of a link
does not enter.**

*Proof.* The trace of the product of the four link matrices is the sum over four indices of products
of matrix elements, one for each link. The matrix elements `C_{ij}` of a link satisfy
`Σ_i ‖C_{ij} f‖² = ‖f‖²`. So by the bound for four such matrices at four sites
(`LGT.ProductVacuum.IsCycleFamily.excNorm_cut_le`) a plaquette with links on both sides has the
constant `N²`, times `2^{4/2} = 4` for the blocks. A plaquette on one side has operator norm at most
`2 N |β|`.

The count of the products alone gives `N⁴` in place of `N²`.
-/

open Matrix ManyBody MeasureTheory
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-! ### The plaquette -/

section Plaquette

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {E : Type*} [Fintype E] [DecidableEq E]

theorem IsLinkBasis.linkOperator_mem (t : E × Bool) (i j : n) :
    hb.linkOperator t i j ∈ (configNet E κ).region {t.1} :=
  siteOperator_mem (hb.isIsometricMatrix t.2) t.1 i j

/-- The link variables of four steps along different links are four matrices at different sites,
with columns that are isometries. -/
theorem IsLinkBasis.isCycleFamily (t : Fin 4 → E × Bool)
    (ht : Function.Injective fun a ↦ (t a).1) :
    IsCycleFamily (fun a ↦ (t a).1) fun a ↦ hb.linkOperator (t a) where
  injective := ht
  mem a := hb.linkOperator_mem (t a)
  column a := ⟨zero_le_one, fun j f ↦ by
    have h2 := hb.sum_norm_sq_lineOperator [t a] j f
    rw [lineOperator, List.map_singleton, List.prod_singleton] at h2
    rw [h2, one_mul]⟩

/-- **A Wilson loop of four different links that lie on both sides of the cut**, between finitely
many states, in the trace norm of the blocks: the bound is `4 N²`. -/
theorem IsLinkBasis.excNorm_cut_loop_le (t : Fin 4 → E × Bool)
    (ht : Function.Injective fun a ↦ (t a).1) {A : Finset E} (h₁ : ∃ a, (t a).1 ∈ A)
    (h₂ : ∃ a, (t a).1 ∉ A) [DecidableEq κ] (s : Finset κ) (ho : o ∈ s)
    (f : Config (fun _ : E ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
        (compressMatrix (linkStates E s) (hb.loopOperator [t 0, t 1, t 2, t 3]) *ᵥ f) ≤
      √2 ^ 4 * (Fintype.card n : ℝ) ^ 2 *
        excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f := by
  have h1 : hb.loopOperator [t 0, t 1, t 2, t 3] = ∑ i, ∑ j, ∑ k, ∑ l,
      hb.linkOperator (t 0) i j * hb.linkOperator (t 1) j k * hb.linkOperator (t 2) k l *
        hb.linkOperator (t 3) l i := by
    simp only [loopOperator, lineOperator, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum,
      mul_assoc]
  rw [h1]
  exact (hb.isCycleFamily t ht).excNorm_cut_le h₁ h₂ ho f

variable {V P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}

/-- A list of four steps along different links as a function. -/
private theorem exists_steps {l : List (E × Bool)} (hl : (l.map Prod.fst).Nodup)
    (h4 : (l.map Prod.fst).toFinset.card = 4) : ∃ t : Fin 4 → E × Bool,
      l = [t 0, t 1, t 2, t 3] ∧ Function.Injective fun a ↦ (t a).1 := by
  rw [List.toFinset_card_of_nodup hl, List.length_map] at h4
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.1 h4
  refine ⟨![a, b, c, d], rfl, ?_⟩
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hl
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

include hb in
/-- **The magnetic energy of a plaquette with four different links in the trace norm across a cut**,
between finitely many states of the links: the bound is `4 · 2 N² B` for `|β_p| ≤ B`, whatever the
cut and the number of the states. -/
theorem IsLinkBasis.excNorm_cut_cutoffInteraction_le [Finite V] [DecidableEq κ] [Nonempty n]
    {p : P} (hp : (plaq p).2.linkList.Nodup) (h4 : (plaq p).2.links.card = 4) {B : ℝ}
    (hβ : ‖β p‖ ≤ B) (s : Finset κ) (ho : o ∈ s) (A : Finset E)
    (f : Config (fun _ : E ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
        ((cutoffInteraction Λ b s plaq β).term p *ᵥ f) ≤
      √2 ^ 4 * (2 * (Fintype.card n : ℝ) ^ 2 * B) *
        excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hβ
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  by_cases hs : (plaq p).2.links ⊆ A ∨ (plaq p).2.links ⊆ Aᶜ
  · refine excNorm_cut_mulVec_le_of_subset ((cutoffInteraction Λ b s plaq β).mem p) hs h4.le
      ((norm_cutoffInteraction_le Λ s μ hD hU hb.haarInner_eq plaq β p).trans ?_) f
    calc 2 * ‖β p‖ * Fintype.card n ≤ 2 * B * (Fintype.card n : ℝ) ^ 2 := by
          gcongr
          exact le_self_pow₀ hN1 two_ne_zero
      _ = 2 * (Fintype.card n : ℝ) ^ 2 * B := by ring
  have hmem : ∀ e, e ∈ (plaq p).2.links ↔ e ∈ (plaq p).2.steps.map Prod.fst := fun e ↦
    Lattice.Path.mem_links_iff _
  have hlinks : ((plaq p).2.steps.map Prod.fst).toFinset = (plaq p).2.links := by
    ext e
    rw [List.mem_toFinset, hmem]
  push Not at hs
  obtain ⟨e₁, he₁, he₁A⟩ := Finset.not_subset.1 hs.2
  obtain ⟨e₂, he₂, he₂A⟩ := Finset.not_subset.1 hs.1
  have he₁A' : e₁ ∈ A := by simpa using he₁A
  -- a list of four steps along the links of the plaquette
  have key : ∀ l : List (E × Bool), (l.map Prod.fst).Nodup →
      (l.map Prod.fst).toFinset = (plaq p).2.links →
      excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
          (compressMatrix (linkStates E s) (hb.loopOperator l) *ᵥ f) ≤
        √2 ^ 4 * (Fintype.card n : ℝ) ^ 2 *
          excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f := by
    intro l hl hl'
    obtain ⟨t, rfl, ht⟩ := exists_steps hl (by rw [hl', h4])
    have h5 : ∀ e ∈ (plaq p).2.links, ∃ a, (t a).1 = e := fun e he ↦ by
      rw [← hl', List.mem_toFinset] at he
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
    obtain ⟨a₁, ha₁⟩ := h5 e₁ he₁
    obtain ⟨a₂, ha₂⟩ := h5 e₂ he₂
    exact hb.excNorm_cut_loop_le t ht ⟨a₁, ha₁ ▸ he₁A'⟩ ⟨a₂, ha₂ ▸ he₂A⟩ s ho f
  have hrev : (reverseSteps (plaq p).2.steps).map Prod.fst =
      ((plaq p).2.steps.map Prod.fst).reverse := by
    rw [reverseSteps, List.map_reverse, List.map_map]
    rfl
  have h1 := key _ hp hlinks
  have h2 := key (reverseSteps (plaq p).2.steps) (by rw [hrev]; exact List.nodup_reverse.2 hp)
    (by rw [hrev, List.toFinset_reverse, hlinks])
  set K := excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f
  have hK : 0 ≤ K := excNorm_nonneg _ _ _
  have h3 : (cutoffInteraction Λ b s plaq β).term p *ᵥ f =
      β p • (compressMatrix (linkStates E s) (hb.loopOperator (plaq p).2.steps) *ᵥ f) +
        star (β p) • (compressMatrix (linkStates E s)
          (hb.loopOperator (reverseSteps (plaq p).2.steps)) *ᵥ f) := by
    rw [hb.cutoffInteraction_term, IsLinkBasis.magneticOperator, compressMatrix_add_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [h3]
  refine (excNorm_add_le _ _ _ _).trans ?_
  rw [excNorm_smul, excNorm_smul, norm_star]
  have h5 := mul_le_mul hβ h1 (excNorm_nonneg _ _ _) hB
  have h6 := mul_le_mul hβ h2 (excNorm_nonneg _ _ _) hB
  refine (add_le_add h5 h6).trans (le_of_eq ?_)
  ring

end Plaquette

end YangMills

end LGT

end
