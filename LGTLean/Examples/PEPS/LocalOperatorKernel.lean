/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Support

/-!
# The kernel of an operator on several links

Zohar and Cirac evaluate an operator `O` acting on a finite set `ℒ` of links, and not diagonal in
the basis of group elements, through its kernel `⟨G'|O|G⟩`.

**Local fix (one function of all the links):** the source prints
`⟨G'|O|G⟩ = ∏_{e ∉ ℒ} δ(g_e, g'_e) ∏_{e ∈ ℒ} f_O(g_e, g'_e)`. The kernel is
`∏_{e ∉ ℒ} δ(g_e, g'_e) · f_O((g_e)_{e ∈ ℒ}, (g'_e)_{e ∈ ℒ})`, with one function of all the links of
`ℒ`, and this characterizes the operators acting on `ℒ`. For two or more links the printed form
fails, even with a different function `f_e` for each link, for the projection onto
`g_{e₁} g_{e₂} = 1`, a diagonal operator; the source speaks of operators that are not diagonal, so
this shows that the form fails in general, not that a statement of the source under its hypotheses
is false. For one link, the case of the electric energy, the two forms agree. See
`docs/paper-gaps/zc17_local_operator_kernel.tex`.

Source: arXiv:1710.11013 (`MC.tex`), lines 566–573.

## Main results

* `LGT.LocalOperatorKernel.mem_supportedOperators_iff_exists_kernel` — the corrected kernel.
* `LGT.LocalOperatorKernel.exists_kernel_ne_prod` — an operator on two links whose kernel is not a
  product over the links.
-/

open ManyBody Finset

noncomputable section

namespace LGT

namespace LocalOperatorKernel

section Kernel

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] [∀ e, Nonempty (X e)]

/-- **The kernel of an operator on the links `ℒ`**: `O` acts on `ℒ` if and only if
`⟨G'|O|G⟩ = ∏_{e ∉ ℒ} δ(g'_e, g_e) · f(G'|_ℒ, G|_ℒ)` for some function `f`. Source, corrected:
arXiv:1710.11013, lines 566–573. -/
theorem mem_supportedOperators_iff_exists_kernel {L : Finset E}
    {O : Matrix (Config X) (Config X) ℂ} :
    O ∈ supportedOperators X L ↔
      ∃ f : ((e : L) → X e) → ((e : L) → X e) → ℂ, ∀ g' g : Config X,
        O g' g = (∏ e ∈ Lᶜ, if g' e = g e then 1 else 0) * f (fun e ↦ g' e) fun e ↦ g e := by
  rw [mem_supportedOperators_iff]
  constructor
  · rintro ⟨h0, h1⟩
    let ext (a b : (e : L) → X e) : Config X := fun e ↦ if h : e ∈ L then a ⟨e, h⟩ else
      Classical.arbitrary _
    refine ⟨fun a b ↦ O (ext a b) (ext b a), fun g' g ↦ ?_⟩
    by_cases h : ∀ e ∉ L, g' e = g e
    · rw [prod_eq_one fun e he ↦ by simp [h e (mem_compl.mp he)], one_mul]
      exact h1 _ _ _ _ (fun e he ↦ by simp [ext, he]) (fun e he ↦ by simp [ext, he]) h
        fun e he ↦ by simp [ext, he]
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      rw [h0 _ _ ⟨e, he, hne⟩, prod_eq_zero (mem_compl.mpr he) (by simp [hne]), zero_mul]
  · rintro ⟨f, hf⟩
    refine ⟨fun σ τ ⟨e, he, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
    · rw [hf, prod_eq_zero (mem_compl.mpr he) (by simp [hne]), zero_mul]
    · rw [hf, hf, prod_eq_one fun e he ↦ by simp [h3 e (mem_compl.mp he)],
        prod_eq_one fun e he ↦ by simp [h4 e (mem_compl.mp he)],
        funext fun e : L ↦ h1 e e.property, funext fun e : L ↦ h2 e e.property]

end Kernel

variable {E G : Type*} [Fintype E] [DecidableEq E] [Group G] [Fintype G] [DecidableEq G]

/-- **The kernel of an operator on two or more links is not a product over the links**: for a
nontrivial finite group and two links `e₁ ≠ e₂` of `ℒ`, the projection onto the configurations with
`g_{e₁} g_{e₂} = 1` acts on `ℒ`, and no functions `f_e` give the printed form. Source, refuted:
arXiv:1710.11013, lines 566–573. -/
theorem exists_kernel_ne_prod [Nontrivial G] {L : Finset E} {e₁ e₂ : E} (h₁ : e₁ ∈ L)
    (h₂ : e₂ ∈ L) (hne : e₁ ≠ e₂) :
    ∃ O ∈ supportedOperators (fun _ : E ↦ G) L, ¬ ∃ f : E → G → G → ℂ, ∀ g' g : E → G,
      O g' g = (∏ e ∈ Lᶜ, if g' e = g e then 1 else 0) * ∏ e ∈ L, f e (g e) (g' e) := by
  refine ⟨Matrix.diagonal fun g ↦ if g e₁ * g e₂ = 1 then 1 else 0,
    diagonal_mem_supportedOperators fun σ τ h ↦ by rw [h e₁ h₁, h e₂ h₂], ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨s, hs⟩ := exists_ne (1 : G)
  have h0 (g : E → G) : (if g e₁ * g e₂ = 1 then (1 : ℂ) else 0) = ∏ e ∈ L, f e (g e) (g e) := by
    simpa using hf g g
  -- the factors do not vanish at the identity, nor at `s` on the link `e₁`
  have hone : ∀ e ∈ L, f e 1 1 ≠ 0 := by
    have := h0 fun _ ↦ 1
    rw [mul_one, ite_eq_left rfl] at this
    exact prod_ne_zero_iff.mp (this ▸ one_ne_zero)
  have hs1 : f e₁ s s ≠ 0 := by
    have := h0 (Function.update (Function.update (fun _ ↦ 1) e₂ s⁻¹) e₁ s)
    rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self,
      mul_inv_cancel, ite_eq_left rfl] at this
    have h' := prod_ne_zero_iff.mp (this ▸ one_ne_zero) e₁ h₁
    rwa [Function.update_self] at h'
  have h := h0 (Function.update (fun _ ↦ 1) e₁ s)
  rw [Function.update_self, Function.update_of_ne hne.symm, mul_one, ite_eq_right hs] at h
  obtain ⟨e, he, h⟩ := prod_eq_zero_iff.mp h.symm
  by_cases hee : e = e₁
  · subst hee
    exact hs1 (by simpa using h)
  · exact hone e he (by simpa [Function.update_of_ne hee] using h)

end LocalOperatorKernel

end LGT

end
