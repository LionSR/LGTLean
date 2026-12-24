/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Contraction of closed strands with multiplets

A closed strand is a matrix-valued function with a row index and a column index. When strands are
contracted with each other and with multiplets along a matching of their indices, the strands
that close among themselves give traces, and the others are absorbed by the multiplets that they
are contracted with (`LGT.exists_contract_chains`). Used in
`LGTLean/Realization/MatterLoopAlgebra.lean` for the Wilson lines of a lattice gauge theory.
-/

open Matrix

noncomputable section

namespace LGT

/-- The type `Option α ⊕ β` as `Option (α ⊕ β)`. -/
def optionSum (α β : Type*) : Option α ⊕ β ≃ Option (α ⊕ β) where
  toFun := Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
  invFun := fun o ↦ o.elim (Sum.inl none) (Sum.map some id)
  left_inv := by rintro ((_ | a) | b) <;> rfl
  right_inv := by rintro (_ | (a | b)) <;> rfl

theorem sumElim_eq_optionSum {α β γ : Type*} (x₀ : γ) (x : α → γ) (c : β → γ)
    (j : Option α ⊕ β) :
    Sum.elim (fun o : Option α ↦ o.elim x₀ x) c j = (optionSum α β j).elim x₀ (Sum.elim x c) := by
  rcases j with (_ | a) | b <;> rfl

variable {n : Type*} [Fintype n] {X 𝓜 : Type*} [AddCommGroup 𝓜] [Module ℂ 𝓜]
  {𝓝 : Type*} [AddCommGroup 𝓝] [Module ℂ 𝓝]

open Classical in
/-- **Contraction of closed strands along a matching.** The strands `M_l`, `l ∈ L`, have the row
index `x_l`; their column indices and the indices of the multiplets `u_β`, `β ∈ C`, are matched by
`σ` with the row indices and the free indices `c`. The sum over the `x_l` is a product of traces
of products of strands, times the contraction in which every multiplet has absorbed the strands
that led to it. -/
theorem exists_contract_chains {S : Subalgebra ℂ (X → ℂ)} {Cl : Set (X → Matrix n n ℂ)}
    (hmul : ∀ M ∈ Cl, ∀ N ∈ Cl, (fun g ↦ M g * N g) ∈ Cl)
    (htr : ∀ M ∈ Cl, (fun g ↦ (M g).trace) ∈ S) {P : (X → n → 𝓜) → Prop}
    (hP : ∀ u, P u → ∀ M ∈ Cl, P fun g z ↦ ∑ x, M g x z • u g x)
    {C R : Type*} [Fintype R] (L : Type) [Fintype L] :
    ∀ (σ : L ⊕ C ≃ L ⊕ R) (M : L → X → Matrix n n ℂ), (∀ l, M l ∈ Cl) →
      ∀ u : C → X → n → 𝓜, (∀ β, P (u β)) →
      ∃ w ∈ S, ∃ (σ' : C ≃ R) (u' : C → X → n → 𝓜), (∀ β, P (u' β)) ∧
        ∀ (g : X) (q : (R → n) → MultilinearMap ℂ (fun _ : C ↦ 𝓜) 𝓝),
          ∑ x : L → n, ∑ c : R → n, (∏ l, M l g (x l) (Sum.elim x c (σ (.inl l)))) •
              q c (fun β ↦ u β g (Sum.elim x c (σ (.inr β)))) =
            w g • ∑ c, q c fun β ↦ u' β g (c (σ' β)) := by
  refine Fintype.induction_empty_option (P := fun L _ ↦
    ∀ (σ : L ⊕ C ≃ L ⊕ R) (M : L → X → Matrix n n ℂ), (∀ l, M l ∈ Cl) →
      ∀ u : C → X → n → 𝓜, (∀ β, P (u β)) →
      ∃ w ∈ S, ∃ (σ' : C ≃ R) (u' : C → X → n → 𝓜), (∀ β, P (u' β)) ∧
        ∀ (g : X) (q : (R → n) → MultilinearMap ℂ (fun _ : C ↦ 𝓜) 𝓝),
          ∑ x : L → n, ∑ c : R → n, (∏ l, M l g (x l) (Sum.elim x c (σ (.inl l)))) •
              q c (fun β ↦ u β g (Sum.elim x c (σ (.inr β)))) =
            w g • ∑ c, q c fun β ↦ u' β g (c (σ' β))) ?_ ?_ ?_ L
  · intro α β _ e ih σ M hM u hu
    let := Fintype.ofEquiv β e.symm
    obtain ⟨w, hw, σ', u', hu', h⟩ := ih
      (((Equiv.sumCongr e (Equiv.refl C)).trans σ).trans (Equiv.sumCongr e.symm (Equiv.refl R)))
      (fun a ↦ M (e a)) (fun a ↦ hM _) u hu
    refine ⟨w, hw, σ', u', hu', fun g q ↦ ?_⟩
    rw [← h g q, ← (Equiv.arrowCongr e (Equiv.refl n)).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hx : ∀ j : β ⊕ R, Sum.elim ((Equiv.arrowCongr e (Equiv.refl n)) x) c j =
        Sum.elim x c (Equiv.sumCongr e.symm (Equiv.refl R) j) := by
      rintro (j | j) <;> rfl
    rw [← e.prod_comp]
    simp only [hx]
    simp [Equiv.arrowCongr]
  · intro σ M _ u hu
    refine ⟨1, one_mem _, ((Equiv.emptySum PEmpty C).symm.trans σ).trans (Equiv.emptySum PEmpty R),
      u, hu, fun g q ↦ ?_⟩
    have hx : ∀ (x : PEmpty.{1} → n) (c : R → n) (j : PEmpty.{1} ⊕ R),
        Sum.elim x c j = c (Equiv.emptySum PEmpty R j) := by
      rintro x c (j | j)
      · exact j.elim
      · rfl
    simp only [hx]
    simp
  · intro α _ ih σ M hM u hu
    let _ : DecidableEq (Option α) := fun a b ↦ Classical.propDecidable (a = b)
    let τ : Option (α ⊕ C) ≃ Option (α ⊕ R) :=
      ((optionSum α C).symm.trans σ).trans (optionSum α R)
    have hτ : ∀ j, optionSum α R (σ j) = τ (optionSum α C j) := fun j ↦ by simp [τ]
    let σ₀ := Equiv.removeNone τ
    have hsum : ∀ (g : X) (q : (R → n) → MultilinearMap ℂ (fun _ : C ↦ 𝓜) 𝓝),
        ∑ x : Option α → n, ∑ c : R → n, (∏ l, M l g (x l) (Sum.elim x c (σ (.inl l)))) •
            q c (fun β ↦ u β g (Sum.elim x c (σ (.inr β)))) =
          ∑ x : α → n, ∑ c : R → n, ∑ x₀ : n,
            (M none g x₀ ((τ none).elim x₀ (Sum.elim x c)) *
              ∏ l, M (some l) g (x l) ((τ (some (.inl l))).elim x₀ (Sum.elim x c))) •
            q c (fun β ↦ u β g ((τ (some (.inr β))).elim x₀ (Sum.elim x c))) := fun g q ↦ by
      rw [← (Equiv.piOptionEquivProd (β := fun _ : Option α ↦ n)).symm.sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x₀ _ ↦ ?_
      have hc : (Equiv.piOptionEquivProd (β := fun _ : Option α ↦ n)).symm (x₀, x) =
          fun o : Option α ↦ o.elim x₀ x := by
        funext j
        cases j <;> rfl
      rw [hc, Fintype.prod_option]
      simp only [sumElim_eq_optionSum, hτ]
      rfl
    by_cases h₀ : τ none = none
    · have hσ : ∀ t, τ (some t) = some (σ₀ t) := fun t ↦
        (Equiv.removeNone_some τ (Option.ne_none_iff_exists'.mp fun h ↦ by
          simpa using τ.injective (h.trans h₀.symm))).symm
      obtain ⟨w, hw, σ', u', hu', h⟩ := ih σ₀ (fun a ↦ M (some a)) (fun a ↦ hM _) u hu
      refine ⟨_, mul_mem (htr _ (hM none)) hw, σ', u', hu', fun g q ↦ ?_⟩
      rw [hsum, Pi.mul_apply, mul_smul, ← h g q, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [h₀, hσ, Option.elim, mul_smul, Matrix.trace, Matrix.diag, Finset.sum_smul]
    · obtain ⟨t₀, ht₀⟩ : ∃ t, τ (some t) = none := by
        obtain ⟨j, hj⟩ := τ.surjective none
        cases j with
        | none => exact absurd hj h₀
        | some t => exact ⟨t, hj⟩
      have hne : ∀ t, t ≠ t₀ → τ (some t) = some (σ₀ t) := fun t ht ↦
        (Equiv.removeNone_some τ (Option.ne_none_iff_exists'.mp fun h ↦ ht (by
          simpa using τ.injective (h.trans ht₀.symm)))).symm
      have hσ₀ : τ none = some (σ₀ t₀) := (Equiv.removeNone_none τ ht₀).symm
      rcases t₀ with a | β₀
      · obtain ⟨w, hw, σ', u', hu', h⟩ := ih σ₀
          (Function.update (fun a ↦ M (some a)) a fun g ↦ M (some a) g * M none g)
          (fun b ↦ by
            by_cases hb : b = a
            · subst hb
              rw [Function.update_self]
              exact hmul _ (hM _) _ (hM _)
            · rw [Function.update_of_ne hb]
              exact hM _) u hu
        refine ⟨w, hw, σ', u', hu', fun g q ↦ ?_⟩
        rw [hsum, ← h g q]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hβ : ∀ β, τ (some (.inr β)) = some (σ₀ (.inr β)) := fun β ↦ hne _ (by simp)
        simp only [hσ₀, hβ, Option.elim]
        rw [← Finset.sum_smul]
        congr 1
        rw [Fintype.prod_eq_mul_prod_compl a, Function.update_self, Matrix.mul_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [Fintype.prod_eq_mul_prod_compl a, ht₀]
        have hp : ∏ l ∈ {a}ᶜ, M (some l) g (x l)
              ((τ (some (.inl l))).elim x₀ (Sum.elim x c)) =
            ∏ l ∈ {a}ᶜ, Function.update (fun a ↦ M (some a)) a (fun g ↦ M (some a) g * M none g)
              l g (x l) (Sum.elim x c (σ₀ (.inl l))) := Finset.prod_congr rfl fun l hl ↦ by
          have hl' : l ≠ a := by simpa using hl
          rw [hne _ (by simpa using hl'), Function.update_of_ne hl']
          rfl
        simp only [Option.elim] at hp ⊢
        rw [hp]
        ring
      · obtain ⟨w, hw, σ', u', hu', h⟩ := ih σ₀ (fun a ↦ M (some a)) (fun a ↦ hM _)
          (Function.update u β₀ fun g z ↦ ∑ x, M none g x z • u β₀ g x)
          (fun β ↦ by
            by_cases hb : β = β₀
            · subst hb
              rw [Function.update_self]
              exact hP _ (hu _) _ (hM _)
            · rw [Function.update_of_ne hb]
              exact hu _)
        refine ⟨w, hw, σ', u', hu', fun g q ↦ ?_⟩
        rw [hsum, ← h g q]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hα : ∀ l, τ (some (.inl l)) = some (σ₀ (.inl l)) := fun l ↦ hne _ (by simp)
        simp only [hσ₀, hα, Option.elim]
        simp only [mul_comm (M none g _ _), mul_smul]
        rw [← Finset.smul_sum]
        congr 1
        let v : C → 𝓜 := fun β ↦ u β g (Sum.elim x c (σ₀ (.inr β)))
        have h1 : (fun β ↦ Function.update u β₀ (fun g z ↦ ∑ x, M none g x z • u β₀ g x) β g
              (Sum.elim x c (σ₀ (.inr β)))) =
            Function.update v β₀
              (∑ x₀, M none g x₀ (Sum.elim x c (σ₀ (.inr β₀))) • u β₀ g x₀) := by
          funext β
          by_cases hb : β = β₀
          · subst hb
            simp
          · simp [hb, v]
        rw [h1, MultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [MultilinearMap.map_update_smul]
        congr 2
        funext β
        by_cases hb : β = β₀
        · subst hb
          simp [ht₀]
        · rw [Function.update_of_ne hb, hne _ (by simpa using hb)]

end LGT
