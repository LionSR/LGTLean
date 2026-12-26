/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import LGTLean.Net.PathBound

/-!
# Clusters of independent links with one strong direction

Independent links of a graph, each one with two vertices. The links of a set `T` (the links in time)
are open with a probability of at most `pt`, which can be close to one, the others (the links in
space) with a probability of at most `ps`. Every vertex has at most two links in `T` and at most
four others.

* `LGT.Clusters.sum_element_le_of_degree` — **let `f ≥ 0` be a function of the vertices with
  `f ≥ 1` on `Z` that grows by at most the factors `β` and `α` along a link in time and in space.
  If**

  `β pt + 12 α ps ≤ 1`,

  **then a link `ℓ` is open and connected with `Z` with a probability of at most
  `3 p ℓ ∑_{v ∈ S ℓ} f v`.** *Proof:* the function `h` of `LGTLean/Net/PathBound.lean` is `f v` if
  the last link is a link in time at `v`, and `3 f v` otherwise.
* `LGT.Clusters.time_factor_le` — for the time step `δ ≤ 1` and the probabilities
  `pt = 1 - tanh (δ J)`, `ps ≤ 2 δ s` the condition holds with `β = e^{κ δ}` if
  `24 α s (1 + J - κ) ≤ J - κ`. So the bound is uniform in the time step.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.Clusters

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {S : E → Finset V}

open scoped Classical in
/-- **Clusters of links with one strong direction.** See the module docstring. -/
theorem sum_element_le_of_degree {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) {D : Finset E}
    {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hF : ∀ F : Finset E, ∑ O ∈ D.powerset with F ⊆ O, w O ≤ (∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O)
    (hS : ∀ e, (S e).card ≤ 2) {T : Finset E} (hT : ∀ v, (T.filter (v ∈ S ·)).card ≤ 2)
    (hTc : ∀ v, (Tᶜ.filter (v ∈ S ·)).card ≤ 4) {pt ps α β : ℝ} (hpt : ∀ e ∈ T, p e ≤ pt)
    (hps : ∀ e ∉ T, p e ≤ ps) (hpt0 : 0 ≤ pt) (hps0 : 0 ≤ ps) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsmall : β * pt + 12 * (α * ps) ≤ 1) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) {Z : Set V}
    (hZ : ∀ v ∈ Z, 1 ≤ f v) (hft : ∀ e ∈ T, ∀ v ∈ S e, ∀ v' ∈ S e, f v' ≤ β * f v)
    (hfs : ∀ e ∉ T, ∀ v ∈ S e, ∀ v' ∈ S e, f v' ≤ α * f v) (ℓ : E) :
    ∑ O ∈ D.powerset with ℓ ∈ O ∧ ∃ z ∈ Z, Reach S O (S ℓ) z, w O ≤
      p ℓ * (∑ v ∈ S ℓ, 3 * f v) * ∑ O ∈ D.powerset, w O := by
  -- the superharmonic function
  set IsTime : V → Option E → Prop := fun v o ↦ ∃ e ∈ T, o = some e ∧ v ∈ S e with hIs
  set h : V → Option E → ℝ := fun v o ↦ if IsTime v o then f v else 3 * f v with hh
  have hh3 : ∀ v o, h v o ≤ 3 * f v := fun v o ↦ by
    simp only [hh]
    have := hf v
    split_ifs <;> linarith
  have hh1 : ∀ v o, f v ≤ h v o := fun v o ↦ by
    simp only [hh]
    have := hf v
    split_ifs <;> linarith
  -- one link
  have hcard : ∀ e, ∀ v ∈ S e, ((S e).erase v).card ≤ 1 := fun e v hv ↦ by
    rw [card_erase_of_mem hv]
    have := hS e
    omega
  have hone : ∀ e, ∀ v ∈ S e, ∀ c : ℝ, 0 ≤ c → (∀ v' ∈ S e, h v' (some e) ≤ c) →
      ∑ v' ∈ (S e).erase v, h v' (some e) ≤ c := fun e v hv c hc hle ↦ by
    calc _ ≤ ∑ _v' ∈ (S e).erase v, c := sum_le_sum fun v' hv' ↦ hle v' (mem_erase.1 hv').2
      _ = ((S e).erase v).card * c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard e v hv) hc
      _ = c := one_mul c
  have htime : ∀ e ∈ T, ∀ v ∈ S e, p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ β * pt * f v :=
    fun e he v hv ↦ by
      have h1 := hone e v hv (β * f v) (mul_nonneg hβ (hf v)) fun v' hv' ↦ by
        simp only [hh]
        rw [ite_eq_left ⟨e, he, rfl, hv'⟩]
        exact hft e he v hv v' hv'
      calc _ ≤ pt * (β * f v) := mul_le_mul (hpt e he) h1
            (sum_nonneg fun v' _ ↦ (hf v').trans (hh1 v' _)) hpt0
        _ = _ := by ring
  have hspace : ∀ e ∉ T, ∀ v ∈ S e, p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤
      3 * (α * ps) * f v := fun e he v hv ↦ by
    have h1 := hone e v hv (3 * (α * f v)) (by have := hf v; positivity) fun v' hv' ↦
      (hh3 v' _).trans (by linarith [hfs e he v hv v' hv'])
    calc _ ≤ ps * (3 * (α * f v)) := mul_le_mul (hps e he) h1
          (sum_nonneg fun v' _ ↦ (hf v').trans (hh1 v' _)) hps0
      _ = _ := by ring
  have hsup : ∀ v ∉ Z, ∀ o, ∑ e with v ∈ S e ∧ some e ≠ o,
      p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ h v o := fun v _ o ↦ by
    have hfv := hf v
    set A := T.filter fun e ↦ v ∈ S e ∧ some e ≠ o with hA
    set B := Tᶜ.filter fun e ↦ v ∈ S e ∧ some e ≠ o with hB
    have hsplit : (univ.filter fun e ↦ v ∈ S e ∧ some e ≠ o) = A ∪ B := by
      rw [hA, hB, ← filter_union, union_compl]
    have hdisj : Disjoint A B := disjoint_filter_filter disjoint_compl_right
    rw [hsplit, sum_union hdisj]
    have hBc : (B.card : ℝ) ≤ 4 := by
      exact_mod_cast (card_le_card fun e he ↦ mem_filter.2 ⟨(mem_filter.1 he).1,
        (mem_filter.1 he).2.1⟩ : B.card ≤ (Tᶜ.filter (v ∈ S ·)).card).trans (hTc v)
    have h1 : ∑ e ∈ A, p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ A.card * (β * pt * f v) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun e he ↦
        htime e (mem_filter.1 he).1 v (mem_filter.1 he).2.1
    have h2 : ∑ e ∈ B, p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ 4 * (3 * (α * ps) * f v) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hBc (by positivity))
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun e he ↦
        hspace e (mem_compl.1 (mem_filter.1 he).1) v (mem_filter.1 he).2.1
    have h3 : 0 ≤ β * pt * f v := by positivity
    have h4 : 0 ≤ α * ps * f v := by positivity
    have h5 := mul_le_mul_of_nonneg_right hsmall hfv
    simp only [hh]
    split_ifs with h6
    · -- the last link is a link in time at `v`: at most one more
      obtain ⟨e₀, he₀, rfl, hv₀⟩ := h6
      have h7 : A ⊆ (T.filter (v ∈ S ·)).erase e₀ := fun e he ↦ by
        obtain ⟨h8, h9, h10⟩ := mem_filter.1 he
        exact mem_erase.2 ⟨fun h11 ↦ h10 (h11 ▸ rfl), mem_filter.2 ⟨h8, h9⟩⟩
      have h8 : A.card ≤ 1 := (card_le_card h7).trans (by
        rw [card_erase_of_mem (mem_filter.2 ⟨he₀, hv₀⟩)]
        have := hT v
        omega)
      have h9 : (A.card : ℝ) * (β * pt * f v) ≤ 1 * (β * pt * f v) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h8) h3
      linarith
    · have h8 : A.card ≤ 2 := (card_le_card fun e he ↦ mem_filter.2 ⟨(mem_filter.1 he).1,
        (mem_filter.1 he).2.1⟩).trans (hT v)
      have h9 : (A.card : ℝ) * (β * pt * f v) ≤ 2 * (β * pt * f v) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h8) h3
      linarith
  refine (sum_reach_element_le hw hp hF (Z := Z) (h := h) (fun v o ↦ (hf v).trans (hh1 v o))
    (fun v hv o ↦ (hZ v hv).trans (hh1 v o)) hsup ℓ).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ ↦ hh3 v _)
    (hp ℓ)) (sum_nonneg fun O _ ↦ hw O)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- **The condition is uniform in the time step `δ`.** -/
theorem time_factor_le {δ J s κ α : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : κ ≤ J) (hα : 0 ≤ α)
    (hs : 0 ≤ s) (hsmall : 24 * (α * s) * (1 + (J - κ)) ≤ J - κ) :
    Real.exp (κ * δ) * (1 - Real.tanh (δ * J)) + 12 * (α * (2 * (δ * s))) ≤ 1 := by
  set y := (J - κ) * δ with hy
  have hy0 : 0 ≤ y := mul_nonneg (sub_nonneg.2 hκ) hδ
  have h1 : 1 - Real.tanh (δ * J) ≤ Real.exp (-(δ * J)) := by
    have h2 := Real.cosh_pos (δ * J)
    have h3 : 1 - Real.tanh (δ * J) = Real.exp (-(δ * J)) / Real.cosh (δ * J) := by
      rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
      field_simp
    rw [h3]
    exact div_le_self (Real.exp_pos _).le (Real.one_le_cosh _)
  have h2 : Real.exp (κ * δ) * (1 - Real.tanh (δ * J)) ≤ Real.exp (-y) := by
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    rw [hy]
    ring
  have h3 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h4 : 24 * (α * s) * δ ≤ y / (1 + y) := by
    rw [le_div_iff₀ (by linarith)]
    have h5 : 1 + y ≤ 1 + (J - κ) := by
      rw [hy]
      nlinarith [sub_nonneg.2 hκ]
    have h6 : 0 ≤ 24 * (α * s) := by positivity
    calc 24 * (α * s) * δ * (1 + y) ≤ 24 * (α * s) * δ * (1 + (J - κ)) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg h6 hδ)
      _ = 24 * (α * s) * (1 + (J - κ)) * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hδ
  have h5 : 1 / (1 + y) + y / (1 + y) = 1 := by
    rw [← add_div, div_self (by linarith)]
  linarith

end LGT.Clusters

end
