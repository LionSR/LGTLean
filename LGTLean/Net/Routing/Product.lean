/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Turning a Cartesian set of inputs into product amplitudes

One designated site contains the logical control. All other
factors are fixed indicators. Normalization can be absorbed at the
designated site.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S Ω R T : Type*} {X : Ω → S → R} {read : Ω → T} {o : S}

/-- The possible inputs form a Cartesian product. The logical variable
can be read at site `o`. -/
structure LocalInput (X : Ω → S → R) (o : S) (read : Ω → T) : Prop where
  combine : ∀ f : S → Ω, ∃ x, ∀ i, X x i = X (f i) i
  extract : ∀ {x y}, X x o = X y o → read x = read y

open scoped Classical in
/-- A local wave function. Only the factor at `o` uses `f`. -/
def factor (X : Ω → S → R) (o : S) (read : Ω → T) (f : T → ℂ) (i : S) (r : R) : ℂ :=
  if h : ∃ x, X x i = r then if i = o then f (read h.choose) else 1 else 0

theorem factor_private (f g : T → ℂ) {i : S} (h : i ≠ o) :
    factor X o read f i = factor X o read g i := by
  funext r
  simp [factor, h]

variable [Fintype S]

/-- A pure product with the logical amplitudes inserted at one site. -/
def product (X : Ω → S → R) (o : S) (read : Ω → T) (f : T → ℂ) (y : S → R) : ℂ :=
  ∏ i, factor X o read f i (y i)

theorem LocalInput.product_apply (h : LocalInput X o read) (f : T → ℂ) (x : Ω) :
    product X o read f (X x) = f (read x) := by
  classical
  have hr (i : S) : ∃ y, X y i = X x i := ⟨x, rfl⟩
  rw [product, prod_eq_single o]
  · rw [factor, dite_eq_left (hr o), ite_eq_left rfl, h.extract (hr o).choose_spec]
  · exact fun j _ hj ↦ by rw [factor, dite_eq_left (hr j), ite_eq_right hj]
  simp

theorem LocalInput.product_support (h : LocalInput X o read) (f : T → ℂ) {y : S → R}
    (hy : product X o read f y ≠ 0) : ∃ x, X x = y := by
  classical
  have hr (i) : ∃ x, X x i = y i := by
    by_contra hn
    exact hy (prod_eq_zero (mem_univ i) (by rw [factor, dite_eq_right hn]))
  choose a ha using hr
  obtain ⟨x, hx⟩ := h.combine a
  exact ⟨x, funext fun i ↦ (hx i).trans (ha i)⟩

end ManyBody.Routing

end
