/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Product vectors supported on a Cartesian product of inputs

Let `S` be a finite set of sites with registers of basis `R`, and let `X x : S → R` be the
contents of the registers for the input `x : Ω`. Assume (`LocalInput X o read`) that the set of
all `X x` is a Cartesian product, that is, contents taken from different inputs at different sites
can be combined, and that a function `read : Ω → T` of the input is determined by the contents at
the single site `o`.

For amplitudes `f : T → ℂ` put at the site `o` the factor that has the value `f (read x)` at the
symbol `X x o`, and at every other site the indicator function of the symbols that occur. All
factors vanish at symbols that do not occur. The product `product X o read f` of these factors
satisfies

    product X o read f (X x) = f (read x),

and it vanishes outside the range of `X`. So every superposition of this form is a product vector,
with the amplitudes at one site.

## Main definitions

* `ManyBody.Routing.LocalInput`: the hypothesis on the inputs.
* `ManyBody.Routing.factor`, `ManyBody.Routing.product`: the factors and the product vector.

## Main results

* `ManyBody.Routing.LocalInput.product_apply`, `ManyBody.Routing.LocalInput.product_support`.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S Ω R T : Type*} {X : Ω → S → R} {read : Ω → T} {o : S}

/-- The register contents `X x` form a Cartesian product over the sites, and `read x` is
determined by the contents at the site `o`. -/
structure LocalInput (X : Ω → S → R) (o : S) (read : Ω → T) : Prop where
  /-- Contents taken from the input `f i` at each site `i` are the contents for some input. -/
  combine : ∀ f : S → Ω, ∃ x, ∀ i, X x i = X (f i) i
  /-- The contents at the site `o` determine `read`. -/
  extract : ∀ {x y}, X x o = X y o → read x = read y

open scoped Classical in
/-- The factor at the site `i` of the product vector with amplitudes `f`: at a symbol `X x i` it
is `f (read x)` if `i = o`, and one otherwise. It vanishes at the symbols that do not occur. -/
def factor (X : Ω → S → R) (o : S) (read : Ω → T) (f : T → ℂ) (i : S) (r : R) : ℂ :=
  if h : ∃ x, X x i = r then if i = o then f (read h.choose) else 1 else 0

/-- The factors at the sites other than `o` do not depend on the amplitudes. -/
theorem factor_private (f g : T → ℂ) {i : S} (h : i ≠ o) :
    factor X o read f i = factor X o read g i := by
  funext r
  simp [factor, h]

variable [Fintype S]

/-- The product vector on the registers with the amplitudes `f` inserted at the site `o`. -/
def product (X : Ω → S → R) (o : S) (read : Ω → T) (f : T → ℂ) (y : S → R) : ℂ :=
  ∏ i, factor X o read f i (y i)

/-- The product vector has the value `f (read x)` at the contents `X x`. -/
theorem LocalInput.product_apply (h : LocalInput X o read) (f : T → ℂ) (x : Ω) :
    product X o read f (X x) = f (read x) := by
  classical
  have hr (i : S) : ∃ y, X y i = X x i := ⟨x, rfl⟩
  rw [product, prod_eq_single o]
  · rw [factor, dite_eq_left (hr o), ite_eq_left rfl, h.extract (hr o).choose_spec]
  · exact fun j _ hj ↦ by rw [factor, dite_eq_left (hr j), ite_eq_right hj]
  simp

/-- The product vector vanishes outside the range of `X`. -/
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
