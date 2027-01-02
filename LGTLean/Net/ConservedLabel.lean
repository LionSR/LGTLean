/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.SimultaneousCutoff

/-!
# Lower bounds for the energy on the classes of a conserved label

Let `X` be a set with a function `f : X → C`, and let `T` be a linear map on the finitely supported
functions `X →₀ ℂ` that preserves the label `f`: the value of `T x` at a point with the label `c`
only depends on the part of `x` on the points with the label `c`. Let `⟨·, ·⟩` be the `ℓ²` inner
product (`ManyBody.basisInner`) and `S ⊆ X`.

A finitely supported function meets finitely many classes `{f = c}`, and `⟨x, T x⟩` is the sum of
the contributions of the classes. So a lower bound of `Re ⟨x, T x⟩` by `a ⟨x, x⟩` on the functions
supported on `S ∩ {f = c}`, for every `c`, holds for all functions supported on `S`. The set of
labels may be infinite, and no minimum has to be attained.

The second result concerns the min-max values. `ManyBody.minMaxBoundsOn` is the set of the `a` for
which some `(k + 1)`-dimensional subspace of a given space, here of the functions supported on `S`,
satisfies `Re ⟨x, T x⟩ ≤ a ⟨x, x⟩`. If `Re ⟨x, T x⟩ > a ⟨x, x⟩` on all classes except `c₀`, such a
subspace can be chosen in the class `c₀`.

## Main results

* `ManyBody.rayleigh_bound_of_fibers`: the lower bound.
* `ManyBody.mem_minMaxBoundsOn_of_fibers`: the restriction to one class.
-/

open Finset

namespace ManyBody

variable {X C : Type*} [DecidableEq C] {T : Module.End ℂ (X →₀ ℂ)}
  {S : Set X} {f : X → C}

private theorem inner_filter_sum
    (hT : ∀ (x : X →₀ ℂ) c i, f i = c → T (x.filter (fun j ↦ f j = c)) i = T x i)
    (x : X →₀ ℂ) :
    (basisInner Finsupp.basisSingleOne x (T x)).re =
      ∑ c ∈ x.support.image f, (basisInner Finsupp.basisSingleOne
        (x.filter (fun j ↦ f j = c)) (T (x.filter (fun j ↦ f j = c)))).re := by
  rw [basisInner_eq_sum _ (Finset.Subset.refl _)]
  change (∑ i ∈ x.support, star (x i) * T x i).re = _
  rw [← sum_fiberwise_of_maps_to (t := x.support.image f)
    (fun i hi ↦ mem_image_of_mem f hi), Complex.re_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [basisInner_eq_sum _ (Finset.Subset.refl _)]
  change _ = (∑ i ∈ (x.filter (fun j ↦ f j = c)).support,
    star (x.filter (fun j ↦ f j = c) i) * T (x.filter (fun j ↦ f j = c)) i).re
  rw [Finsupp.support_filter]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have he := (mem_filter.mp hi).2
  rw [hT x c i he, Finsupp.filter_apply, ite_eq_left he]

/-- Let `T` preserve the label `f`. If `Re ⟨x, T x⟩ ≥ a ⟨x, x⟩` for the functions supported on
`S ∩ {f = c}`, for every label `c`, then the same holds for all functions supported on `S`. -/
theorem rayleigh_bound_of_fibers
    (hT : ∀ (x : X →₀ ℂ) c i, f i = c → T (x.filter (fun j ↦ f j = c)) i = T x i)
    {a : ℝ} (hb : ∀ c, ∀ x ∈ Finsupp.supported ℂ ℂ (S ∩ {i | f i = c}),
      a * (basisInner Finsupp.basisSingleOne x x).re ≤
        (basisInner Finsupp.basisSingleOne x (T x)).re)
    (x : X →₀ ℂ) (hx : x ∈ Finsupp.supported ℂ ℂ S) :
    a * (basisInner Finsupp.basisSingleOne x x).re ≤
      (basisInner Finsupp.basisSingleOne x (T x)).re := by
  have hn := inner_filter_sum (T := LinearMap.id) (f := f)
    (fun x c i hi ↦ Finsupp.filter_apply_pos _ _ hi) x
  rw [inner_filter_sum hT, show (basisInner Finsupp.basisSingleOne x x).re = _ from hn, mul_sum]
  refine sum_le_sum fun c _ ↦ hb c _ ?_
  rw [Finsupp.mem_supported]
  intro i hi
  rw [Finsupp.support_filter] at hi
  exact ⟨(Finsupp.mem_supported ℂ x).mp hx (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

/-- Let `T` preserve the label `f`, and let `Re ⟨x, T x⟩ > a ⟨x, x⟩` for the nonzero functions
supported on `S ∩ {f = c}`, for every label `c ≠ c₀`. If some `(k + 1)`-dimensional space of
functions supported on `S` satisfies `Re ⟨x, T x⟩ ≤ a ⟨x, x⟩`, then there is such a space of
functions supported on `S ∩ {f = c₀}`. -/
theorem mem_minMaxBoundsOn_of_fibers
    (hT : ∀ (x : X →₀ ℂ) c i, f i = c → T (x.filter (fun j ↦ f j = c)) i = T x i)
    {a : ℝ} {c₀ : C}
    (hb : ∀ c, c ≠ c₀ → ∀ x ∈ Finsupp.supported ℂ ℂ (S ∩ {i | f i = c}), x ≠ 0 →
      a * (basisInner Finsupp.basisSingleOne x x).re <
        (basisInner Finsupp.basisSingleOne x (T x)).re)
    {k : ℕ} (h : a ∈ minMaxBoundsOn Finsupp.basisSingleOne T (Finsupp.supported ℂ ℂ S) k) :
    a ∈ minMaxBoundsOn Finsupp.basisSingleOne T
      (Finsupp.supported ℂ ℂ (S ∩ {i | f i = c₀})) k := by
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := X)
  let d := fun x ↦ (basisInner b x (T x)).re - a * (basisInner b x x).re
  let P (c : C) : Module.End ℂ (X →₀ ℂ) :=
    { toFun := fun x ↦ x.filter (fun i ↦ f i = c)
      map_add' := fun _ _ ↦ Finsupp.filter_add
      map_smul' := fun _ _ ↦ Finsupp.filter_smul }
  obtain ⟨W, hW, hk, hr⟩ := h
  have hp (x) (hx : x ∈ W) (c) :
      P c x ∈ Finsupp.supported ℂ ℂ (S ∩ {i | f i = c}) := by
    rw [Finsupp.mem_supported]
    intro i hi
    have hh : i ∈ x.support ∧ f i = c := mem_filter.mp hi
    exact ⟨(Finsupp.mem_supported ℂ x).mp (hW hx) hh.1, hh.2⟩
  have hn (x) (hx : x ∈ W) :
      ∑ c ∈ x.support.image f, d (P c x) ≤ 0 := by
    have he := hr x hx
    have hh := inner_filter_sum (T := LinearMap.id) (f := f)
      (fun x c i hi ↦ Finsupp.filter_apply_pos _ _ hi) x
    rw [inner_filter_sum hT, show (basisInner Finsupp.basisSingleOne x x).re = _ from hh,
      mul_sum, ← sub_nonpos, ← sum_sub_distrib] at he
    exact he
  have hd (x) (hx : x ∈ W) (c) (hc : c ≠ c₀) : 0 ≤ d (P c x) := by
    by_cases hz : P c x = 0
    · simp [hz, d]
    exact sub_nonneg.mpr (hb _ hc _ (hp x hx c) hz).le
  have hi : Function.Injective ((P c₀).domRestrict W) := by
    intro x y he
    let z := x.val - y.val
    have hz : z ∈ W := W.sub_mem x.property y.property
    have h₀ : P c₀ z = 0 := by unfold z; rw [map_sub, sub_eq_zero]; exact he
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hne
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (show z ≠ 0 from hne)
    have hpi : P (f i) z ≠ 0 := by
      intro hzero
      have hh := congrArg (fun x : X →₀ ℂ ↦ x i) hzero
      exact Finsupp.mem_support_iff.mp hi (by simpa [P, Finsupp.filter_apply] using hh)
    have hc : f i ≠ c₀ := fun h ↦ hpi (h.symm ▸ h₀)
    refine (not_lt_of_ge (hn z hz)) (sum_pos' (fun c _ ↦ ?_) ?_)
    · by_cases he : c = c₀
      · simp [he, h₀, d]
      exact hd z hz c he
    · exact ⟨_, mem_image_of_mem f hi, sub_pos.mpr (hb _ hc _ (hp z hz _) hpi)⟩
  refine ⟨W.map (P c₀), ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hp x hx _
  · rw [← hk, ← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]
  · rintro _ ⟨x, hx, rfl⟩
    change (basisInner b (P c₀ x) (T (P c₀ x))).re ≤ a * (basisInner b (P c₀ x) (P c₀ x)).re
    by_cases hmem : c₀ ∈ x.support.image f
    · have hsum := hn x hx
      rw [← add_sum_erase _ _ hmem] at hsum
      have hpos : 0 ≤ ∑ c ∈ (x.support.image f).erase c₀, d (P c x) :=
        sum_nonneg fun c hc ↦ hd x hx c (mem_erase.mp hc).1
      exact sub_nonpos.mp ((le_add_of_nonneg_right hpos).trans hsum)
    have hz : P c₀ x = 0 := by
      ext i
      by_cases he : f i = c₀
      · have hi : i ∉ x.support := fun hi ↦ hmem (mem_image.mpr ⟨_, hi, he⟩)
        simp [P, Finsupp.filter_apply, Finsupp.notMem_support_iff.mp hi]
      simp [P, he]
    simp [hz]

end ManyBody
