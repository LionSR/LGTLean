/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.StringNetPart

/-!
# An even local operator is determined by its compression

An operator of a region `S` of the net of the even operators (`LGT.ProductVacuum.stringRegion`) has
the same matrix elements, up to signs, for every configuration of the sites outside `S`. So it is
determined by its compression to the configurations that agree with one configuration outside `S`.

* `LGT.PatternGap.eq_of_compressTo_eq`: two operators of a region in a part of the sites with the
  same compression to this part are equal.
* `LGT.PatternGap.apply_ketL2_eq_of_extends`: the matrix elements of an operator that acts on the
  states of a part, for every configuration outside it.
* `LGT.PatternGap.commute_phase_of_mem_stringRegion`: a function of the configurations that does
  not change with finitely many sites commutes with the even local operators.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 𝔼' κ : Type*} {φ : 𝔼' ↪ 𝔼} {y : 𝔼 → κ}

/-- **The matrix elements of an operator that acts on the states of a part.** -/
theorem apply_ketL2_eq_of_extends {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {A' : ConfigL2 𝔼' κ →L[ℂ] ConfigL2 𝔼' κ} (x z : 𝔼 → κ) (h : Extends φ z A A')
    [Decidable (∀ e ∉ Set.range φ, x e = z e)] :
    A (ketL2 z) x = if ∀ e ∉ Set.range φ, x e = z e then A' (ketL2 (z ∘ φ)) (x ∘ φ) else 0 := by
  have hext : ∀ x : 𝔼 → κ, (∀ e ∉ Set.range φ, x e = z e) → extendEmb φ z (x ∘ φ) = x :=
    fun x hx ↦ funext fun e ↦ by
      by_cases he : ∃ c, φ c = e
      · obtain ⟨c, rfl⟩ := he
        exact extendEmb_apply φ z _ c
      · rw [extendEmb_apply_of_notMem φ z _ he, hx e he]
  have h1 := h.apply (ketL2 (z ∘ φ))
  change A (embedL2 (extendEmb φ z) _) = embedL2 (extendEmb φ z) _ at h1
  rw [embedL2_ketL2, hext z fun _ _ ↦ rfl] at h1
  rw [h1]
  split_ifs with hx
  · conv_lhs => rw [← hext x hx]
    exact embedL2_apply_map _ _ _
  · refine embedL2_apply_of_notMem _ _ fun a ha ↦ hx fun e he ↦ ?_
    rw [← ha]
    exact extendEmb_apply_of_notMem φ z _ he

variable [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {N : 𝔼 → Finset 𝔼} {S : Finset 𝔼}

/-- **An even local operator is determined by its compression** to a part of the sites that
contains its region. -/
theorem eq_of_compressTo_eq {A B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : A ∈ stringRegion p N S)
    (hB : B ∈ stringRegion p N S) (hS : ∀ e ∈ S, e ∈ Set.range φ)
    (h : compressTo φ y A = compressTo φ y B) : A = B := by
  refine ext_ketL2_apply fun x z ↦ ?_
  by_cases hxz : ∃ e ∉ S, x e ≠ z e
  · rw [apply_eq_zero_of_mem_stringRegion hA hxz, apply_eq_zero_of_mem_stringRegion hB hxz]
  push Not at hxz
  -- the configurations with the values of `y` outside `S`
  have hin : ∀ (x : 𝔼 → κ), ∀ e ∈ S, x e = extendEmb φ y (x ∘ φ) e := fun x e he ↦ by
    obtain ⟨c, rfl⟩ := hS e he
    exact (extendEmb_apply φ y (x ∘ φ) c).symm
  have hout : ∀ e ∉ S, extendEmb φ y (x ∘ φ) e = extendEmb φ y (z ∘ φ) e := fun e he ↦ by
    by_cases h1 : ∃ c, φ c = e
    · obtain ⟨c, rfl⟩ := h1
      rw [extendEmb_apply, extendEmb_apply]
      exact hxz _ he
    · rw [extendEmb_apply_of_notMem φ y _ h1, extendEmb_apply_of_notMem φ y _ h1]
  have key : ∀ {O}, O ∈ stringRegion p N S →
      paritySign (stringExponent p N S x + stringExponent p N S z) * O (ketL2 z) x =
        paritySign (stringExponent p N S (extendEmb φ y (x ∘ φ)) +
          stringExponent p N S (extendEmb φ y (z ∘ φ))) *
            compressTo φ y O (ketL2 (z ∘ φ)) (x ∘ φ) := fun hO ↦ by
    have h1 := (mem_configNet_region_iff.1 (mem_stringRegion.1 hO).1).2 x z _ _ (hin x) (hin z) hxz
      hout
    rwa [signOp_mul_mul_apply, signOp_mul_mul_apply, ← compressTo_ketL2_apply] at h1
  have h1 := key hA
  rw [h, ← key hB] at h1
  exact mul_left_cancel₀ (paritySign_ne_zero _) h1

open UniformTrotter in
/-- **A function that does not change with finitely many sites** commutes with the even local
operators, in its bounded functions. -/
theorem commute_phase_of_mem_stringRegion {g : (𝔼 → κ) → ℝ}
    (hg : ∀ x z, (∀ e ∉ S, x e = z e) → g x = g z) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ stringRegion p N S) (t : ℝ) : Commute (phase g t) A := by
  refine ext_ketL2_apply fun x z ↦ ?_
  have h1 : phase g t (ketL2 z) = Complex.exp (((-(t * g z) : ℝ) : ℂ) * Complex.I) • ketL2 z :=
    lp.ext (funext fun k ↦ by
      rw [phase_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      split_ifs with hk
      · rw [hk]
      · rw [mul_zero, mul_zero])
  change phase g t (A (ketL2 z)) x = A (phase g t (ketL2 z)) x
  rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, phase_apply]
  by_cases hxz : ∃ e ∉ S, x e ≠ z e
  · rw [apply_eq_zero_of_mem_stringRegion hA hxz, mul_zero, mul_zero]
  · push Not at hxz
    rw [hg x z hxz]

end PatternGap

end LGT

end
