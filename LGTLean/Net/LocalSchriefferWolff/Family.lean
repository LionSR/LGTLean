/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Potential

/-!
# The potential of a family of terms

A Hamiltonian `H = Σ_i h_i` is usually given by terms `h_i` with supports `T_i`, several of which
can have the same support. The potential of the family collects them,
`Φ_Z = Σ_{i : T_i = Z} h_i`. Its norm is at most `B` if at every site `x`
```
Σ_{i : x ∈ T_i} e^{κ |T_i|} ‖h_i‖ ≤ B,
```
and a class of terms with at most `s` sites, at most `g` of them at a site, and norms at most `w`
contributes `g e^{κ s} w` to the sum. This gives `‖Φ‖_κ` in terms of the strengths, the sizes and
the number of the terms, for terms of bounded range independently of the number of sites.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.Potential.gather` — the potential of a family of terms.

## Main results

* `ManyBody.Potential.total_gather`, `ManyBody.Potential.isLocal_gather`,
  `ManyBody.Potential.supportedOn_gather`, `ManyBody.Potential.star_gather`.
* `ManyBody.Potential.localNorm_gather_le`, `ManyBody.Potential.sum_mem_support_le` — the bound of
  the norm.
-/

open Finset

namespace ManyBody

namespace Potential

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {A : Type*}

/-- **The potential of a family of terms** `h_i` with supports `T_i`: the term of the region `Z` is
the sum of the `h_i` with `T_i = Z`. -/
def gather [AddCommMonoid A] (T : ι → Finset V) (h : ι → A) : Finset V → A :=
  fun Z ↦ ∑ i with T i = Z, h i

/-- The operator of the potential is the sum of the terms. -/
theorem total_gather [Fintype V] [AddCommMonoid A] (T : ι → Finset V) (h : ι → A) :
    total (gather T h) = ∑ i, h i :=
  sum_fiberwise _ _ _

/-- The potential is local if every term is localized in its support. -/
theorem isLocal_gather [Ring A] [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} {T : ι → Finset V} {h : ι → A}
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) : IsLocal 𝔄 (gather T h) := fun _ ↦
  sum_mem fun i hi ↦ (mem_filter.mp hi).2 ▸ hh i

/-- The potential vanishes on the regions that are not of the class of the supports. -/
theorem supportedOn_gather [Ring A] {P : Finset V → Prop} {T : ι → Finset V} (hT : ∀ i, P (T i))
    (h : ι → A) : SupportedOn P (gather T h) := fun _ hZ ↦
  sum_eq_zero fun i hi ↦ absurd ((mem_filter.mp hi).2 ▸ hT i) hZ

/-- There is no term on the empty region if all the supports are nonempty. -/
theorem gather_empty [AddCommMonoid A] {T : ι → Finset V} (hT : ∀ i, (T i).Nonempty) (h : ι → A) :
    gather T h ∅ = 0 :=
  sum_eq_zero fun i hi ↦ absurd (mem_filter.mp hi).2 (hT i).ne_empty

/-- **The potential is self-adjoint** if a bijection `ρ` of the terms that preserves the supports
sends every term to its adjoint: `ρ` exchanges a hop and the hop back, or the two orientations of
a plaquette. -/
theorem star_gather [AddCommMonoid A] [StarAddMonoid A] {T : ι → Finset V} {h : ι → A}
    (ρ : Equiv.Perm ι) (hρT : ∀ i, T (ρ i) = T i) (hρ : ∀ i, h (ρ i) = star (h i)) :
    star (gather T h) = gather T h := by
  funext Z
  rw [Pi.star_apply, gather, star_sum]
  simp only [← hρ]
  exact sum_equiv ρ (by simp [hρT]) fun _ _ ↦ rfl

/-- The potential of two families is the sum of the potentials. -/
theorem gather_sumElim {κ : Type*} [Fintype κ] [AddCommMonoid A] (T : ι → Finset V)
    (T' : κ → Finset V) (h : ι → A) (h' : κ → A) :
    gather (Sum.elim T T') (Sum.elim h h') = gather T h + gather T' h' := by
  funext Z
  simp only [gather, Pi.add_apply, sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr!

/-- **The norm of the potential of a family**: if `Σ_{i : x ∈ T_i} u(T_i) e^{κ |T_i|} ‖h_i‖ ≤ B` at
every site `x`, then `‖Φ‖_{κ, u} ≤ B`. -/
theorem normLE_gather [NormedRing A] {T : ι → Finset V} {h : ι → A} {κ B : ℝ} {u : Finset V → ℝ}
    (hu : IsWeight u)
    (hB : ∀ x, ∑ i with x ∈ T i, u (T i) * (Real.exp (κ * #(T i)) * ‖h i‖) ≤ B) :
    NormLE κ (gather T h) B u := fun x Λ ↦ by
  have h0 : ∀ i, 0 ≤ u (T i) * (Real.exp (κ * #(T i)) * ‖h i‖) := fun i ↦
    mul_nonneg (hu.nonneg _) (by positivity)
  refine le_trans ?_ (hB x)
  calc _ ≤ ∑ Z ∈ Λ.powerset with x ∈ Z,
        ∑ i with T i = Z, u (T i) * (Real.exp (κ * #(T i)) * ‖h i‖) := by
        refine sum_le_sum fun Z _ ↦ ?_
        calc _ ≤ u Z * (Real.exp (κ * #Z) * ∑ i with T i = Z, ‖h i‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
                (Real.exp_pos _).le) (hu.nonneg Z)
          _ = _ := by
              rw [mul_sum, mul_sum]
              exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    _ = ∑ i with T i ∈ Λ.powerset.filter (x ∈ ·), u (T i) * (Real.exp (κ * #(T i)) * ‖h i‖) := by
        rw [← sum_fiberwise_of_maps_to (g := T) (t := Λ.powerset.filter (x ∈ ·))
          fun i hi ↦ (mem_filter.mp hi).2]
        refine sum_congr rfl fun Z hZ ↦ sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hi ↦ ⟨by rw [hi]; exact mem_filter.mp hZ, hi⟩, fun hi ↦ hi.2⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ i, (mem_filter.mp (mem_filter.mp hi).2).2⟩)
        fun i _ _ ↦ h0 i

/-- The norm of the potential of a family, for `localNorm` and the weight `1`. -/
theorem localNorm_gather_le [NormedRing A] {T : ι → Finset V} {h : ι → A} {κ B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ∑ i with x ∈ T i, Real.exp (κ * #(T i)) * ‖h i‖ ≤ B) :
    localNorm κ (gather T h) ≤ B :=
  (normLE_gather .one fun x ↦ by simpa using hB x).localNorm_le hB0

/-- **The contribution of a class of terms at a site**: if at most `g` terms have `x` in their
support, and these have at most `s` sites and norms at most `w`, then
`Σ_{i : x ∈ T_i} e^{κ |T_i|} ‖h_i‖ ≤ g e^{κ s} w`, for `κ ≥ 0`. -/
theorem sum_mem_support_le [SeminormedAddCommGroup A] {T : ι → Finset V} {h : ι → A} {κ w : ℝ}
    {g s : ℕ} (hκ : 0 ≤ κ) (hw : 0 ≤ w) {x : V} (hg : #{i | x ∈ T i} ≤ g)
    (hs : ∀ i, x ∈ T i → #(T i) ≤ s) (hh : ∀ i, x ∈ T i → ‖h i‖ ≤ w) :
    ∑ i with x ∈ T i, Real.exp (κ * #(T i)) * ‖h i‖ ≤ g * (Real.exp (κ * s) * w) := by
  have h1 : (#{i | x ∈ T i} : ℝ) ≤ g := by exact_mod_cast hg
  calc _ ≤ #{i | x ∈ T i} • (Real.exp (κ * s) * w) := sum_le_card_nsmul _ _ _ fun i hi ↦ by
        have hi := (mem_filter.mp hi).2
        have h2 : (#(T i) : ℝ) ≤ s := by exact_mod_cast hs i hi
        gcongr
        exact hh i hi
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr

end Potential

end ManyBody
