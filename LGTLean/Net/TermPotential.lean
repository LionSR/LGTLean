/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteRangeRegister

/-!
# The potential of a family of local terms

A Hamiltonian on a lattice is a sum of terms `A_v` with supports `T_v`, for example the plaquettes
and the vertices of `ℤ²`. If `v` can be read off from one site of its support, the potential
`Φ_Z = Σ_{v : T_v = Z} A_v` is a finite sum for infinitely many terms also
(`ManyBody.Potential.ofTerms`).

* `ManyBody.Potential.totalOn_ofTerms`: the operator in a region is the sum of the terms whose
  support lies in the region.
* `ManyBody.IsFiniteRange.ofTerms`, `ManyBody.IsFiniteRange.add`: the potential has a finite range
  if the terms are bounded, small, and every site is in at most `m` supports.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 κ V : Type*} [DecidableEq 𝔼] [DecidableEq V]

namespace Potential

variable {A : Type*} [AddCommMonoid A]

/-- **The potential of the terms `A_v` with the supports `T_v`**: `Φ_Z = Σ_{v : T_v = Z} A_v`. The
sum is over the values of `site` on `Z`, so that only the terms with `v = site e` for an `e ∈ T_v`
occur. -/
def ofTerms (site : 𝔼 → V) (T : V → Finset 𝔼) (f : V → A) (Z : Finset 𝔼) : A :=
  ∑ v ∈ Z.image site with T v = Z, f v

/-- **The operator in a region** is the sum of the terms with a support in the region. -/
theorem totalOn_ofTerms {site : 𝔼 → V} {T : V → Finset 𝔼} (f : V → A) {Λ : Finset 𝔼} {W : Finset V}
    (hW : ∀ v, v ∈ W ↔ T v ⊆ Λ ∧ v ∈ (T v).image site) :
    totalOn Λ (ofTerms site T f) = ∑ v ∈ W, f v := by
  have h1 : ∀ Z ∈ Λ.powerset, ofTerms site T f Z = ∑ v ∈ W, if T v = Z then f v else 0 :=
    fun Z hZ ↦ by
      rw [ofTerms, ← sum_filter]
      refine sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
      rw [mem_filter, mem_filter, hW]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨⟨mem_powerset.1 hZ, h⟩, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨h.2, rfl⟩
  rw [totalOn, sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [sum_ite_eq, ite_eq_left (mem_powerset.2 ((hW v).1 hv).1)]

/-- Terms with the same supports and values near `Z` define the same term `Φ_Z`. -/
theorem ofTerms_congr {site : 𝔼 → V} {T T' : V → Finset 𝔼} {f f' : V → A} {Z : Finset 𝔼}
    (h : ∀ e ∈ Z, T (site e) = T' (site e) ∧ f (site e) = f' (site e)) :
    ofTerms site T f Z = ofTerms site T' f' Z := by
  have h1 : ∀ v ∈ Z.image site, T v = T' v ∧ f v = f' v := fun v hv ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    exact h e he
  refine sum_congr (filter_congr fun v hv ↦ by rw [(h1 v hv).1]) fun v hv ↦ ?_
  exact (h1 v (mem_filter.1 hv).1).2

end Potential

namespace IsFiniteRange

variable {ρ : 𝔼 → ℕ} {s q : ℕ} {χ χ' K : ℝ}

/-- The sum of two potentials of finite range. -/
theorem add {Φ Ψ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (h : IsFiniteRange Φ ρ s q χ K)
    (h' : IsFiniteRange Ψ ρ s q χ' K) : IsFiniteRange (Φ + Ψ) ρ s q (χ + χ') K := by
  have hne : ∀ Z, (Φ + Ψ) Z ≠ 0 → Φ Z ≠ 0 ∨ Ψ Z ≠ 0 := fun Z hZ ↦ by
    by_contra hcon
    push Not at hcon
    exact hZ (by rw [Pi.add_apply, hcon.1, hcon.2, add_zero])
  refine ⟨by rw [star_add, h.star_eq, h'.star_eq], fun Z ↦ add_mem (h.isLocal Z) (h'.isLocal Z),
    add_nonneg h.strength_nonneg h'.strength_nonneg, fun Λ x ↦ ?_, fun Z hZ ↦ ?_, fun Z hZ ↦ ?_,
    h.sum_weight_le⟩
  · refine (sum_le_sum fun Z _ ↦ norm_add_le (Φ Z) (Ψ Z)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (h.sum_le Λ x) (h'.sum_le Λ x)
  · exact (hne Z hZ).elim (h.card_le Z) (h'.card_le Z)
  · exact (hne Z hZ).elim (h.range Z) (h'.range Z)

/-- **The potential of a family of bounded terms** has a finite range, if every site is in at most
`m` supports, a support has at most `q` sites, and the values of `ρ` on it differ by at most `s`. -/
theorem ofTerms {site : 𝔼 → V} {T : V → Finset 𝔼} {f : V → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hf : ∀ v, star (f v) = f v) (hfT : ∀ v, f v ∈ (configNet 𝔼 κ).region (T v)) {a : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ v, ‖f v‖ ≤ a) {m : ℕ} {C : 𝔼 → Finset V} (hC : ∀ x, (C x).card ≤ m)
    (hTC : ∀ v, ∀ x ∈ T v, v ∈ C x) (hTq : ∀ v, (T v).card ≤ q)
    (hTs : ∀ v, ∀ x ∈ T v, ∀ y ∈ T v, ρ x ≤ ρ y + s)
    (hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x ≤ K) :
    IsFiniteRange (Potential.ofTerms site T f) ρ s q (m * a) K := by
  have hne : ∀ Z, Potential.ofTerms site T f Z ≠ 0 → ∃ v, T v = Z := fun Z hZ ↦ by
    by_contra hcon
    push Not at hcon
    exact hZ (by rw [Potential.ofTerms, filter_false_of_mem fun v _ ↦ hcon v, sum_empty])
  refine ⟨funext fun Z ↦ ?_, fun Z ↦ sum_mem fun v hv ↦ ?_, by positivity, fun Λ x ↦ ?_,
    fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, hK⟩
  · rw [Pi.star_apply, Potential.ofTerms, star_sum]
    exact sum_congr rfl fun v _ ↦ hf v
  · rw [← (mem_filter.1 hv).2]
    exact hfT v
  · calc ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Potential.ofTerms site T f Z‖
        ≤ ∑ Z ∈ Λ.powerset with x ∈ Z, ∑ v ∈ C x, if T v = Z then a else 0 := by
          refine sum_le_sum fun Z hZ ↦ ?_
          refine (norm_sum_le _ _).trans ?_
          rw [← sum_filter]
          refine (sum_le_sum fun v _ ↦ hfa v).trans (sum_le_sum_of_subset_of_nonneg
            (fun v hv ↦ ?_) fun _ _ _ ↦ ha)
          obtain ⟨-, hv⟩ := mem_filter.1 hv
          exact mem_filter.2 ⟨hTC v x (hv ▸ (mem_filter.1 hZ).2), hv⟩
      _ = ∑ v ∈ C x, ∑ Z ∈ Λ.powerset with x ∈ Z, if T v = Z then a else 0 := sum_comm
      _ ≤ ∑ _v ∈ C x, a := sum_le_sum fun v _ ↦ by
          rw [sum_ite_eq]
          split_ifs
          exacts [le_rfl, ha]
      _ = (C x).card * a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * a := by gcongr; exact hC x
  · obtain ⟨v, rfl⟩ := hne Z hZ
    exact hTq v
  · obtain ⟨v, rfl⟩ := hne Z hZ
    exact hTs v

end IsFiniteRange

end ManyBody

end
