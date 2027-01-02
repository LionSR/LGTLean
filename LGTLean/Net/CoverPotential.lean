/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteRangeRegister

/-!
# The potential of a locally finite family of terms

Let `A_v` be terms with the supports `T_v`, finite sets of sites, such that the terms at a site `x`
belong to a finite set `C x`. Then `Φ_Z = Σ_{v : T_v = Z} A_v` is a potential
(`ManyBody.Potential.ofCover`). In `LGTLean/Net/TermPotential.lean` every term belongs to one of its
sites; here a site can have many terms, such as a link of the lattice `ℤ^d` in many plaquettes.

* `ManyBody.Potential.totalOn_ofCover`: the operator in a region is the sum of the terms with a
  support in the region.
* `ManyBody.Potential.ofCover_congr`: two families that agree near `Z` have the same term `Φ_Z`.
* `ManyBody.IsFiniteRange.ofCover`: bounded terms with bounded supports give a potential of finite
  range.
-/

open Finset

noncomputable section

namespace ManyBody

variable {𝔼 κ V : Type*} [DecidableEq 𝔼] [DecidableEq V]

namespace Potential

variable {A : Type*} [AddCommMonoid A]

/-- **The potential of the terms `A_v` with the supports `T_v`**: `Φ_Z = Σ_{v : T_v = Z} A_v`. -/
def ofCover (C : 𝔼 → Finset V) (T : V → Finset 𝔼) (f : V → A) (Z : Finset 𝔼) : A :=
  ∑ v ∈ Z.biUnion C with T v = Z, f v

/-- **The operator in a region** is the sum of the terms with a support in the region. -/
theorem totalOn_ofCover {C : 𝔼 → Finset V} {T : V → Finset 𝔼} (f : V → A)
    (hC : ∀ v, ∀ x ∈ T v, v ∈ C x) (hT : ∀ v, (T v).Nonempty) {Λ : Finset 𝔼} {W : Finset V}
    (hW : ∀ v, v ∈ W ↔ T v ⊆ Λ) : totalOn Λ (ofCover C T f) = ∑ v ∈ W, f v := by
  have h1 : ∀ Z ∈ Λ.powerset, ofCover C T f Z = ∑ v ∈ W, if T v = Z then f v else 0 :=
    fun Z hZ ↦ by
      rw [ofCover, ← sum_filter]
      refine sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
      rw [mem_filter, mem_filter, hW]
      constructor
      · rintro ⟨-, rfl⟩
        exact ⟨mem_powerset.1 hZ, rfl⟩
      · rintro ⟨-, rfl⟩
        obtain ⟨x, hx⟩ := hT v
        exact ⟨mem_biUnion.2 ⟨x, hx, hC v x hx⟩, rfl⟩
  rw [totalOn, sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [sum_ite_eq, ite_eq_left (mem_powerset.2 ((hW v).1 hv))]

/-- Families that agree near `Z` define the same term `Φ_Z`. -/
theorem ofCover_congr {C C' : 𝔼 → Finset V} {T T' : V → Finset 𝔼} {f f' : V → A} {Z : Finset 𝔼}
    (h : ∀ x ∈ Z, C x = C' x ∧ ∀ v ∈ C x, T v = T' v ∧ f v = f' v) :
    ofCover C T f Z = ofCover C' T' f' Z := by
  have h0 : Z.biUnion C = Z.biUnion C' := biUnion_congr rfl fun x hx ↦ (h x hx).1
  have h1 : ∀ v ∈ Z.biUnion C, T v = T' v ∧ f v = f' v := fun v hv ↦ by
    obtain ⟨x, hx, hv⟩ := mem_biUnion.1 hv
    exact (h x hx).2 v hv
  rw [ofCover, ofCover, ← h0]
  refine sum_congr (filter_congr fun v hv ↦ by rw [(h1 v hv).1]) fun v hv ↦ ?_
  exact (h1 v (mem_filter.1 hv).1).2

end Potential

/-- **The potential of a family of bounded terms** has a finite range, if every site is in at most
`m` supports, a support has at most `q` sites, and the values of `ρ` on it differ by at most `s`. -/
theorem IsFiniteRange.ofCover {ρ : 𝔼 → ℕ} {s q : ℕ} {K : ℝ} {C : 𝔼 → Finset V}
    {T : V → Finset 𝔼} {f : V → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hf : ∀ v, star (f v) = f v) (hfT : ∀ v, f v ∈ (configNet 𝔼 κ).region (T v)) {a : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ v, ‖f v‖ ≤ a) {m : ℕ} (hCm : ∀ x, #(C x) ≤ m)
    (hC : ∀ v, ∀ x ∈ T v, v ∈ C x) (hTq : ∀ v, #(T v) ≤ q)
    (hTs : ∀ v, ∀ x ∈ T v, ∀ y ∈ T v, ρ x ≤ ρ y + s)
    (hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x ≤ K) :
    IsFiniteRange (Potential.ofCover C T f) ρ s q (m * a) K := by
  have hne : ∀ Z, Potential.ofCover C T f Z ≠ 0 → ∃ v, T v = Z := fun Z hZ ↦ by
    by_contra hcon
    push Not at hcon
    exact hZ (by rw [Potential.ofCover, filter_false_of_mem fun v _ ↦ hcon v, sum_empty])
  refine ⟨funext fun Z ↦ ?_, fun Z ↦ sum_mem fun v hv ↦ ?_, by positivity, fun Λ x ↦ ?_,
    fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, hK⟩
  · rw [Pi.star_apply, Potential.ofCover, star_sum]
    exact sum_congr rfl fun v _ ↦ hf v
  · rw [← (mem_filter.1 hv).2]
    exact hfT v
  · calc ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Potential.ofCover C T f Z‖
        ≤ ∑ Z ∈ Λ.powerset with x ∈ Z, ∑ v ∈ C x, if T v = Z then a else 0 := by
          refine sum_le_sum fun Z hZ ↦ ?_
          refine (norm_sum_le _ _).trans ?_
          rw [← sum_filter]
          refine (sum_le_sum fun v _ ↦ hfa v).trans (sum_le_sum_of_subset_of_nonneg
            (fun v hv ↦ ?_) fun _ _ _ ↦ ha)
          obtain ⟨-, hv⟩ := mem_filter.1 hv
          exact mem_filter.2 ⟨hC v x (hv ▸ (mem_filter.1 hZ).2), hv⟩
      _ = ∑ v ∈ C x, ∑ Z ∈ Λ.powerset with x ∈ Z, if T v = Z then a else 0 := sum_comm
      _ ≤ ∑ _v ∈ C x, a := sum_le_sum fun v _ ↦ by
          rw [sum_ite_eq]
          split_ifs
          exacts [le_rfl, ha]
      _ = #(C x) * a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * a := by gcongr; exact hCm x
  · obtain ⟨v, rfl⟩ := hne Z hZ
    exact hTq v
  · obtain ⟨v, rfl⟩ := hne Z hZ
    exact hTs v

end ManyBody

end
