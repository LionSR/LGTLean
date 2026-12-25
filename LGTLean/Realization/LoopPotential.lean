/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterCircuit
import LGTLean.Realization.LoopOperator

/-!
# The magnetic energy of an infinite lattice

A locally finite family of closed paths on an infinite set `𝔼` of links is a
`LGT.LoopFamily 𝔼 P`: every link is on finitely many of the paths. For a unitary link variable `U`
(`LGT.IsUnitaryLink`) the magnetic energy `Σ_p (β_p tr W_p + β̄_p tr W_p†)` of the family is the
potential `LGT.LoopFamily.potential`, with the terms `LGT.loopOperator` on the links of the paths.
The part of it in a finite set `Λ` of links is the sum over the paths in `Λ`
(`LGT.LoopFamily.totalOn_potential`).

If every link is on at most `c` paths, with at most `q` steps each, whose links have distances `ρ`
that differ by at most `s`, and if the balls of `ρ` grow slowly, the potential has finite range with
the strength `2 n c B`, where `|β_p| ≤ B` (`LGT.LoopFamily.isFiniteRange`), and it raises the
heights of the links by at most one (`LGT.LoopFamily.isHeightStep`). The theorems of
`LGTLean.Net.FiniteRangeRegister` and `LGTLean.Net.RegisterCircuit` then hold for every coupling.
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT

/-- **A locally finite family of closed paths**, given by their steps, on a set of links that may be
infinite. No path visits a link twice. -/
structure LoopFamily (𝔼 P : Type*) [DecidableEq 𝔼] where
  /-- The steps of a path. -/
  steps : P → List (𝔼 × Bool)
  /-- No path visits a link twice. -/
  nodup : ∀ p, ((steps p).map Prod.fst).Nodup
  /-- Every path has a link. -/
  ne_nil : ∀ p, steps p ≠ []
  /-- The paths through a link. -/
  through : 𝔼 → Finset P
  /-- The paths through a link. -/
  mem_through : ∀ p x, p ∈ through x ↔ x ∈ loopLinks (steps p)

namespace LoopFamily

variable {𝔼 P κ M n : Type*} [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M] [Fintype n]
  [DecidableEq n] {b : Module.Basis κ ℂ M} {f : κ → ℕ} {U U' : Matrix n n (Module.End ℂ M)}
  (L : LoopFamily 𝔼 P) (β : P → ℂ)

open Classical in
/-- The paths with a link in `Λ`. -/
def meeting (Λ : Finset 𝔼) : Finset P := Λ.biUnion L.through

theorem mem_meeting {Λ : Finset 𝔼} {p : P} :
    p ∈ L.meeting Λ ↔ ∃ x ∈ Λ, x ∈ loopLinks (L.steps p) := by
  simp [meeting, L.mem_through]

theorem nonempty_links (p : P) : (loopLinks (L.steps p)).Nonempty := by
  obtain ⟨s, l, hs⟩ := List.exists_cons_of_ne_nil (L.ne_nil p)
  exact ⟨s.1, mem_loopLinks.2 ⟨s, hs ▸ List.mem_cons_self, rfl⟩⟩

variable (b U U') in
/-- **The magnetic energy as a potential**: the term of a finite set `Z` of links is the sum of
`β_p tr W_p + β̄_p tr W_p†` over the paths with the set `Z` of links. -/
def potential (Z : Finset 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  ∑ p ∈ L.meeting Z with loopLinks (L.steps p) = Z, loopOperator b U U' (β p) (L.steps p)

/-- **The magnetic energy of a finite set of links** is the sum over the paths in it. -/
theorem totalOn_potential (Λ : Finset 𝔼) : Potential.totalOn Λ (L.potential b U U' β) =
    ∑ p ∈ L.meeting Λ with loopLinks (L.steps p) ⊆ Λ, loopOperator b U U' (β p) (L.steps p) := by
  have h1 : ∀ Z ∈ Λ.powerset, L.potential b U U' β Z =
      ∑ p ∈ (L.meeting Λ).filter (fun p ↦ loopLinks (L.steps p) ⊆ Λ) with
        loopLinks (L.steps p) = Z, loopOperator b U U' (β p) (L.steps p) := fun Z hZ ↦ by
    refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, mem_meeting]
    constructor
    · rintro ⟨⟨x, hx, hx'⟩, rfl⟩
      exact ⟨⟨⟨x, Finset.mem_powerset.1 hZ hx, hx'⟩, Finset.mem_powerset.1 hZ⟩, rfl⟩
    · rintro ⟨-, rfl⟩
      obtain ⟨x, hx⟩ := L.nonempty_links p
      exact ⟨⟨x, hx, hx⟩, rfl⟩
  rw [Potential.totalOn, Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun p hp ↦
    Finset.mem_powerset.2 (Finset.mem_filter.1 hp).2) _

theorem potential_empty : L.potential b U U' β ∅ = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    have h1 := L.nonempty_links p
    rw [(Finset.mem_filter.1 hp).2] at h1
    exact (Finset.not_nonempty_empty h1).elim

/-- **The number of terms in a set of `n` links** is at most `c n`, if every link is on at most `c`
paths. -/
theorem card_activeRegions_le {c : ℕ} (hc : ∀ x, (L.through x).card ≤ c) (Λ : Finset 𝔼) :
    (activeRegions (L.potential b U U' β) Λ).card ≤ Λ.card * c := by
  classical
  have h1 : activeRegions (L.potential b U U' β) Λ ⊆
      (L.meeting Λ).image fun p ↦ loopLinks (L.steps p) := fun Z hZ ↦ by
    obtain ⟨hZ1, hZ2⟩ := Finset.mem_filter.1 hZ
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ2
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨x, hx, hx'⟩ := L.mem_meeting.1 hp1
    exact Finset.mem_image.2
      ⟨p, L.mem_meeting.2 ⟨x, Finset.mem_powerset.1 hZ1 hx, hx'⟩, hp2⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ hc x

variable (h : IsUnitaryLink b f U U')
include h

theorem star_potential : star (L.potential b U U' β) = L.potential b U U' β :=
  funext fun _ ↦ (star_sum _ _).trans
    (Finset.sum_congr rfl fun p _ ↦ h.isSelfAdjoint_loopOperator (β p) (L.steps p))

theorem isLocal_potential : Potential.IsLocal (configNet 𝔼 κ) (L.potential b U U' β) := fun Z ↦
  Subalgebra.sum_mem _ fun p hp ↦ by
    have := h.loopOperator_mem (β p) (L.steps p)
    rwa [(Finset.mem_filter.1 hp).2] at this

/-- **The magnetic energy raises the height of every link by at most one.** -/
theorem isHeightStep : IsHeightStep (fun _ : 𝔼 ↦ f) (L.potential b U U' β) := fun Z x N ψ hψ ↦ by
  rw [potential, sum_apply]
  exact Submodule.sum_mem _ fun p _ ↦ h.loopOperator_apply_mem (L.nodup p) (β p) x N hψ

theorem sum_norm_potential_le {c : ℕ} (hc : ∀ x, (L.through x).card ≤ c) {B : ℝ}
    (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) (Λ : Finset 𝔼) (x : 𝔼) :
    ∑ Z ∈ Λ.powerset with x ∈ Z, ‖L.potential b U U' β Z‖ ≤ 2 * Fintype.card n * c * B := by
  have h1 : ∀ Z ∈ Λ.powerset.filter fun Z ↦ x ∈ Z, ‖L.potential b U U' β Z‖ ≤
      ∑ p ∈ L.through x with loopLinks (L.steps p) = Z, 2 * Fintype.card n * B := fun Z hZ ↦ by
    have e : (L.meeting Z).filter (fun p ↦ loopLinks (L.steps p) = Z) =
        (L.through x).filter fun p ↦ loopLinks (L.steps p) = Z := Finset.ext fun p ↦ by
      simp only [Finset.mem_filter, mem_meeting, L.mem_through]
      constructor
      · rintro ⟨-, rfl⟩
        exact ⟨(Finset.mem_filter.1 hZ).2, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨x, hx, hx⟩, rfl⟩
    rw [potential, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    refine (h.norm_loopOperator_le (β p) (L.steps p)).trans ?_
    gcongr
    exact hB p
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (((L.through x).filter fun p ↦
      loopLinks (L.steps p) ∈ Λ.powerset.filter fun Z ↦ x ∈ Z).card : ℝ) ≤ c := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (hc x)
  calc _ ≤ (c : ℝ) * (2 * Fintype.card n * B) := by gcongr
    _ = _ := by ring

/-- **The magnetic energy has finite range**, for every coupling. -/
theorem isFiniteRange {c q s : ℕ} (hc : ∀ x, (L.through x).card ≤ c)
    (hq : ∀ p, (L.steps p).length ≤ q) {B : ℝ} (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) {ρ : 𝔼 → ℕ}
    (hs : ∀ p, ∀ x ∈ loopLinks (L.steps p), ∀ y ∈ loopLinks (L.steps p), ρ x ≤ ρ y + s) {K : ℝ}
    (hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x ≤ K) :
    IsFiniteRange (L.potential b U U' β) ρ s q (2 * Fintype.card n * c * B) K := by
  have h0 : ∀ Z, L.potential b U U' β Z ≠ 0 → ∃ p, loopLinks (L.steps p) = Z := fun Z hZ ↦ by
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  exact
    { star_eq := L.star_potential β h
      isLocal := L.isLocal_potential β h
      strength_nonneg := by positivity
      sum_le := L.sum_norm_potential_le β h hc hB hB0
      card_le := fun Z hZ ↦ by
        obtain ⟨p, rfl⟩ := h0 Z hZ
        exact (card_loopLinks_le _).trans (hq p)
      range := fun Z hZ ↦ by
        obtain ⟨p, rfl⟩ := h0 Z hZ
        exact hs p
      sum_weight_le := hK }

end LoopFamily

end LGT

end
