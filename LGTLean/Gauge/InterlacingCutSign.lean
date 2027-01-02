/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Interlacing
import LGTLean.Net.PairSign
import Mathlib.Analysis.Complex.Basic

/-!
# Factorization of the interlacing sign across a vertex cut

For a lattice `Λ` with ordered vertices and link parities `s : κ → ℂ` satisfying `s k ^ 2 = 1`,
the interlacing sign `(-1)^{q(p)}` of a configuration (`LGT.InterlacingSign.configSign`) factorizes
across any cut where the vertices of `A` precede all others into two `±1`-valued factors controlled
only by the parities of the links crossing `A` (`LGT.InterlacingSign.exists_configSign_eq_mul`).
-/

open ManyBody

noncomputable section

namespace LGT

namespace InterlacingSign

variable {κ m V E : Type*} [Fintype V] [LinearOrder V] [DecidableEq E] [Fintype E]

/-- **The sign of a configuration** of the links with the parities `s`: `(-1)^{q(p)}`. -/
def configSign (Λ : Lattice V E) (s : κ → ℂ) (k : E ⊕ V → κ × m) : ℂ :=
  pairSignValue Λ.interlacedPairs fun e ↦ s (k (.inl e)).1

/-- **The sign factorizes across a cut** in which the vertices of `A` come first: it is a function
of the configuration on one side and of the parities of the links between `A` and its complement
that belong to the other side, times a function with the roles of the sides exchanged. -/
theorem exists_configSign_eq_mul {Λ : Lattice V E} {s : κ → ℂ} (hsq : ∀ k, s k * s k = 1)
    {A : Finset V} (hA : ∀ x ∈ A, ∀ y ∉ A, x < y) {S : Finset (E ⊕ V)}
    (hS : ∀ e, .inl e ∈ S ↔ Λ.src e ∈ A) :
    ∃ (J K : Finset E) (β : ({e // e ∉ S} → κ × m) → K → Bool)
      (α : ({e // e ∈ S} → κ × m) → J → Bool) (u : ({e // e ∈ S} → κ × m) → (K → Bool) → ℂ)
      (v : ({e // e ∉ S} → κ × m) → (J → Bool) → ℂ),
      J.card + K.card = (Λ.crossing A).card ∧ (∀ x q, u x q * u x q = 1) ∧
        (∀ y q, v y q * v y q = 1) ∧ ∀ x y,
          configSign Λ s (fun e ↦ if h : e ∈ S then x ⟨e, h⟩ else y ⟨e, h⟩) =
            u x (β y) * v y (α x) := by
  classical
  have hsign : ∀ k, s k = 1 ∨ s k = -1 := fun k ↦ mul_self_eq_one_iff.1 (hsq k)
  -- the links from `A` to the complement, and from the complement to `A`
  let J := (Λ.crossing A).filter fun e ↦ Λ.src e ∈ A
  let K := (Λ.crossing A).filter fun e ↦ Λ.src e ∉ A
  let bit : Bool → ℂ := fun q ↦ if q then 1 else -1
  have hbit : ∀ q, bit q * bit q = 1 := fun q ↦ by cases q <;> simp [bit]
  have hbit' : ∀ k, bit (decide (s k = 1)) = s k := fun k ↦ by
    rcases hsign k with h | h
    · simp [bit, h]
    · have h1 : decide (s k = 1) = false := decide_eq_false (by rw [h]; norm_num)
      rw [h1, h]
      rfl
  -- the parities as seen from the two sides
  let σ : ({e // e ∈ S} → κ × m) → (K → Bool) → E → ℂ := fun x q e ↦
    if h : .inl e ∈ S then s (x ⟨.inl e, h⟩).1 else if h' : e ∈ K then bit (q ⟨e, h'⟩) else 1
  let σ' : ({e // e ∉ S} → κ × m) → (J → Bool) → E → ℂ := fun y q e ↦
    if h : .inl e ∉ S then s (y ⟨.inl e, h⟩).1 else if h' : e ∈ J then bit (q ⟨e, h'⟩) else 1
  have hσ : ∀ x q e, σ x q e * σ x q e = 1 := fun x q e ↦ by
    simp only [σ]
    split_ifs <;> first | exact hsq _ | exact hbit _ | exact one_mul 1
  have hσ' : ∀ y q e, σ' y q e * σ' y q e = 1 := fun y q e ↦ by
    simp only [σ']
    split_ifs <;> first | exact hsq _ | exact hbit _ | exact one_mul 1
  let β : ({e // e ∉ S} → κ × m) → K → Bool := fun y e ↦
    decide (s (y ⟨.inl e, fun h ↦ (Finset.mem_filter.1 e.property).2 ((hS _).1 h)⟩).1 = 1)
  let α : ({e // e ∈ S} → κ × m) → J → Bool := fun x e ↦
    decide (s (x ⟨.inl e, (hS _).2 (Finset.mem_filter.1 e.property).2⟩).1 = 1)
  let P : Sym2 E → Prop := fun p ↦ ∀ e ∈ p, Λ.src e ∈ A ∨ e ∈ K
  let u : ({e // e ∈ S} → κ × m) → (K → Bool) → ℂ := fun x q ↦
    pairSignValue (Λ.interlacedPairs.filter P) (σ x q)
  let v : ({e // e ∉ S} → κ × m) → (J → Bool) → ℂ := fun y q ↦
    pairSignValue (Λ.interlacedPairs.filter fun p ↦ ¬P p) (σ' y q)
  refine ⟨J, K, β, α, u, v, Finset.card_filter_add_card_filter_not _,
    fun x q ↦ pairSignValue_mul_self _ (hσ x q), fun y q ↦ pairSignValue_mul_self _ (hσ' y q),
    fun x y ↦ ?_⟩
  set k : E ⊕ V → κ × m := fun e ↦ if h : e ∈ S then x ⟨e, h⟩ else y ⟨e, h⟩ with hk
  have hσk : ∀ e, Λ.src e ∈ A ∨ e ∈ K → s (k (.inl e)).1 = σ x (β y) e := fun e he ↦ by
    by_cases h : .inl e ∈ S
    · simp only [hk, σ, dite_eq_left h]
    · have h' : e ∈ K := he.resolve_left fun h1 ↦ h ((hS e).2 h1)
      simp only [hk, σ, dite_eq_right h, dite_eq_left h', β, hbit']
  have hσk' : ∀ e, Λ.src e ∉ A ∨ e ∈ J → s (k (.inl e)).1 = σ' y (α x) e := fun e he ↦ by
    by_cases h : .inl e ∉ S
    · simp only [hk, σ', dite_eq_right h, dite_eq_left h]
    · have h' : e ∈ J := he.resolve_left fun h1 ↦ h fun h2 ↦ h1 ((hS e).1 h2)
      simp only [hk, σ', dite_eq_left (not_not.1 h), dite_eq_right h, dite_eq_left h', α, hbit']
  rw [configSign, pairSignValue, ← Finset.prod_filter_mul_prod_filter_not _ P]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
    (Finset.prod_congr rfl fun p hp ↦ ?_)
  · exact controlledValue_congr fun e he ↦ hσk e ((Finset.mem_filter.1 hp).2 e he)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    refine controlledValue_congr fun e he ↦ hσk' e ?_
    by_contra hne
    push Not at hne
    -- `e` lies inside `A`, and some link of the pair outside
    obtain ⟨e₂, he₂, h3⟩ : ∃ e₂ ∈ p, ¬(Λ.src e₂ ∈ A ∨ e₂ ∈ K) := by
      by_contra hcon
      exact hp2 fun e he ↦ by_contra fun h4 ↦ hcon ⟨e, he, h4⟩
    rw [not_or] at h3
    have h5 : Λ.dst e ∈ A := by
      by_contra h6
      exact hne.2 (Finset.mem_filter.2 ⟨Lattice.mem_crossing.2 (by tauto), hne.1⟩)
    have h7 : Λ.dst e₂ ∉ A := fun h6 ↦
      h3.2 (Finset.mem_filter.2 ⟨Lattice.mem_crossing.2 (by tauto), h3.1⟩)
    have h8 : p = s(e, e₂) := by
      have h9 : e ≠ e₂ := by rintro rfl; exact h3.1 hne.1
      exact (Sym2.mem_and_mem_iff h9).1 ⟨he, he₂⟩
    rw [h8, Lattice.mem_interlacedPairs] at hp1
    exact Lattice.notMem_interlaced hA hne.1 h5 h3.1 h7 hp1

end InterlacingSign

end LGT

end
