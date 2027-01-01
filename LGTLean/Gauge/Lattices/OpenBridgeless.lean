/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.SquareRectangle

/-!
# The shortest closed flux on open lattices

A nonempty set of links in which every cut of the vertices is crossed at least twice, or not at
all, such as the support of a closed electric flux, has at least four links on the open rectangle
and on the open hypercubic lattice in any dimension. A link `e` of the direction `μ` is the only
link of its direction across the cut that consists of the half line behind it, so this cut is
crossed by a link of another direction; and the cut by the hyperplane through `e` is crossed by
links of the direction `μ` only, so there are two links in each of two directions. On the torus,
where the flux may also wind around the lattice, the statement is
`LGT.four_le_card_of_isBridgeless`.

## Main results

* `LGT.Lattice.four_le_card_of_cuts` — the statement for a lattice with such cuts.
* `LGT.four_le_card_rectangle`, `LGT.four_le_card_hypercubicOpen` — the two lattices.
-/

open Finset

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E}

/-- **At least four links**: let every link `e` have a cut that separates its ends and the ends of
no other link of the same direction, and a cut that separates its ends and only the ends of links
of the same direction. Then a nonempty bridgeless set of links has at least four links. -/
theorem four_le_card_of_cuts [Fintype E] {D : Type*} (dir : E → D)
    (h₁ : ∀ e, ∃ A : V → Prop, ¬ (A (Λ.src e) ↔ A (Λ.dst e)) ∧
      ∀ e', dir e' = dir e → ¬ (A (Λ.src e') ↔ A (Λ.dst e')) → e' = e)
    (h₂ : ∀ e, ∃ A : V → Prop, ¬ (A (Λ.src e) ↔ A (Λ.dst e)) ∧
      ∀ e', ¬ (A (Λ.src e') ↔ A (Λ.dst e')) → dir e' = dir e)
    {c : E → Prop} [DecidablePred c] (hc : Λ.IsBridgeless c) (hne : ∃ e, c e) :
    4 ≤ #{e | c e} := by
  classical
  obtain ⟨e, he⟩ := hne
  obtain ⟨A, hA, hA'⟩ := h₁ e
  obtain ⟨e', hne', he', hs'⟩ := hc A e he hA
  have hd : dir e' ≠ dir e := fun h ↦ hne' (hA' e' h hs')
  have htwo : ∀ e, c e → ∃ e₂, e₂ ≠ e ∧ c e₂ ∧ dir e₂ = dir e := fun e he ↦ by
    obtain ⟨A, hA, hA'⟩ := h₂ e
    obtain ⟨e₂, h1, h2, h3⟩ := hc A e he hA
    exact ⟨e₂, h1, h2, hA' e₂ h3⟩
  obtain ⟨f, hf, hcf, hdf⟩ := htwo e he
  obtain ⟨f', hf', hcf', hdf'⟩ := htwo e' he'
  have hcard : #({e, f, e', f'} : Finset E) = 4 := by
    have h1 : e ≠ e' := fun h ↦ hd (by rw [h])
    have h2 : e ≠ f' := fun h ↦ hd (by rw [← hdf', ← h])
    have h3 : f ≠ e' := fun h ↦ hd (by rw [← h, hdf])
    have h4 : f ≠ f' := fun h ↦ hd (by rw [← hdf', ← h, hdf])
    rw [card_insert_of_notMem (by simp [hf.symm, h1, h2]),
      card_insert_of_notMem (by simp [h3, h4]), card_pair hf'.symm]
  rw [← hcard]
  refine card_le_card fun x hx ↦ ?_
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [*]

end Lattice

/-- **A nonempty bridgeless set of links of the open rectangle has at least four links.** -/
theorem four_le_card_rectangle {m n : ℕ} {c : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → Prop}
    [DecidablePred c] (hc : (squareRectangle m n).IsBridgeless c) (hne : ∃ e, c e) :
    4 ≤ #{e | c e} := by
  refine Lattice.four_le_card_of_cuts (Λ := squareRectangle m n) Sum.isLeft ?_ ?_ hc hne
  · rintro (⟨i, b⟩ | ⟨a, j⟩)
    · refine ⟨fun v ↦ v.2 = b ∧ (v.1 : ℕ) ≤ i, by simp, ?_⟩
      rintro (⟨i', b'⟩ | ⟨a', j'⟩) hd hs
      · simp only [Fin.val_castSucc, Fin.val_succ] at hs
        have : b' = b := by by_contra h; simp [h] at hs
        subst this
        rw [show i' = i from Fin.ext (by simp only [true_and] at hs; omega)]
      · simp at hd
    · refine ⟨fun v ↦ v.1 = a ∧ (v.2 : ℕ) ≤ j, by simp, ?_⟩
      rintro (⟨i', b'⟩ | ⟨a', j'⟩) hd hs
      · simp at hd
      · simp only [Fin.val_castSucc, Fin.val_succ] at hs
        have : a' = a := by by_contra h; simp [h] at hs
        subst this
        rw [show j' = j from Fin.ext (by simp only [true_and] at hs; omega)]
  · rintro (⟨i, b⟩ | ⟨a, j⟩)
    · refine ⟨fun v ↦ (v.1 : ℕ) ≤ i, by simp, ?_⟩
      rintro (⟨i', b'⟩ | ⟨a', j'⟩) hs
      · rfl
      · simp at hs
    · refine ⟨fun v ↦ (v.2 : ℕ) ≤ j, by simp, ?_⟩
      rintro (⟨i', b'⟩ | ⟨a', j'⟩) hs
      · simp at hs
      · rfl

/-- **A nonempty bridgeless set of links of the open hypercubic lattice has at least four
links**, in every dimension. -/
theorem four_le_card_hypercubicOpen {d L : ℕ} {c : HypercubicOpenLink L d → Prop}
    [DecidablePred c] (hc : (hypercubicOpen L d).IsBridgeless c) (hne : ∃ e, c e) :
    4 ≤ #{e | c e} := by
  refine Lattice.four_le_card_of_cuts (Λ := hypercubicOpen L d) (fun e ↦ e.val.2) ?_ ?_ hc hne
  · rintro ⟨⟨x, μ⟩, hx⟩
    refine ⟨fun y ↦ (∀ ν, ν ≠ μ → y ν = x ν) ∧ (y μ : ℕ) ≤ x μ, ?_, ?_⟩
    · simp
    · rintro ⟨⟨x', μ'⟩, hx'⟩ hd hs
      obtain rfl : μ' = μ := hd
      have h1 : (∀ ν, ν ≠ μ' → hypercubicOpenStep x' μ' hx' ν = x ν) ↔
          ∀ ν, ν ≠ μ' → x' ν = x ν :=
        forall₂_congr fun ν hν ↦ by rw [hypercubicOpenStep_of_ne _ _ hν]
      simp only [h1, hypercubicOpenStep_self] at hs
      have h2 : ∀ ν, ν ≠ μ' → x' ν = x ν := by
        by_contra h
        exact hs ⟨fun h' ↦ (h h'.1).elim, fun h' ↦ (h h'.1).elim⟩
      have h3 : x' = x := funext fun ν ↦ by
        by_cases hν : ν = μ'
        · subst hν
          have h4 : ¬ ((x' ν : ℕ) ≤ x ν ↔ (x' ν : ℕ) + 1 ≤ x ν) := fun h ↦
            hs (and_congr_right fun _ ↦ h)
          exact Fin.ext (by omega)
        · exact h2 ν hν
      subst h3
      rfl
  · rintro ⟨⟨x, μ⟩, hx⟩
    refine ⟨fun y ↦ (y μ : ℕ) ≤ x μ, by simp, ?_⟩
    rintro ⟨⟨x', μ'⟩, hx'⟩ hs
    by_contra hd
    exact hs (by dsimp only; rw [hypercubicOpenStep_of_ne _ _ fun h ↦ hd h.symm])

end LGT
