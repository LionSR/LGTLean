/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.DivergenceFree
import LGTLean.Gauge.Lattices.HypercubicBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fluxes with given charges on the hypercubic lattice

A flux on the links with given divergence `q` passes through every closed surface with a strength at
least that of the charge inside. If `δ` is an integer function of the vertices that changes by at
most one along a link, the surfaces between `δ ≤ r` and `δ ≥ r + 1` have no link in common, and

`Σ_r |Q_r| ≤ Σ_e |l_e|`, `Q_r` the charge in `δ ≤ r`

(`LGT.Lattice.sum_size_charge_le`), where `|·|` is any even subadditive function on the group of the
fluxes, for `ℤ_N` the distance from zero. On the open hypercubic lattice the distance
`Σ_i |x_i - y_i|` of two vertices, the number of links of a shortest path, is such a function
(`LGT.sumDist_step`). A flux from `x` to `y` of strength one that uses this number of links exists
(`LGT.exists_flux_sumDist`). A flux without divergence that is not zero uses at least four links
(`LGT.four_le_card_of_isDivergenceFree`).

## Main definitions

* `LGT.sumDist` — the distance `Σ_i |x_i - y_i|`.

## Main results

* `LGT.Lattice.sum_size_charge_le` — the flux through disjoint surfaces.
* `LGT.sumDist_step` — the distance changes by at most one along a link.
* `LGT.exists_flux_sumDist` — a flux along a shortest path.
* `LGT.four_le_card_of_isDivergenceFree` — closed fluxes use at least four links.
-/

open Finset

namespace LGT

namespace Lattice

variable {V E X : Type*} {Λ : Lattice V E} [DecidableEq V] [Fintype V] [Fintype E] [AddCommGroup X]

/-- **The flux through a surface**: the size of the charge in a set of vertices is at most the sum
of the sizes of the fluxes of the links that leave or enter the set. -/
theorem size_sum_divergence_le {N : X → ℕ} (h0 : N 0 = 0) (hadd : ∀ a b, N (a + b) ≤ N a + N b)
    (hneg : ∀ a, N (-a) = N a) (p : V → Prop) [DecidablePred p] (l : E → X) :
    N (∑ v with p v, Λ.divergence l v) ≤
      ∑ e, if (p (Λ.src e) ∧ ¬p (Λ.dst e)) ∨ (p (Λ.dst e) ∧ ¬p (Λ.src e)) then N (l e) else 0 := by
  have h1 := sum_zsmul_divergence (Λ := Λ) l fun v ↦ if p v then 1 else 0
  simp only [ite_smul, one_smul, zero_smul] at h1
  rw [sum_filter, h1]
  have h2 : ∀ s : Finset E, ∀ f : E → X, N (∑ e ∈ s, f e) ≤ ∑ e ∈ s, N (f e) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert e s he ih =>
      rw [sum_insert he, sum_insert he]
      exact (hadd _ _).trans (Nat.add_le_add_left ih _)
  refine (h2 _ _).trans (sum_le_sum fun e _ ↦ ?_)
  by_cases hs : p (Λ.src e) <;> by_cases hd : p (Λ.dst e) <;> simp [hs, hd, h0, hneg]

/-- **The flux through disjoint surfaces.** Let `δ` change by at most one along every link. Then
the sum over `r < R` of the sizes of the charges in `δ ≤ r` is at most the sum of the sizes of the
fluxes of all links. -/
theorem sum_size_charge_le {N : X → ℕ} (h0 : N 0 = 0) (hadd : ∀ a b, N (a + b) ≤ N a + N b)
    (hneg : ∀ a, N (-a) = N a) {δ : V → ℕ}
    (hδ : ∀ e, δ (Λ.src e) ≤ δ (Λ.dst e) + 1 ∧ δ (Λ.dst e) ≤ δ (Λ.src e) + 1) (R : ℕ) (l : E → X) :
    ∑ r ∈ range R, N (∑ v with δ v ≤ r, Λ.divergence l v) ≤ ∑ e, N (l e) := by
  refine (sum_le_sum fun r _ ↦ size_sum_divergence_le (Λ := Λ) h0 hadd hneg (fun v ↦ δ v ≤ r)
    l).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (card_le_one.2 ?_)).trans (Nat.one_mul _).le
  intro r hr r' hr'
  have h1 := (mem_filter.1 hr).2
  have h2 := (mem_filter.1 hr').2
  have h3 := hδ e
  omega

end Lattice

variable {L d : ℕ}

/-- The flow of a square is different from zero on at most four links. -/
theorem card_filter_flow_square_le (p : HypercubicOpenSquare L d) :
    (univ.filter fun e ↦ (hypercubicOpenSquare p).2.flow e ≠ 0).card ≤ 4 := by
  refine (card_le_card (t := {p.1.link₁, p.1.link₂, p.1.link₃, p.1.link₄}) fun e he ↦ ?_).trans
    card_le_four
  have h1 := (mem_filter.1 he).2
  refine by_contra fun h2 ↦ h1 ?_
  simp only [mem_insert, mem_singleton, not_or] at h2
  change (hypercubicOpenPlaquette p.1).flow e = 0
  rw [flow_hypercubicOpenPlaquette]
  simp [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]

/-- **The distance `Σ_i |x_i - y_i|`** of two vertices of the hypercubic lattice, the number of
links of a shortest path. -/
def sumDist (x y : Fin d → Fin L) : ℕ :=
  ∑ i, ((x i : ℤ) - (y i : ℤ)).natAbs

theorem sumDist_self (x : Fin d → Fin L) : sumDist x x = 0 := by simp [sumDist]

theorem sumDist_eq_zero_iff {x y : Fin d → Fin L} : sumDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ Fin.ext ?_, fun h ↦ h ▸ sumDist_self x⟩
  have h1 := (sum_eq_zero_iff.1 h) i (mem_univ i)
  omega

theorem sumDist_comm (x y : Fin d → Fin L) : sumDist x y = sumDist y x :=
  sum_congr rfl fun i _ ↦ by omega

theorem sumDist_step_eq (x y : Fin d → Fin L) (μ : Fin d) (hx : (x μ : ℕ) + 1 < L) :
    (sumDist (hypercubicOpenStep x μ hx) y : ℤ) - sumDist x y =
      ((x μ : ℤ) + 1 - y μ).natAbs - ((x μ : ℤ) - y μ).natAbs := by
  rw [sumDist, sumDist, ← add_sum_erase _ _ (mem_univ μ),
    ← add_sum_erase (a := μ) _ (fun i ↦ ((x i : ℤ) - (y i : ℤ)).natAbs) (mem_univ μ),
    sum_congr rfl fun i hi ↦ by rw [hypercubicOpenStep_of_ne _ _ (ne_of_mem_erase hi)],
    hypercubicOpenStep_self]
  push_cast
  ring

/-- The distance from a vertex changes by at most one along a link. -/
theorem sumDist_step (y : Fin d → Fin L) (e : HypercubicOpenLink L d) :
    sumDist ((hypercubicOpen L d).src e) y ≤ sumDist ((hypercubicOpen L d).dst e) y + 1 ∧
      sumDist ((hypercubicOpen L d).dst e) y ≤ sumDist ((hypercubicOpen L d).src e) y + 1 := by
  obtain ⟨⟨x, μ⟩, hx⟩ := e
  have h := sumDist_step_eq x y μ hx
  dsimp only at h ⊢
  omega

/-- A vertex different from `y` has a neighbour that is closer to `y`. -/
theorem exists_link_sumDist {x y : Fin d → Fin L} (h : x ≠ y) :
    ∃ e : HypercubicOpenLink L d,
      ((hypercubicOpen L d).src e = x ∧
        sumDist ((hypercubicOpen L d).dst e) y + 1 = sumDist x y) ∨
      ((hypercubicOpen L d).dst e = x ∧
        sumDist ((hypercubicOpen L d).src e) y + 1 = sumDist x y) := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 h
  have hμ' : (x μ : ℕ) ≠ y μ := fun h1 ↦ hμ (Fin.ext h1)
  rcases Nat.lt_or_gt_of_ne hμ' with h1 | h1
  · have hx : (x μ : ℕ) + 1 < L := by have := (y μ).2; omega
    refine ⟨⟨⟨x, μ⟩, hx⟩, Or.inl ⟨rfl, ?_⟩⟩
    have h2 := sumDist_step_eq x y μ hx
    change sumDist (hypercubicOpenStep x μ hx) y + 1 = _
    omega
  · set x' : Fin d → Fin L := Function.update x μ ⟨x μ - 1, by have := (x μ).2; omega⟩ with hx'
    have h3 : (x' μ : ℕ) = x μ - 1 := by rw [hx', Function.update_self]
    have hx : (x' μ : ℕ) + 1 < L := by have := (x μ).2; omega
    have h4 : hypercubicOpenStep x' μ hx = x := by
      funext i
      by_cases hi : i = μ
      · subst hi
        exact Fin.ext (by rw [hypercubicOpenStep_self, h3]; omega)
      · rw [hypercubicOpenStep_of_ne _ _ hi, hx', Function.update_of_ne hi]
    refine ⟨⟨⟨x', μ⟩, hx⟩, Or.inr ⟨h4, ?_⟩⟩
    have h2 := sumDist_step_eq x' y μ hx
    rw [h4] at h2
    change sumDist x' y + 1 = _
    omega

/-- **A flux along a shortest path**: for two vertices `x` and `y` there is a flux with values in
`{-1, 0, 1}` that is different from zero on `Σ_i |x_i - y_i|` links, with divergence one at `x` and
minus one at `y`. -/
theorem exists_flux_sumDist (x y : Fin d → Fin L) :
    ∃ l : HypercubicOpenLink L d → ℤ,
      (∀ v, (hypercubicOpen L d).divergence l v =
        (if x = v then 1 else 0) - if y = v then 1 else 0) ∧
      (∀ e, l e = 0 ∨ l e = 1 ∨ l e = -1) ∧
      (univ.filter fun e ↦ l e ≠ 0).card = sumDist x y ∧
      ∀ e, l e ≠ 0 → sumDist ((hypercubicOpen L d).src e) y ≤ sumDist x y ∧
        sumDist ((hypercubicOpen L d).dst e) y ≤ sumDist x y := by
  induction h : sumDist x y generalizing x with
  | zero =>
    obtain rfl := sumDist_eq_zero_iff.1 h
    exact ⟨0, fun v ↦ by simp, fun e ↦ Or.inl rfl, by simp, fun e he ↦ absurd rfl he⟩
  | succ R ih =>
    have hxy : x ≠ y := fun h1 ↦ by simp [h1, sumDist_self] at h
    obtain ⟨e₀, he₀⟩ := exists_link_sumDist hxy
    obtain ⟨x', s, hs, hx', hdiv, hbig⟩ : ∃ x' : Fin d → Fin L, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        sumDist x' y = R ∧
        (∀ v, (hypercubicOpen L d).divergence (Pi.single e₀ s) v =
          (if x = v then 1 else 0) - if x' = v then 1 else 0) ∧
        (sumDist ((hypercubicOpen L d).src e₀) y = R + 1 ∧
            sumDist ((hypercubicOpen L d).dst e₀) y ≤ R + 1 ∨
          sumDist ((hypercubicOpen L d).dst e₀) y = R + 1 ∧
            sumDist ((hypercubicOpen L d).src e₀) y ≤ R + 1) := by
      rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(hypercubicOpen L d).dst e₀, 1, Or.inl rfl, by omega, fun v ↦ by
          rw [Lattice.divergence_single, h1], Or.inl ?_⟩
        rw [h1]
        omega
      · refine ⟨(hypercubicOpen L d).src e₀, -1, Or.inr rfl, by omega, fun v ↦ ?_, Or.inr ?_⟩
        · rw [Lattice.divergence_single, h1]
          split_ifs <;> simp
        · rw [h1]
          omega
    obtain ⟨l, h1, h2, h3, h4⟩ := ih x' hx'
    have h5 : l e₀ = 0 := by
      by_contra h6
      have h7 := h4 e₀ h6
      omega
    have hs0 : s ≠ 0 := by omega
    have h6 : ∀ e, (Pi.single e₀ s + l : HypercubicOpenLink L d → ℤ) e =
        if e = e₀ then s else l e := fun e ↦ by
      rw [Pi.add_apply, Pi.single_apply]
      split_ifs with he
      · rw [he, h5, add_zero]
      · rw [zero_add]
    refine ⟨Pi.single e₀ s + l, fun v ↦ ?_, fun e ↦ ?_, ?_, fun e he ↦ ?_⟩
    · rw [Lattice.divergence_add, hdiv, h1]
      ring
    · rw [h6]
      split_ifs
      · exact Or.inr hs
      · exact h2 e
    · have h7 : (univ.filter fun e ↦ (Pi.single e₀ s + l : HypercubicOpenLink L d → ℤ) e ≠ 0) =
          insert e₀ (univ.filter fun e ↦ l e ≠ 0) := by
        ext e
        rw [mem_filter, mem_insert, mem_filter, h6]
        by_cases he : e = e₀ <;> simp [he, hs0]
      rw [h7, card_insert_of_notMem (by simp [h5]), h3]
    · rw [h6] at he
      split_ifs at he with he'
      · subst he'
        omega
      · have h7 := h4 e he
        omega

/-! ### Closed fluxes -/

/-- **A flux without divergence uses at least four links** of the open hypercubic lattice, or is
zero. The fluxes have values in any commutative group. -/
theorem four_le_card_of_isDivergenceFree {X : Type*} [AddCommGroup X] [DecidableEq X]
    {l : HypercubicOpenLink L d → X} (hl : (hypercubicOpen L d).IsDivergenceFree l) (h0 : l ≠ 0) :
    4 ≤ (univ.filter fun e ↦ l e ≠ 0).card := by
  have hb := hl.isBridgeless
  -- a second link with flux in the same direction
  have h1 : ∀ e : HypercubicOpenLink L d, l e ≠ 0 → ∃ e', e' ≠ e ∧ l e' ≠ 0 ∧ e'.1.2 = e.1.2 := by
    rintro ⟨⟨x, μ⟩, hx⟩ he
    obtain ⟨⟨⟨x', μ'⟩, hx'⟩, h2, h3, h4⟩ := hb (fun z ↦ (z μ : ℕ) ≤ x μ) ⟨⟨x, μ⟩, hx⟩ he (by
      change ¬((x μ : ℕ) ≤ x μ ↔ ((hypercubicOpenStep x μ hx μ : Fin L) : ℕ) ≤ x μ)
      rw [hypercubicOpenStep_self]
      omega)
    refine ⟨_, h2, h3, ?_⟩
    by_contra h5
    refine h4 ?_
    change ((x' μ : ℕ) ≤ x μ ↔ ((hypercubicOpenStep x' μ' hx' μ : Fin L) : ℕ) ≤ x μ)
    rw [hypercubicOpenStep_of_ne _ _ (Ne.symm h5)]
  -- a link with flux in another direction
  have h2 : ∀ e : HypercubicOpenLink L d, l e ≠ 0 → ∃ e', l e' ≠ 0 ∧ e'.1.2 ≠ e.1.2 := by
    rintro ⟨⟨x, μ⟩, hx⟩ he
    obtain ⟨⟨⟨x', μ'⟩, hx'⟩, h2, h3, h4⟩ := hb
      (fun z ↦ (∀ i, i ≠ μ → z i = x i) ∧ (z μ : ℕ) ≤ x μ) ⟨⟨x, μ⟩, hx⟩ he (by
        change ¬((∀ i, i ≠ μ → x i = x i) ∧ (x μ : ℕ) ≤ x μ ↔ (∀ i, i ≠ μ →
          hypercubicOpenStep x μ hx i = x i) ∧ ((hypercubicOpenStep x μ hx μ : Fin L) : ℕ) ≤ x μ)
        rw [hypercubicOpenStep_self]
        exact fun h ↦ absurd (h.1 ⟨fun _ _ ↦ rfl, le_rfl⟩).2 (by omega))
    refine ⟨_, h3, fun h5 ↦ ?_⟩
    change μ' = μ at h5
    subst h5
    refine h4 ?_
    change (∀ i, i ≠ μ' → x' i = x i) ∧ (x' μ' : ℕ) ≤ x μ' ↔ (∀ i, i ≠ μ' →
      hypercubicOpenStep x' μ' hx' i = x i) ∧
        ((hypercubicOpenStep x' μ' hx' μ' : Fin L) : ℕ) ≤ x μ'
    rw [hypercubicOpenStep_self]
    have h6 : (∀ i, i ≠ μ' → hypercubicOpenStep x' μ' hx' i = x i) ↔ ∀ i, i ≠ μ' → x' i = x i :=
      forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hypercubicOpenStep_of_ne _ _ hi]
    rw [h6]
    refine and_congr_right fun h7 ↦ ⟨fun h8 ↦ ?_, fun h8 ↦ by omega⟩
    by_contra h9
    refine h2 (Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl))
    by_cases hi : i = μ'
    · subst hi
      exact Fin.ext (by dsimp only; omega)
    · exact h7 i hi
  obtain ⟨e₁, he₁⟩ := Function.ne_iff.1 h0
  obtain ⟨e₂, h21, he₂, hd₂⟩ := h1 e₁ he₁
  obtain ⟨e₃, he₃, hd₃⟩ := h2 e₁ he₁
  obtain ⟨e₄, h43, he₄, hd₄⟩ := h1 e₃ he₃
  have h31 : e₃ ≠ e₁ := fun h ↦ hd₃ (by rw [h])
  have h32 : e₃ ≠ e₂ := fun h ↦ hd₃ (by rw [h, hd₂])
  have h41 : e₄ ≠ e₁ := fun h ↦ hd₃ (by rw [← hd₄, h])
  have h42 : e₄ ≠ e₂ := fun h ↦ hd₃ (by rw [← hd₄, h, hd₂])
  have h5 : ({e₁, e₂, e₃, e₄} : Finset (HypercubicOpenLink L d)) ⊆
      univ.filter fun e ↦ l e ≠ 0 := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simpa
  refine le_trans (le_of_eq ?_) (card_le_card h5)
  rw [card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm]),
    card_insert_of_notMem (by simp [h32.symm, h42.symm]),
    card_insert_of_notMem (by simp [h43.symm]), card_singleton]

end LGT
