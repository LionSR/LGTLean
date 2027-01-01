/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringEnergy
import LGTLean.Reduction.ColumnReach

/-!
# The energies that a hop on a link can reach

The estimates of the block-diagonalization sum the norms of the blocks of an operator over the
values of the energies after its action. An operator that acts on one link and its two ends, and
that reaches at most `M'` representations of the link from a given one, reaches at most
`8 M' |m|²` values of the energies `LGT.YangMills.MatterSites.stringEnergy` from given ones, where
`|m|` is the number of the states of the matter at a vertex
(`LGT.YangMills.MatterSites.hasColumn_of_link`). Here it is essential that the energies separate the
representations: one value of the electric energy can belong to many of them.
-/

open Matrix ManyBody Module LGT.PatternGap LGT.ProductVacuum LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {ι : Type*} {d : ι → Type*} {m : Type*} [Fintype m] {L : ℕ} {C ℓ : ι → ℝ}
  {δ : Fin (L + 1) → m → ℝ} {o : Σ J, d J × d J} {μ₀ : m} {A : ι} {x y : ℕ} {a M J W : ℝ}
  {X : Finset (Fin L ⊕ Fin (L + 1))}
  {T : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}

open Classical in
/-- The energies of the parts of a link with the representation `K`. -/
private def linkPart (C ℓ : ι → ℝ) (A : ι) (x y : ℕ) (a W : ℝ) (e : Fin L) (K : ι) :
    Option Bool → ℝ
  | none => if (x ≤ e ∧ (e : ℕ) < y) ∧ K = A then 0 else a * ℓ K
  | some false => if (x ≤ e ∧ (e : ℕ) < y) ∧ K = A then a * C A / W else 0
  | some true => if (x ≤ e ∧ (e : ℕ) < y) ∧ K = A then 0 else a * (C K - ℓ K)

private theorem stringEnergy_link (e : Fin L) (t : Option Bool)
    (z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m) :
    stringEnergy C ℓ δ o μ₀ A x y a M J W (.inl (e, t)) z =
      linkPart C ℓ A x y a W e (z (.inl e)).1.1 t := by
  rcases t with _ | _ | _ <;> rfl

/-- The energies of the parts of a link determine its representation. -/
private theorem linkPart_injective (hℓ : Function.Injective ℓ) (ha : 0 < a) (hCA : 0 < a * C A)
    (hW : 0 < W) (e : Fin L) : Function.Injective (linkPart C ℓ A x y a W e) := fun K K' h ↦ by
  have h1 := congrFun h none
  have h2 := congrFun h (some false)
  have h3 : a * C A / W ≠ 0 := (div_pos hCA hW).ne'
  simp only [linkPart] at h1 h2
  split_ifs at h1 h2 with h4 h5 h5
  · rw [h4.2, h5.2]
  · exact (h3 h2).elim
  · exact (h3 h2.symm).elim
  · exact hℓ (mul_left_cancel₀ ha.ne' h1)

open Classical in
/-- **The energies after a hop on the link `e`.** -/
theorem hasColumn_of_link (hℓ : Function.Injective ℓ) (ha : 0 < a) (hCA : 0 < a * C A)
    (hW : 0 < W) {t : ℝ} (hT : ‖T‖ ≤ t) (e : Fin L) (v v' : Fin (L + 1)) {M' : ℕ}
    (heX : .inl e ∈ X)
    (hloc : ∀ w z, T (ketL2 w) z ≠ 0 → ∀ s, s ≠ .inl e → s ≠ .inr v → s ≠ .inr v' → z s = w s)
    (hreach : ∀ K, ∃ S : Finset ι, S.card ≤ M' ∧ ∀ w z, (w (.inl e)).1.1 = K →
      T (ketL2 w) z ≠ 0 → (z (.inl e)).1.1 ∈ S) :
    HasColumn (energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X) 1 T
      fun _ ↦ (M' * (2 * ((Fintype.card m * 2) * (Fintype.card m * 2))) : ℕ) * t := by
  set h := stringEnergy C ℓ δ o μ₀ A x y a M J W with hh
  refine hasColumn_of_reach hT fun l ↦ ?_
  by_cases hl : ∃ w, energyLabel h stringSupport X w = l
  swap
  · exact ⟨∅, by simp, fun z w hw _ ↦ (hl ⟨w, hw⟩).elim⟩
  obtain ⟨w₀, hw₀⟩ := hl
  obtain ⟨S, hS, hSr⟩ := hreach (w₀ (.inl e)).1.1
  -- the new energies from the new representation, the matter at the ends and the idle factors
  let Φ : ι × Bool × (m × Bool) × (m × Bool) → StringPart L → ℝ := fun p c ↦
    if stringSupport c ⊆ X then
      match c with
      | .inl (e', t) => if e' = e then linkPart C ℓ A x y a W e p.1 t else l c
      | .inr (.inl u) => if u = v then M * δ u p.2.2.1.1 else
          if u = v' then M * δ u p.2.2.2.1 else l c
      | .inr (.inr (.inl e')) => if e' = e then (if p.2.1 then 0 else J) else l c
      | .inr (.inr (.inr u)) => if u = v then (if p.2.2.1.2 then 0 else J) else
          if u = v' then (if p.2.2.2.2 then 0 else J) else l c
    else 0
  refine ⟨(S ×ˢ Finset.univ).image Φ, ?_, fun z w hw hz ↦ ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    refine Nat.mul_le_mul hS (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  · -- the representation of `w` is that of `w₀`
    have hrep : (w (.inl e)).1.1 = (w₀ (.inl e)).1.1 := by
      refine linkPart_injective hℓ ha hCA hW (x := x) (y := y) e (funext fun t ↦ ?_)
      have h1 := congrFun (hw.trans hw₀.symm) (.inl (e, t))
      have h2 : stringSupport (.inl (e, t)) ⊆ X := Finset.singleton_subset_iff.2 heX
      rw [energyLabel, energyLabel, ite_eq_left h2, ite_eq_left h2, hh, stringEnergy_link,
        stringEnergy_link] at h1
      exact h1
    have hlw : ∀ c, stringSupport c ⊆ X → l c = h c w := fun c hc ↦ by
      rw [← hw, energyLabel, ite_eq_left hc]
    refine Finset.mem_image.2 ⟨((z (.inl e)).1.1, decide ((z (.inl e)).2 = μ₀),
      ((z (.inr v)).2, decide ((z (.inr v)).1 = o)), ((z (.inr v')).2,
        decide ((z (.inr v')).1 = o))), Finset.mem_product.2 ⟨hSr w z hrep hz, Finset.mem_univ _⟩,
        funext fun c ↦ ?_⟩
    by_cases hc : stringSupport c ⊆ X
    swap
    · rw [energyLabel, ite_eq_right hc]
      exact ite_eq_right hc
    rw [energyLabel, ite_eq_left hc]
    refine (ite_eq_left hc).trans ?_
    rcases c with ⟨e', t⟩ | u | e' | u
    · simp only
      by_cases he : e' = e
      · rw [ite_eq_left he, he, hh, stringEnergy_link]
      · rw [ite_eq_right he, hlw _ hc, hh, stringEnergy_link, stringEnergy_link,
          hloc w z hz (.inl e') (fun h ↦ he (Sum.inl_injective h)) Sum.inl_ne_inr Sum.inl_ne_inr]
    · simp only
      by_cases hu : u = v
      · rw [ite_eq_left hu, hu]; rfl
      rw [ite_eq_right hu]
      by_cases hu' : u = v'
      · rw [ite_eq_left hu', hu']; rfl
      · rw [ite_eq_right hu', hlw _ hc, hh, stringEnergy, stringEnergy,
          hloc w z hz (.inr u) Sum.inr_ne_inl (fun h ↦ hu (Sum.inr_injective h))
            fun h ↦ hu' (Sum.inr_injective h)]
    · simp only
      by_cases he : e' = e
      · rw [ite_eq_left he, he, hh, stringEnergy]
        by_cases h1 : (z (.inl e)).2 = μ₀ <;> simp [h1]
      · rw [ite_eq_right he, hlw _ hc, hh, stringEnergy, stringEnergy,
          hloc w z hz (.inl e') (fun h ↦ he (Sum.inl_injective h)) Sum.inl_ne_inr Sum.inl_ne_inr]
    · simp only
      by_cases hu : u = v
      · rw [ite_eq_left hu, hu, hh, stringEnergy]
        by_cases h1 : (z (.inr v)).1 = o <;> simp [h1]
      rw [ite_eq_right hu]
      by_cases hu' : u = v'
      · rw [ite_eq_left hu', hu', hh, stringEnergy]
        by_cases h1 : (z (.inr v')).1 = o <;> simp [h1]
      · rw [ite_eq_right hu', hlw _ hc, hh, stringEnergy, stringEnergy,
          hloc w z hz (.inr u) Sum.inr_ne_inl (fun h ↦ hu (Sum.inr_injective h))
            fun h ↦ hu' (Sum.inr_injective h)]

end MatterSites

end YangMills

end LGT

end
