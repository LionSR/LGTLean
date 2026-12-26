/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PatternMass
import LGTLean.Reduction.WallIsoperimetry

/-!
# The small regions of the false vacuum on the torus

Consider staggered quarks with a small mass `M` on the torus `(ℤ/L)^D`, with the energies of the
walls `LGT.YangMills.MatterSites.patternEnergy`, where the least energy of a wall is `J / N`. Inside
a region of the false vacuum the mass gains at most `M N` at every vertex. If the region has at most
`ℓ^D / 2` vertices, `ℓ ≤ L`, then the change of the filling costs an energy of the walls that is at
least `J / (2 ℓ N)` times the change of the number of fermions
(`LGT.sum_abs_sub_le_mul_sum_wallEnergy`). For `6 ℓ M ≤ J / N` this is at least three times what the
mass gains.

`LGT.YangMills.MatterSites.IsPatternEnergy.isSmallClass_torus`: **the supports with at most
`ℓ^D / 2` vertices are small sets for the theorems on the false vacuum**, together with those for
which `4 M N |X| ≤ J / N`. So the small sets have up to a constant times `(J / (N M))^D`
vertices, if this is less than the volume, and not only of the order of `J / (N² M)`.
-/

open ManyBody LGT.PatternGap

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {κ n : Type*} [Fintype n]

/-- **The small regions**: the energy of the mass is small, or there are at most `ℓ^D / 2`
vertices. -/
def IsSmallRegion {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (n : Type*) [Fintype n]
    (J M : ℝ) (ℓ D : ℕ) (X : Finset (E ⊕ V)) : Prop :=
  IsSmallSupport n J M X ∨ 2 * (supportVertices X).card ≤ ℓ ^ D

variable [Nonempty n] {D L ℓ : ℕ} [NeZero L] {o : κ}
  {u : Bool → (Fin D → ZMod L) × Fin D → κ → ℝ} {J Ji Je M : ℝ} {c : (Fin D → ZMod L) → Bool}

/-- A small region does not contain all vertices, if the energy of the mass of the whole volume is
not small. -/
theorem IsSmallRegion.exists_notMem {X : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))}
    (hX : IsSmallRegion n J M ℓ D X) (hM : 0 < M) (hℓ : ℓ ≤ L)
    (hV : J / Fintype.card n < 4 * (M * Fintype.card n * (L : ℝ) ^ D)) :
    ∃ v : Fin D → ZMod L, (.inr v : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) ∉ X := by
  classical
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hcardV : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  by_contra! hall
  have h1 : (supportVertices X).card = L ^ D := by
    rw [supportVertices, Finset.filter_true_of_mem fun v _ ↦ hall v, Finset.card_univ, hcardV]
  rcases hX with hX | hX
  · have h2 : ((L : ℝ) ^ D) ≤ X.card := by exact_mod_cast h1 ▸ card_supportVertices_le X
    have h3 : 4 * (M * Fintype.card n * X.card) ≤ J / Fintype.card n := hX
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos hM hN).le
    linarith
  · have h2 : ℓ ^ D ≤ L ^ D := Nat.pow_le_pow_left hℓ D
    have h3 : 0 < L ^ D := pow_pos (NeZero.pos L) D
    omega

/-- **The small regions on the torus**, with the weight `g = L^D`. -/
theorem IsPatternEnergy.isSmallClass_torus (hE : IsPatternEnergy n o u J Ji Je)
    (hc : ∀ e, c ((hypercubicTorus L D).dst e) = !c ((hypercubicTorus L D).src e)) (hM : 0 < M)
    (hMJ : M * Fintype.card n ≤ J / Fintype.card n) (hℓ : ℓ ≤ L)
    (hℓM : 6 * (ℓ * M) ≤ J / Fintype.card n) {d : ℕ}
    (hd : ∀ v : Fin D → ZMod L, (Finset.univ.filter fun e ↦
      (.inr v : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) ∈
        hopSites (hypercubicTorus L D) e).card ≤ d) :
    IsSmallClass (hypercubicTorus L D) o u J Ji c n (1 / (4 * (d + 1))) ((L : ℝ) ^ D)
      (M / (L : ℝ) ^ D) (IsSmallRegion n J M ℓ D) := by
  classical
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < (L : ℝ) ^ D := pow_pos (by exact_mod_cast NeZero.pos L) D
  have hcardV : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have hg : (L : ℝ) ^ D * (M / (L : ℝ) ^ D) = M := by field_simp
  have h0 := hE.isSmallClass_isSmallSupport (Λ := hypercubicTorus L D) (Ji := Ji) hc hM hd
  refine ⟨fun X Z hXZ hZ ↦ hZ.imp (h0.mono X Z hXZ) fun h ↦ le_trans ?_ h, fun X hX hS ↦ ?_,
    fun X _ ↦ ?_, fun X _ _ ↦ by rwa [hg], fun X hX hS x hxq hxw hxa ↦ ?_⟩
  · refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun v hv ↦ ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hXZ (Finset.mem_filter.1 hv).2⟩
  · rw [hg]
    have h1 := h0.large X hX fun h ↦ hS (.inl h)
    rwa [one_mul] at h1
  · have h1 : ((supportVertices X).card : ℝ) ≤ (L : ℝ) ^ D := by
      exact_mod_cast hcardV ▸ Finset.card_le_univ (supportVertices X)
    calc _ ≤ M / (L : ℝ) ^ D * Fintype.card n * (L : ℝ) ^ D := by gcongr
      _ = M * Fintype.card n := by field_simp
      _ ≤ _ := hMJ
  rw [hg]
  rcases hS with hS | hS
  · have h1 := h0.walls X hX hS x hxq hxw hxa
    rwa [one_mul] at h1
  -- the numbers of the fermions
  let k : (Fin D → ZMod L) → ℕ := fun v ↦ (x (.inr v)).2.card
  have hkN : ∀ v, k v ≤ Fintype.card n := fun v ↦ Finset.card_le_univ _
  have hcard : 2 * (Finset.univ.filter fun v ↦ k v ≠ if !c v then Fintype.card n else 0).card ≤
      ℓ ^ D := by
    refine (Nat.mul_le_mul_left 2 (Finset.card_le_card fun v hv ↦ ?_)).trans hS
    refine Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩
    by_contra h1
    refine (Finset.mem_filter.1 hv).2 ?_
    change (x (.inr v)).2.card = _
    rw [hxq _ h1]
    exact card_fill _
  have h1 := sum_abs_sub_le_mul_sum_wallEnergy (s := fun v ↦ !c v) (m := k) Fintype.card_pos hℓ
    (fun e ↦ by rw [hc]) hkN hcard
  have h2 : ∑ v ∈ supportVertices X, ((Fintype.card n : ℝ) - defect c v x) ≤
      ∑ v, |(k v : ℝ) - if !c v then (Fintype.card n : ℝ) else 0| := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
      sub_nonneg.2 (defect_le v x)).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [defect]
    change _ ≤ |((x (.inr v)).2.card : ℝ) - _|
    cases c v
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [abs_sub_comm]
      exact le_abs_self _
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, sub_zero, sub_sub_cancel]
      exact le_abs_self _
  have hwall : ∀ e, 0 ≤ wallEnergy (Fintype.card n) (k ((hypercubicTorus L D).src e))
      (k ((hypercubicTorus L D).dst e)) := fun e ↦ wallEnergy_nonneg (hkN _) (hkN _)
  have h3 : J * ∑ e, wallEnergy (Fintype.card n) (k ((hypercubicTorus L D).src e))
      (k ((hypercubicTorus L D).dst e)) ≤
        ∑ b, patternEnergy (hypercubicTorus L D) o u J Ji b x := by
    have hu : ∀ f e k, 0 ≤ u f e k := fun f e k ↦ by
      by_cases hk : k = o
      · rw [hk, hE.vacuum]
      · exact (hE.div_pos.le.trans hE.div_le_electric).trans (hE.le_electric f e k hk)
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    refine le_trans ?_ (le_add_of_nonneg_right
      (Finset.sum_nonneg fun s _ ↦ hE.nonneg (.inr s) x))
    rw [Fintype.sum_prod_type fun b ↦ patternEnergy (hypercubicTorus L D) o u J Ji (.inl b) x]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [Fintype.sum_bool]
    change _ ≤ u true e _ + (u false e _ + J * wallEnergy _ _ _)
    linarith [hu true e (x (.inl e)).1, hu false e (x (.inl e)).1]
  refine le_trans ?_ h3
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hM.le)
  have h5 : 6 * (ℓ * M) * Fintype.card n ≤ J := (le_div_iff₀ hN).1 hℓM
  have h6 := mul_le_mul_of_nonneg_right h5 (Finset.sum_nonneg fun e _ ↦ hwall e :
    0 ≤ ∑ e, wallEnergy (Fintype.card n) (k ((hypercubicTorus L D).src e))
      (k ((hypercubicTorus L D).dst e)))
  linarith

end MatterSites

end YangMills

end LGT

end
