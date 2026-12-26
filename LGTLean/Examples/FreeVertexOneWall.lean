/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWallEnergies

/-!
# The fillings with one wall on a ring with an odd number of free vertices

A ring with a free sublattice `A`, as in `LGTLean/Examples/FreeVertexWalls.lean`, whose number `ℓ`
of vertices is odd. The energies of a filling `ν` of `A` are those of its walls: `h / 2` for two
neighbouring vertices of `A` that are empty, and `W - h / 2` for two that are full.

An alternating filling does not close, so there is at least one wall. The fillings with one wall of
two empty vertices are given by its position `v ∈ A`, and there are `ℓ` of them
(`LGT.YangMills.MatterSites.exists_empty_walls`). Every other filling has a wall of two full
vertices or at least three walls, and an energy of at least `min(3 h / 2, W - h / 2)`
(`LGT.YangMills.MatterSites.exists_empty_wall_states`). The same is true with empty and full
vertices exchanged (`LGT.YangMills.MatterSites.exists_full_wall_states`).
-/

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {s : V → Bool} {σ : Equiv.Perm V} {e₁ e₂ : V → E} (hR : IsWallRing Λ s σ e₁ e₂)
  (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
  (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = 2) {h W : ℝ}

include hR

/-- The number of the full neighbours depends on the filling of `A`. -/
theorem IsWallRing.fullNeighbours_congr {ν ν' : V → Bool} (hν : ∀ w, s w = false → ν w = ν' w)
    {z : V} (hz : s z = true) : fullNeighbours Λ s ν z = fullNeighbours Λ s ν' z := by
  obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
  rw [hR.fullNeighbours_eq ν hv, hR.fullNeighbours_eq ν' hv, hν v hv,
    hν (σ v) ((hR.sublattice v).trans hv)]

/-- The energy depends on the filling of `A`. -/
theorem IsWallRing.wallSum_congr {ν ν' : V → Bool} (hν : ∀ w, s w = false → ν w = ν' w) :
    wallSum Λ s h W ν = wallSum Λ s h W ν' :=
  Finset.sum_congr rfl fun z _ ↦ by
    split_ifs with hz
    · rw [hR.fullNeighbours_congr hν hz]
    · rfl

/-- **Full and empty vertices exchanged.** -/
theorem IsWallRing.fullNeighbours_not (ν : V → Bool) {z : V} (hz : s z = true) :
    fullNeighbours Λ s (fun v ↦ !ν v) z + fullNeighbours Λ s ν z = 2 := by
  obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
  rw [hR.fullNeighbours_eq ν hv, hR.fullNeighbours_eq _ hv]
  cases ν v <;> cases ν (σ v) <;> simp

/-- The energy with full and empty vertices exchanged. -/
theorem IsWallRing.wallSum_not (ν : V → Bool) :
    wallSum Λ s h W (fun v ↦ !ν v) = wallSum Λ s (2 * W - h) W ν :=
  Finset.sum_congr rfl fun z _ ↦ by
    split_ifs with hz
    · have h1 := hR.fullNeighbours_not ν hz
      have h2 : fullNeighbours Λ s ν z ≤ 2 := by omega
      rw [show fullNeighbours Λ s (fun v ↦ !ν v) z = 2 - fullNeighbours Λ s ν z by omega]
      generalize fullNeighbours Λ s ν z = k at h2
      interval_cases k
      · change W - h / 2 = (2 * W - h) / 2
        ring
      · rfl
      · change h / 2 = W - (2 * W - h) / 2
        ring
    · rfl

include hs hq

/-- **The fillings with one wall of two empty vertices**, one for every position `v ∈ A`. -/
theorem exists_empty_walls (hodd : (Finset.univ.filter fun v ↦ s v = true).card % 2 = 1) :
    ∃ p : {v // s v = false} → V → Bool,
      (∀ v, 2 * freeNumber s (p v) + 1 = (Finset.univ.filter fun v ↦ s v = true).card) ∧
      (∀ v, fullNeighbours Λ s (p v) (fullEnd Λ s (e₁ v)) = 0 ∧
        ∀ z, s z = true → z ≠ fullEnd Λ s (e₁ v) → fullNeighbours Λ s (p v) z = 1) ∧
      (∀ v v', (∀ w, s w = false → p v w = p v' w) → v = v') ∧
      ∀ ν : V → Bool, (∃ v, ∀ w, s w = false → p v w = ν w) ∨
        (∃ z, s z = true ∧ fullNeighbours Λ s ν z = 2) ∨
          2 * freeNumber s ν + 3 ≤ (Finset.univ.filter fun v ↦ s v = true).card := by
  set ℓ := (Finset.univ.filter fun v ↦ s v = true).card with hℓ
  have hsum := sum_fullNeighbours_sub_one (Λ := Λ) hs hq
  -- the alternating fillings that are cut at a vertex
  have hex : ∀ v : {v // s v = false}, ∃ ν : V → Bool,
      fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) = 0 ∧
        ∀ z, s z = true → z ≠ fullEnd Λ s (e₁ v) → fullNeighbours Λ s ν z = 1 := fun v ↦ by
    have hσv : s (σ v) = false := (hR.sublattice v).trans v.property
    obtain ⟨ν, h0, hν⟩ := hR.exists_alternating hσv
    have hone : ∀ z, s z = true → z ≠ fullEnd Λ s (e₁ v) → fullNeighbours Λ s ν z = 1 := by
      intro z hz hne
      obtain ⟨w, hw, rfl⟩ := hR.exists_eq z hz
      rw [hR.fullNeighbours_eq ν hw, hν w hw fun h1 ↦ hne (by rw [σ.injective h1])]
      cases ν w <;> simp
    refine ⟨ν, ?_, hone⟩
    have h1 := hsum ν
    rw [Finset.sum_eq_single (fullEnd Λ s (e₁ v)) (fun z _ hne ↦ by
        split_ifs with hz
        · rw [hone z hz hne]; simp
        · rfl) (fun h2 ↦ absurd (Finset.mem_univ _) h2), ite_eq_left (s_fullEnd hs _)] at h1
    have h2 : fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) + ℓ = 2 * freeNumber s ν + 1 := by
      have : (fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) : ℝ) + ℓ = 2 * freeNumber s ν + 1 := by
        linarith
      exact_mod_cast this
    have h3 : fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) ≤ 1 := by
      rw [hR.fullNeighbours_eq ν v.property, h0]
      cases ν v <;> simp
    omega
  choose p hp0 hp1 using hex
  -- the two vertices at the wall are empty
  have hempty : ∀ (ν : V → Bool) {v : V}, s v = false →
      fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) = 0 → ν v = false ∧ ν (σ v) = false :=
    fun ν v hv h1 ↦ by
      rw [hR.fullNeighbours_eq ν hv] at h1
      cases h2 : ν v <;> cases h3 : ν (σ v) <;> simp [h2, h3] at h1 ⊢
  have halt : ∀ (ν : V → Bool) {v : V}, s v = false →
      fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) = 1 → ν (σ v) = !ν v := fun ν v hv h1 ↦ by
    rw [hR.fullNeighbours_eq ν hv] at h1
    cases h2 : ν v <;> cases h3 : ν (σ v) <;> simp [h2, h3] at h1 ⊢
  refine ⟨p, fun v ↦ ?_, fun v ↦ ⟨hp0 v, hp1 v⟩, fun v v' hvv ↦ ?_, fun ν ↦ ?_⟩
  · have h1 := hsum (p v)
    rw [Finset.sum_eq_single (fullEnd Λ s (e₁ v)) (fun z _ hne ↦ by
        split_ifs with hz
        · rw [hp1 v z hz hne]; simp
        · rfl) (fun h2 ↦ absurd (Finset.mem_univ _) h2), ite_eq_left (s_fullEnd hs _), hp0 v] at h1
    have : (2 * freeNumber s (p v) : ℝ) + 1 = ℓ := by push_cast at h1; linarith
    exact_mod_cast this
  · by_contra hne
    have h1 := hp1 v _ (s_fullEnd hs (e₁ v')) fun h2 ↦
      hne (Subtype.ext (hR.injective _ _ v.property v'.property h2.symm))
    rw [hR.fullNeighbours_congr hvv (s_fullEnd hs _), hp0 v'] at h1
    exact zero_ne_one h1
  · by_contra hcon
    push Not at hcon
    obtain ⟨hcon, h2, h3⟩ := hcon
    have hle : ∀ z, s z = true → fullNeighbours Λ s ν z ≤ 1 := fun z hz ↦ by
      have h4 := hR.fullNeighbours_le ν hz
      have h5 := h2 z hz
      omega
    have h1 := hsum ν
    -- there is an empty pair
    obtain ⟨z₀, hz₀, hn₀⟩ : ∃ z, s z = true ∧ fullNeighbours Λ s ν z = 0 := by
      by_contra h4
      push Not at h4
      rw [Finset.sum_eq_zero fun z _ ↦ by
        split_ifs with hz
        · have h5 : fullNeighbours Λ s ν z = 1 := by
            have := hle z hz
            have := h4 z hz
            omega
          rw [h5]; simp
        · rfl] at h1
      have h5 : ℓ = 2 * freeNumber s ν := by
        have : (ℓ : ℝ) = 2 * freeNumber s ν := by linarith
        exact_mod_cast this
      omega
    obtain ⟨v, hv, rfl⟩ := hR.exists_eq z₀ hz₀
    -- and only one
    have hν1 : ∀ z, s z = true → z ≠ fullEnd Λ s (e₁ v) → fullNeighbours Λ s ν z = 1 := by
      intro z hz hne
      by_contra h4
      have h5 : fullNeighbours Λ s ν z = 0 := by have := hle z hz; omega
      have h6 : ∑ z, (if s z = true then ((fullNeighbours Λ s ν z : ℝ) - 1) else 0) ≤
          ∑ z' ∈ {z, fullEnd Λ s (e₁ v)},
            if s z' = true then ((fullNeighbours Λ s ν z' : ℝ) - 1) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) fun z' _ _ ↦ ?_
        split_ifs with hz'
        · have : (fullNeighbours Λ s ν z' : ℝ) ≤ 1 := by exact_mod_cast hle z' hz'
          linarith
        · exact le_rfl
      rw [Finset.sum_pair hne, ite_eq_left hz, ite_eq_left hz₀, h5, hn₀, h1] at h6
      have h7 : 2 * freeNumber s ν + 2 ≤ ℓ := by
        have : (2 * freeNumber s ν : ℝ) + 2 ≤ ℓ := by push_cast at h6; linarith
        exact_mod_cast this
      omega
    obtain ⟨w, hw, hne⟩ := hcon ⟨v, hv⟩
    refine hne ?_
    obtain ⟨k, rfl⟩ := hR.transitive v w hv hw
    have h4 : ∀ k : ℕ, s (σ^[k] v) = false ∧ p ⟨v, hv⟩ (σ^[k] v) = ν (σ^[k] v) := fun k ↦ by
      have hp := hempty _ hv (hp0 ⟨v, hv⟩)
      have hν := hempty _ hv hn₀
      induction k with
      | zero => exact ⟨hv, hp.1.trans hν.1.symm⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨(hR.sublattice _).trans ih.1, ?_⟩
        by_cases hk : σ^[k] v = v
        · rw [hk, hp.2, hν.2]
        · have h5 : fullEnd Λ s (e₁ (σ^[k] v)) ≠ fullEnd Λ s (e₁ v) := fun h6 ↦
            hk (hR.injective _ _ ih.1 hv h6)
          rw [halt _ ih.1 (hp1 ⟨v, hv⟩ _ (s_fullEnd hs _) h5),
            halt _ ih.1 (hν1 _ (s_fullEnd hs _) h5), ih.2]
    exact (h4 k).2

/-- **The states with one wall of two empty vertices** and the energies of the other fillings. -/
theorem exists_empty_wall_states (hodd : (Finset.univ.filter fun v ↦ s v = true).card % 2 = 1)
    (hh : 0 ≤ h) (hW : h ≤ 2 * W) :
    ∃ p : {v // s v = false} → V → Bool,
      (∀ v, 2 * freeNumber s (p v) + 1 = (Finset.univ.filter fun v ↦ s v = true).card) ∧
      (∀ v, wallSum Λ s h W (p v) = h / 2) ∧
      (∀ v v', (∀ w, s w = false → p v w = p v' w) → v = v') ∧
      ∀ ν : V → Bool, (∃ v, ∀ w, s w = false → p v w = ν w) ∨
        h / 2 + min h (W - h) ≤ wallSum Λ s h W ν := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_empty_walls hR hs hq hodd
  refine ⟨p, h1, fun v ↦ ?_, h3, fun ν ↦ (h4 ν).imp id fun h5 ↦ ?_⟩
  · rw [wallSum, Finset.sum_eq_single (fullEnd Λ s (e₁ v)) (fun z _ hne ↦ by
        split_ifs with hz
        · rw [(h2 v).2 z hz hne]; rfl
        · rfl) (fun h2 ↦ absurd (Finset.mem_univ _) h2), ite_eq_left (s_fullEnd hs _), (h2 v).1]
    rfl
  · rcases h5 with ⟨z, hz, h6⟩ | h6
    · have h7 : W - h / 2 ≤ wallSum Λ s h W ν := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun z ↦ if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0)
          (fun z' _ ↦ ?_) (Finset.mem_univ z))
        · rw [ite_eq_left hz, h6]; rfl
        · split_ifs
          · match fullNeighbours Λ s ν z' with
            | 0 => exact div_nonneg hh zero_le_two
            | 1 => exact le_rfl
            | k + 2 =>
              change 0 ≤ W - h / 2
              linarith
          · exact le_rfl
      linarith [min_le_right h (W - h)]
    · have h7 := (le_wallSum hR hs hq (h := h) (W := W) (by linarith) (by linarith) ν).1
      have h8 : (2 * freeNumber s ν : ℝ) + 3 ≤
          (Finset.univ.filter fun v ↦ s v = true).card := by exact_mod_cast h6
      nlinarith [min_le_left h (W - h)]

/-- **The states with one wall of two full vertices** and the energies of the other fillings. -/
theorem exists_full_wall_states (hodd : (Finset.univ.filter fun v ↦ s v = true).card % 2 = 1)
    (hh : 0 ≤ h) (hW : h ≤ 2 * W) :
    ∃ p : {v // s v = false} → V → Bool,
      (∀ v, 2 * freeNumber s (p v) = (Finset.univ.filter fun v ↦ s v = true).card + 1) ∧
      (∀ v, wallSum Λ s h W (p v) = W - h / 2) ∧
      (∀ v v', (∀ w, s w = false → p v w = p v' w) → v = v') ∧
      ∀ ν : V → Bool, (∃ v, ∀ w, s w = false → p v w = ν w) ∨
        W - h / 2 + min (h - W) (2 * W - h) ≤ wallSum Λ s h W ν := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_empty_wall_states hR hs hq hodd (h := 2 * W - h) (W := W)
    (by linarith) (by linarith)
  refine ⟨fun v w ↦ !p v w, fun v ↦ ?_, fun v ↦ ?_, fun v v' hvv ↦ h3 v v' fun w hw ↦ ?_,
    fun ν ↦ ?_⟩
  · have h5 := sum_fullNeighbours_sub_one (Λ := Λ) hs hq (p v)
    have h6 := sum_fullNeighbours_sub_one (Λ := Λ) hs hq fun w ↦ !p v w
    have h7 : ∑ z, (if s z = true then ((fullNeighbours Λ s (fun w ↦ !p v w) z : ℝ) - 1) else 0) =
        -∑ z, (if s z = true then ((fullNeighbours Λ s (p v) z : ℝ) - 1) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hz
      · have h8 : (fullNeighbours Λ s (fun w ↦ !p v w) z : ℝ) + fullNeighbours Λ s (p v) z = 2 := by
          exact_mod_cast hR.fullNeighbours_not (p v) hz
        linarith
      · rw [neg_zero]
    have h8 : (2 * freeNumber s (p v) : ℝ) + 1 =
        (Finset.univ.filter fun v ↦ s v = true).card := by exact_mod_cast h1 v
    have h9 : (2 * freeNumber s (fun w ↦ !p v w) : ℝ) =
        (Finset.univ.filter fun v ↦ s v = true).card + 1 := by
      rw [h6, h5] at h7
      linarith
    exact_mod_cast h9
  · rw [hR.wallSum_not, h2]; ring
  · have h5 := hvv w hw
    beta_reduce at h5
    exact Bool.not_inj h5
  · have h5 : ν = fun w ↦ !(fun w ↦ !ν w) w := funext fun w ↦ (Bool.not_not _).symm
    rcases h4 (fun w ↦ !ν w) with ⟨v, hv⟩ | h6
    · exact .inl ⟨v, fun w hw ↦ by
        have h7 := hv w hw
        beta_reduce
        rw [h7, Bool.not_not]⟩
    · right
      rw [h5, hR.wallSum_not]
      refine le_trans (le_of_eq ?_) h6
      rw [min_comm, show W - (2 * W - h) = h - W by ring]
      ring

end MatterSites

end YangMills

end LGT

end
