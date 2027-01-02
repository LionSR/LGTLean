/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleState
import LGTLean.Examples.TwoFieldRegimes
import LGTLean.Net.PlanarClusters

/-!
# The density of the aligned links in the ground state is not intermediate

The theory in two fields of a finite group `G` with `q = t ^ 1024` elements on the `L × L` torus,
`L = 2 ℓ`, with both regimes allowed.

* `LGT.MatterCells.sum_sq_clusters_ge`: if the density of the aligned links at the beginning of a
  half slab is between `1/(2 N)` and `1 - 1/(2 N)`, and all components of the boxes that are off
  have less than `L / 2` boxes, then the sum of the squares of their sizes is at least
  `L² / (4 N)`.
* `LGT.MatterCells.sum_window_le`: **such configurations have at most the part `3 L² e^{-L/(4 N)}`
  of the weight of the closed histories.**
* `LGT.MatterCells.window_le_of`: **the same for the square of the ground state**, and
  `LGT.MatterCells.window_le` for the densities between a quarter and three quarters.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard RandomClusters PlanarClusters

variable {G : Type*} [Group G] {ℓ : ℕ} [NeZero ℓ]

/-! ### The boxes of one half slab -/

/-- Two boxes in one square share a corner. -/
theorem corner_of_box {L : ℕ} {p a : ZMod L × ZMod L} (h : a ∈ box p) :
    (p.1 + 1, p.2 + 1) ∈ corners a := by
  obtain ⟨i, j, hi, hj, rfl⟩ := mem_box.1 h
  rw [mem_corners]
  interval_cases i <;> interval_cases j <;> simp

open scoped Classical in
/-- The number of the aligned links. -/
def alignedCard (U : Var (2 * ℓ) → G) : ℕ :=
  #{e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool | Aligned e U}

open scoped Classical in
/-- **Each link is in two boxes.** -/
theorem two_mul_card_le {P : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → Prop}
    {B : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))} (h : ∀ p ∈ B, ∀ e ∈ plaquetteLinks p, P e) :
    2 * #B ≤ #{e | P e} := by
  have h1 := sum_sum_sideSet (L := 2 * ℓ) two_le fun e ↦ if P e then (1 : ℝ) else 0
  have h2 : ∑ _p ∈ B, (4 : ℝ) ≤ ∑ p, ∑ e ∈ plaquetteLinks p, if P e then (1 : ℝ) else 0 := by
    refine (sum_le_sum fun p hp ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      fun p _ _ ↦ sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
    rw [sum_congr rfl fun e he ↦ ite_eq_left (h p hp e he), sum_const, nsmul_eq_mul, mul_one,
      card_sideSet two_le]
  rw [h1, sum_const, nsmul_eq_mul, sum_boole] at h2
  have h3 : (2 * #B : ℝ) ≤ #{e | P e} := by linarith
  exact_mod_cast h3

/-- The numbers of the boxes, if most of them are confined. -/
theorem numbers_confinement {V N n m H C K T : ℕ} (hE : n + m = V * 2) (hC : 2 * C ≤ m)
    (h1 : V ≤ N * n) (h3 : H ≤ T) (h4 : V ≤ H + (C + K)) (hK : K ≤ T) : V ≤ 4 * N * T := by
  have h5 : n ≤ 4 * T := by omega
  calc V ≤ N * n := h1
    _ ≤ N * (4 * T) := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

/-- The numbers of the boxes, if most of them are in the Higgs regime. -/
theorem numbers_higgs {V N n H T : ℕ} (hH : 2 * H ≤ n) (h2 : N * n + V ≤ 2 * N * V)
    (h3 : V ≤ H + T) : V ≤ 4 * N * T := by
  have h4 : N * (2 * V) ≤ N * (n + 2 * T) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

open scoped Classical in
/-- **With an intermediate density** the boxes that are off have large components. -/
theorem sum_sq_clusters_ge {r N : ℕ} (s : ℕ → Var (2 * ℓ) → G)
    (h1 : (2 * ℓ) ^ 2 ≤ N * alignedCard (s 0))
    (h2 : N * alignedCard (s 0) + (2 * ℓ) ^ 2 ≤ 2 * N * (2 * ℓ) ^ 2)
    (hL : ∀ γ ∈ clusters (boxGraph (2 * ℓ)) {p | IsOff (fun _ ↦ True) r p s}, 2 * #γ < 2 * ℓ) :
    (2 * ℓ) ^ 2 ≤ 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) {p | IsOff (fun _ ↦ True) r p s},
      #γ ^ 2 := by
  set K : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)) := {p | IsOff (fun _ ↦ True) r p s} with hK
  have hs : ∀ j, s (r * 0 + j) = s j := fun j ↦ by rw [mul_zero, zero_add]
  have hph : ∀ p ∉ K, ∃ κ, HasPhase r s p 0 κ := fun p hp ↦ by
    have h3 : ¬ IsOff (fun _ ↦ True) r p fun j ↦ s (r * 0 + j) := by
      simp only [hs]
      exact fun h ↦ hp (mem_filter.2 ⟨mem_univ _, h⟩)
    obtain ⟨κ, -, h4⟩ := exists_hasPhase h3
    exact ⟨κ, h4⟩
  set κ : ZMod (2 * ℓ) × ZMod (2 * ℓ) → ZMod 2 := fun p ↦ if HasPhase r s p 0 true then 1 else 0
    with hκd
  have hcor : ∀ a κ₁ κ₂, HasPhase r s a 0 κ₁ → HasPhase r s a 0 κ₂ → κ₁ = κ₂ := fun a κ₁ κ₂ h h' ↦
    h.eq_of_corner h' (v := a) (by simp [corners]) (by simp [corners])
  have hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b := fun p a ha b hb hak hbk ↦ by
    obtain ⟨κ₁, h3⟩ := hph a hak
    obtain ⟨κ₂, h4⟩ := hph b hbk
    obtain rfl := h3.eq_of_corner h4 (corner_of_box ha) (corner_of_box hb)
    cases κ₁
    · simp only [hκd]
      rw [ite_eq_right fun h ↦ absurd (hcor a _ _ h h3) (by simp),
        ite_eq_right fun h ↦ absurd (hcor b _ _ h h4) (by simp)]
    · simp only [hκd, h3, h4]
  obtain ⟨c, hc⟩ := exists_sea hκ hL
  set T := ∑ γ ∈ clusters (boxGraph (2 * ℓ)) K, #γ ^ 2 with hT
  have hoff : #K ≤ T := by
    rw [← sum_card_clusters (G := boxGraph (2 * ℓ)) (K := K)]
    exact sum_le_sum fun γ _ ↦ Nat.le_self_pow two_ne_zero _
  -- the links of the boxes
  have hal : ∀ p κ', HasPhase r s p 0 κ' → ∀ e ∈ plaquetteLinks p, (Aligned e (s 0) ↔ κ' = true) :=
    fun p κ' h e he ↦ by
      have h3 := h.sat_iff (c := .inr e) (mem_insert_of_mem (mem_map.2 ⟨e, he, rfl⟩))
        (Nat.zero_le r)
      rwa [hs] at h3
  have hH : 2 * #{p | HasPhase r s p 0 true} ≤ alignedCard (s 0) :=
    two_mul_card_le fun p hp e he ↦ (hal p true (mem_filter.1 hp).2 e he).2 rfl
  have hC : 2 * #{p | HasPhase r s p 0 false} ≤ #{e | ¬ Aligned e (s 0)} := by
    convert two_mul_card_le (P := fun e ↦ ¬ Aligned e (s 0)) (B := {p | HasPhase r s p 0 false})
      fun p hp e he h ↦ absurd ((hal p false (mem_filter.1 hp).2 e he).1 h) (by simp)
  have hE : alignedCard (s 0) + #{e | ¬ Aligned e (s 0)} = (2 * ℓ) ^ 2 * 2 := by
    rw [alignedCard, card_filter_add_card_filter_not, card_univ]
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    ring
  have hV : #(univ : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))) = (2 * ℓ) ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card, sq]
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 c with rfl | rfl
  · -- confinement fills the torus
    have h3 : #{p | HasPhase r s p 0 true} ≤ T := by
      refine le_trans (card_le_card fun p hp ↦ ?_) hc
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [hκd, (mem_filter.1 hp).2, ite_true]
      decide
    have h4 : (2 * ℓ) ^ 2 ≤
        #{p | HasPhase r s p 0 true} + (#{p | HasPhase r s p 0 false} + #K) := by
      rw [← hV]
      refine le_trans (card_le_card (t := ({p | HasPhase r s p 0 true} : Finset _) ∪
        (({p | HasPhase r s p 0 false} : Finset _) ∪ K)) fun p _ ↦ ?_)
          ((card_union_le _ _).trans (add_le_add_right (card_union_le _ _) _))
      by_cases hp : p ∈ K
      · exact mem_union_right _ (mem_union_right _ hp)
      · obtain ⟨κ', h5⟩ := hph p hp
        cases κ'
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h5⟩))
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h5⟩)
    exact numbers_confinement hE hC h1 h3 h4 hoff
  · -- the Higgs regime fills the torus
    have h3 : (2 * ℓ) ^ 2 ≤ #{p | HasPhase r s p 0 true} + #{p | κ p ≠ 1} := by
      rw [← hV]
      refine le_trans (card_le_card (t := ({p | HasPhase r s p 0 true} : Finset _) ∪
        ({p | κ p ≠ 1} : Finset _)) fun p _ ↦ ?_) (card_union_le _ _)
      by_cases hp : HasPhase r s p 0 true
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hp⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        simp only [hκd, hp, ite_false]
        decide
    exact numbers_higgs hH h2 (h3.trans (Nat.add_le_add_left hc _))

/-! ### The weight of the closed histories -/

variable [Fintype G] [DecidableEq G]

open scoped Classical in
/-- Boxes that are off in one half slab. -/
theorem sum_off_slab_le {t α β γ η M : ℝ} (H : IsLarge G t α β γ M) (hη : 0 ≤ η) {m r : ℕ}
    [NeZero m] [NeZero r] (hm : 3120 ≤ 2 * m) (hr : M ≤ r)
    (hE : HasEnergy G ℓ (RegimeKind fun _ ↦ True) α β γ η r)
    (A : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))) :
    (∑ g : LongHist G ℓ m r, if A ⊆ ({p | IsOff (fun _ ↦ True) r p (slab g 0)} : Finset _) then
      circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g else 0) ≤
      (∑ g : LongHist G ℓ m r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g) * (18 / t) ^ #A := by
  have h1 := sum_off_le (G := G) (ℓ := ℓ) (m := m) (r := r) H.one_le H.card H.links H.links_le
    H.vertices H.vertices_le H.plaquettes hη H.size hm hr hE
      (A.map ⟨fun p ↦ (p, 0), fun p p' h ↦ congrArg Prod.fst h⟩)
  rw [card_map] at h1
  refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h1
  have h2 : A ⊆ ({p | IsOff (fun _ ↦ True) r p (slab g 0)} : Finset _) ↔
      ∀ c ∈ A.map ⟨fun p ↦ (p, (0 : ZMod (2 * m))), fun p p' h ↦ congrArg Prod.fst h⟩,
        IsOff (fun _ ↦ True) r c.1 (slab g c.2) := by
    refine ⟨fun h c hc ↦ ?_, fun h p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    · obtain ⟨p, hp, rfl⟩ := mem_map.1 hc
      exact (mem_filter.1 (h hp)).2
    · exact h (p, 0) (mem_map.2 ⟨p, hp, rfl⟩)
  simp only [h2]

open scoped Classical in
/-- **Intermediate densities are improbable** in the closed histories. -/
theorem sum_window_le {t α β γ η M : ℝ} (H : IsLarge G t α β γ M) (hη : 0 ≤ η) {m r : ℕ}
    [NeZero m] [NeZero r] (hm : 1560 ≤ m) (hr : M ≤ r)
    (hE : HasEnergy G ℓ (RegimeKind fun _ ↦ True) α β γ η r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 ^ 14 * N * (18 / t) ≤ 1) :
    (∑ g : LongHist G ℓ m r, if (2 * ℓ) ^ 2 ≤ N * alignedCard (conf g 0) ∧
        N * alignedCard (conf g 0) + (2 * ℓ) ^ 2 ≤ 2 * N * (2 * ℓ) ^ 2 then
      circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g else 0) ≤
      3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N))) *
        ∑ g : LongHist G ℓ m r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
          (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g := by
  have ht : 0 < t := one_pos.trans_le H.one_le
  have hlq : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
  have hα0 : 0 ≤ α := le_trans (by positivity) H.links
  have hγ0 : 0 ≤ γ := le_trans (by positivity) H.vertices
  set W : LongHist G ℓ m r → ℝ := circleWeight (α / (r * Fintype.card G))
    (γ / (r * Fintype.card G)) (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) with hW
  have hW0 : ∀ g, 0 ≤ W g := circleWeight_nonneg (by positivity) (by positivity) _ _
  set Z := ∑ g, W g with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun g _ ↦ hW0 g
  set u := 18 / t with hu
  have hu0 : 0 ≤ u := by positivity
  set R : LongHist G ℓ m r → Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)) := fun g ↦
    {p | IsOff (fun _ ↦ True) r p (slab g 0)} with hR
  have hbad : ∀ A : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)),
      (∑ g, if A ⊆ R g then W g else 0) ≤ Z * u ^ #A :=
    fun A ↦ sum_off_slab_le (m := m) H hη (by omega) hr hE A
  have h0 : ∀ g : LongHist G ℓ m r, slab g 0 0 = conf g 0 := fun g ↦ by
    funext e
    simp [slab, conf]
  refine (sum_le_sum fun g _ ↦ ?_).trans (sum_bad_plane_le (R := R) hW0 hZ0 hu0 hbad hN hsmall)
  split_ifs with h1 h2
  · have h3 := sum_sq_clusters_ge (r := r) (slab g 0) (by rw [h0]; exact h1.1)
      (by rw [h0]; exact h1.2) h2.1
    exact absurd h2.2 (not_lt.2 h3)
  · exact le_rfl
  · exact le_rfl
  · exact hW0 g

/-! ### The ground state -/

/-- The sum over the links and matter variables of a function of the links in the unitary gauge. -/
theorem sum_dress (F : LinkConf G (2 * ℓ) → ℝ) : ∑ U : Var (2 * ℓ) → G, F (dress U) =
    Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ) → G) * ∑ g, F g := by
  have h1 : ∀ φ : ZMod (2 * ℓ) × ZMod (2 * ℓ) → G,
      ∑ g : LinkConf G (2 * ℓ), F (dress (Sum.elim g φ)) = ∑ g, F g := fun φ ↦ by
    refine Fintype.sum_equiv (Equiv.piCongrRight fun e ↦ (Equiv.mulLeft (φ e.1)⁻¹).trans
      (Equiv.mulRight (φ (target e)))) _ _ fun g ↦ congrArg F (funext fun e ↦ ?_)
    rw [dress_apply]
    rfl
  calc _ = ∑ x : LinkConf G (2 * ℓ) × (ZMod (2 * ℓ) × ZMod (2 * ℓ) → G),
        F (dress (Sum.elim x.1 x.2)) :=
        Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun U ↦ by
          congr 2
          exact (Sum.elim_comp_inl_inr U).symm
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **Intermediate densities are improbable in the ground state**, for the configurations of the
links. -/
theorem window_le_of {t a b J h τ M l : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hJ : 0 < J) (hh : 0 ≤ h)
    (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (hE : ∀ᶠ r : ℕ in atTop, HasEnergy G ℓ (RegimeKind fun _ ↦ True) (τ * a / 2) (τ * b / 2)
      (τ * J / 2) (τ * h / 2) r) {N : ℕ} (hN : 1 ≤ N) (hsmall : 2 ^ 14 * N * (18 / t) ≤ 1)
    {Ω : LinkConf G (2 * ℓ) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J h *ᵥ Ω = l • Ω) :
    ∑ g with (2 * ℓ) ^ 2 ≤ N * #{e | g e = 1} ∧
        N * #{e | g e = 1} + (2 * ℓ) ^ 2 ≤ 2 * N * (2 * ℓ) ^ 2, Ω g ^ 2 ≤
      3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N))) * ∑ g, Ω g ^ 2 := by
  set Q : LinkConf G (2 * ℓ) → Prop := fun g ↦
    (2 * ℓ) ^ 2 ≤ N * #{e | g e = 1} ∧
      N * #{e | g e = 1} + (2 * ℓ) ^ 2 ≤ 2 * N * (2 * ℓ) ^ 2 with hQ
  have h0 : ∀ U : Var (2 * ℓ) → G, alignedCard U = #{e | dress U e = 1} := fun U ↦ by
    unfold alignedCard
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, aligned_iff]
  have hM0 : ∀ᶠ r : ℕ in atTop, M ≤ r :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)
  have h1 := CircleLaw.weight_le_of_circle (a := fun e : Var (2 * ℓ) ↦ τ / 2 * rate a J e)
    (fun e ↦ mul_pos (by positivity) (by rcases e with e | v; exacts [ha, hJ]))
      ((isTop_dress hΩ hl).scale (τ / 2)) (fun U ↦ Q (dress U)) (m₀ := 1560)
        (ε := 3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N)))) fun m hm _ ↦ by
      filter_upwards [hM0, hE] with r hr1 hr2 _
      have h2 := sum_window_le H (by positivity) hm hr1 hr2 hN hsmall
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
      have h4 : ∀ g : LongHist G ℓ m r, CircleLaw.law
          (fun e ↦ (r : ℝ)⁻¹ * (τ / 2 * rate a J e / Fintype.card G))
            (fun U ↦ Real.exp ((r : ℝ)⁻¹ * (τ / 2 * pot b h U))) g =
          circleWeight (τ * a / 2 / (r * Fintype.card G)) (τ * J / 2 / (r * Fintype.card G))
            (Real.exp (τ * b / 2 / (2 * r))) (Real.exp (τ * h / 2 / (4 * r))) g :=
        law_eq_circleWeight hr0
      simp only [h4]
      refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h2
      simp only [hQ, ← h0]
      rfl
  have h2 := sum_dress (G := G) (ℓ := ℓ) fun g ↦ if Q g then Ω g ^ 2 else 0
  have h3 := sum_dress (G := G) (ℓ := ℓ) fun g ↦ Ω g ^ 2
  rw [h3, mul_left_comm] at h1
  rw [sum_filter]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1)
    (Nat.cast_pos.2 (Fintype.card_pos (α := ZMod (2 * ℓ) × ZMod (2 * ℓ) → G)))
  rw [← h2, sum_filter]
  exact sum_congr rfl fun U _ ↦ by congr

open scoped Classical in
/-- **Densities between a quarter and three quarters.** -/
theorem window_le {t a b J h τ M l : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hJ : 0 < J) (hh : 0 ≤ h)
    (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (hE : ∀ᶠ r : ℕ in atTop, HasEnergy G ℓ (RegimeKind fun _ ↦ True) (τ * a / 2) (τ * b / 2)
      (τ * J / 2) (τ * h / 2) r) (hsmall : 2 ^ 15 * (18 / t) ≤ 1)
    {Ω : LinkConf G (2 * ℓ) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J h *ᵥ Ω = l • Ω) :
    ∑ g with (2 * ℓ) ^ 2 ≤ 2 * #{e | g e = 1} ∧ 2 * #{e | g e = 1} ≤ 3 * (2 * ℓ) ^ 2, Ω g ^ 2 ≤
      3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / 8)) * ∑ g, Ω g ^ 2 := by
  have h1 := window_le_of (N := 2) hτ ha hJ hh H hE one_le_two
    (by push_cast; linarith) hΩ hl
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_) fun g _ _ ↦ sq_nonneg _)
    (h1.trans ?_)
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨mem_univ _, h2, by omega⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity)) (sum_nonneg fun g _ ↦ sq_nonneg _)
    have h2 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    push_cast
    linarith

end LGT.MatterCells

end
