/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldLayerPaths
import LGTLean.Examples.TwoFieldTilt

/-!
# The weight of two copies that are in different regimes on all layers

Two copies of the histories of events of the theory in two fields on the `L × L` torus, `L = 2 ℓ`,
with `M₀ + 2` slabs, and the layers `k < k₀` of cells in which both copies are in one of the two
regimes (`LGTLean/Net/SurfaceLayers.lean`).

* `LGT.MatterCells.card_layers_le`: if two copies cannot be exchanged on any of these layers, then
  on each layer one copy is in the confinement regime and the other one in the Higgs regime. So for
  each regime `κ` the number `L² k₀` is at most the number of the boxes that are off, plus the
  number of the cells of both copies in the regime `κ`.
* `LGT.MatterCells.stuckBound_torus`: **the estimate `LGT.EventHistory.StuckBound` holds** with
  `k₀ = M₀ / 4` layers and the rate `g`, if the energy per vertex for a field at the distance `λ`
  shows that the regime `κ` is not that of the ground state for `h`.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard EventHistory Surface

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-! ### The layers -/

/-- There is no exchange on the layers `k < k₀`. -/
abbrev TorusStuck {M₀ r : ℕ} (k₀ : ℕ)
    (x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) : Prop :=
  IsStuck (torusGeometry G (2 * ℓ)) 1 IsNeutral (fun _ ↦ True) k₀ x

/-- **On a layer one of the copies is in the regime `κ`**, or a box is off. -/
theorem phase_of_isLayer {M₀ r k₀ k : ℕ} (hr : 0 < r)
    {x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)} (hv : AllValid x)
    (hs : TorusStuck k₀ x) (hk : k < k₀) (hn : ∀ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 →
      ¬ Within (torusNear ℓ) (torusGood x) k c) (κ : Bool) {p : ZMod (2 * ℓ) × ZMod (2 * ℓ)}
    {t : Fin (M₀ + 1 + 1)} (hl : IsLayer (torusNear ℓ) (torusGood x) k (.inl p, t))
    (hoff : ∀ i : Site 1 ℓ M₀, i.2.1 = p → (i.2.2 : ℕ) / 2 = t → ¬ IsOffAt (fun _ ↦ True) x i) :
    PhaseAt (x 0) κ (p, t) ∨ PhaseAt (x 1) κ (p, t) := by
  have ht := t.isLt
  have h1 : ∀ a : Fin 2, ∃ κ', HasPhase r (eventPath (x a)) p (2 * t) κ' ∧
      IsKind (torusGeometry G (2 * ℓ)) 1 IsNeutral (x a) (.inl p) t κ' := fun a ↦ by
    obtain ⟨κ₀, -, h2⟩ := exists_hasPhase (hoff (a, p, ⟨2 * t, by omega⟩) rfl (by simp))
    obtain ⟨κ₁, -, h3⟩ := exists_hasPhase (hoff (a, p, ⟨2 * t + 1, by omega⟩) rfl
      (by simp only; omega))
    obtain rfl := h2.eq_of_succ h3
    exact ⟨κ₀, h2, isKind_of_hasPhase (c := .inl p) hr (hv a) (Nat.le_of_lt_succ ht) h2 h3⟩
  obtain ⟨κ₀, h2, h3⟩ := h1 0
  obtain ⟨κ₁, h4, h5⟩ := h1 1
  have h6 : κ₀ ≠ κ₁ := fun h ↦ by
    subst h
    exact hs.kind_ne hk (cellNear_refl linkList_ne_nil) (fun _ _ ↦ CellNear.symm)
      (reflTransGen_cellNear linkList_ne_nil Z2.squareTorus_connected) hn hl
        (by decide : (0 : Fin 2) ≠ 1) h3 h5
  by_cases h7 : κ₀ = κ
  · exact .inl (h7 ▸ h2)
  · have h8 : κ₁ = κ := by
      revert h6 h7
      cases κ₀ <;> cases κ₁ <;> cases κ <;> simp
    exact .inr (h8 ▸ h4)

open scoped Classical in
/-- **The cells on the layers.** -/
theorem card_layers_le {M₀ r k₀ : ℕ} (hr : 0 < r)
    {x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)} (hv : AllValid x)
    (hs : TorusStuck k₀ x) (hn : ¬ ∃ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
      Within (torusNear ℓ) (torusGood x) k₀ c) (κ : Bool) :
    (2 * ℓ) ^ 2 * k₀ ≤ #{i : Site 1 ℓ M₀ | IsOffAt (fun _ ↦ True) x i} +
      (#{c | PhaseAt (x 0) κ c} + #{c | PhaseAt (x 1) κ c}) := by
  have hn' : ∀ k < k₀, ∀ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 →
      ¬ Within (torusNear ℓ) (torusGood x) k c := fun k hk c hc h ↦ hn ⟨c, hc, h.mono hk.le⟩
  have h1 : ∀ y : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin k₀, ∃ t,
      IsLayer (torusNear ℓ) (torusGood x) y.2 (.inl y.1, t) := fun y ↦
    exists_isLayer (cellNear_refl linkList_ne_nil) (hn' _ y.2.isLt _ (by simp))
  choose T hT using h1
  let F : Site 1 ℓ M₀ → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) := fun i ↦
    (i.2.1, ⟨(i.2.2 : ℕ) / 2, by have := i.2.2.isLt; omega⟩)
  have h2 : #(univ : Finset ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin k₀)) ≤
      #(image F {i : Site 1 ℓ M₀ | IsOffAt (fun _ ↦ True) x i} ∪
        (({c | PhaseAt (x 0) κ c} : Finset _) ∪ ({c | PhaseAt (x 1) κ c} : Finset _))) := by
    refine card_le_card_of_injOn (fun y ↦ (y.1, T y)) (fun y _ ↦ ?_) fun y _ y' _ h ↦ ?_
    · rw [mem_coe, mem_union, mem_union]
      by_cases h3 : ∀ i : Site 1 ℓ M₀, i.2.1 = y.1 → (i.2.2 : ℕ) / 2 = T y →
          ¬ IsOffAt (fun _ ↦ True) x i
      · refine .inr ((phase_of_isLayer hr hv hs y.2.isLt (hn' _ y.2.isLt) κ (hT y) h3).imp ?_ ?_)
          <;> exact fun h ↦ mem_filter.2 ⟨mem_univ _, h⟩
      · push Not at h3
        obtain ⟨i, h4, h5, h6⟩ := h3
        exact .inl (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h6⟩, Prod.ext h4 (Fin.ext h5)⟩)
    · have h' : (y.1, T y) = (y'.1, T y') := h
      have h3 : y.1 = y'.1 := (Prod.mk.inj h').1
      have h4 : T y = T y' := (Prod.mk.inj h').2
      have h5 := hT y
      rw [h3, h4] at h5
      exact Prod.ext h3 (Fin.ext (h5.eq (fun _ _ ↦ CellNear.symm) (hT y')))
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin, ← sq] at h2
  refine h2.trans ((card_union_le _ _).trans (add_le_add card_image_le (card_union_le _ _)))

/-! ### Sums over the histories -/

open scoped Classical in
/-- **Many bad sites**, if each of them costs a factor. -/
theorem sum_many_le {Ω J : Type*} [Fintype Ω] [Fintype J] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {bad : Ω → J → Prop} {Z u : ℝ}
    (hbad : ∀ A : Finset J, (∑ ω, if ∀ j ∈ A, bad ω j then W ω else 0) ≤ Z * u ^ #A) (hZ : 0 ≤ Z)
    (hu : 0 ≤ u) (N : ℕ) : (∑ ω, if N ≤ #{j | bad ω j} then W ω else 0) ≤
      2 ^ Fintype.card J * (Z * u ^ N) := by
  calc _ ≤ ∑ ω, ∑ A ∈ powersetCard N (univ : Finset J),
        (if ∀ j ∈ A, bad ω j then W ω else 0) := sum_le_sum fun ω _ ↦ by
        have h0 : ∀ A : Finset J, 0 ≤ if ∀ j ∈ A, bad ω j then W ω else 0 := fun A ↦ by
          split_ifs
          exacts [hW ω, le_rfl]
        split_ifs with h
        · obtain ⟨A, hA, hAN⟩ := exists_subset_card_eq h
          refine le_trans (le_of_eq ?_) (single_le_sum (fun A _ ↦ h0 A)
            (mem_powersetCard.2 ⟨subset_univ A, hAN⟩))
          rw [ite_eq_left fun j hj ↦ (mem_filter.1 (hA hj)).2]
        · exact sum_nonneg fun A _ ↦ h0 A
    _ = ∑ A ∈ powersetCard N (univ : Finset J),
        ∑ ω, (if ∀ j ∈ A, bad ω j then W ω else 0) := sum_comm
    _ ≤ ∑ _A ∈ powersetCard N (univ : Finset J), Z * u ^ N := sum_le_sum fun A hA ↦ by
        rw [← (mem_powersetCard.1 hA).2]
        exact hbad A
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.choose_le_two_pow _ _

/-- Two independent copies. -/
theorem sum_two {Ω : Type*} [Fintype Ω] (F₀ F₁ : Ω → ℝ) :
    ∑ x : Fin 2 → Ω, F₀ (x 0) * F₁ (x 1) = (∑ ω, F₀ ω) * ∑ ω, F₁ ω := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv Ω) _ _ fun x ↦ rfl

theorem sum_two_le {Ω : Type*} [Fintype Ω] {F₀ F₁ : Ω → ℝ} (h₀ : ∀ ω, 0 ≤ F₀ ω)
    (h₁ : ∀ ω, 0 ≤ F₁ ω) {A B : ℝ} (hA : ∑ ω, F₀ ω ≤ A) (hB : ∑ ω, F₁ ω ≤ B) :
    ∑ x : Fin 2 → Ω, F₀ (x 0) * F₁ (x 1) ≤ A * B := by
  rw [sum_two]
  exact mul_le_mul hA hB (sum_nonneg fun ω _ ↦ h₁ ω) ((sum_nonneg fun ω _ ↦ h₀ ω).trans hA)

open scoped Classical in
/-- **The three cases** for a family without an exchange. -/
theorem stuck_split_le {M₀ r k₀ N₁ N₂ : ℕ} (hr : 0 < r)
    {W : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r) → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hWv : ∀ x, ¬ Valid (gaugeLines G (squareTorus (2 * ℓ)))
      (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))) x → W x = 0)
    (hN : N₁ + 2 * N₂ ≤ (2 * ℓ) ^ 2 * k₀) (κ : Bool)
    (x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) :
    (if TorusStuck k₀ x then ∏ k, W (x k) else 0) ≤
      (if AllValid x ∧ ∃ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
        Within (torusNear ℓ) (torusGood x) k₀ c then ∏ k, W (x k) else 0) +
      (if N₁ ≤ #{i : Site 1 ℓ M₀ | IsOffAt (fun _ ↦ True) x i} then ∏ k, W (x k) else 0) +
      (if N₂ ≤ #{c | PhaseAt (x 0) κ c} then W (x 0) else 0) * W (x 1) +
      W (x 0) * (if N₂ ≤ #{c | PhaseAt (x 1) κ c} then W (x 1) else 0) := by
  have hx : 0 ≤ ∏ k, W (x k) := prod_nonneg fun k _ ↦ hW0 _
  have hx2 : ∏ k, W (x k) = W (x 0) * W (x 1) := Fin.prod_univ_two fun k ↦ W (x k)
  have g0 : ∀ (P : Prop) [Decidable P] (y : ℝ), 0 ≤ y → 0 ≤ if P then y else 0 := fun P _ y hy ↦ by
    split_ifs
    exacts [hy, le_rfl]
  have g1 := g0 (AllValid x ∧ ∃ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
      Within (torusNear ℓ) (torusGood x) k₀ c) _ hx
  have g2 := g0 (N₁ ≤ #{i : Site 1 ℓ M₀ | IsOffAt (fun _ ↦ True) x i}) _ hx
  have g3 := mul_nonneg (g0 (N₂ ≤ #{c | PhaseAt (x 0) κ c}) _ (hW0 (x 0))) (hW0 (x 1))
  have g4 := mul_nonneg (hW0 (x 0)) (g0 (N₂ ≤ #{c | PhaseAt (x 1) κ c}) _ (hW0 (x 1)))
  by_cases hs : TorusStuck k₀ x ∧ AllValid x
  swap
  · refine le_trans (le_of_eq ?_) (add_nonneg (add_nonneg (add_nonneg g1 g2) g3) g4)
    split_ifs with hs'
    · -- a history that is not valid has the weight zero
      have hval : ¬ AllValid x := fun h ↦ hs ⟨hs', h⟩
      unfold AllValid at hval
      push Not at hval
      obtain ⟨k, hk⟩ := hval
      exact prod_eq_zero (mem_univ k) (hWv _ hk)
    · rfl
  obtain ⟨hs, hval⟩ := hs
  rw [ite_eq_left hs]
  by_cases hw : ∃ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
      Within (torusNear ℓ) (torusGood x) k₀ c
  · rw [ite_eq_left ⟨hval, hw⟩]
    linarith
  have h8 := card_layers_le hr hval hs hw κ
  by_cases h9 : N₁ ≤ #{i : Site 1 ℓ M₀ | IsOffAt (fun _ ↦ True) x i}
  · rw [ite_eq_left h9] at g2 ⊢
    linarith
  by_cases h10 : N₂ ≤ #{c | PhaseAt (x 0) κ c}
  · rw [ite_eq_left h10, ← hx2] at g3 ⊢
    linarith
  have h11 : N₂ ≤ #{c | PhaseAt (x 1) κ c} := by omega
  rw [ite_eq_left h11, ← hx2] at g4 ⊢
  linarith

open scoped Classical in
/-- **The weight of the families without an exchange**, from the estimates for the boxes that are
off and for one copy. -/
theorem sum_stuck_le {M₀ r k₀ N₁ N₂ : ℕ} (hr : 0 < r)
    {W : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r) → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hWv : ∀ x, ¬ Valid (gaugeLines G (squareTorus (2 * ℓ)))
      (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))) x → W x = 0)
    (hN : N₁ + 2 * N₂ ≤ (2 * ℓ) ^ 2 * k₀) (κ : Bool) {Y Y' u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (huv : u ≤ v ^ 81)
    (h1 : ∀ A : Finset (Site 1 ℓ M₀), (∑ x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r),
      if ∀ i ∈ A, IsOffAt (fun _ ↦ True) x i then ∏ k, W (x k) else 0) ≤ Y ^ 2 * u ^ #A)
    (h4 : ∑ x, W x ≤ Y)
    (h5 : ∑ x, (if N₂ ≤ #{c | PhaseAt x κ c} then W x else 0) ≤ Y') :
    (∑ x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r),
      if TorusStuck k₀ x then ∏ k, W (x k) else 0) ≤
      (Fintype.card (Con (2 * ℓ)) * 109 : ℕ) * ((81 * 109 : ℕ) : ℝ) ^ M₀ *
          (Y ^ 2 * v ^ (M₀ - k₀)) +
        2 ^ Fintype.card (Site 1 ℓ M₀) * (Y ^ 2 * u ^ N₁) + 2 * (Y' * Y) := by
  have hP0 : ∀ x : Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r), 0 ≤ ∏ k, W (x k) :=
    fun x ↦ prod_nonneg fun k _ ↦ hW0 _
  have h2 := sum_within_le (G := G) (ℓ := ℓ) (M₀ := M₀) (r := r) hr hP0
    (sq_nonneg Y) hv hv1 (fun A ↦ (h1 A).trans (mul_le_mul_of_nonneg_left (by
      rw [pow_mul]
      exact pow_le_pow_left₀ hu huv _) (sq_nonneg Y))) k₀
  have h3 := sum_many_le (Ω := Fin 2 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r))
    (J := Site 1 ℓ M₀) (bad := IsOffAt (M₀ := M₀) (r := r) fun _ ↦ True) hP0
      (fun A ↦ by convert h1 A) (sq_nonneg Y) hu N₁
  have h50 : ∀ x, 0 ≤ if N₂ ≤ #{c | PhaseAt x κ c} then W x else 0 := fun x ↦ by
    split_ifs
    exacts [hW0 x, le_rfl]
  have h6 := sum_two_le h50 hW0 h5 h4
  have h7 := (sum_two_le hW0 h50 h4 h5).trans_eq (mul_comm _ _)
  have h8 := sum_le_sum fun x (_ : x ∈ univ) ↦ stuck_split_le hr hW0 hWv hN κ x
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h8
  refine h8.trans ?_
  exact (add_le_add (add_le_add (add_le_add h2 h3) h6) h7).trans_eq (by ring)

/-! ### The estimate -/

/-- The total weight of the closed histories with `M₀ + 3` slabs for the field `h`. -/
def closedTotal (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ℓ : ℕ) [NeZero ℓ]
    (a b J h τ : ℝ) (M₀ r : ℕ) [NeZero r] : ℝ :=
  ∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
    (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
      (Real.exp (τ * h / 2 / (4 * r))) g

/-- **The weight of the families without an exchange**, by three parts: paths with few good cells,
many boxes that are off, and many cells of one copy in the regime `κ`. -/
theorem stuckWeight_le {t a b J h τ M v lam : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    {M₀ r : ℕ} [NeZero r] (hM₀ : 1557 ≤ M₀) (hr : M ≤ r)
    (hE : HasEnergy G ℓ (RegimeKind fun _ ↦ True) (τ * a / 2) (τ * b / 2) (τ * J / 2)
      (τ * h / 2) r) (hv : 0 ≤ v) (hv1 : v ≤ 1) (htv : 18 / t ≤ v ^ 81) (hlam : 0 ≤ lam) (κ : Bool)
    {k₀ N₁ N₂ : ℕ} (hN : N₁ + 2 * N₂ ≤ (2 * ℓ) ^ 2 * k₀) {Y Y' : ℝ}
    (hY : Y = (∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e)⁻¹ *
      closedTotal G ℓ a b J h τ M₀ r)
    (hY' : Y' = (∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e)⁻¹ *
      (closedTotal G ℓ a b J (h + bif κ then lam else -lam) τ M₀ r *
        Real.exp (τ * lam * ((bif κ then 0 else 2 * (2 * ℓ) ^ 2 * ((M₀ + 3 : ℕ) : ℝ)) - N₂)))) :
    stuckWeight (torusGeometry G (2 * ℓ)) 1 IsNeutral (fun _ ↦ True) 1
        (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
        ((twoFieldRates G (ZMod (2 * ℓ) × ZMod (2 * ℓ)) ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool)
          (ZMod (2 * ℓ) × ZMod (2 * ℓ)) a b J h).factors ((r : ℝ)⁻¹ * (τ / 2))) k₀ M₀ r ≤
      (Fintype.card (Con (2 * ℓ)) * 109 : ℕ) * ((81 * 109 : ℕ) : ℝ) ^ M₀ *
          (Y ^ 2 * v ^ (M₀ - k₀)) +
        2 ^ Fintype.card (Site 1 ℓ M₀) * (Y ^ 2 * (18 / t) ^ N₁) + 2 * (Y' * Y) := by
  classical
  have ht : 0 < t := one_pos.trans_le H.one_le
  have hc0 : 0 < ∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e :=
    prod_pos fun e _ ↦ by
      rcases e with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;> positivity
  have h1 := sum_stuck_le (G := G) (ℓ := ℓ) (M₀ := M₀) (r := r) (u := 18 / t) (Y := Y) (Y' := Y')
    (W := eventWeight ((r : ℝ)⁻¹ * (τ / 2)) a b J h) (NeZero.pos r)
    (eventWeight_nonneg (by positivity) ha.le hb hJ.le hh) (fun x hx ↦ ite_eq_right hx) hN κ
    (by positivity) hv hv1 htv (fun A ↦ by
      rw [hY]
      exact sum_family_boxes_le (n := 1) hτ ha hb hJ hh H hM₀ hr hE A) (by
      have h5 := sum_boxes_le hτ.le ha.le hb hJ.le hh H hM₀ hr hE ∅
      simp only [notMem_empty, false_imp_iff, implies_true, ite_true, card_empty, pow_zero,
        mul_one] at h5
      rw [hY, le_inv_mul_iff₀ hc0]
      exact h5) (by
      have h6 := sum_phase_le (G := G) (ℓ := ℓ) (r := r) hτ.le ha.le hb hJ.le hh hlam κ M₀ N₂
      rw [hY', le_inv_mul_iff₀ hc0]
      exact h6)
  rw [stuckWeight, sum_filter]
  exact h1

/-- The numbers in `LGT.MatterCells.stuckBound_torus`: the decay with `16 j` slabs. -/
theorem decay_sixteen {y s : ℝ} (hy : 0 ≤ y) (h : y ≤ Real.exp (-(16 * s))) (j : ℕ) :
    y ^ j ≤ Real.exp (2 * s) * Real.exp (-(s * ((16 * j : ℕ) + 2))) := by
  calc y ^ j ≤ Real.exp (-(16 * s)) ^ j := pow_le_pow_left₀ hy h j
    _ = _ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- The decay for the boxes that are off, with the number of the choices. -/
theorem sites_decay_le {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (ht2 : 2 ^ 32 * (18 / t) ≤ Real.exp (-(16 * s))) (j : ℕ) :
    (2 : ℝ) ^ Fintype.card (Site 1 ℓ (16 * j)) * (18 / t) ^ (2 * j * (2 * ℓ) ^ 2) ≤
      2 ^ (8 * (2 * ℓ) ^ 2) *
        (Real.exp (2 * s) * Real.exp (-(s * ((16 * j : ℕ) + 2)))) := by
  have hcard : Fintype.card (Site 1 ℓ (16 * j)) =
      8 * (2 * ℓ) ^ 2 + 32 * (2 * (2 * ℓ) ^ 2 * j) := by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  have hz : 0 ≤ 2 ^ 32 * (18 / t) := by positivity
  have hz1 : 2 ^ 32 * (18 / t) ≤ 1 := ht2.trans (Real.exp_le_one_iff.2 (by
    linarith))
  have hne : 2 * (2 * ℓ) ^ 2 ≠ 0 := by have := NeZero.ne ℓ; positivity
  have h4 := decay_sixteen (by positivity)
    ((pow_le_of_le_one hz hz1 hne).trans ht2) j
  have h5 : (2 : ℝ) ^ Fintype.card (Site 1 ℓ (16 * j)) * (18 / t) ^ (2 * j * (2 * ℓ) ^ 2) =
      2 ^ (8 * (2 * ℓ) ^ 2) * ((2 ^ 32 * (18 / t)) ^ (2 * (2 * ℓ) ^ 2)) ^ j := by
    rw [hcard, pow_add, pow_mul 2 32, show 2 * j * (2 * ℓ) ^ 2 = 2 * (2 * ℓ) ^ 2 * j by ring,
      mul_assoc, ← mul_pow, pow_mul _ (2 * (2 * ℓ) ^ 2) j]
  rw [h5]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The exponent for the cells in the regime that is not that of the ground state. -/
theorem exponent_le {τ lam g l l' : ℝ} (hτ : 0 < τ) {κ : Bool}
    (hL : 32 * g ≤ lam * (2 * ℓ) ^ 2)
    (hl' : l' + lam * (bif κ then 0 else 2 * (2 * (ℓ : ℝ)) ^ 2) ≤ l + lam * (2 * ℓ) ^ 2 / 32)
    (j : ℕ) : ((16 * j + 3 : ℕ) : ℝ) * (τ * l') +
      τ * lam * ((bif κ then 0 else 2 * (2 * ℓ) ^ 2 * ((16 * j + 3 : ℕ) : ℝ)) -
        (j * (2 * ℓ) ^ 2 : ℕ)) ≤
      τ * l + 3 * (τ * lam * (2 * ℓ) ^ 2) / 32 + ((16 * j : ℕ) + 2) * τ * l +
        (2 * (g * τ) + -(g * (((16 * j : ℕ) + 2) * τ))) := by
  have h6 : (bif κ then (0 : ℝ) else 2 * (2 * ℓ) ^ 2 * ((16 * j + 3 : ℕ) : ℝ)) =
      (bif κ then 0 else 2 * (2 * (ℓ : ℝ)) ^ 2) * ((16 * j + 3 : ℕ) : ℝ) := by
    cases κ <;> simp
  rw [h6]
  set ξ : ℝ := bif κ then 0 else 2 * (2 * (ℓ : ℝ)) ^ 2 with hξ
  have h7 : 0 ≤ ((16 * j + 3 : ℕ) : ℝ) * τ := by positivity
  have h8 := mul_le_mul_of_nonneg_left hl' h7
  have h9 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (j : ℝ) * τ)
  push_cast at h8 ⊢
  linarith

/-- The sum of the three parts. -/
theorem add_three_le {A D P R B F Y Y' a₁ b₁ a₂ b₂ : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hR : 0 ≤ R) (h₁ : 0 ≤ a₁ * b₁) (h₂ : 0 ≤ a₂ * b₂) (hF : 0 ≤ F) (hY : 0 ≤ Y) (hYD : Y ≤ D * P)
    (k₁ : a₁ * b₁ ≤ R) (k₂ : a₂ * b₂ ≤ B * R) (k₃ : Y' ≤ F * P * R) :
    A * a₁ * (Y ^ 2 * b₁) + a₂ * (Y ^ 2 * b₂) + 2 * (Y' * Y) ≤
      A * (D * P) ^ 2 * R + (D * P) ^ 2 * (B * R) + 2 * (F * P * R * (D * P)) := by
  have h3 : Y ^ 2 ≤ (D * P) ^ 2 := pow_le_pow_left₀ hY hYD 2
  calc _ = A * Y ^ 2 * (a₁ * b₁) + Y ^ 2 * (a₂ * b₂) + 2 * (Y' * Y) := by ring
    _ ≤ _ := by gcongr

/-- **The estimate for the families without an exchange holds on the torus** for two copies. `l` and
`l'` are the largest eigenvalues of `C - H` for the fields `h` and `h' = h + λ` (`κ = true`) or
`h' = h - λ` (`κ = false`). The condition `hl'` says that the slope of the lowest energy between
these fields is that of the other regime, up to `λ L² / 32`. -/
theorem stuckBound_torus {t a b J h τ M v lam g l l' : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (hE : ∀ᶠ r : ℕ in atTop, HasEnergy G ℓ (RegimeKind fun _ ↦ True) (τ * a / 2) (τ * b / 2)
      (τ * J / 2) (τ * h / 2) r) (hg : 0 ≤ g) (hv : 0 ≤ v) (hv1 : v ≤ 1) (htv : 18 / t ≤ v ^ 81)
    (hv2 : 8829 ^ 16 * v ^ 12 ≤ Real.exp (-(16 * (g * τ))))
    (ht2 : 2 ^ 32 * (18 / t) ≤ Real.exp (-(16 * (g * τ)))) (hlam : 0 ≤ lam) (κ : Bool)
    (hL : 32 * g ≤ lam * (2 * ℓ) ^ 2)
    (hl' : l' + lam * (bif κ then 0 else 2 * (2 * (ℓ : ℝ)) ^ 2) ≤ l + lam * (2 * ℓ) ^ 2 / 32)
    {Ω Ω' : LinkConf G (2 * ℓ) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hΩ' : ∀ g, 0 < Ω' g)
    (hl : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J h *ᵥ Ω = l • Ω)
    (hle' : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J
      (h + bif κ then lam else -lam) *ᵥ Ω' = l' • Ω') :
    StuckBound (torusGeometry G (2 * ℓ)) 1 IsNeutral (fun _ ↦ True) 1 (fun M₀ ↦ M₀ / 4)
      (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
        (twoFieldRates G (ZMod (2 * ℓ) × ZMod (2 * ℓ)) ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool)
          (ZMod (2 * ℓ) × ZMod (2 * ℓ)) a b J h) τ l g := by
  have ht : 0 < t := one_pos.trans_le H.one_le
  set c := ∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e with hc
  have hc0 : 0 < c := prod_pos fun e _ ↦ by
    rcases e with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;> positivity
  set X : ℝ := Real.exp 1 * Fintype.card (Var (2 * ℓ) → G) with hX
  have hX0 : 0 ≤ X := by positivity
  set V : ℝ := (2 * ℓ) ^ 2 with hV
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (NeZero.pos ℓ)
    nlinarith
  have hV2 : (((2 * ℓ) ^ 2 : ℕ) : ℝ) = V := by push_cast; rfl
  set D := c⁻¹ * X * Real.exp (τ * l) with hD
  have hD0 : 0 ≤ D := by positivity
  set A₁ : ℝ := ((Fintype.card (Con (2 * ℓ)) * 109 : ℕ) : ℝ) with hA₁
  refine ⟨(A₁ * D ^ 2 + 2 ^ (8 * (2 * ℓ) ^ 2) * D ^ 2 +
    2 * (D * Real.exp (3 * (τ * lam * V) / 32) * D)) * Real.exp (2 * (g * τ)),
      frequently_atTop.2 fun n₀ ↦ ⟨16 * (n₀ + 98), by omega, ?_⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, j = n₀ + 98 := ⟨_, rfl⟩
  rw [← hj]
  have h1 : ∀ᶠ r : ℕ in atTop, M ≤ r :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h1.and (hE.and
    ((eventually_total_le ha hJ hτ hΩ hl (16 * j + 3)).and
      (eventually_total_le ha hJ hτ hΩ' hle' (16 * j + 3)))))] with m hm
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hm
  have h2 := stuckWeight_le (G := G) (ℓ := ℓ) (M₀ := 16 * j) (r := m + 1) (k₀ := 16 * j / 4)
    (N₁ := 2 * j * (2 * ℓ) ^ 2) (N₂ := j * (2 * ℓ) ^ 2) hτ ha hb hJ hh H (by omega) hm1 hm2 hv hv1
      htv hlam κ (by rw [show 16 * j / 4 = 4 * j by omega]; exact le_of_eq (by ring)) rfl rfl
  have h3 : (((m + 1 : ℕ) : ℝ))⁻¹ = ((m : ℝ) + 1)⁻¹ := by push_cast; rfl
  rw [h3] at h2
  refine h2.trans ?_
  rw [← hc]
  set P := Real.exp ((((16 * j : ℕ) : ℝ) + 2) * τ * l) with hP
  set Q := Real.exp (-(g * ((((16 * j : ℕ) : ℝ) + 2) * τ))) with hQ
  have hQ' : Real.exp (-(g * τ * ((16 * j : ℕ) + 2))) = Q := by rw [hQ]; congr 1; ring
  set Y := c⁻¹ * closedTotal G ℓ a b J h τ (16 * j) (m + 1) with hY
  have hx : ∀ y : ℝ, 0 ≤ y → 0 ≤ τ * y / 2 / ((m + 1 : ℕ) * Fintype.card G) := fun y hy ↦ by
    positivity
  have hY0 : 0 ≤ Y := mul_nonneg (by positivity)
    (sum_nonneg fun g _ ↦ circleWeight_nonneg (hx a ha.le) (hx J hJ.le) _ _ g)
  have hYD : Y ≤ D * P := by
    have h4 : Y ≤ c⁻¹ * (X * Real.exp (((16 * j + 3 : ℕ) : ℝ) * (τ * l))) :=
      mul_le_mul_of_nonneg_left hm3 (by positivity)
    refine h4.trans (le_of_eq ?_)
    have h5 : Real.exp (((16 * j + 3 : ℕ) : ℝ) * (τ * l)) = Real.exp (τ * l) * P := by
      rw [hP, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h5, hD]
    ring
  have hP0 : 0 ≤ P := (Real.exp_pos _).le
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  -- paths with few good cells
  have k1 : ((81 * 109 : ℕ) : ℝ) ^ (16 * j) * v ^ (16 * j - 16 * j / 4) ≤
      Real.exp (2 * (g * τ)) * Q := by
    have h4 := decay_sixteen (by positivity) hv2 j
    rw [hQ'] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [show 16 * j - 16 * j / 4 = 12 * j by omega, mul_pow, ← pow_mul, ← pow_mul]
    norm_num
  -- boxes that are off
  have k2 := sites_decay_le (ℓ := ℓ) ht (by positivity : 0 ≤ g * τ) ht2 j
  rw [hQ'] at k2
  -- cells in the regime that is not that of the ground state
  have k3 : c⁻¹ * (closedTotal G ℓ a b J (h + bif κ then lam else -lam) τ (16 * j) (m + 1) *
      Real.exp (τ * lam * ((bif κ then 0 else 2 * (2 * ℓ) ^ 2 * ((16 * j + 3 : ℕ) : ℝ)) -
        (j * (2 * ℓ) ^ 2 : ℕ)))) ≤
      D * Real.exp (3 * (τ * lam * V) / 32) * P * (Real.exp (2 * (g * τ)) * Q) := by
    have h4 : closedTotal G ℓ a b J (h + bif κ then lam else -lam) τ (16 * j) (m + 1) ≤
        X * Real.exp (((16 * j + 3 : ℕ) : ℝ) * (τ * l')) := hm4
    have h5 : D * Real.exp (3 * (τ * lam * V) / 32) * P * (Real.exp (2 * (g * τ)) * Q) =
        c⁻¹ * (X * Real.exp (τ * l + 3 * (τ * lam * V) / 32 + ((16 * j : ℕ) + 2) * τ * l +
          (2 * (g * τ) + -(g * (((16 * j : ℕ) + 2) * τ))))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, hD, hP, hQ]
      ring
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hX0
    exact exponent_le hτ hL hl' j
  refine (add_three_le (Nat.cast_nonneg _) hP0 (by positivity) (by positivity) (by positivity)
    (by positivity) hY0 hYD k1 k2 k3).trans_eq (by ring)

end LGT.MatterCells

end
