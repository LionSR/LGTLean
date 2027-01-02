/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeLayerPaths
import LGTLean.Examples.CubeTilt

/-!
# Two copies that are in different phases on all layers, in every dimension

Two copies of the histories of events of the theory in two fields on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`,
with `M₀ + 2` slabs of the length `2 σ`, and the layers `k < k₀` of cells in which both copies are
confined or in the Higgs phase (`LGTLean/Net/SurfaceLayers.lean`).

* `LGT.Hypercubic.card_layers_le`: if two copies cannot be exchanged on any of these layers, then on
  each layer one copy is confined and the other one is in the Higgs phase. So for each of the two
  phases `κ` the number `(2ℓ)^d k₀` is at most the number of the boxes that are off, plus the number
  of the cubes of both copies in the phase `κ`.
* `LGT.Hypercubic.stuckWeight_le`: the weight of such families, by three parts.
* `LGT.Hypercubic.stuckBound_cube`: **the estimate `LGT.EventHistory.StuckBound` holds** with
  `k₀ = M₀ / 4` layers and the rate `g`, if the lowest energies for the field `h` and for a field at
  the distance `λ` show that the phase `κ` is not that of the ground state for `h`.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory Surface MatterVariables ReflectedCells ChainCount

variable {G : Type*} [Group G] {d ℓ : ℕ} [NeZero ℓ]

/-! ### The layers -/

/-- There is no exchange on the layers `k < k₀`. -/
abbrev CubeStuck {M₀ r : ℕ} (k₀ : ℕ) (x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r)) : Prop :=
  IsStuck (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)
    linkList_ne_nil) 1 IsNeutral (fun _ ↦ True) k₀ x

/-- **On a layer one of the copies is in the phase `κ`**, or a box is off. -/
theorem phase_of_isLayer {hd : 2 ≤ d} {M₀ r k₀ k : ℕ} (hr : 0 < r)
    {x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r)} (hv : ∀ a, IsValid (x a))
    (hs : CubeStuck k₀ x) (hk : k < k₀)
    (hn : ∀ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 →
      ¬ Within (cubeNear d ℓ) (cubeGood x) k c) (κ : Bool) {c : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d}
    {t : Fin (M₀ + 1 + 1)} (hl : IsLayer (cubeNear d ℓ) (cubeGood x) k (c, t))
    (hoff : ∀ i : Site 1 d ℓ M₀, i.2.1 = cubeOf c → (i.2.2 : ℕ) / 2 = t →
      ¬ IsOffAt (fun _ ↦ True) hd x i) :
    EventPhase hd (x 0) κ (cubeOf c, t) ∨ EventPhase hd (x 1) κ (cubeOf c, t) := by
  have ht := t.isLt
  have h1 : ∀ a : Fin 2, ∃ κ', EventPhase hd (x a) κ' (cubeOf c, t) ∧
      IsKind (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)
        linkList_ne_nil) 1 IsNeutral (x a) c t κ' := fun a ↦ by
    obtain ⟨κ₀, -, h2⟩ := exists_phaseOf (hoff (a, cubeOf c, ⟨2 * t, by omega⟩) rfl (by simp))
    obtain ⟨κ₁, -, h3⟩ := exists_phaseOf (hoff (a, cubeOf c, ⟨2 * t + 1, by omega⟩) rfl
      (by simp only; omega))
    obtain rfl : κ₀ = κ₁ := phaseOf_injective (phase_eq_time h2 h3
      (by simp only [mul_add, mul_one, add_zero]))
    refine ⟨κ₀, h2, isKind_of_hasRegime linkList_ne_nil hr (hv a) (Nat.le_of_lt_succ ht)
      fun b ↦ ?_⟩
    cases b
    exacts [hasRegime_of_inPhase h2, hasRegime_of_inPhase h3]
  obtain ⟨κ₀, h2, h3⟩ := h1 0
  obtain ⟨κ₁, h4, h5⟩ := h1 1
  have h6 : κ₀ ≠ κ₁ := fun h ↦ by
    subst h
    exact hs.kind_ne hk (cellNear_refl linkList_ne_nil) (fun _ _ ↦ CellNear.symm)
      (reflTransGen_cellNear linkList_ne_nil hypercubicTorus_connected) hn hl
        (by decide : (0 : Fin 2) ≠ 1) h3 h5
  by_cases h7 : κ₀ = κ
  · exact .inl (h7 ▸ h2)
  · have h8 : κ₁ = κ := by
      revert h6 h7
      cases κ₀ <;> cases κ₁ <;> cases κ <;> simp
    exact .inr (h8 ▸ h4)

open scoped Classical in
/-- **The cells on the layers.** -/
theorem card_layers_le {hd : 2 ≤ d} {M₀ r k₀ : ℕ} (hr : 0 < r)
    {x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r)} (hv : ∀ a, IsValid (x a))
    (hs : CubeStuck k₀ x)
    (hn : ¬ ∃ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
      Within (cubeNear d ℓ) (cubeGood x) k₀ c) (κ : Bool) :
    (2 * ℓ) ^ d * k₀ ≤ #{i : Site 1 d ℓ M₀ | IsOffAt (fun _ ↦ True) hd x i} +
      (#{c | EventPhase hd (x 0) κ c} + #{c | EventPhase hd (x 1) κ c}) := by
  have hn' : ∀ k < k₀, ∀ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 →
      ¬ Within (cubeNear d ℓ) (cubeGood x) k c := fun k hk c hc h ↦ hn ⟨c, hc, h.mono hk.le⟩
  let μ₀ : Fin d := ⟨0, by omega⟩
  have h1 : ∀ y : (Fin d → ZMod (2 * ℓ)) × Fin k₀, ∃ t,
      IsLayer (cubeNear d ℓ) (cubeGood x) y.2 (.inr (y.1, μ₀), t) := fun y ↦
    exists_isLayer (cellNear_refl linkList_ne_nil) (hn' _ y.2.isLt _ (by simp))
  choose T hT using h1
  let F : Site 1 d ℓ M₀ → (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) := fun i ↦
    (i.2.1, ⟨(i.2.2 : ℕ) / 2, by have := i.2.2.isLt; omega⟩)
  have h2 : #(univ : Finset ((Fin d → ZMod (2 * ℓ)) × Fin k₀)) ≤
      #(image F {i : Site 1 d ℓ M₀ | IsOffAt (fun _ ↦ True) hd x i} ∪
        (({c | EventPhase hd (x 0) κ c} : Finset _) ∪
          ({c | EventPhase hd (x 1) κ c} : Finset _))) := by
    refine card_le_card_of_injOn (fun y ↦ (y.1, T y)) (fun y _ ↦ ?_) fun y _ y' _ h ↦ ?_
    · rw [mem_coe, mem_union, mem_union]
      by_cases h3 : ∀ i : Site 1 d ℓ M₀, i.2.1 = y.1 → (i.2.2 : ℕ) / 2 = T y →
          ¬ IsOffAt (fun _ ↦ True) hd x i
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
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_fin] at h2
  refine h2.trans ((card_union_le _ _).trans (add_le_add card_image_le (card_union_le _ _)))

/-! ### Sums over the histories -/

open scoped Classical in
/-- **The three cases** for a family without an exchange. -/
theorem stuck_split_le {hd : 2 ≤ d} {M₀ r k₀ N₁ N₂ : ℕ} (hr : 0 < r)
    {W : CubeHistory G d ℓ (steps (M₀ + 1) r) → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hWv : ∀ x, ¬ IsValid x → W x = 0) (hN : N₁ + 2 * N₂ ≤ (2 * ℓ) ^ d * k₀) (κ : Bool)
    (x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r)) :
    (if CubeStuck k₀ x then ∏ k, W (x k) else 0) ≤
      (if (∀ a, IsValid (x a)) ∧
        ∃ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
          Within (cubeNear d ℓ) (cubeGood x) k₀ c then ∏ k, W (x k) else 0) +
      (if N₁ ≤ #{i : Site 1 d ℓ M₀ | IsOffAt (fun _ ↦ True) hd x i} then ∏ k, W (x k) else 0) +
      (if N₂ ≤ #{c | EventPhase hd (x 0) κ c} then W (x 0) else 0) * W (x 1) +
      W (x 0) * (if N₂ ≤ #{c | EventPhase hd (x 1) κ c} then W (x 1) else 0) := by
  have hx : 0 ≤ ∏ k, W (x k) := prod_nonneg fun k _ ↦ hW0 _
  have hx2 : ∏ k, W (x k) = W (x 0) * W (x 1) := Fin.prod_univ_two fun k ↦ W (x k)
  have g0 : ∀ (P : Prop) [Decidable P] (y : ℝ), 0 ≤ y → 0 ≤ if P then y else 0 := fun P _ y hy ↦ by
    split_ifs
    exacts [hy, le_rfl]
  have g1 := g0 ((∀ a, IsValid (x a)) ∧
    ∃ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
      Within (cubeNear d ℓ) (cubeGood x) k₀ c) _ hx
  have g2 := g0 (N₁ ≤ #{i : Site 1 d ℓ M₀ | IsOffAt (fun _ ↦ True) hd x i}) _ hx
  have g3 := mul_nonneg (g0 (N₂ ≤ #{c | EventPhase hd (x 0) κ c}) _ (hW0 (x 0))) (hW0 (x 1))
  have g4 := mul_nonneg (hW0 (x 0)) (g0 (N₂ ≤ #{c | EventPhase hd (x 1) κ c}) _ (hW0 (x 1)))
  by_cases hs : CubeStuck k₀ x ∧ ∀ a, IsValid (x a)
  swap
  · refine le_trans (le_of_eq ?_) (add_nonneg (add_nonneg (add_nonneg g1 g2) g3) g4)
    split_ifs with hs'
    · -- a history that is not valid has the weight zero
      have hval : ¬ ∀ a, IsValid (x a) := fun h ↦ hs ⟨hs', h⟩
      rw [not_forall] at hval
      obtain ⟨k, hk⟩ := hval
      exact prod_eq_zero (mem_univ k) (hWv _ hk)
    · rfl
  obtain ⟨hs, hval⟩ := hs
  rw [ite_eq_left hs]
  by_cases hw : ∃ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), M₀ ≤ c.2 ∧
      Within (cubeNear d ℓ) (cubeGood x) k₀ c
  · rw [ite_eq_left ⟨hval, hw⟩]
    linarith
  have h8 := card_layers_le (hd := hd) hr hval hs hw κ
  by_cases h9 : N₁ ≤ #{i : Site 1 d ℓ M₀ | IsOffAt (fun _ ↦ True) hd x i}
  · rw [ite_eq_left h9] at g2 ⊢
    linarith
  by_cases h10 : N₂ ≤ #{c | EventPhase hd (x 0) κ c}
  · rw [ite_eq_left h10, ← hx2] at g3 ⊢
    linarith
  have h11 : N₂ ≤ #{c | EventPhase hd (x 1) κ c} := by omega
  rw [ite_eq_left h11, ← hx2] at g4 ⊢
  linarith

open scoped Classical in
/-- **The weight of the families without an exchange**, from the estimates for the boxes that are
off and for one copy. -/
theorem sum_stuck_le [Fintype G] {hd : 2 ≤ d} {M₀ r k₀ N₁ N₂ : ℕ} (hr : 0 < r)
    {W : CubeHistory G d ℓ (steps (M₀ + 1) r) → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hWv : ∀ x, ¬ IsValid x → W x = 0) (hN : N₁ + 2 * N₂ ≤ (2 * ℓ) ^ d * k₀) (κ : Bool)
    {Y Y' u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v ≤ 1) (huv : u ≤ v ^ cellDegree d)
    (h1 : ∀ A : Finset (Site 1 d ℓ M₀), (∑ x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r),
      if ∀ i ∈ A, IsOffAt (fun _ ↦ True) hd x i then ∏ k, W (x k) else 0) ≤ Y ^ 2 * u ^ #A)
    (h4 : ∑ x, W x ≤ Y)
    (h5 : ∑ x, (if N₂ ≤ #{c | EventPhase hd x κ c} then W x else 0) ≤ Y') :
    (∑ x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r),
      if CubeStuck k₀ x then ∏ k, W (x k) else 0) ≤
      (Fintype.card (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) * boxDegree d : ℕ) *
          ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ M₀ * (Y ^ 2 * v ^ (M₀ - k₀)) +
        2 ^ Fintype.card (Site 1 d ℓ M₀) * (Y ^ 2 * u ^ N₁) + 2 * (Y' * Y) := by
  have hP0 : ∀ x : Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r), 0 ≤ ∏ k, W (x k) :=
    fun x ↦ prod_nonneg fun k _ ↦ hW0 _
  have h2 := sum_within_le (hd := hd) hr hP0 (sq_nonneg Y) hv hv1
    (fun A ↦ (h1 A).trans (mul_le_mul_of_nonneg_left (by
      rw [pow_mul]
      exact pow_le_pow_left₀ hu huv _) (sq_nonneg Y))) k₀
  have h3 := sum_many_le (Ω := Fin 2 → CubeHistory G d ℓ (steps (M₀ + 1) r))
    (J := Site 1 d ℓ M₀) (bad := IsOffAt (M₀ := M₀) (r := r) (fun _ ↦ True) hd) hP0
      (fun A ↦ by convert h1 A) (sq_nonneg Y) hu N₁
  have h50 : ∀ x, 0 ≤ if N₂ ≤ #{c | EventPhase hd x κ c} then W x else 0 := fun x ↦ by
    split_ifs
    exacts [hW0 x, le_rfl]
  have h6 := sum_two_le h50 hW0 h5 h4
  have h7 := (sum_two_le hW0 h50 h4 h5).trans_eq (mul_comm _ _)
  have h8 := sum_le_sum fun x (_ : x ∈ univ) ↦ stuck_split_le (hd := hd) hr hW0 hWv hN κ x
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h8
  refine h8.trans ?_
  exact (add_le_add (add_le_add (add_le_add h2 h3) h6) h7).trans_eq (by ring)

/-! ### The estimate -/

variable [Fintype G] [DecidableEq G]

/-- The weight of one copy with `N` half slabs of cubes in the phase `κ`, by the field `h'`. -/
def tiltWeight (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d ℓ : ℕ) [NeZero ℓ]
    (σ a b J h lam : ℝ) (κ : Bool) (M₀ r N : ℕ) [NeZero r] : ℝ :=
  copyWeight G d ℓ σ a b J (h + bif κ then lam else -lam) M₀ r * Real.exp (σ * lam * d *
    ((bif κ then 0 else (2 * ℓ) ^ d * (2 * ((M₀ + 3 : ℕ) : ℝ))) - N))

/-- **The weight of the families without an exchange**, by three parts: paths with few good cells,
many boxes that are off, and many cubes of one copy in the phase `κ`. -/
theorem stuckWeight_le {hd : 2 ≤ d} {σ a b J h u v lam : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) {M₀ r : ℕ} [NeZero r]
    (H : OffBound G ℓ (fun _ ↦ True) hd σ a b J h u (M₀ + 3) r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (huv : u ≤ v ^ cellDegree d) (hlam : 0 ≤ lam) (κ : Bool) {k₀ N₁ N₂ : ℕ}
    (hN : N₁ + 2 * N₂ ≤ (2 * ℓ) ^ d * k₀) :
    stuckWeight (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)
        linkList_ne_nil) 1 IsNeutral (fun _ ↦ True) 1
        (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d))
        ((twoFieldRates G (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J
          h).factors ((r : ℝ)⁻¹ * σ)) k₀ M₀ r ≤
      (Fintype.card (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) * boxDegree d : ℕ) *
          ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ M₀ *
            (copyWeight G d ℓ σ a b J h M₀ r ^ 2 * v ^ (M₀ - k₀)) +
        2 ^ Fintype.card (Site 1 d ℓ M₀) * (copyWeight G d ℓ σ a b J h M₀ r ^ 2 * u ^ N₁) +
          2 * (tiltWeight G d ℓ σ a b J h lam κ M₀ r N₂ * copyWeight G d ℓ σ a b J h M₀ r) := by
  classical
  have hc0 := joint_pos (G := G) (d := d) (ℓ := ℓ) hσ ha hJ
  have h1 := sum_stuck_le (G := G) (hd := hd) (M₀ := M₀) (r := r) (u := u)
    (Y := copyWeight G d ℓ σ a b J h M₀ r) (Y' := tiltWeight G d ℓ σ a b J h lam κ M₀ r N₂)
    (W := eventWeight ((r : ℝ)⁻¹ * σ) a b J h) (NeZero.pos r)
    (eventWeight_nonneg (by positivity) ha.le hb hJ.le hh) (fun x hx ↦ ite_eq_right hx) hN κ
    hu hv hv1 huv (fun A ↦ sum_family_boxes_le (n := 1) hσ ha hb hJ hh H A) (by
      have h5 := sum_boxes_le hσ.le ha.le hb hJ.le hh H ∅
      simp only [notMem_empty, false_imp_iff, implies_true, ite_true, card_empty, pow_zero,
        mul_one] at h5
      rw [copyWeight, le_inv_mul_iff₀ hc0]
      exact h5) (by
      have h6 := sum_inPhase_le (G := G) (ℓ := ℓ) (r := r) (hd := hd) hσ.le ha.le hb hJ.le hh hlam κ
        M₀ N₂
      rw [tiltWeight, copyWeight, mul_assoc, le_inv_mul_iff₀ hc0]
      exact h6)
  rw [stuckWeight, sum_filter]
  exact h1

/-- The decay for the boxes that are off, with the number of the choices. -/
theorem sites_decay_le {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hu2 : 2 ^ 32 * u ≤ Real.exp (-(16 * s))) (j : ℕ) :
    (2 : ℝ) ^ Fintype.card (Site 1 d ℓ (16 * j)) * u ^ (2 * j * (2 * ℓ) ^ d) ≤
      2 ^ (8 * (2 * ℓ) ^ d) * (Real.exp (2 * s) * Real.exp (-(s * ((16 * j : ℕ) + 2)))) := by
  have hcard : Fintype.card (Site 1 d ℓ (16 * j)) =
      8 * (2 * ℓ) ^ d + 32 * (2 * (2 * ℓ) ^ d * j) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    ring
  have hz : 0 ≤ 2 ^ 32 * u := by positivity
  have hz1 : 2 ^ 32 * u ≤ 1 := hu2.trans (Real.exp_le_one_iff.2 (by linarith))
  have hne : 2 * (2 * ℓ) ^ d ≠ 0 := by have := NeZero.ne ℓ; positivity
  have h4 := decay_sixteen (by positivity) ((pow_le_of_le_one hz hz1 hne).trans hu2) j
  have h5 : (2 : ℝ) ^ Fintype.card (Site 1 d ℓ (16 * j)) * u ^ (2 * j * (2 * ℓ) ^ d) =
      2 ^ (8 * (2 * ℓ) ^ d) * ((2 ^ 32 * u) ^ (2 * (2 * ℓ) ^ d)) ^ j := by
    rw [hcard, pow_add, pow_mul 2 32, show 2 * j * (2 * ℓ) ^ d = 2 * (2 * ℓ) ^ d * j by ring,
      mul_assoc, ← mul_pow, pow_mul _ (2 * (2 * ℓ) ^ d) j]
  rw [h5]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The exponent for the cubes in the phase that is not that of the ground state. `V` is the number
of the links. -/
theorem exponent_le {σ lam g l l' V : ℝ} (hσ : 0 < σ) {κ : Bool} (hL : 64 * g ≤ lam * V)
    (hl' : l' + lam * (bif κ then 0 else V) ≤ l + lam * V / 64) (j : ℕ) :
    2 * ((16 * j + 3 : ℕ) : ℝ) * (σ * l') +
      σ * lam * (V * (bif κ then 0 else 2 * ((16 * j + 3 : ℕ) : ℝ)) - j * V) ≤
      2 * σ * l + 6 * (σ * lam * V) / 64 + ((16 * j : ℕ) + 2) * (2 * σ) * l +
        (2 * (g * (2 * σ)) + -(g * (((16 * j : ℕ) + 2) * (2 * σ)))) := by
  have h6 : V * (bif κ then 0 else 2 * ((16 * j + 3 : ℕ) : ℝ)) =
      (bif κ then 0 else V) * (2 * ((16 * j + 3 : ℕ) : ℝ)) := by cases κ <;> simp
  rw [h6]
  set ξ : ℝ := bif κ then 0 else V with hξ
  have h7 : 0 ≤ 2 * ((16 * j + 3 : ℕ) : ℝ) * σ := by positivity
  have h8 := mul_le_mul_of_nonneg_left hl' h7
  have h9 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (j : ℝ) * σ)
  push_cast at h8 ⊢
  linarith

/-- The weight of one copy, from the total weight of the closed histories. -/
theorem copyWeight_le {σ a b J h X l : ℝ} {M₀ r : ℕ} [NeZero r] (hc : 0 < joint G d ℓ σ a J)
    (H : ∑ g : Hist G d ℓ (M₀ + 3) r, slabWeight σ a b J h g ≤
      X * Real.exp (2 * ((M₀ + 3 : ℕ) : ℝ) * (σ * l))) :
    copyWeight G d ℓ σ a b J h M₀ r ≤
      (joint G d ℓ σ a J)⁻¹ * X * Real.exp (2 * ((M₀ + 3 : ℕ) : ℝ) * (σ * l)) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left H (inv_pos.2 hc).le

/-- **The estimate for the families without an exchange holds on the torus `(ℤ/2ℓ)^d`** for two
copies, with slabs of the length `2 σ`. `l` and `l'` are the largest eigenvalues of `C - H` for the
fields `h` and `h' = h + λ` (`κ = true`) or `h' = h - λ` (`κ = false`), and `V = d (2ℓ)^d` is the
number of the links. The condition `hl'` says that the slope of the lowest energy between these
fields is that of the other phase, up to `λ V / 64`. -/
theorem stuckBound_cube {hd : 2 ≤ d} {σ a b J h u v lam g l l' V : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (huv : u ≤ v ^ cellDegree d) (hg : 0 ≤ g)
    (hv2 : ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ 16 * v ^ 12 ≤ Real.exp (-(16 * (g * (2 * σ)))))
    (hu2 : 2 ^ 32 * u ≤ Real.exp (-(16 * (g * (2 * σ)))))
    (H : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      OffBound G ℓ (fun _ ↦ True) hd σ a b J h u m r) (hlam : 0 ≤ lam) (κ : Bool)
    (hV : V = d * (2 * ℓ) ^ d) (hL : 64 * g ≤ lam * V)
    (hl' : l' + lam * (bif κ then 0 else V) ≤ l + lam * V / 64)
    {Ω Ω' : (Link (2 * ℓ) d → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hΩ' : ∀ g, 0 < Ω' g)
    (hl : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω =
      l • Ω)
    (hle' : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J
      (h + bif κ then lam else -lam) *ᵥ Ω' = l' • Ω') :
    StuckBound (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)
        linkList_ne_nil) 1 IsNeutral (fun _ ↦ True) 1 (fun M₀ ↦ M₀ / 4)
      (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d))
      (twoFieldRates G (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J h)
        (2 * σ) l g := by
  have hc0 := joint_pos (G := G) (d := d) (ℓ := ℓ) hσ ha hJ
  set c := joint G d ℓ σ a J with hc
  set X : ℝ := Real.exp 1 * Fintype.card (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) with hX
  have hX0 : 0 ≤ X := by positivity
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  set D := c⁻¹ * X * Real.exp (2 * σ * l) with hD
  have hD0 : 0 ≤ D := by positivity
  set A₁ : ℝ := ((Fintype.card (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) * boxDegree d : ℕ) : ℝ) with hA₁
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 H
  refine ⟨(A₁ * D ^ 2 + 2 ^ (8 * (2 * ℓ) ^ d) * D ^ 2 +
    2 * (D * Real.exp (6 * (σ * lam * V) / 64) * D)) * Real.exp (2 * (g * (2 * σ))),
      frequently_atTop.2 fun n₀ ↦ ⟨16 * (n₀ + n₁), by omega, ?_⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, j = n₀ + n₁ := ⟨_, rfl⟩
  rw [← hj]
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ((hn₁ (16 * j + 3) (by omega)).and
    ((eventually_total_le hd hσ ha hJ hΩ hl (16 * j + 3)).and
      (eventually_total_le hd hσ ha hJ hΩ' hle' (16 * j + 3))))] with m hm
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have h2 := stuckWeight_le (G := G) (hd := hd) (M₀ := 16 * j) (r := m + 1) (k₀ := 16 * j / 4)
    (N₁ := 2 * j * (2 * ℓ) ^ d) (N₂ := j * (2 * ℓ) ^ d) hσ ha hb hJ hh hm1 hu hv hv1 huv hlam κ
      (by rw [show 16 * j / 4 = 4 * j by omega]; exact le_of_eq (by ring))
  have h3 : ((m + 1 : ℕ) : ℝ)⁻¹ * σ = ((m : ℝ) + 1)⁻¹ * (2 * σ / 2) := by
    push_cast
    rw [mul_div_cancel_left₀ σ two_ne_zero]
  rw [h3] at h2
  refine h2.trans ?_
  set P := Real.exp ((((16 * j : ℕ) : ℝ) + 2) * (2 * σ) * l) with hP
  set Q := Real.exp (-(g * ((((16 * j : ℕ) : ℝ) + 2) * (2 * σ)))) with hQ
  have hQ' : Real.exp (-(g * (2 * σ) * ((16 * j : ℕ) + 2))) = Q := by rw [hQ]; congr 1; ring
  have hP0 : 0 ≤ P := (Real.exp_pos _).le
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  have hY0 : 0 ≤ copyWeight G d ℓ σ a b J h (16 * j) (m + 1) := mul_nonneg (inv_pos.2 hc0).le
    (sum_nonneg fun g _ ↦ slabWeight_nonneg hσ.le ha.le hJ.le g)
  have hYD : copyWeight G d ℓ σ a b J h (16 * j) (m + 1) ≤ D * P := by
    refine (copyWeight_le hc0 hm2).trans (le_of_eq ?_)
    have h5 : Real.exp (2 * ((16 * j + 3 : ℕ) : ℝ) * (σ * l)) = Real.exp (2 * σ * l) * P := by
      rw [hP, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h5, hD]
    ring
  -- paths with few good cells
  have k1 : ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ (16 * j) * v ^ (16 * j - 16 * j / 4) ≤
      Real.exp (2 * (g * (2 * σ))) * Q := by
    have h4 := decay_sixteen (by positivity) hv2 j
    rw [hQ'] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [show 16 * j - 16 * j / 4 = 12 * j by omega, mul_pow, ← pow_mul, ← pow_mul]
  -- boxes that are off
  have k2 := sites_decay_le (d := d) (ℓ := ℓ) hu (by positivity : 0 ≤ g * (2 * σ)) hu2 j
  rw [hQ'] at k2
  -- cubes in the phase that is not that of the ground state
  have k3 : tiltWeight G d ℓ σ a b J h lam κ (16 * j) (m + 1) (j * (2 * ℓ) ^ d) ≤
      D * Real.exp (6 * (σ * lam * V) / 64) * P * (Real.exp (2 * (g * (2 * σ))) * Q) := by
    have h4 := copyWeight_le hc0 hm3
    have h5 : D * Real.exp (6 * (σ * lam * V) / 64) * P * (Real.exp (2 * (g * (2 * σ))) * Q) =
        c⁻¹ * X * Real.exp (2 * σ * l + 6 * (σ * lam * V) / 64 + ((16 * j : ℕ) + 2) * (2 * σ) * l +
          (2 * (g * (2 * σ)) + -(g * (((16 * j : ℕ) + 2) * (2 * σ))))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, hD, hP, hQ]
      ring
    have h6 : σ * lam * d * ((bif κ then 0 else (2 * (ℓ : ℝ)) ^ d * (2 * ((16 * j + 3 : ℕ) : ℝ))) -
        ((j * (2 * ℓ) ^ d : ℕ) : ℝ)) =
          σ * lam * (V * (bif κ then 0 else 2 * ((16 * j + 3 : ℕ) : ℝ)) - j * V) := by
      rw [hV]
      cases κ <;> simp only [Bool.cond_false, Bool.cond_true] <;> push_cast <;> ring
    rw [h5, tiltWeight, h6]
    refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    exact exponent_le hσ hL hl' j
  refine (add_three_le (Nat.cast_nonneg _) hP0 (by positivity) (by positivity) (by positivity)
    (by positivity) hY0 hYD k1 k2 k3).trans_eq (by ring)

end LGT.Hypercubic

end
