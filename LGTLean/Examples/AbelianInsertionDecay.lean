/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianInsertedTraces
import LGTLean.Examples.AbelianTwoFieldOrder

/-!
# Distant local operators decouple in the gauge theory of a finite abelian group in two fields

The random clusters of `LGTLean/Examples/AbelianClusterTraces.lean` on the space-time torus with
`2 L` units of time, and two operators `X(u, f)` on links in one square with a side of about `L/5`,
at the times `0` and `L`.

* `LGT.AbelianFields.exists_boxBounds`: in a box with `R` units to each side, the shells between
  the balls of the radii `k` and `2 k` around the middle are good up to an exponentially small
  probability, and the influence of the surface on the ball of the radius `2 k` is small.
* `LGT.AbelianFields.exists_decoupling`: **the mean of the product of two insertions is the product
  of the means up to `e^{-c L}`**, uniformly in `0 < a ≤ a'`, `0 ≤ h ≤ h₀`, the place of the
  square, the operators, and infinitely many numbers of time steps.
-/

open Finset Filter LGT.CubicCells LGT.SpinClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts

open Z2 (boxSides boxCenter timeSides atTime le_depth_boxCenter)

/-! ### The bounds in one box -/

section Box

variable {B : Type} [AddCommGroup B] [Finite B] {b J κ : ℝ}

/-- The sum of the weights over a ball. -/
theorem sum_weight_ball_le {n : Fin 3 → ℕ} {q a h : ℝ} {m k : ℕ} (hq : 1 ≤ q) (ha : 0 < a)
    (hb : 0 < b) (hJ : 0 < J) (hh : 0 ≤ h) (hm : 0 < m) {x : BoxVertex n} (hx : IsDeep 2 m x k) :
    ∑ e ∈ ballCells 2 m x k, weight n q a b J h m e ≤
      (2 * k + 1) ^ 3 * (q ^ 2 * (6 * (a + b + J + h))) := by
  classical
  have hP := cellProb_mem (n := n) hq ha hb hJ hh hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine sum_ballCells_le hm (fun e ↦ ?_) (fun β ↦ ?_) hx
  · unfold weight
    split_ifs
    exacts [zero_le_one, mul_nonneg (by positivity)
      (mul_nonneg (hP e).1 (sub_nonneg.2 (hP e).2.le))]
  · have h4 : ∀ i ∈ ({i | vertexBlock 2 m (cellCorner i) = β ∧ ¬IsBoundaryCell i} :
        Finset (BoxPlaq n ⊕ BoxLink n)), weight n q a b J h m i ≤
          q ^ 2 * ((a + b + J + h) / m) := fun i hi ↦ by
      rw [weight, ite_eq_right (mem_filter.1 hi).2.2]
      exact mul_le_mul_of_nonneg_left (cellProb_mul_le hq ha hb hJ hh hm i) (by positivity)
    refine (sum_le_card_nsmul _ _ _ h4).trans ?_
    rw [nsmul_eq_mul]
    have h6 : (#{i : BoxPlaq n ⊕ BoxLink n |
        vertexBlock 2 m (cellCorner i) = β ∧ ¬IsBoundaryCell i} : ℝ) ≤ 6 * m := by
      exact_mod_cast Z2.card_blockCells_le hm β
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
    field_simp

open scoped Classical in
/-- **The bounds in one box**, for the balls of the radii `k` and `2 k` around the middle. -/
theorem exists_boxBounds {a' : ℝ} (ha' : 0 ≤ a') (hb : 0 < b) (hJ : 0 < J) (hκ : 0 < κ) :
    ∃ h₀ C c : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ m : ℕ, TorusDecay B (m + 1) a' b κ →
      ∀ a, 0 < a → a ≤ a' → ∀ h ∈ Set.Icc 0 h₀, ∀ R k : ℕ, 0 < k → 2 * k < R →
        IsDeep 2 (m + 1) (boxCenter R m) (2 * k) ∧
        (∀ η, FactorClusters.mean (CubicCells.groupFactor (boxSides R m) B)
          (outerValues (ballCells 2 (m + 1) (boxCenter R m) (2 * k))
            (cellProb _ (Nat.card B) a b J h (m + 1)) η) (fun O ↦
              if O ∩ (ballCells 2 (m + 1) (boxCenter R m) (2 * k) \
                ballCells 2 (m + 1) (boxCenter R m) k) ∈ goodShells
                  (ballLo 2 (m + 1) (boxCenter R m) k) (ballHi 2 (m + 1) (boxCenter R m) k)
                  (ballLo 2 (m + 1) (boxCenter R m) (2 * k))
                  (ballHi 2 (m + 1) (boxCenter R m) (2 * k)) then 0 else 1) ≤
          C * k ^ 3 * Real.exp (-(c * k))) ∧
        ∑ e ∈ ballCells 2 (m + 1) (boxCenter R m) (2 * k),
          (FactorClusters.openProb (CubicCells.groupFactor (boxSides R m) B)
              (fun e ↦ if IsBoundaryCell e then 1 else
                cellProb _ (Nat.card B) a b J h (m + 1) e) e -
            FactorClusters.openProb (CubicCells.groupFactor (boxSides R m) B)
              (cellProb _ (Nat.card B) a b J h (m + 1)) e) ≤
          C * k ^ 3 * Real.exp (-(c * (R - 2 * k))) := by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  obtain ⟨h₁, C₀, c₀, hh₁, hC₀, hc₀, hbad⟩ := exists_rareShells (B := B) hb hJ hκ
  obtain ⟨h₂, C, θ, hh₂, hC, hθ, hdec⟩ := exists_cellDecay (B := B) ha' hb hJ hκ
  set w := (Nat.card B : ℝ) ^ 2 * (6 * (a' + b + J + h₂)) with hw
  have hw0 : 0 ≤ w := by positivity
  refine ⟨min h₁ h₂, C₀ + C * (125 * w), min c₀ θ, lt_min hh₁ hh₂, by positivity, lt_min hc₀ hθ,
    fun m hm a ha haa h hh R k hk hkR ↦ ?_⟩
  have hh1 : h ∈ Set.Icc 0 h₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hh2 : h ∈ Set.Icc 0 h₂ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
  have hm1 : TorusDecay B (m + 1) a b κ := hm.mono m.succ_pos ha haa hb
  have hR := le_depth_boxCenter R m
  have hkR' : 2 * (k : ℝ) < R := by exact_mod_cast hkR
  have hdeep : IsDeep 2 (m + 1) (boxCenter R m) (2 * k) :=
    (lt_depth_iff m.succ_pos).1 (by push_cast; linarith)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨hdeep, fun η ↦ ?_, ?_⟩
  · refine (hbad _ (m + 1) k m.succ_pos hk a ha hm1 h hh1 _ hdeep η).trans
      ((min_le_right _ _).trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity)) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (by linarith)))) (Real.exp_pos _).le (by positivity)
  · have h1 : ∀ e ∈ ballCells 2 (m + 1) (boxCenter R m) (2 * k),
        FactorClusters.openProb (CubicCells.groupFactor (boxSides R m) B)
            (fun e ↦ if IsBoundaryCell e then 1 else
              cellProb _ (Nat.card B) a b J h (m + 1) e) e -
          FactorClusters.openProb (CubicCells.groupFactor (boxSides R m) B)
            (cellProb _ (Nat.card B) a b J h (m + 1)) e ≤
        weight _ (Nat.card B) a b J h (m + 1) e * (C * Real.exp (-(θ * (R - 2 * k)))) :=
      fun e he ↦ by
        have h2 := hdec (m + 1) m.succ_pos hm a ha haa h hh2 (boxSides R m) e
        have h3 := depth_le_add m.succ_pos (corner_of_mem_cellsIn he)
        have h4 : Real.exp (-(θ * depth 2 (m + 1) (cellCorner e))) ≤
            Real.exp (-(θ * (R - 2 * k))) := by
          refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hθ.le))
          push_cast at h3
          linarith
        have hP := cellProb_mem (n := boxSides R m) hq ha hb hJ hh.1 m.succ_pos
        have hW : 0 ≤ weight (boxSides R m) (Nat.card B) a b J h (m + 1) e := by
          unfold weight
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity)
            (mul_nonneg (hP e).1 (sub_nonneg.2 (hP e).2.le))]
        refine h2.trans ((mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hW)).trans (le_of_eq ?_))
        ring
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    have h5 := sum_weight_ball_le (n := boxSides R m) (b := b) (J := J) hq ha hb hJ hh.1
      m.succ_pos hdeep
    have h6 : ((2 * ((2 * k : ℕ) : ℝ) + 1) ^ 3) * ((Nat.card B : ℝ) ^ 2 * (6 * (a + b + J + h))) ≤
        125 * k ^ 3 * w := by
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (by linarith [hh2.2]) (by positivity))
        (by have := hh.1; positivity) (by positivity)
      calc _ ≤ (5 * (k : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
        _ = _ := by ring
    have hR0 : 0 ≤ (R : ℝ) - 2 * k := by linarith
    calc _ ≤ 125 * (k : ℝ) ^ 3 * w * (C * Real.exp (-(θ * (R - 2 * k)))) :=
          mul_le_mul_of_nonneg_right (h5.trans h6) (by positivity)
      _ = C * (125 * w) * k ^ 3 * Real.exp (-(θ * (R - 2 * k))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀)
          (by positivity)) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
            (min_le_right _ _) hR0))) (Real.exp_pos _).le (by positivity)

end Box

/-! ### Elements of the torus near a link -/

section Torus

variable {N n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B]

/-- A condition is about the values on its links. -/
theorem torusHom_eq_zero {c : (TorusVertex N × Fin 3) ⊕ CubicCells.TorusLink N}
    {σ : CubicCells.TorusLink N → B} (h : ∀ l ∈ torusSet N c, σ l = 0) : torusHom N B c σ = 0 := by
  rcases c with p | l
  · have h1 := h (p.1, p.2 + 1) (mem_insert_self _ _)
    have h2 := h (torusShift p.1 (p.2 + 1), p.2 + 2) (mem_insert_of_mem (mem_insert_self _ _))
    have h3 := h (torusShift p.1 (p.2 + 2), p.2 + 1)
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have h4 := h (p.1, p.2 + 2)
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    change (σ _ - σ _) + (σ _ - σ _) = 0
    rw [h1, h2, h3, h4, sub_zero, add_zero]
  · exact h l (mem_singleton_self _)

/-- **An element of the torus with a link well inside of a sub-box** is an element of the
sub-box. -/
theorem mem_cells_of_link (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) {lo hi : Fin 3 → ℕ}
    (hhi : ∀ j, hi j ≤ n j) {l : BoxLink n}
    (hl : ∀ j, lo j + 1 ≤ (l.val.1 j : ℕ) ∧ (l.val.1 j : ℕ) + 1 ≤ hi j)
    {c : (TorusVertex N × Fin 3) ⊕ CubicCells.TorusLink N}
    (hc : linkPlace hn o l ∈ torusSet N c) : c ∈ (cellsIn lo hi).map (cellPlace hn o) := by
  rcases c with p | l'
  · obtain ⟨e, he⟩ : ∃ e, cellPlace hn o e = .inl p := by
      by_contra! h
      obtain ⟨j, -, hj⟩ := isBoundary_of_mem hn o p h l hc
      have := hl j; have := hhi j
      omega
    rw [← he, (isBox hn o).map_eq e, Finset.mem_map'] at hc
    rcases e with p' | l'
    · refine mem_map.2 ⟨.inl p', mem_cellsIn_inl.2 fun j ↦ ?_, he⟩
      have h1 : ∀ i (hi : (p'.val.1 i : ℕ) < n i), (p'.val.1 j : ℕ) ≤ boxShift p'.val.1 i hi j ∧
          (boxShift p'.val.1 i hi j : ℕ) ≤ p'.val.1 j + 1 := fun i hi ↦ by
        by_cases h : j = i
        · subst h
          rw [boxShift, Function.update_self]
          exact ⟨Nat.le_succ _, le_rfl⟩
        · rw [boxShift, Function.update_of_ne h]
          exact ⟨le_rfl, Nat.le_succ _⟩
      have h2 : (p'.val.1 j : ℕ) ≤ l.val.1 j ∧ (l.val.1 j : ℕ) ≤ p'.val.1 j + 1 := by
        change l ∈ ({plaqLinkA p', plaqLinkB p', plaqLinkC p', plaqLinkD p'} :
          Finset (BoxLink n)) at hc
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        exacts [⟨le_rfl, Nat.le_succ _⟩, h1 _ p'.property.1, h1 _ p'.property.2,
          ⟨le_rfl, Nat.le_succ _⟩]
      have h3 := hl j
      split_ifs <;> omega
    · cases he
  · have h1 : linkPlace hn o l = l' := mem_singleton.1 hc
    refine mem_map.2 ⟨.inr l, mem_cellsIn_inr.2 fun j ↦ ?_, congrArg Sum.inr h1⟩
    have := hl j
    split_ifs <;> omega

end Torus

/-! ### Operators near a vertex -/

section Near

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L] {n : ℕ}

local notation "𝓛" => CubicCells.TorusLink (timeSides L n)

/-- **The square with the side `2 ρ` around the vertex `v`.** -/
def IsNearLink (v : ZMod L × ZMod L) (ρ : ℕ) (e : TorusLink L L) : Prop :=
  ∃ x y : ℕ, x ≤ 2 * ρ ∧ y ≤ 2 * ρ ∧ e.1 = (v.1 - ρ + x, v.2 - ρ + y)

/-- The corner of the box with its middle at the vertex `v` and the time `z`. -/
def boxOrigin (R m : ℕ) (v : ZMod L × ZMod L) (z : Fin (n + 1)) : TorusVertex (timeSides L n) :=
  fun j ↦ atTime v z j - ((boxCenter R m j : ℕ) : ZMod _)

/-- The link `e` at the time `z`. -/
def linkAt (e : TorusLink L L) (z : Fin (n + 1)) : 𝓛 := (atTime e.1 z, if e.2 then 1 else 0)

variable {R m ρ k : ℕ} {v : ZMod L × ZMod L} {z : Fin (n + 1)}

/-- **A link near the vertex** is in the box, near its middle. -/
theorem exists_boxLink (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (hk : ρ + 2 ≤ k)
    (hdeep : IsDeep 2 (m + 1) (boxCenter R m) k) {e : TorusLink L L} (he : IsNearLink v ρ e) :
    ∃ l : BoxLink (boxSides R m), linkPlace hn (boxOrigin R m v z) l = linkAt e z ∧
      ∀ j, ballLo 2 (m + 1) (boxCenter R m) k j + 1 ≤ (l.val.1 j : ℕ) ∧
        (l.val.1 j : ℕ) + 1 ≤ ballHi 2 (m + 1) (boxCenter R m) k j := by
  obtain ⟨x, y, hx, hy, hxy⟩ := he
  have h0 : 1 * k < R ∧ R + 1 * k < 2 * R := hdeep 0
  have h2 : (m + 1) * k < R * (m + 1) ∧ R * (m + 1) + (m + 1) * k < 2 * R * (m + 1) := hdeep 2
  let w : BoxVertex (boxSides R m) := fun j ↦ match j with
    | 0 => ⟨R - ρ + x, by change _ < 2 * R + 1; omega⟩
    | 1 => ⟨R - ρ + y, by change _ < 2 * R + 1; omega⟩
    | 2 => ⟨R * (m + 1), by change _ < 2 * R * (m + 1) + 1; omega⟩
  have hw : (w (if e.2 then 1 else 0) : ℕ) < boxSides R m (if e.2 then 1 else 0) := by
    cases e.2
    · change R - ρ + x < 2 * R; omega
    · change R - ρ + y < 2 * R; omega
  have hcast : ∀ t : ℕ, ((R - ρ + t : ℕ) : ZMod L) = (R : ZMod L) - ρ + t := fun t ↦ by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
  refine ⟨⟨(w, if e.2 then 1 else 0), hw⟩, Prod.ext (funext fun j ↦ ?_) rfl, fun j ↦ ?_⟩
  · fin_cases j
    · change v.1 - ((R : ℕ) : ZMod L) + ((R - ρ + x : ℕ) : ZMod L) = e.1.1
      rw [hcast, hxy]
      ring
    · change v.2 - ((R : ℕ) : ZMod L) + ((R - ρ + y : ℕ) : ZMod L) = e.1.2
      rw [hcast, hxy]
      ring
    · exact sub_add_cancel _ _
  · have h3 : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k m.succ_pos
    fin_cases j
    · change R - 1 * k + 1 ≤ R - ρ + x ∧ R - ρ + x + 1 ≤ R + 1 * k; omega
    · change R - 1 * k + 1 ≤ R - ρ + y ∧ R - ρ + y + 1 ≤ R + 1 * k; omega
    · change R * (m + 1) - (m + 1) * k + 1 ≤ R * (m + 1) ∧
        R * (m + 1) + 1 ≤ R * (m + 1) + (m + 1) * k
      omega

/-- The configuration of a slice, link by link. -/
theorem sliceLift_ne_zero {f : TorusLink L L → G} {l : 𝓛} (h : sliceLift z f l ≠ 0) :
    ∃ e, f e ≠ 1 ∧ l = linkAt e z := by
  obtain ⟨x, i⟩ := l
  have hz : timeOf x = z := by
    by_contra h1
    exact h (ite_eq_right h1)
  have hx : atTime (x 0, x 1) z = x := by
    rw [← hz]
    exact (Z2.timeEquiv L n).apply_symm_apply x
  unfold sliceLift at h
  rw [ite_eq_left hz] at h
  fin_cases i
  · refine ⟨((x 0, x 1), false), fun h1 ↦ h ?_, Prod.ext hx.symm rfl⟩
    exact congrArg Additive.ofMul h1
  · refine ⟨((x 0, x 1), true), fun h1 ↦ h ?_, Prod.ext hx.symm rfl⟩
    exact congrArg Additive.ofMul h1
  · exact (h rfl).elim

theorem sliceLift_one : sliceLift (L := L) z (1 : TorusLink L L → G) = 0 := by
  funext l
  by_contra h
  obtain ⟨e, h1, -⟩ := sliceLift_ne_zero h
  exact h1 rfl

/-- **The changed conditions are near the operator.** -/
theorem shiftCond_eq_zero (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (hk : ρ + 2 ≤ k)
    (hdeep : IsDeep 2 (m + 1) (boxCenter R m) k) {f : TorusLink L L → G}
    (hf : ∀ e, f e ≠ 1 → IsNearLink v ρ e)
    {c : (TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛}
    (hc : c ∉ (ballCells 2 (m + 1) (boxCenter R m) k).map
      (cellPlace hn (boxOrigin R m v z))) :
    shiftCond (Pi.mulSingle (z : ℕ) f) c = 0 := by
  rw [shiftCond, neg_eq_zero]
  by_cases hz : cellTime c = z
  · rw [hz, Pi.mulSingle_eq_same]
    refine torusHom_eq_zero fun l hl ↦ ?_
    by_contra h
    obtain ⟨e, h1, rfl⟩ := sliceLift_ne_zero h
    obtain ⟨u, h2, h3⟩ := exists_boxLink (z := z) hn hk hdeep (hf e h1)
    rw [← h2] at hl
    exact hc (mem_cells_of_link hn _ (fun j ↦ (hdeep j).2.le) h3 hl)
  · rw [Pi.mulSingle_eq_of_ne fun h ↦ hz (Fin.ext h), sliceLift_one, map_zero]

/-- **The character depends on the links near the operator.** -/
theorem pathChar_congr (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (hk : ρ + 2 ≤ k)
    (hdeep : IsDeep 2 (m + 1) (boxCenter R m) k) {u : TorusLink L L → Dual G}
    (hu : ∀ e, u e ≠ 1 → IsNearLink v ρ e) (σ σ' : 𝓛 → Additive G)
    (h : ∀ l ∈ linkPlace hn (boxOrigin R m v z) '' linksIn (ballLo 2 (m + 1) (boxCenter R m) k)
      (ballHi 2 (m + 1) (boxCenter R m) k), σ l = σ' l) :
    pathChar L n (Pi.mulSingle (z : ℕ) u) σ = pathChar L n (Pi.mulSingle (z : ℕ) u) σ' := by
  rw [pathChar_apply, pathChar_apply]
  refine prod_congr rfl fun z' _ ↦ ?_
  by_cases hz : (z' : ℕ) = z
  · rw [hz, Pi.mulSingle_eq_same]
    obtain rfl := Fin.ext hz
    refine prod_congr rfl fun e _ ↦ ?_
    by_cases he : u e = 1
    · rw [he, one_chr, one_chr]
    · obtain ⟨l, h2, h3⟩ := exists_boxLink (z := z') hn hk hdeep (hu e he)
      have h4 : σ (linkAt e z') = σ' (linkAt e z') := h _ ⟨l, fun j ↦ by
        have := h3 j
        split_ifs <;> omega, h2⟩
      change chr (u e) (σ (linkAt e z')).toMul = chr (u e) (σ' (linkAt e z')).toMul
      rw [h4]
  · rw [Pi.mulSingle_eq_of_ne hz, linkPhase_one, linkPhase_one]

/-- Changed conditions add up. -/
theorem shiftCond_mul (s s' : ℕ → TorusLink L L → G) :
    shiftCond (L := L) (n := n) (s * s') = shiftCond s + shiftCond s' := by
  have h1 : ∀ (z : Fin (n + 1)) (f f' : TorusLink L L → G),
      sliceLift z (f * f') = sliceLift z f + sliceLift z f' := fun z f f' ↦ by
    funext ⟨x, i⟩
    rw [Pi.add_apply]
    unfold sliceLift
    split_ifs
    · fin_cases i
      exacts [rfl, rfl, (add_zero 0).symm]
    · exact (add_zero 0).symm
  funext c
  rw [Pi.add_apply]
  simp only [shiftCond, Pi.mul_apply, h1, map_add, neg_add]

/-- Characters multiply. -/
theorem pathChar_mul (u u' : ℕ → TorusLink L L → Dual G) :
    pathChar L n (u * u') = pathChar L n u * pathChar L n u' := by
  ext σ
  change pathChar L n (u * u') σ = pathChar L n u σ * pathChar L n u' σ
  rw [pathChar_apply, pathChar_apply, pathChar_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun z _ ↦ ?_
  simp only [linkPhase, Pi.mul_apply, mul_chr, prod_mul_distrib]

end Near

/-! ### Two operators at distant times -/

section Decoupling

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **The boxes at the times `0` and `L`** of a torus with `2 L` units of time do not meet. -/
theorem disjoint_boxes {L : ℕ} [NeZero L] {R m k T : ℕ} (hT : T = 2 * L * (m + 1) - 1)
    (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L T j) (hRk : R + k < L)
    (hdeep : IsDeep 2 (m + 1) (boxCenter R m) k) (v v' : ZMod L × ZMod L)
    {z : Fin (T + 1)} (hz : (z : ℕ) = L * (m + 1)) :
    Disjoint ((ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn (boxOrigin R m v z)))
      ((univ : Finset (BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m))).map
        (cellPlace hn (boxOrigin R m v' 0))) := by
  let W : (TorusVertex (timeSides L T) × Fin 3) ⊕ CubicCells.TorusLink (timeSides L T) →
      TorusVertex (timeSides L T) := fun c ↦ c.elim Prod.fst Prod.fst
  have hW : ∀ o e, W (cellPlace hn o e) = place o (cellCorner e) := fun o e ↦ by
    rcases e with p | l <;> rfl
  rw [disjoint_left]
  intro c hc hc'
  obtain ⟨e, he, rfl⟩ := mem_map.1 hc
  obtain ⟨e', -, h⟩ := mem_map.1 hc'
  have h1 : place (boxOrigin R m v' 0) (cellCorner e') 2 =
      place (boxOrigin R m v z) (cellCorner e) 2 := by
    rw [← hW, ← hW, h]
  let ζ : ZMod (T + 1) := z
  have h3 : (0 : ZMod (T + 1)) - ((R * (m + 1) : ℕ) : ZMod (T + 1)) +
      ((cellCorner e' 2 : ℕ) : ZMod (T + 1)) = ζ - ((R * (m + 1) : ℕ) :
        ZMod (T + 1)) + ((cellCorner e 2 : ℕ) : ZMod (T + 1)) := h1
  have h4 : ζ = ((L * (m + 1) : ℕ) : ZMod (T + 1)) := by
    rw [← hz]
    exact (ZMod.natCast_zmod_val (n := T + 1) ζ).symm
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hpos : 0 < L * (m + 1) := by positivity
  have hT1 : T + 1 = 2 * (L * (m + 1)) := by rw [hT, ← mul_assoc]; omega
  have h5 : ((T + 1 : ℕ) : ℤ) ∣ (((cellCorner e' 2 : ℕ) : ℤ) - (cellCorner e 2 : ℕ) -
      (L * (m + 1) : ℕ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [h4] at h3
    push_cast at h3 ⊢
    linear_combination h3
  obtain ⟨h6, h7⟩ := corner_of_mem_cellsIn he 2
  have h8 : ballLo 2 (m + 1) (boxCenter R m) k 2 = R * (m + 1) - (m + 1) * k := rfl
  have h9 : ballHi 2 (m + 1) (boxCenter R m) k 2 = R * (m + 1) + (m + 1) * k := rfl
  rw [h8] at h6
  rw [h9] at h7
  have h10 : (cellCorner e' 2 : ℕ) ≤ 2 * R * (m + 1) := Nat.lt_succ_iff.1 (cellCorner e' 2).isLt
  have h11 : R * (m + 1) + (m + 1) * k < L * (m + 1) := by
    rw [mul_comm (m + 1) k, ← add_mul]
    exact Nat.mul_lt_mul_of_pos_right hRk m.succ_pos
  have h12 : 2 * R * (m + 1) = 2 * (R * (m + 1)) := by ring
  have h13 : (m + 1) * k < R * (m + 1) := (hdeep 2).1
  rw [h12] at h10
  rw [hT1] at h5
  obtain ⟨t, ht⟩ := h5
  generalize L * (m + 1) = P at *
  generalize R * (m + 1) = Q at *
  generalize (m + 1) * k = K at *
  have h15 : ((cellCorner e 2 : ℕ) : ℤ) ≤ Q + K ∧ (Q : ℤ) ≤ (cellCorner e 2 : ℕ) + K ∧
      ((cellCorner e' 2 : ℕ) : ℤ) ≤ 2 * Q ∧ (0 : ℤ) ≤ (cellCorner e' 2 : ℕ) ∧
        (Q : ℤ) + K < P ∧ (0 : ℤ) < P := by omega
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h15
  push_cast at ht
  rcases lt_or_ge t 0 with h16 | h16
  · have h17 := mul_nonneg g6.le (by omega : 0 ≤ -(t + 1))
    linarith
  · have h17 := mul_nonneg g6.le h16
    linarith

open scoped Classical in
/-- **Two operators near one vertex at the times `0` and `L` decouple.** -/
theorem exists_decoupling {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ᶠ m : ℕ in atTop, ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, ∀ v : ZMod L × ZMod L,
        ∀ (u₁ u₂ : TorusLink L L → Dual G) (f₁ f₂ : TorusLink L L → G),
        (∀ e, u₁ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, u₂ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, f₁ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, f₂ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        ‖GroupClusters.cmean (torusFactor (timeSides L (2 * L * (m + 1) - 1)) (Additive G))
            (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
              (GroupClusters.ins (torusHom _ (Additive G))
                (shiftCond (Pi.mulSingle 0 f₁ * Pi.mulSingle (L * (m + 1)) f₂))
                (pathChar L _ (Pi.mulSingle 0 u₁ * Pi.mulSingle (L * (m + 1)) u₂))) -
          GroupClusters.cmean (torusFactor (timeSides L (2 * L * (m + 1) - 1)) (Additive G))
            (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
              (GroupClusters.ins (torusHom _ (Additive G)) (shiftCond (Pi.mulSingle 0 f₁))
                (pathChar L _ (Pi.mulSingle 0 u₁))) *
          GroupClusters.cmean (torusFactor (timeSides L (2 * L * (m + 1) - 1)) (Additive G))
            (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
              (GroupClusters.ins (torusHom _ (Additive G))
                (shiftCond (Pi.mulSingle (L * (m + 1)) f₂))
                (pathChar L _ (Pi.mulSingle (L * (m + 1)) u₂)))‖ ≤ Real.exp (-(c * L)) := by
  obtain ⟨h₀, C, c, hh₀, hC, hc, hbounds⟩ := exists_boxBounds (B := Additive G) ha'.le hb hJ hκ
  have hfreq := frequently_torusDecay (B := Additive G) H
  obtain ⟨L₁, hL₁⟩ := Z2.exists_pow_mul_exp_le (32 * C * Real.exp c) (c := c / 10) (ν := 1)
    (by positivity) one_pos
  refine ⟨h₀, c / 20, hh₀, by positivity, max L₁ 60, fun L _ hL ↦ hfreq.mono fun m hm a ha h hh v
    u₁ u₂ f₁ f₂ hu₁ hu₂ hf₁ hf₂ ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hL60⟩ := hL
  set R := (L - 1) / 2 with hR
  set k := L / 10 with hk
  have hk0 : 0 < k := by omega
  have hkR : 2 * k < R := by omega
  have hRL : 2 * R + 1 ≤ L := by omega
  have hRk : R + 2 * k < L := by omega
  set T := 2 * L * (m + 1) - 1 with hT
  have hn : ∀ j, boxSides R m j + 1 ≤ timeSides L T j := fun j ↦ by
    fin_cases j
    · exact hRL
    · exact hRL
    · change 2 * R * (m + 1) + 1 ≤ T + 1
      have h1 := Nat.mul_le_mul_right (m + 1) (show 2 * R + 1 ≤ 2 * L by omega)
      have h2 : 2 * R * (m + 1) + 1 ≤ (2 * R + 1) * (m + 1) := by
        rw [add_mul, one_mul]
        omega
      omega
  have hpos : 0 < L * (m + 1) := by positivity
  have hT1 : T + 1 = 2 * (L * (m + 1)) := by
    rw [hT, ← mul_assoc]
    exact Nat.sub_add_cancel (by rw [mul_assoc]; omega)
  let z : Fin (T + 1) := ⟨L * (m + 1), by
    rw [hT1, two_mul]; exact Nat.lt_add_of_pos_left hpos⟩
  obtain ⟨hdeep2, hβ, hι⟩ := hbounds m hm a ha.1 ha.2 h hh R k hk0 hkR
  have hdeep1 : IsDeep 2 (m + 1) (boxCenter R m) k := isDeep_mono (by omega) hdeep2
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard : Nat.card (Additive G) = Fintype.card G := Nat.card_eq_fintype_card.trans
    (Fintype.card_congr Additive.toMul)
  set p := torusProb (L := L) (n := T) (Fintype.card G) a b J h ((m : ℝ) + 1) with hp
  have hp0 : ∀ e, 0 ≤ p e := fun e ↦ (torusProb_mem hq ha.1 hb hJ hh.1 hr e).1
  have hp1 : ∀ e, p e ≤ 1 := fun e ↦ (torusProb_mem hq ha.1 hb hJ hh.1 hr e).2
  have hp₀ : ∀ (o : TorusVertex (timeSides L T)) e, p (cellPlace hn o e) =
      cellProb (boxSides R m) (Nat.card (Additive G)) a b J h (m + 1) e := fun o e ↦ by
    rw [hcard]
    rcases e with e | l <;> simp only [cellProb, Nat.cast_add, Nat.cast_one] <;> rfl
  -- the two shells
  have hbox : ∀ j, 0 < ballLo 2 (m + 1) (boxCenter R m) (2 * k) j ∧
      ballHi 2 (m + 1) (boxCenter R m) (2 * k) j < boxSides R m j := fun j ↦ by
    have := hdeep2 j
    simp only [ballLo, ballHi]
    omega
  have hshell : ∀ j, ballLo 2 (m + 1) (boxCenter R m) (2 * k) j <
      ballLo 2 (m + 1) (boxCenter R m) k j ∧ ballHi 2 (m + 1) (boxCenter R m) k j <
        ballHi 2 (m + 1) (boxCenter R m) (2 * k) j := fun j ↦ by
    have h1 := hdeep2 j
    have h2 : blockSide 2 (m + 1) j * (2 * k) = 2 * (blockSide 2 (m + 1) j * k) := by ring
    have h3 := Nat.mul_pos (blockSide_pos (τ := 2) m.succ_pos j) hk0
    rw [h2] at h1
    simp only [ballLo, ballHi, h2]
    generalize blockSide 2 (m + 1) j * k = w at *
    omega
  set β := C * k ^ 3 * Real.exp (-(c * k)) with hβd
  set ι := C * k ^ 3 * Real.exp (-(c * (R - 2 * k))) with hιd
  have hbad : ∀ o : TorusVertex (timeSides L T), FactorClusters.mean
      (torusFactor (timeSides L T) (Additive G)) p (fun O ↦
        if GroupClusters.HasCutoff (torusHom (timeSides L T) (Additive G))
          ((ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o))
          ((ballCells 2 (m + 1) (boxCenter R m) (2 * k)).map (cellPlace hn o))
          (linkPlace hn o '' linksIn (ballLo 2 (m + 1) (boxCenter R m) k)
            (ballHi 2 (m + 1) (boxCenter R m) k))
          (linkPlace hn o '' linksIn (ballLo 2 (m + 1) (boxCenter R m) (2 * k))
            (ballHi 2 (m + 1) (boxCenter R m) (2 * k))) O then 0 else 1) ≤ β + ι := fun o ↦
    mean_not_hasCutoff_le (B := Additive G) hn o hp0 hp1 (hp₀ o) hbox hshell hβ hι
  have hinf : ∀ (o : TorusVertex (timeSides L T)) η, _ := fun o η ↦
    (sum_influence_le (B := Additive G) hn o hp0 hp1 (hp₀ o)
      (ballCells 2 (m + 1) (boxCenter R m) (2 * k)) η).trans hι
  have hfac : GroupClusters.countFactor (GroupClusters.kernels
      (torusHom (timeSides L T) (Additive G))) = torusFactor (timeSides L T) (Additive G) := by
    rw [kernels_torusHom]; rfl
  have hdis := disjoint_boxes hT hn hRk hdeep2 v v (z := z) rfl
  have hsub : (ballCells 2 (m + 1) (boxCenter R m) k).map
      (cellPlace hn (boxOrigin R m v z)) ⊆ (ballCells 2 (m + 1) (boxCenter R m) (2 * k)).map
        (cellPlace hn (boxOrigin R m v z)) := map_subset_map.2 (ballCells_mono _ (by omega))
  have hdis' : Disjoint ((ballCells 2 (m + 1) (boxCenter R m) k).map
      (cellPlace hn (boxOrigin R m v z))) ((ballCells 2 (m + 1) (boxCenter R m) (2 * k)).map
        (cellPlace hn (boxOrigin R m v 0))) :=
    (hdis.mono_left hsub).mono_right (map_subset_map.2 (subset_univ _))
  have hρ : k - 2 + 2 ≤ k := by omega
  have hΛ : Disjoint (linkPlace hn (boxOrigin R m v z) ''
      linksIn (ballLo 2 (m + 1) (boxCenter R m) k) (ballHi 2 (m + 1) (boxCenter R m) k))
      (linkPlace hn (boxOrigin R m v 0) '' linksIn (ballLo 2 (m + 1) (boxCenter R m) (2 * k))
        (ballHi 2 (m + 1) (boxCenter R m) (2 * k))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact disjoint_left.1 hdis' (mem_map.2 ⟨.inr x, mem_cellsIn_inr.2 hx, rfl⟩)
      (mem_map.2 ⟨.inr y, mem_cellsIn_inr.2 hy, congrArg Sum.inr hxy⟩)
  have key := GroupClusters.norm_mean_ins_sub_le (r := torusHom (timeSides L T) (Additive G))
    (p := p) hp0 hp1 (β := β + ι) (ι := ι)
    (φ₁ := shiftCond (Pi.mulSingle ((0 : Fin (T + 1)) : ℕ) f₁))
    (φ₂ := shiftCond (Pi.mulSingle (z : ℕ) f₂))
    (χ₁ := pathChar L T (Pi.mulSingle ((0 : Fin (T + 1)) : ℕ) u₁))
    (χ₂ := pathChar L T (Pi.mulSingle (z : ℕ) u₂))
    (map_subset_map.2 (ballCells_mono _ (by omega))) hsub hdis hdis'
    (torusHom_congr hn (boxOrigin R m v 0)) (torusHom_congr hn (boxOrigin R m v z))
    (fun e he ↦ shiftCond_eq_zero hn hρ hdeep1 hf₁ he)
    (fun e he ↦ shiftCond_eq_zero hn hρ hdeep1 hf₂ he)
    (pathChar_congr hn hρ hdeep1 hu₁) (pathChar_congr hn hρ hdeep1 hu₂)
    hΛ
    (by rw [hfac]; exact hbad _) (by rw [hfac]; exact hbad _)
    (fun η ↦ by rw [hfac]; exact hinf _ η)
  rw [hfac, ← shiftCond_mul, ← pathChar_mul] at key
  refine key.trans ?_
  -- the numbers
  have hLr : (60 : ℝ) ≤ L := by exact_mod_cast hL60
  have hk1 : (L : ℝ) / 10 - 1 ≤ k := by
    have : (L : ℝ) ≤ 10 * k + 9 := by exact_mod_cast (by omega : L ≤ 10 * k + 9)
    linarith
  have hk2 : (k : ℝ) ≤ L / 10 := by
    have : 10 * (k : ℝ) ≤ L := by exact_mod_cast (by omega : 10 * k ≤ L)
    linarith
  have hR1 : (L : ℝ) / 2 - 1 ≤ R := by
    have : (L : ℝ) ≤ 2 * R + 2 := by exact_mod_cast (by omega : L ≤ 2 * R + 2)
    linarith
  set E := Real.exp c * Real.exp (-(c / 10 * L)) with hE
  have hE1 : Real.exp (-(c * k)) ≤ E := by
    rw [hE, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hE2 : Real.exp (-(c * (R - 2 * k))) ≤ E := by
    rw [hE, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hk3 : (k : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) 3
  have hb1 : β ≤ C * L ^ 3 * E := mul_le_mul (mul_le_mul_of_nonneg_left hk3 hC) hE1
    (Real.exp_pos _).le (by positivity)
  have hb2 : ι ≤ C * L ^ 3 * E := mul_le_mul (mul_le_mul_of_nonneg_left hk3 hC) hE2
    (Real.exp_pos _).le (by positivity)
  have h1 := hL₁ L hL1
  have h2 : c / 10 / 2 = c / 20 := by ring
  rw [h2, one_mul] at h1
  refine le_trans ?_ h1
  have h3 : 32 * C * Real.exp c * L ^ 3 * Real.exp (-(c / 10 * L)) = 32 * (C * L ^ 3 * E) := by
    rw [hE]; ring
  rw [h3]
  have h4 : 0 ≤ C * (L : ℝ) ^ 3 * E := by positivity
  linarith

end Decoupling

end LGT.AbelianFields

end
