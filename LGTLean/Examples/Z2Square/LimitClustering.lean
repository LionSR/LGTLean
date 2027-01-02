/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.VolumeLimit

/-!
# The toric code in two fields: exponential clustering in the limit of large volumes

For the toric code in two fields, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, in the
phase with topological order, and for finite sets `P`, `Q` of links, called patterns, let
`ω(P, Q)` be the limit `L → ∞` of the expectations of `Π_{e ∈ P} Z_e Π_{e ∈ Q} X_e` on the `L × L`
torus, which is common to the four low states (`LGT.Z2.limitMean`,
`LGT.Z2.exists_limitExpectation`).

* `LGT.Z2.exists_limitMean_clustering`: **for two patterns in squares of side `r` at the distance
  `D`, the limit of the product differs from the product of the limits by at most
  `C_r e^{-c_r D}`**, for `0 ≤ h ≤ h₀`, with constants that do not depend on `h` and the places.
  The limits do not depend on the place.

*Proof.* On a large torus the insertion of the second pattern is a function of cells outside of a
box around the first one, and the influence of the outside on the first pattern is exponentially
small in the side of the box (`LGT.Z2.exists_insertion_influence`).

For `h < 0` the limit is `(-1)^{|P|} ω_{-h}(P, Q)`, by the flip of all links
(`LGT.Z2.exists_limitExpectation`), so the same bound holds for patterns `P` that do not overlap.
-/

open Finset Matrix Filter
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising LGT.CubicCells LGT.SpinClusters

/-! ### Shifted patterns -/

/-- The pattern shifted by `x`. -/
def shiftPattern (x : ℕ × ℕ) (P : Finset ((ℕ × ℕ) × Bool)) : Finset ((ℕ × ℕ) × Bool) :=
  P.image fun e ↦ ((e.1.1 + x.1, e.1.2 + x.2), e.2)

/-- The vertex `v + x` of the torus. -/
def shiftVertex {L : ℕ} (v : ZMod L × ZMod L) (x : ℕ × ℕ) : ZMod L × ZMod L :=
  (v.1 + (x.1 : ZMod L), v.2 + (x.2 : ZMod L))

/-- Placing the pattern shifted by `x` at `v` is the same as placing the pattern at `v + x`. -/
theorem image_shiftPattern {L : ℕ} (v : ZMod L × ZMod L) (x : ℕ × ℕ)
    (P : Finset ((ℕ × ℕ) × Bool)) :
    (shiftPattern x P).image (linkAt v) = P.image (linkAt (shiftVertex v x)) := by
  rw [shiftPattern, image_image]
  refine image_congr fun e _ ↦ ?_
  simp only [Function.comp_apply, linkAt, shiftVertex]
  push_cast
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp only <;> ring

/-- The distance of two places. -/
def placeDist (x y : ℕ × ℕ) : ℕ :=
  max ((x.1 : ℤ) - y.1).natAbs ((x.2 : ℤ) - y.2).natAbs

/-- The cells at a place far from `x` are not in the box around `x`. -/
theorem notMem_box_of_placeDist {L : ℕ} [NeZero L] {n R m r : ℕ}
    (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (v : ZMod L × ZMod L) {x y : ℕ × ℕ}
    (hxy : R + r ≤ placeDist x y) (hL : x.1 + x.2 + y.1 + y.2 + 2 * R + r + 1 ≤ L)
    {c : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)} {a b : ℕ}
    (ha : a < r) (hb : b < r) (hc : torusCorner c =
      atTime ((shiftVertex v y).1 + (a : ZMod L), (shiftVertex v y).2 + (b : ZMod L)) 0) :
    c ∉ univ.map (cellPlace hn (boxOrigin R m (shiftVertex v x) 0)) := fun h ↦ by
  obtain ⟨e, -, rfl⟩ := mem_map.1 h
  rw [torusCorner_cellPlace] at hc
  have key : ∀ {w : ZMod L} {p q c d : ℕ}, c < 2 * R + 1 → d < r → p + 2 * R + 1 ≤ L →
      q + R + r ≤ L → w + (p : ZMod L) - ((R : ℕ) : ZMod L) + (c : ZMod L) =
        w + (q : ZMod L) + (d : ZMod L) → ((p : ℤ) - q).natAbs < R + r :=
    fun {w p q c d} hc hd hp hq h1 ↦ by
      have h2 : ((p + c : ℕ) : ZMod L) = ((q + d + R : ℕ) : ZMod L) := by
        push_cast
        linear_combination h1
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega
  have h1 := key (w := v.1) (p := x.1) (q := y.1) (cellCorner e 0).isLt ha (by omega) (by omega)
    (congrFun hc 0)
  have h2 := key (w := v.2) (p := x.2) (q := y.2) (cellCorner e 1).isLt hb (by omega) (by omega)
    (congrFun hc 1)
  exact absurd hxy (not_le.2 (max_lt h1 h2))

/-! ### One torus -/

/-- **Clustering on a torus**, for all fields in `[0, h₀]`. -/
theorem exists_twoTimeMean_clustering {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0, ∀ r : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ s ∈ Set.Icc 0 h₀, ∀ P Q P' Q' : Finset ((ℕ × ℕ) × Bool),
      (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → (∀ e ∈ P' ∪ Q', e.1.1 < r ∧ e.1.2 < r) →
      ∀ x y : ℕ × ℕ, ∀ (L : ℕ) [NeZero L], 4 * (x.1 + x.2 + y.1 + y.2 + r + 1) ≤ L →
      ∀ v : ZMod L × ZMod L,
        |twoTimeMean κ (-(2 * β)) J L s (localMatrix
            ((shiftPattern x P ∪ shiftPattern y P').image (linkAt v))
            ((shiftPattern x Q ∪ shiftPattern y Q').image (linkAt v))) -
          twoTimeMean κ (-(2 * β)) J L s
              (localMatrix ((shiftPattern x P).image (linkAt v))
                ((shiftPattern x Q).image (linkAt v))) *
            twoTimeMean κ (-(2 * β)) J L s
              (localMatrix ((shiftPattern y P').image (linkAt v))
                ((shiftPattern y Q').image (linkAt v)))| ≤
          C * Real.exp (-(c * placeDist x y)) := by
  classical
  obtain ⟨M, hM, h₀, hh₀, C₀, c₀, C, θ, hC₀, hc₀, hC, hθ, hin⟩ :=
    exists_cellInputs_of_criterion hκ.le hβ hJ h
  obtain ⟨hbad, hcell⟩ := hin κ ⟨hκ.le, le_rfl⟩
  have hb : 0 ≤ -(2 * β) := by linarith
  refine ⟨h₀, hh₀, fun r ↦ ?_⟩
  obtain ⟨C', c', hC', hc', R₀, H⟩ := exists_insertion_influence hκ hb hJ.le hh₀.le hC₀ hc₀ hC hθ
    hbad hcell r
  set A : ℝ := 3 ^ (4 * (2 * r ^ 2)) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  set N₀ := R₀ + 2 * r + 1 with hN₀
  refine ⟨2 * A ^ 2 * (C' + 1) * Real.exp (c' * N₀), c', by positivity, hc',
    fun s hs P Q P' Q' hPQ hPQ' x y L _ hL v ↦ ?_⟩
  set D := placeDist x y with hD
  have hDle : D ≤ x.1 + x.2 + y.1 + y.2 := by
    rw [hD, placeDist]
    omega
  -- the numbers of the factors
  have hcard : ∀ P : Finset ((ℕ × ℕ) × Bool), (∀ e ∈ P, e.1.1 < r ∧ e.1.2 < r) →
      P.card ≤ 2 * r ^ 2 := fun P hP ↦ by
    refine (card_le_card (t := (range r ×ˢ range r) ×ˢ (univ : Finset Bool)) fun e he ↦ ?_).trans
      (le_of_eq ?_)
    · exact mem_product.2 ⟨mem_product.2 ⟨mem_range.2 (hP e he).1, mem_range.2 (hP e he).2⟩,
        mem_univ _⟩
    · rw [card_product, card_product, card_range, card_univ, Fintype.card_bool]
      ring
  set G := P.image (linkAt (shiftVertex v x)) with hG
  set F := Q.image (linkAt (shiftVertex v x)) with hF
  set G' := P'.image (linkAt (shiftVertex v y)) with hG'
  set F' := Q'.image (linkAt (shiftVertex v y)) with hF'
  have cG : G.card ≤ 2 * r ^ 2 :=
    card_image_le.trans (hcard P fun e he ↦ hPQ e (mem_union_left _ he))
  have cF : F.card ≤ 2 * r ^ 2 :=
    card_image_le.trans (hcard Q fun e he ↦ hPQ e (mem_union_right _ he))
  have cG' : G'.card ≤ 2 * r ^ 2 :=
    card_image_le.trans (hcard P' fun e he ↦ hPQ' e (mem_union_left _ he))
  have cF' : F'.card ≤ 2 * r ^ 2 :=
    card_image_le.trans (hcard Q' fun e he ↦ hPQ' e (mem_union_right _ he))
  have cGG := card_union_le G G'
  have cFF := card_union_le F F'
  rw [image_union, image_union, image_shiftPattern, image_shiftPattern, image_shiftPattern,
    image_shiftPattern, ← hG, ← hF, ← hG', ← hF']
  have key : ∀ s ∈ Set.Ioc 0 h₀,
      |twoTimeMean κ (-(2 * β)) J L s (localMatrix (G ∪ G') (F ∪ F')) -
        twoTimeMean κ (-(2 * β)) J L s (localMatrix G F) *
          twoTimeMean κ (-(2 * β)) J L s (localMatrix G' F')| ≤
        2 * A ^ 2 * (C' + 1) * Real.exp (c' * N₀) * Real.exp (-(c' * D)) := fun s hs ↦ by
    have hlim := fun G F ↦ tendsto_twoTimeMean (L := L) (by omega) hκ hb hJ.le hs.1 G F
    refine le_of_tendsto_of_frequently ((hlim _ _).sub ((hlim _ _).mul (hlim _ _))).abs
      (hM.mono fun m hm ↦ ?_)
    set n := 2 * (L * (m + 1)) - 1 with hn
    set t := gridCoupling L n κ (-(2 * β)) J s m with ht
    obtain ⟨hP0, hP1⟩ := gridProb_mem (L := L) (n := n) (m := m) hκ.le hb hJ.le hs.1.le
    -- the size of the insertions
    have hbd : ∀ G F : Finset ((ZMod L × ZMod L) × Bool), G.card + F.card ≤ 4 * (2 * r ^ 2) →
        SpinClusters.mean (torusSet (timeSides L n)) (couplingProb t)
          (fun O ↦ |localInsertion t G F 0 0 O|) ≤ A := fun G F hGF ↦
      (mean_abs_localInsertion_le hκ hb hJ.le hs.1 m G F 0 0 hP0 hP1 (fun _ _ ↦ rfl)
        fun _ _ ↦ rfl).trans (pow_le_pow_right₀ (by norm_num) hGF)
    have habs : ∀ G F : Finset ((ZMod L × ZMod L) × Bool), G.card + F.card ≤ 4 * (2 * r ^ 2) →
        |SpinClusters.mean (torusSet (timeSides L n)) (couplingProb t)
          (localInsertion t G F 0 0)| ≤ A := fun G F hGF ↦ by
      refine le_trans (abs_le.2 ⟨?_, ?_⟩) (hbd G F hGF)
      · have h1 := SpinClusters.mean_mono (S := torusSet (timeSides L n))
          (F := fun O ↦ -1 * |localInsertion t G F 0 0 O|) hP0 hP1 fun O ↦ by
            have := neg_abs_le (localInsertion t G F 0 0 O); linarith
        rw [SpinClusters.mean_const_mul] at h1
        linarith
      · exact SpinClusters.mean_mono hP0 hP1 fun O ↦ le_abs_self _
    have hA0 : 0 < A := by positivity
    by_cases hDN : D < N₀
    · -- near patterns
      have h1 := habs (G ∪ G') (F ∪ F') (by omega)
      have h2 := habs G F (by omega)
      have h3 := habs G' F' (by omega)
      have h4 : 1 ≤ Real.exp (c' * N₀) * Real.exp (-(c' * D)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h5 : (D : ℝ) ≤ N₀ := by exact_mod_cast hDN.le
        have := mul_le_mul_of_nonneg_left h5 hc'.le
        linarith
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have h5 := mul_le_mul h2 h3 (abs_nonneg _) hA0.le
      have h6 : A + A * A ≤ 2 * A ^ 2 * (C' + 1) := by
        have : 0 ≤ A ^ 2 * C' := by positivity
        nlinarith
      calc _ ≤ A + A * A := add_le_add h1 h5
        _ ≤ 2 * A ^ 2 * (C' + 1) * 1 := by rw [mul_one]; exact h6
        _ ≤ 2 * A ^ 2 * (C' + 1) * (Real.exp (c' * N₀) * Real.exp (-(c' * D))) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    -- distant patterns
    push Not at hDN
    obtain ⟨R, hR⟩ : ∃ R, D = R + r := ⟨D - r, by omega⟩
    have hsides : ∀ j, boxSides R m j + 1 ≤ timeSides L n j := boxSides_le_time (by omega) (by
      have h1 := Nat.mul_le_mul_right (m + 1) (show 2 * R + 1 ≤ L by omega)
      have h2 : (2 * R + 1) * (m + 1) = 2 * R * (m + 1) + (m + 1) := by ring
      omega)
    obtain ⟨_, HR⟩ := H R (by omega) m hm s hs P Q hPQ
    have HL := (HR L n hsides (shiftVertex v x)).2
    set K := univ.map (cellPlace hsides (boxOrigin R m (shiftVertex v x) 0)) with hK
    have hout : ∀ e ∈ P' ∪ Q', spaceCell (n := n) 0 (linkAt (shiftVertex v y) e) ∉ K ∧
        slabCell (n := n) 0 (linkAt (shiftVertex v y) e) ∉ K := fun e he ↦
      ⟨notMem_box_of_placeDist hsides v hR.ge (by omega) (hPQ' e he).1 (hPQ' e he).2 rfl,
        notMem_box_of_placeDist hsides v hR.ge (by omega) (hPQ' e he).1 (hPQ' e he).2 rfl⟩
    have hin : ∀ e ∈ P ∪ Q, spaceCell (n := n) 0 (linkAt (shiftVertex v x) e) ∈ K ∧
        slabCell (n := n) 0 (linkAt (shiftVertex v x) e) ∈ K := fun e he ↦ by
      constructor
      · obtain ⟨c, -, h1⟩ := (exists_common_cell (m := m) (show r < R by omega) (hPQ e he).1
          (hPQ e he).2 (linkDirection e.2)).2
        exact mem_map.2 ⟨c, mem_univ _, h1 L n hsides _⟩
      · obtain ⟨c, -, h1⟩ := (exists_common_cell (m := m) (show r < R by omega) (hPQ e he).1
          (hPQ e he).2 (if e.2 then 0 else 1)).1
        exact mem_map.2 ⟨c, mem_univ _, h1 L n hsides _⟩
    -- the insertion of both patterns is the product
    have hprod : localInsertion t (G ∪ G') (F ∪ F') (0 : Fin (n + 1)) 0 =
        fun O ↦ localInsertion t G F 0 0 O * localInsertion t G' F' 0 0 O := funext fun O ↦ by
      have d1 : Disjoint (G.image (spaceCell (n := n) 0)) (G'.image (spaceCell 0)) := by
        rw [disjoint_left]
        rintro _ h1 h2
        obtain ⟨_, h3, rfl⟩ := mem_image.1 h1
        obtain ⟨e, he, rfl⟩ := mem_image.1 h3
        obtain ⟨_, h4, h5⟩ := mem_image.1 h2
        obtain ⟨e', he', rfl⟩ := mem_image.1 h4
        exact (hout e' (mem_union_left _ he')).1 (h5 ▸ (hin e (mem_union_left _ he)).1)
      have d2 : Disjoint (F.image (slabCell (n := n) 0)) (F'.image (slabCell 0)) := by
        rw [disjoint_left]
        rintro _ h1 h2
        obtain ⟨_, h3, rfl⟩ := mem_image.1 h1
        obtain ⟨e, he, rfl⟩ := mem_image.1 h3
        obtain ⟨_, h4, h5⟩ := mem_image.1 h2
        obtain ⟨e', he', rfl⟩ := mem_image.1 h4
        exact (hout e' (mem_union_right _ he')).2 (h5 ▸ (hin e (mem_union_right _ he)).2)
      simp only [localInsertion, insertion]
      rw [image_union, image_union, prod_union d1, prod_union d2]
      ring
    rw [hprod]
    have h1 := abs_covariance_le (S := torusSet (timeSides L n)) K hP0 hP1
      (φ := localInsertion t G F 0 0) (φ' := localInsertion t G' F' 0 0) (fun O O' hO ↦ by
        have h2 : ∀ c, c ∉ K → (c ∈ O ↔ c ∈ O') := fun c hc ↦ by
          have h3 := Finset.ext_iff.1 hO c
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at h3
          exact ⟨fun h ↦ (h3.1 ⟨h, hc⟩).1, fun h ↦ (h3.2 ⟨h, hc⟩).1⟩
        refine localInsertion_congr t (fun e he ↦ ?_) fun e he ↦ ?_
        · obtain ⟨e', he', rfl⟩ := mem_image.1 he
          exact h2 _ (hout e' (mem_union_left _ he')).1
        · obtain ⟨e', he', rfl⟩ := mem_image.1 he
          exact h2 _ (hout e' (mem_union_right _ he')).2) HL
    refine h1.trans ?_
    have h2 := hbd G' F' (by omega)
    have h20 := (SpinClusters.mean_const (S := torusSet (timeSides L n)) hP0 hP1 0).symm.le.trans
      (SpinClusters.mean_mono hP0 hP1 fun O ↦ abs_nonneg (localInsertion t G' F' 0 0 O))
    have h3 : Real.exp (-(c' * R)) ≤ Real.exp (c' * N₀) * Real.exp (-(c' * D)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : (D : ℝ) ≤ R + N₀ := by exact_mod_cast (show D ≤ R + N₀ by omega)
      have := mul_le_mul_of_nonneg_left h4 hc'.le
      linarith
    set E := Real.exp (c' * N₀) * Real.exp (-(c' * D)) with hE
    have hE0 : 0 < E := by positivity
    calc _ ≤ 2 * (C' * E) * A := mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 hC') zero_le_two) h2 h20 (by positivity)
      _ ≤ 2 * ((C' + 1) * E) * A ^ 2 := by
          have h4 : A ≤ A ^ 2 := by nlinarith
          gcongr
          linarith
      _ = _ := by rw [hE]; ring
  have h1 : closure (Set.Ioc 0 h₀) ⊆ {s |
      |twoTimeMean κ (-(2 * β)) J L s (localMatrix (G ∪ G') (F ∪ F')) -
        twoTimeMean κ (-(2 * β)) J L s (localMatrix G F) *
          twoTimeMean κ (-(2 * β)) J L s (localMatrix G' F')| ≤
        2 * A ^ 2 * (C' + 1) * Real.exp (c' * N₀) * Real.exp (-(c' * D))} :=
    closure_minimal key (isClosed_le ((continuous_twoTimeMean κ _ J _ _).sub
      ((continuous_twoTimeMean κ _ J _ _).mul (continuous_twoTimeMean κ _ J _ _))).abs
        continuous_const)
  rw [closure_Ioc hh₀.ne] at h1
  exact h1 hs

/-! ### The limit -/

/-- A pattern is in a square. -/
theorem exists_side (P Q : Finset ((ℕ × ℕ) × Bool)) :
    ∃ r, ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r := by
  refine ⟨(P ∪ Q).sup (fun e ↦ e.1.1 + e.1.2) + 1, fun e he ↦ ?_⟩
  have h1 := le_sup (f := fun e : (ℕ × ℕ) × Bool ↦ e.1.1 + e.1.2) he
  omega

/-- The means on the tori converge to the limit, at the place `0`. -/
theorem exists_tendsto_limitMean {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0, ∀ s ∈ Set.Icc 0 h₀,
      ∀ (P Q : Finset ((ℕ × ℕ) × Bool)) (v : (n : ℕ) → ZMod (n + 1) × ZMod (n + 1)),
        Tendsto (fun n : ℕ ↦ twoTimeMean (L := n + 1) κ (-(2 * β)) J (n + 1 : ℕ) s
          (localMatrix (P.image (linkAt (v n))) (Q.image (linkAt (v n))))) atTop
            (nhds (limitMean κ (-(2 * β)) J s P Q)) := by
  obtain ⟨h₀, hh₀, H⟩ := exists_abs_twoTimeMean_sub_limitMean_le hκ hβ hJ h
  refine ⟨h₀, hh₀, fun s hs P Q v ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_side P Q
  obtain ⟨C, c, hC, hc, L₀, H⟩ := H r
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ ↦ c * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hc
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero' (.of_forall fun n ↦ dist_nonneg) ?_ h2
  filter_upwards [eventually_ge_atTop L₀] with n hn
  rw [Real.dist_eq]
  exact H (n + 1) (by omega) s hs P Q hr (v n)

/-- **The limits do not depend on the place, and they cluster exponentially**, for all fields in
`[0, h₀]`. -/
theorem exists_limitMean_clustering {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0,
      (∀ s ∈ Set.Icc 0 h₀, ∀ (P Q : Finset ((ℕ × ℕ) × Bool)) (x : ℕ × ℕ),
        limitMean κ (-(2 * β)) J s (shiftPattern x P) (shiftPattern x Q) =
          limitMean κ (-(2 * β)) J s P Q) ∧
      ∀ r : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
        ∀ s ∈ Set.Icc 0 h₀, ∀ P Q P' Q' : Finset ((ℕ × ℕ) × Bool),
        (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → (∀ e ∈ P' ∪ Q', e.1.1 < r ∧ e.1.2 < r) →
        ∀ x y : ℕ × ℕ,
          |limitMean κ (-(2 * β)) J s (shiftPattern x P ∪ shiftPattern y P')
              (shiftPattern x Q ∪ shiftPattern y Q') -
            limitMean κ (-(2 * β)) J s P Q * limitMean κ (-(2 * β)) J s P' Q'| ≤
              C * Real.exp (-(c * placeDist x y)) := by
  obtain ⟨h₁, hh₁, H₁⟩ := exists_tendsto_limitMean hκ hβ hJ h
  obtain ⟨h₂, hh₂, H₂⟩ := exists_twoTimeMean_clustering hκ hβ hJ h
  have hshift : ∀ s ∈ Set.Icc 0 (min h₁ h₂), ∀ (P Q : Finset ((ℕ × ℕ) × Bool)) (x : ℕ × ℕ),
      limitMean κ (-(2 * β)) J s (shiftPattern x P) (shiftPattern x Q) =
        limitMean κ (-(2 * β)) J s P Q := fun s hs P Q x ↦ by
    have hs' : s ∈ Set.Icc 0 h₁ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have h1 := H₁ s hs' (shiftPattern x P) (shiftPattern x Q) fun _ ↦ 0
    simp only [image_shiftPattern] at h1
    exact tendsto_nhds_unique h1 (H₁ s hs' P Q fun n ↦ shiftVertex 0 x)
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, hshift, fun r ↦ ?_⟩
  obtain ⟨C, c, hC, hc, H₂⟩ := H₂ r
  refine ⟨C, c, hC, hc, fun s hs P Q P' Q' hPQ hPQ' x y ↦ ?_⟩
  have hs1 : s ∈ Set.Icc 0 h₁ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hs2 : s ∈ Set.Icc 0 h₂ := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  rw [← hshift s hs P Q x, ← hshift s hs P' Q' y]
  have hl := fun P Q ↦ H₁ s hs1 P Q fun _ ↦ 0
  refine le_of_tendsto ((hl _ _).sub ((hl _ _).mul (hl _ _))).abs ?_
  filter_upwards [eventually_ge_atTop (4 * (x.1 + x.2 + y.1 + y.2 + r + 1))] with n hn
  exact H₂ s hs2 P Q P' Q' hPQ hPQ' x y (n + 1) (by omega) 0

end LGT.Z2

end
