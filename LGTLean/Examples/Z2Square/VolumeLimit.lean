/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.StableLocalOrder

/-!
# The toric code in two fields: local expectations in different volumes

The mean of a product of operators `Z_e` and `X_e` in a square of a fixed size, in the state
`e^{-2LH}` on the `L × L` torus, for the toric code in two fields.

* `LGT.SpinClusters.IsBox.mean_outer_empty`: if all elements outside of the inner system are closed,
  the mean of a function of its elements is the mean in the inner system alone.
* `LGT.Z2.exists_volume_independence`: **for `κ < l |β|`, `J > 0` and `0 ≤ h ≤ h₀` the means on two
  tori with sides of at least `L`, for the same pattern of links at any two places, differ by at
  most `C e^{-c L}`.** So they converge exponentially fast for `L → ∞`, and the limit does not
  depend on the place.
* `LGT.Z2.exists_limitExpectation`: **for `|h| ≤ h₀` the matrix of the product between the four low
  states is, up to `C_r e^{-c_r L}`, a number `ω` times the identity, and `ω` does not depend on
  `L`, on the place and on the level.** On the torus there are four levels, but their local
  expectations have one common limit. If the four levels came from a broken symmetry, there would
  be several.

*Proof.* In the classical model the mean on each torus is close to the mean in one box with free
links that fits into both (`LGT.Z2.exists_influence_le`).

**Limits.** The limit is given on the products of `Z_e` and `X_e`, which span the local operators.
That it is a gapped ground state of the dynamics of the infinite plane is proved in
`LGTLean/Examples/Z2Square/PlaneState.lean`. Nothing is said about other ground states in the
infinite plane.

## Main definitions

* `LGT.Z2.linkAt` — the link at a given position relative to a vertex.
* `LGT.Z2.limitMean`, `LGT.Z2.limitExpectation` — the limits of the local expectations.
-/

open Finset Matrix Filter
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E V' E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E'] {S : E → Finset V}
  {S' : E' → Finset V'} {ι : V' ↪ V} {j : E' ↪ E}

/-- **If everything outside of the inner system is closed**, the mean of a function of the elements
of the inner system is its mean in the inner system alone. -/
theorem IsBox.mean_outer_empty (hbox : IsBox S' S ι j) (p : E → ℝ) (G : Finset E' → ℝ) :
    mean S (outerValues (univ.map j) p ∅) (fun O ↦ G (innerPart j O)) = mean S' (p ∘ j) G := by
  have h1 : ∀ e, e ∉ Set.range j → outerValues (univ.map j) p ∅ e = 0 := fun e he ↦ by
    have h2 : e ∉ univ.map j := fun h ↦ by
      obtain ⟨e', -, h3⟩ := mem_map.1 h
      exact he ⟨e', h3⟩
    simp [outerValues, h2]
  rw [mean_map S j h1]
  simp only [innerPart_map]
  have h3 : (fun e' ↦ outerValues (univ.map j) p ∅ (j e')) = p ∘ j := funext fun e' ↦ by
    rw [outerValues, ite_eq_left (mem_map_of_mem j (mem_univ e'))]
    rfl
  rw [h3]
  exact hbox.mean_comp _ _

/-- If the means given the elements outside of `K` differ by at most `δ` from the one with
everything outside closed, so does the mean without conditions. -/
theorem abs_mean_sub_outer_le {p : E → ℝ} (K : Finset E) (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {φ : Finset E → ℝ} {δ : ℝ}
    (h : ∀ η, |mean S (outerValues K p η) φ - mean S (outerValues K p ∅) φ| ≤ δ) :
    |mean S p φ - mean S (outerValues K p ∅) φ| ≤ δ := by
  have h1 := abs_covariance_le (S := S) K hp hp1 (φ := φ) (φ' := fun _ ↦ 1) (fun _ _ _ ↦ rfl) h
  set a := mean S (outerValues K p ∅) φ
  have h2 : ∀ O, a - δ ≤ mean S (outerValues K p (O \ K)) φ ∧
      mean S (outerValues K p (O \ K)) φ ≤ a + δ := fun O ↦ by
    have := abs_le.1 (h (O \ K))
    constructor <;> linarith
  rw [mean_eq_outer K hp hp1 φ, abs_le]
  have h3 := mean_mono (S := S) hp hp1 fun O ↦ (h2 O).1
  have h4 := mean_mono (S := S) hp hp1 fun O ↦ (h2 O).2
  rw [mean_const hp hp1] at h3 h4
  constructor <;> linarith

end LGT.SpinClusters

namespace LGT.Z2

open GroupElement LGT.Ising LGT.CubicCells LGT.SpinClusters

/-! ### The same pattern of links at different places -/

/-- The link with the position `e` relative to the vertex `v` of the torus. -/
def linkAt {L : ℕ} (v : ZMod L × ZMod L) (e : (ℕ × ℕ) × Bool) : (ZMod L × ZMod L) × Bool :=
  ((v.1 + (e.1.1 : ZMod L), v.2 + (e.1.2 : ZMod L)), e.2)

/-- For `r ≤ L` different positions in a square of side `r` give different links of the torus. -/
theorem linkAt_injOn {L : ℕ} [NeZero L] (v : ZMod L × ZMod L) {r : ℕ} (hr : r ≤ L)
    {P : Finset ((ℕ × ℕ) × Bool)} (hP : ∀ e ∈ P, e.1.1 < r ∧ e.1.2 < r) :
    Set.InjOn (linkAt v) P := fun e he e' he' h ↦ by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  have key : ∀ {a b : ℕ}, a < r → b < r → (a : ZMod L) = b → a = b := fun ha hb hab ↦ by
    have h5 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h5
  have he := hP e he
  have he' := hP e' he'
  exact Prod.ext (Prod.ext (key he.1 he'.1 (add_left_cancel h3))
    (key he.2 he'.2 (add_left_cancel h4))) h2

/-- **The insertion of a pattern as a function on the box**, the same for all tori. `R` is the half
side of the box and `k` the radius of a ball that contains the pattern. -/
theorem exists_common_insertion {R m k : ℕ} (hk : 0 < k) (hkR : k < R) (κ b J s : ℝ)
    (P Q : Finset ((ℕ × ℕ) × Bool)) (hP : ∀ e ∈ P ∪ Q, e.1.1 < k ∧ e.1.2 < k) :
    ∃ G : Finset (BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m)) → ℝ,
      (∀ O O', O ∩ ballCells 2 (m + 1) (boxCenter R m) k =
        O' ∩ ballCells 2 (m + 1) (boxCenter R m) k → G O = G O') ∧
      ∀ (L : ℕ) [NeZero L] (n : ℕ) (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j)
        (v : ZMod L × ZMod L) (O),
        localInsertion (gridCoupling L n κ b J s m) (P.image (linkAt v)) (Q.image (linkAt v)) 0 0
          O = G (innerPart (cellPlace hn (boxOrigin R m v 0)) O) := by
  classical
  have h1 : ∀ e : (ℕ × ℕ) × Bool, ∃ c d : BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m),
      e ∈ P ∪ Q → c ∈ ballCells 2 (m + 1) (boxCenter R m) k ∧
        d ∈ ballCells 2 (m + 1) (boxCenter R m) k ∧
        ∀ (L : ℕ) [NeZero L] (n : ℕ) (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j)
          (v : ZMod L × ZMod L), cellPlace hn (boxOrigin R m v 0) c = spaceCell 0 (linkAt v e) ∧
            cellPlace hn (boxOrigin R m v 0) d = slabCell 0 (linkAt v e) := fun e ↦ by
    by_cases he : e ∈ P ∪ Q
    · obtain ⟨ha, hb⟩ := hP e he
      obtain ⟨c, hc, h2⟩ := (exists_common_cell (m := m) hkR ha hb (linkDirection e.2)).2
      obtain ⟨d, hd, h3⟩ := (exists_common_cell (m := m) hkR ha hb (if e.2 then 0 else 1)).1
      exact ⟨c, d, fun _ ↦ ⟨hc, hd, fun L _ n hn v ↦ ⟨h2 L n hn v, h3 L n hn v⟩⟩⟩
    · obtain ⟨c, -⟩ := (exists_common_cell (m := m) hkR (a := 0) (b := 0) hk hk
        0).1
      exact ⟨c, c, fun h ↦ absurd h he⟩
  choose c d hcd using h1
  set tl := linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s) with htl
  set tp := plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b) with htp
  refine ⟨fun O ↦ (∏ e ∈ P, if c e ∈ O then 1 / tl (linkDirection e.2) else -1) *
    ∏ e ∈ Q, if d e ∈ O then -1 else
      (1 + tp (if e.2 then 0 else 1)) / (1 - tp (if e.2 then 0 else 1)), fun O O' hO ↦ ?_,
    fun L _ n hn v O ↦ ?_⟩
  · have h2 : ∀ x ∈ ballCells 2 (m + 1) (boxCenter R m) k, x ∈ O ↔ x ∈ O' := fun x hx ↦ by
      have h3 := Finset.ext_iff.1 hO x
      rw [mem_inter, mem_inter] at h3
      exact ⟨fun h ↦ (h3.1 ⟨h, hx⟩).1, fun h ↦ (h3.2 ⟨h, hx⟩).1⟩
    refine congrArg₂ _ (prod_congr rfl fun e he ↦ ?_) (prod_congr rfl fun e he ↦ ?_)
    · exact if_congr (h2 _ (hcd e (mem_union_left _ he)).1) rfl rfl
    · exact if_congr (h2 _ (hcd e (mem_union_right _ he)).2.1) rfl rfl
  · have hkL : k ≤ L := by
      have : 2 * R + 1 ≤ L := hn 0
      omega
    rw [localInsertion, insertion, prod_image fun _ _ _ _ h' ↦ (spaceCell_injective h').2,
      prod_image fun _ _ _ _ h' ↦ (slabCell_injective h').2,
      prod_image (linkAt_injOn v hkL fun e he ↦ hP e (mem_union_left _ he)),
      prod_image (linkAt_injOn v hkL fun e he ↦ hP e (mem_union_right _ he))]
    refine congrArg₂ _ (prod_congr rfl fun e he ↦ ?_) (prod_congr rfl fun e he ↦ ?_)
    · have h2 := ((hcd e (mem_union_left _ he)).2.2 L n hn v).1
      rw [openFactor, ← h2]
      simp only [mem_innerPart]
      rw [h2]
      rfl
    · have h2 := ((hcd e (mem_union_right _ he)).2.2 L n hn v).2
      rw [closedFactor, ← h2]
      simp only [mem_innerPart]
      rw [h2]
      rfl

/-- The probabilities on the torus are in `[0, 1]`. -/
theorem gridProb_mem {L : ℕ} [NeZero L] {n m : ℕ} {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hs : 0 ≤ s) : (∀ e, 0 ≤ couplingProb (gridCoupling L n κ b J s m) e) ∧
      ∀ e, couplingProb (gridCoupling L n κ b J s m) e ≤ 1 := by
  have hδ : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have h1 : ∀ e, 0 ≤ gridCoupling L n κ b J s m e ∧ gridCoupling L n κ b J s m e ≤ 1 := by
    rintro (⟨x, i⟩ | ⟨x, i⟩)
    exacts [plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) i,
      linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs) i]
  exact ⟨couplingProb_nonneg (fun e ↦ (h1 e).1) fun e ↦ (h1 e).2,
    couplingProb_le_one (fun e ↦ (h1 e).1) fun e ↦ (h1 e).2⟩

/-- **The influence of everything outside of a box around a pattern of links on its insertion** is
exponentially small in the half side `R` of the box. -/
theorem exists_insertion_influence {M : Set ℕ} {κ b J h C₀ c₀ C θ : ℝ} (hκ : 0 < κ)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hbad : RareInnerShellsWith C₀ c₀ M κ b J h) (hcell : CellDecayWith C θ M κ b J h) (r : ℕ) :
    ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h,
      ∀ P Q : Finset ((ℕ × ℕ) × Bool), (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) →
      ∃ G : Finset (BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m)) → ℝ,
      ∀ (L : ℕ) [NeZero L] (n : ℕ) (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j)
        (v : ZMod L × ZMod L),
        (localInsertion (gridCoupling L n κ b J s m) (P.image (linkAt v)) (Q.image (linkAt v)) 0 0 =
          fun O ↦ G (innerPart (cellPlace hn (boxOrigin R m v 0)) O)) ∧
        ∀ η, |SpinClusters.mean (torusSet (timeSides L n))
            (outerValues (univ.map (cellPlace hn (boxOrigin R m v 0)))
              (couplingProb (gridCoupling L n κ b J s m)) η)
            (localInsertion (gridCoupling L n κ b J s m) (P.image (linkAt v))
              (Q.image (linkAt v)) 0 0) -
          SpinClusters.mean (torusSet (timeSides L n))
            (outerValues (univ.map (cellPlace hn (boxOrigin R m v 0)))
              (couplingProb (gridCoupling L n κ b J s m)) ∅)
            (localInsertion (gridCoupling L n κ b J s m) (P.image (linkAt v))
              (Q.image (linkAt v)) 0 0)| ≤ C' * Real.exp (-(c' * R)) := by
  classical
  obtain ⟨k₀, H⟩ := exists_influence_le hκ.le hb hJ hh hC₀ hc₀ hC hθ
  obtain ⟨C', c', hC', hc', R₀, H⟩ := H (max k₀ (r + 1)) (le_max_left _ _)
  replace H := H κ ⟨hκ.le, le_rfl⟩ M hbad hcell
  set k := max k₀ (r + 1) with hk
  have hrk : r < k := le_max_right k₀ (r + 1)
  refine ⟨3 ^ (2 * (2 * r ^ 2)) * C', c', by positivity, hc', max R₀ (k + 1),
    fun R hR m hm s hs P Q hPQ ↦ ?_⟩
  have hRR : R₀ ≤ R := (le_max_left _ _).trans hR
  have hkR : k < R := (le_max_right _ _).trans hR
  obtain ⟨G, hG, hGL⟩ := exists_common_insertion (m := m) (by omega) hkR κ b J s P Q fun e he ↦
    ⟨(hPQ e he).1.trans hrk, (hPQ e he).2.trans hrk⟩
  refine ⟨G, fun L _ n hn v ↦ ?_⟩
  set o := boxOrigin (n := n) R m v 0
  set t := gridCoupling L n κ b J s m with ht
  have hδ : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have ht01 : ∀ e, 0 ≤ t e ∧ t e ≤ 1 := by
    rintro (⟨x, i⟩ | ⟨x, i⟩)
    exacts [plaqCoupling_mem (mul_nonneg hδ hκ.le) (mul_nonneg hδ hb) i,
      linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1.le) i]
  have hP0 : ∀ e, 0 ≤ couplingProb t e :=
    couplingProb_nonneg (fun e ↦ (ht01 e).1) fun e ↦ (ht01 e).2
  have hP1 : ∀ e, couplingProb t e ≤ 1 :=
    couplingProb_le_one (fun e ↦ (ht01 e).1) fun e ↦ (ht01 e).2
  set φ := localInsertion t (P.image (linkAt v)) (Q.image (linkAt v)) (0 : Fin (n + 1)) 0 with hφ
  have hφG : φ = fun O ↦ G (innerPart (cellPlace hn o) O) := funext fun O ↦ hGL L n hn v O
  -- the number of the factors
  have hcard : ∀ P' ⊆ P ∪ Q, P'.card ≤ 2 * r ^ 2 := fun P' hP' ↦ by
    refine (card_le_card (t := (range r ×ˢ range r) ×ˢ (univ : Finset Bool)) fun e he ↦ ?_).trans
      (le_of_eq ?_)
    · have := hPQ e (hP' he)
      exact mem_product.2 ⟨mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2⟩, mem_univ _⟩
    · rw [card_product, card_product, card_range, card_univ, Fintype.card_bool]
      ring
  have hpow : (3 : ℝ) ^ ((P.image (linkAt v)).card + (Q.image (linkAt v)).card) ≤
      3 ^ (2 * (2 * r ^ 2)) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h1 := card_image_le (s := P) (f := linkAt v)
    have h2 := card_image_le (s := Q) (f := linkAt v)
    have h3 := hcard P subset_union_left
    have h4 := hcard Q subset_union_right
    omega
  -- the cells of the pattern are in the ball
  have hin : ∀ e ∈ P ∪ Q,
      spaceCell 0 (linkAt v e) ∈ (ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o) ∧
      slabCell 0 (linkAt v e) ∈ (ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o) :=
    fun e he ↦ by
      have ha := (hPQ e he).1.trans hrk
      have hb := (hPQ e he).2.trans hrk
      constructor
      · obtain ⟨x, hx, h1⟩ := (exists_common_cell (m := m) hkR ha hb (linkDirection e.2)).2
        exact mem_map.2 ⟨x, hx, h1 L n hn v⟩
      · obtain ⟨x, hx, h1⟩ := (exists_common_cell (m := m) hkR ha hb (if e.2 then 0 else 1)).1
        exact mem_map.2 ⟨x, hx, h1 L n hn v⟩
  have h1 := H R hRR L m hm s hs n hn o φ (3 ^ (2 * (2 * r ^ 2)))
    (fun O O' hO ↦ by
      rw [hφG]
      refine hG _ _ ?_
      rw [← innerPart_inter_map, ← innerPart_inter_map, hO])
    (fun η ↦ (mean_abs_localInsertion_le hκ hb hJ hs.1 m _ _ 0 0 (outerValues_nonneg _ hP0 η)
      (outerValues_le_one _ hP1 η) (fun e he ↦ by
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        exact ite_eq_left (hin e' (mem_union_left _ he')).1) fun e he ↦ by
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        exact ite_eq_left (hin e' (mem_union_right _ he')).2).trans hpow)
  exact ⟨hφG, fun η ↦ (h1 η).trans (le_of_eq (by ring))⟩

/-- **The mean in the classical model does not depend on the volume and the place**, up to an
exponentially small error. -/
theorem exists_insertion_independence {M : Set ℕ} {κ b J h C₀ c₀ C θ : ℝ} (hκ : 0 < κ)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hbad : RareInnerShellsWith C₀ c₀ M κ b J h) (hcell : CellDecayWith C θ M κ b J h) (r : ℕ) :
    ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h,
      ∀ P Q : Finset ((ℕ × ℕ) × Bool), (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∃ y : ℝ,
      ∀ (L : ℕ) [NeZero L] (n : ℕ), (∀ j, boxSides R m j + 1 ≤ timeSides L n j) →
      ∀ v : ZMod L × ZMod L,
        |SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
          (localInsertion (gridCoupling L n κ b J s m) (P.image (linkAt v)) (Q.image (linkAt v))
            0 0) - y| ≤ C' * Real.exp (-(c' * R)) := by
  obtain ⟨C', c', hC', hc', R₀, H⟩ :=
    exists_insertion_influence hκ hb hJ hh hC₀ hc₀ hC hθ hbad hcell r
  refine ⟨C', c', hC', hc', R₀, fun R hR m hm s hs P Q hPQ ↦ ?_⟩
  obtain ⟨G, H⟩ := H R hR m hm s hs P Q hPQ
  refine ⟨SpinClusters.mean (boxSet (boxSides R m)) (boxProb (boxSides R m) κ b J s m) G,
    fun L _ n hn v ↦ ?_⟩
  obtain ⟨hφG, h1⟩ := H L n hn v
  obtain ⟨hP0, hP1⟩ := gridProb_mem (L := L) (n := n) (m := m) hκ.le hb hJ hs.1.le
  have h2 := abs_mean_sub_outer_le (S := torusSet (timeSides L n)) _ hP0 hP1 h1
  have h3 : SpinClusters.mean (torusSet (timeSides L n))
      (outerValues (univ.map (cellPlace hn (boxOrigin R m v 0)))
        (couplingProb (gridCoupling L n κ b J s m)) ∅)
        (localInsertion (gridCoupling L n κ b J s m) (P.image (linkAt v)) (Q.image (linkAt v))
          0 0) =
        SpinClusters.mean (boxSet (boxSides R m)) (boxProb (boxSides R m) κ b J s m) G := by
    rw [hφG, (isBox hn _).mean_outer_empty]
    congr 1
    funext e
    rcases e with p | l <;> rfl
  rw [← h3]
  exact h2

/-! ### The quantum system -/

/-- The mean of a product of `Z_e` and `X_e` as a limit of means in the classical model. -/
theorem tendsto_twoTimeMean {L : ℕ} [NeZero L] (hL : 1 < L) {κ b J s : ℝ} (hκ : 0 < κ)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 < s) (G F : Finset ((ZMod L × ZMod L) × Bool)) :
    Tendsto (fun m : ℕ ↦ SpinClusters.mean (torusSet (timeSides L (2 * (L * (m + 1)) - 1)))
      (couplingProb (gridCoupling L (2 * (L * (m + 1)) - 1) κ b J s m))
      (localInsertion (gridCoupling L (2 * (L * (m + 1)) - 1) κ b J s m) G F 0 0)) atTop
        (nhds (twoTimeMean κ b J L s (localMatrix G F))) := by
  have h1 : localMatrix (L := L) ∅ ∅ = 1 := by
    rw [localMatrix, signProduct_empty, flipOn_empty, map_one, mul_one]
    exact diagonal_one
  have l2 := tendsto_trace_word (L := L) κ b J s (T := L) (by omega) G F ∅ ∅
  rw [h1, transpose_one, mul_one, mul_assoc] at l2
  refine (l2.congr' ?_)
  filter_upwards with m
  have hN : 2 ≤ L * (m + 1) := by nlinarith
  have hn : 2 * (L * (m + 1)) - 1 + 1 = 2 * (L * (m + 1)) := by omega
  have e2 := mean_localInsertion_eq hL hκ hb hJ hs G F ∅ ∅ m hN hn
  simp only [localInsertion_empty, mul_one] at e2
  rw [e2, mul_assoc]

/-- The mean of a matrix in the state `e^{-2uH}` is continuous in the second field. -/
theorem continuous_twoTimeMean {L : ℕ} [NeZero L] (κ b J u : ℝ)
    (O : Matrix ((ZMod L × ZMod L) × Bool → ℤˣ) ((ZMod L × ZMod L) × Bool → ℤˣ) ℝ) :
    Continuous fun s ↦ twoTimeMean κ b J u s O := by
  have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp (u • fieldMatrix L κ b J s) := by
    refine (NormedSpace.exp_continuous
      (𝔸 := Matrix ((ZMod L × ZMod L) × Bool → ℤˣ) ((ZMod L × ZMod L) × Bool → ℤˣ) ℝ)).comp ?_
    unfold fieldMatrix
    fun_prop
  have h2 : ∀ s, (NormedSpace.exp (u • fieldMatrix L κ b J s) *
      NormedSpace.exp (u • fieldMatrix L κ b J s)).trace ≠ 0 := fun s ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    exact ((isHermitian_fieldMatrix κ b J s).smul (IsSelfAdjoint.all (u + u))).trace_exp_pos.ne'
  have h3 : Continuous fun M : Matrix ((ZMod L × ZMod L) × Bool → ℤˣ)
      ((ZMod L × ZMod L) × Bool → ℤˣ) ℝ ↦ M.trace := continuous_id.matrix_trace
  unfold twoTimeMean
  exact (h3.comp (continuous_const.mul (h1.mul h1))).div (h3.comp (h1.mul h1)) h2

/-- **The local expectations do not depend on the volume and the place**, up to an exponentially
small error, for all fields in `[0, h₀]`. -/
theorem exists_volume_independence {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0, ∀ r : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ,
      ∀ (L L' : ℕ) [NeZero L] [NeZero L'], L₀ ≤ L → L ≤ L' → ∀ s ∈ Set.Icc 0 h₀,
      ∀ P Q : Finset ((ℕ × ℕ) × Bool), (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) →
      ∀ (v : ZMod L × ZMod L) (v' : ZMod L' × ZMod L'),
        |twoTimeMean κ (-(2 * β)) J L s (localMatrix (P.image (linkAt v)) (Q.image (linkAt v))) -
          twoTimeMean κ (-(2 * β)) J L' s
            (localMatrix (P.image (linkAt v')) (Q.image (linkAt v')))| ≤
              C * Real.exp (-(c * L)) := by
  obtain ⟨M, hM, h₀, hh₀, C₀, c₀, C, θ, hC₀, hc₀, hC, hθ, hin⟩ :=
    exists_cellInputs_of_criterion hκ.le hβ hJ h
  obtain ⟨hbad, hcell⟩ := hin κ ⟨hκ.le, le_rfl⟩
  have hb : 0 ≤ -(2 * β) := by linarith
  refine ⟨h₀, hh₀, fun r ↦ ?_⟩
  obtain ⟨C', c', hC', hc', R₀, H⟩ := exists_insertion_independence hκ hb hJ.le hh₀.le hC₀ hc₀ hC hθ
    hbad hcell r
  refine ⟨2 * C' * Real.exp c', c' / 2, by positivity, by linarith, 2 * R₀ + 4,
    fun L L' _ _ hL hLL' s hs P Q hPQ v v' ↦ ?_⟩
  have key : ∀ s ∈ Set.Ioc 0 h₀,
      |twoTimeMean κ (-(2 * β)) J L s (localMatrix (P.image (linkAt v)) (Q.image (linkAt v))) -
        twoTimeMean κ (-(2 * β)) J L' s
          (localMatrix (P.image (linkAt v')) (Q.image (linkAt v')))| ≤
            2 * C' * Real.exp c' * Real.exp (-(c' / 2 * L)) := fun s hs ↦ by
    refine le_of_tendsto_of_frequently
      (((tendsto_twoTimeMean (L := L) (by omega) hκ hb hJ.le hs.1 _ _).sub
        (tendsto_twoTimeMean (L := L') (by omega) hκ hb hJ.le hs.1 _ _)).abs)
      (hM.mono fun m hm ↦ ?_)
    set R := (L - 1) / 2 with hR
    have hRL : 2 * R + 1 ≤ L := by omega
    have hLR : L ≤ 2 * R + 2 := by omega
    obtain ⟨y, hy⟩ := H R (by omega) m hm s hs P Q hPQ
    have hsides : ∀ L'' : ℕ, ∀ [NeZero L''], L ≤ L'' →
        ∀ j, boxSides R m j + 1 ≤ timeSides L'' (2 * (L'' * (m + 1)) - 1) j :=
      fun L'' _ hL'' ↦ boxSides_le_time (hRL.trans hL'') (by
        have h1 := Nat.mul_le_mul_right (m + 1) (hRL.trans hL'')
        have h2 : (2 * R + 1) * (m + 1) = 2 * R * (m + 1) + (m + 1) := by ring
        omega)
    have h1 := hy L _ (hsides L le_rfl) v
    have h2 := hy L' _ (hsides L' hLL') v'
    have h3 : Real.exp (-(c' * R)) ≤ Real.exp c' * Real.exp (-(c' / 2 * L)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : (L : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hLR
      nlinarith
    rw [abs_sub_comm] at h2
    refine (abs_sub_le _ y _).trans ((add_le_add h1 h2).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left h3 hC'
    linarith
  have h1 : closure (Set.Ioc 0 h₀) ⊆
      {s | |twoTimeMean κ (-(2 * β)) J L s
          (localMatrix (P.image (linkAt v)) (Q.image (linkAt v))) -
        twoTimeMean κ (-(2 * β)) J L' s
          (localMatrix (P.image (linkAt v')) (Q.image (linkAt v')))| ≤
            2 * C' * Real.exp c' * Real.exp (-(c' / 2 * L))} :=
    closure_minimal key (isClosed_le ((continuous_twoTimeMean κ _ J _ _).sub
      (continuous_twoTimeMean κ _ J _ _)).abs continuous_const)
  rw [closure_Ioc hh₀.ne] at h1
  exact h1 hs

/-! ### The limit -/

/-- The links of a pattern with positions less than `r`, placed at `v`, lie in the square with the
corner `v` and the side `r`. -/
theorem inSquare_linkAt {L r : ℕ} [NeZero L] (v : ZMod L × ZMod L)
    {P Q : Finset ((ℕ × ℕ) × Bool)} (hPQ : ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) :
    ∀ e ∈ P.image (linkAt v) ∪ Q.image (linkAt v), InSquare v r e := fun e he ↦ by
  rw [← image_union] at he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  exact ⟨e'.1.1, e'.1.2, (hPQ e' he').1, (hPQ e' he').2, rfl⟩

/-- The limit of the means of a product. -/
def limitMean (κ b J s : ℝ) (P Q : Finset ((ℕ × ℕ) × Bool)) : ℝ :=
  limUnder atTop fun n : ℕ ↦ twoTimeMean (L := n + 1) κ b J (n + 1 : ℕ) s
    (localMatrix (P.image (linkAt 0)) (Q.image (linkAt 0)))

/-- **The means converge exponentially fast**, at every place. -/
theorem exists_abs_twoTimeMean_sub_limitMean_le {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0, ∀ r : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Set.Icc 0 h₀,
      ∀ P Q : Finset ((ℕ × ℕ) × Bool), (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) →
      ∀ v : ZMod L × ZMod L,
        |twoTimeMean κ (-(2 * β)) J L s (localMatrix (P.image (linkAt v)) (Q.image (linkAt v))) -
          limitMean κ (-(2 * β)) J s P Q| ≤ C * Real.exp (-(c * L)) := by
  obtain ⟨h₀, hh₀, H⟩ := exists_volume_independence hκ hβ hJ h
  refine ⟨h₀, hh₀, fun r ↦ ?_⟩
  obtain ⟨C, c, hC, hc, L₀, H⟩ := H r
  refine ⟨C, c, hC, hc, L₀, fun L _ hL s hs P Q hPQ v ↦ ?_⟩
  set u : ℕ → ℝ := fun n ↦ twoTimeMean (L := n + 1) κ (-(2 * β)) J (n + 1 : ℕ) s
    (localMatrix (P.image (linkAt 0)) (Q.image (linkAt 0))) with hu
  have hexp : Tendsto (fun n : ℕ ↦ C * Real.exp (-(c * n))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rwa [mul_zero] at h2
  have hcau : CauchySeq u := by
    rw [← cauchySeq_shift L₀]
    refine cauchySeq_of_le_tendsto_0' (fun n ↦ C * Real.exp (-(c * n))) (fun n k hnk ↦ ?_) hexp
    rw [Real.dist_eq]
    refine (H (n + L₀ + 1) (k + L₀ + 1) (by omega) (by omega) s hs P Q hPQ 0 0).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left ?_ hc.le))) hC
    exact Nat.cast_le.2 (by omega)
  have hlim : Tendsto u atTop (nhds (limitMean κ (-(2 * β)) J s P Q)) := hcau.tendsto_limUnder
  refine le_of_tendsto (tendsto_const_nhds.sub hlim).abs ?_
  filter_upwards [eventually_ge_atTop L] with n hn
  exact H L (n + 1) hL (by omega) s hs P Q hPQ v 0

/-- **The expectation of a product in the limit**, for every sign of the second field: the flip of
all links maps the field `h` to `-h` and gives a sign for each `Z_e`. -/
def limitExpectation (κ b J h : ℝ) (P Q : Finset ((ℕ × ℕ) × Bool)) : ℝ :=
  if 0 ≤ h then limitMean κ b J h P Q else (-1) ^ P.card * limitMean κ b J (-h) P Q

/-- **One limit for the four levels.** `l` is the critical value of the `ℤ₂` gauge theory. For every
`a < l |β|` and `J > 0` there is `h₀ > 0` such that for all `|h| ≤ h₀` the numbers `ω(P, Q) =
LGT.Z2.limitExpectation`, for all finite patterns of links, satisfy: for all large `L` there are
four orthonormal low states as in `LGT.Z2.exists_stableLocalOrder`, and the matrix of `Π_{e ∈ P} Z_e
Π_{e ∈ Q} X_e` between them, at every place `v`, is `ω(P, Q)` times the identity up to `C_r e^{-c_r
L}`, for patterns in a square of side `r`. The constants do not depend on `h`. -/
theorem exists_limitExpectation : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ,
        ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ), (∀ r, 0 < c' r) ∧ ∀ h : ℝ, |h| ≤ h₀ →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
            ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
              IsLowStates L a (2 * |β|) J h C c g ψ ∧
              ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L) (P Q : Finset ((ℕ × ℕ) × Bool)),
                (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∀ i j,
                  ‖stateInner L (ψ i) (localProduct (P.image (linkAt v)) (Q.image (linkAt v))
                    (ψ j)) - if i = j then (limitExpectation a (2 * |β|) J h P Q : ℂ)
                      else 0‖ ≤
                      C' r * Real.exp (-(c' r * L))) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨h₁, hh₁, hcov⟩ := exists_hasCellCovariance ha.le hβ hJ hcrit
  obtain ⟨h₀, hh₀, hbox⟩ := exists_hasBoxDecay_of_criterion ha.le hβ hJ hcrit
  obtain ⟨c, g, hc, hg, L₀, C₁, c₁, L₁, hC₁, hc₁, H₁⟩ :=
    exists_lowStates_twoTimeMean ha ⟨ha.le, le_rfl⟩ hβ hJ hh₁ hh₀ hcrit hbox hcov
  set h₂ := min h₁ h₀
  have hh₂ : 0 < h₂ := lt_min hh₁ hh₀
  obtain ⟨h₃, hh₃, H₂⟩ := exists_abs_twoTimeMean_sub_limitMean_le ha hβ hJ hcrit
  choose C₂ c₂ hC₂ hc₂ L₂ H₂ using H₂
  rw [abs_of_neg hβ, mul_neg]
  set b := -(2 * β)
  -- the states for `h ≥ 0`
  have key : ∀ h ∈ Set.Icc 0 (min h₂ h₃), ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L a b J h 1 c g ψ ∧
        ∀ r, max r (max (L₁ r) (L₂ r)) ≤ L → ∀ (v : ZMod L × ZMod L)
          (P Q : Finset ((ℕ × ℕ) × Bool)), (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∀ i j,
            ‖stateInner L (ψ i) (localProduct (P.image (linkAt v)) (Q.image (linkAt v)) (ψ j)) -
              if i = j then (limitMean a b J h P Q : ℂ) else 0‖ ≤
                (C₁ r + C₂ r) * Real.exp (-(min (c₁ r) (c₂ r) * L)) := fun h hh L _ hL ↦ by
    obtain ⟨ψ, h2, h3⟩ := H₁ L hL h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    refine ⟨ψ, h2, fun r hr v P Q hPQ i j ↦ ?_⟩
    simp only [max_le_iff] at hr
    have h4 := h3 r hr.2.1 v _ _ (inSquare_linkAt v hPQ) i j
    have h5 := H₂ r L hr.2.2 h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩ P Q hPQ v
    have e1 : Real.exp (-(c₁ r * L)) ≤ Real.exp (-(min (c₁ r) (c₂ r) * L)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg _)))
    have e2 : Real.exp (-(c₂ r * L)) ≤ Real.exp (-(min (c₁ r) (c₂ r) * L)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Nat.cast_nonneg _)))
    have h6 := h4.trans (mul_le_mul_of_nonneg_left e1 (hC₁ r))
    have h7 := h5.trans (mul_le_mul_of_nonneg_left e2 (hC₂ r))
    rw [add_mul]
    by_cases hij : i = j
    · rw [ite_eq_left hij] at h6 ⊢
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at h7
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h6 h7)
    · rw [ite_eq_right hij] at h6 ⊢
      exact h6.trans (le_add_of_nonneg_right (mul_nonneg (hC₂ r) (Real.exp_pos _).le))
  refine ⟨min h₂ h₃, lt_min hh₂ hh₃, 1, c, g, hc, hg, L₀, fun r ↦ C₁ r + C₂ r,
    fun r ↦ min (c₁ r) (c₂ r), fun r ↦ max r (max (L₁ r) (L₂ r)),
    fun r ↦ lt_min (hc₁ r) (hc₂ r), fun h hh ↦ ?_⟩
  rcases le_or_gt 0 h with h0 | h0
  · simp only [limitExpectation, ite_eq_left h0]
    exact key h ⟨h0, (le_abs_self h).trans hh⟩
  · simp only [limitExpectation, ite_eq_right h0.not_ge]
    intro L _ hL
    obtain ⟨ψ, h2, h3⟩ := key (-h) ⟨neg_nonneg.2 h0.le, (neg_le_abs h).trans hh⟩ L hL
    refine ⟨fun i ↦ flipLinks (ψ i), ?_, fun r hr v P Q hPQ i j ↦ ?_⟩
    · have h4 := h2.flip
      rwa [neg_neg] at h4
    · have hcard : (P.image (linkAt v)).card = P.card := card_image_of_injOn
        (linkAt_injOn v ((le_max_left _ _).trans hr) fun e he ↦ hPQ e (mem_union_left _ he))
      rw [localProduct_flipLinks, map_smul, stateInner_flipLinks, smul_eq_mul, hcard]
      refine (le_of_eq ?_).trans (h3 r hr v P Q hPQ i j)
      rw [show ((-1 : ℂ) ^ P.card * stateInner L (ψ i)
          (localProduct (P.image (linkAt v)) (Q.image (linkAt v)) (ψ j)) -
          if i = j then (((-1) ^ P.card * limitMean a b J (-h) P Q : ℝ) : ℂ) else 0) =
            (-1) ^ P.card * (stateInner L (ψ i)
              (localProduct (P.image (linkAt v)) (Q.image (linkAt v)) (ψ j)) -
                if i = j then (limitMean a b J (-h) P Q : ℂ) else 0) by
        split_ifs <;> push_cast <;> ring, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

end LGT.Z2

end
