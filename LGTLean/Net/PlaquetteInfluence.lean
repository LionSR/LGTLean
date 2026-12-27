/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColumnBounds
import LGTLean.Net.OuterWiring
import LGTLean.Net.PlaquetteRatio

/-!
# The influence of the outside on a plaquette

The random clusters of the plaquettes and links of a box for a finite abelian group `B` with `q`
elements, and a sub-box. Plaquettes and links in the interior of the sub-box have given
probabilities; all other elements are given.

* `LGT.CubicCells.mean_closedPart_eq`: without open links the closed plaquettes are the open bonds
  of the Potts clusters on the cubes with the probabilities `q (1 - p) / (q (1 - p) + p)`; here `p`
  may be zero or one.
* `LGT.CubicCells.mean_ratio_eq_reach`: the mean of the quotient for a plaquette `e` is
  `1 / (1 + (q - 1) P)`, with the probability `P` that the two cubes at `e` are joined, if the bond
  `e` is removed.
* `LGT.CubicCells.mean_ratio_sub_le`: **without open links in the interior, the means of the
  quotient for the two extreme outsides, all open and all closed, differ by at most `q - 1` times
  the probability that a cube at `e` is joined to the surface of the sub-box, with a wired
  surface.**
* `LGT.CubicCells.plaq_influence_le`: **for any two outsides `η ⊆ η'` the mean for `η'` exceeds that
  for `η` by at most this number plus twice the bound `LGT.CubicCells.columnBound` for the
  probability of an open link in space or of an open column in the interior.**

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open GroupClusters FactorClusters Clusters
open HomogeneousClusters (constOn clusterFactor mean_reach_le_add reach_nonneg monotone_reach)
open SpinClusters (bernoulli outerValues outerValues_nonneg outerValues_le_one outerValues_mono)

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

/-! ### The dual clusters -/

/-- The probability of the dual bond. -/
def dualProb (q p : ℝ) : ℝ := q * (1 - p) / (q * (1 - p) + p)

theorem dualProb_den_pos {q p : ℝ} (hq : 1 ≤ q) (_ : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < q * (1 - p) + p := by
  nlinarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.2 hp1)]

theorem dualProb_zero {q : ℝ} (hq : 1 ≤ q) : dualProb q 0 = 1 := by
  have : q ≠ 0 := by linarith
  simp [dualProb, this]

theorem dualProb_one (q : ℝ) : dualProb q 1 = 0 := by simp [dualProb]

theorem dualProb_pos {q p : ℝ} (hq : 1 ≤ q) (hp : 0 ≤ p) (hp1 : p < 1) : 0 < dualProb q p :=
  div_pos (mul_pos (by linarith) (sub_pos.2 hp1)) (dualProb_den_pos hq hp hp1.le)

theorem dualProb_lt_one {q p : ℝ} (hq : 1 ≤ q) (hp : 0 < p) (hp1 : p ≤ 1) : dualProb q p < 1 :=
  (div_lt_one (dualProb_den_pos hq hp.le hp1)).2 (by linarith)

variable (n B) in
/-- The factor of the Potts clusters of the cubes and the exterior. -/
def cubeFactor (T : Finset (Option (BoxCube n))) : ClusterFactor (BoxPlaq n) :=
  clusterFactor (AddChar B ℂ) plaqEnds T

/-- **The closed plaquettes without open links.** -/
theorem mean_closedPart_eq {p : BoxPlaq n → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (H : Finset (BoxPlaq n) → ℝ) :
    mean (groupFactor n B) (Sum.elim p fun _ ↦ 0) (fun O ↦ H (closedPart O)) =
      mean (cubeFactor n B ∅) (fun e ↦ dualProb (Nat.card B) (p e)) H := by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  set c : ℝ := ∏ e, (Nat.card B * (1 - p e) + p e) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ (dualProb_den_pos hq (hp e) (hp1 e)).ne'
  have h1 : ∀ ω, closedWeight B p ω =
      c * weight (cubeFactor n B ∅) (fun e ↦ dualProb (Nat.card B) (p e)) ω := fun ω ↦ by
    have h2 : Nat.card (cubeFunctions n (AddChar B ℂ) (ω : Set (BoxPlaq n))) =
        Nat.card (RandomCluster.comp (fun e : BoxPlaq n ↦ constOn (AddChar B ℂ) (plaqEnds e))
          (constOn (AddChar B ℂ) ∅) ω) := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
      rw [RandomCluster.mem_comp]
      constructor
      · refine fun h ↦ ⟨fun u hu ↦ (notMem_empty u hu).elim, fun e he u hu v hv ↦ ?_⟩
        have h3 := h e he
        simp only [plaqEnds, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [rfl, h3, h3.symm, rfl]
      · exact fun h e he ↦ h.2 e he _ (by simp [plaqEnds]) _ (by simp [plaqEnds])
    have h3 : cubeFactor n B ∅ ω = (Nat.card (cubeFunctions n (AddChar B ℂ)
        (ω : Set (BoxPlaq n))) : ℝ) := by rw [h2]; rfl
    rw [closedWeight, weight, h3, ← mul_assoc, bernoulli, hc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ ↦ ?_
    have h4 := (dualProb_den_pos hq (hp e) (hp1 e)).ne'
    rw [dualProb]
    split_ifs
    · field_simp
    · field_simp
      ring
  rw [group_mean_plaqs_eq, mean]
  simp only [h1]
  rw [sum_congr rfl fun ω _ ↦ mul_left_comm (H ω) _ _, ← mul_sum, ← mul_sum,
    mul_div_mul_left _ _ hc0]

open scoped Classical in
/-- The probability that the two cubes at `e` are joined. -/
def joinedAt (e : BoxPlaq n) (ω : Finset (BoxPlaq n)) : ℝ :=
  if Reach plaqEnds ω {plaqSrc e} (plaqDst e) then 1 else 0

/-- **The mean of the quotient for a plaquette, without open links.** -/
theorem mean_ratio_eq_reach {p : BoxPlaq n → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (e : BoxPlaq n) :
    mean (groupFactor n B) (Sum.elim (Function.update p e 0) fun _ ↦ 0)
        (ratio (groupFactor n B) (.inl e)) =
      (1 + (Nat.card B - 1) * mean (cubeFactor n B ∅)
        (Function.update (fun e ↦ dualProb (Nat.card B) (p e)) e 0) (joinedAt e))⁻¹ := by
  classical
  have hu : ∀ r : ℝ, (Sum.elim (Function.update p e r) fun _ ↦ 0 :
      BoxPlaq n ⊕ BoxLink n → ℝ) = Function.update (Sum.elim p fun _ ↦ 0) (.inl e) r := fun r ↦
    Sum.update_elim_inl.symm
  have hq0 : ∀ i, 0 ≤ Function.update p e 1 i := fun i ↦ by
    by_cases h : i = e
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hp i
  have hq1 : ∀ i, Function.update p e 1 i ≤ 1 := fun i ↦ by
    by_cases h : i = e
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hp1 i
  have hd : (fun i ↦ dualProb (Nat.card B) (Function.update p e 1 i)) =
      Function.update (fun e ↦ dualProb (Nat.card B) (p e)) e 0 := by
    funext i
    by_cases h : i = e
    · subst h; simp [dualProb_one]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  rw [hu, mean_ratio_eq_inv, ← hu, ← hd]
  congr 1
  rw [mean_congr_support (F' := fun O ↦ 1 + (Nat.card B - 1) * joinedAt e (closedPart O))
    fun O hO ↦ ?_]
  · have h1 := mean_closedPart_eq (B := B) hq0 hq1 fun ω ↦ 1 + (Nat.card B - 1) * joinedAt e ω
    have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
    rw [h1, mean_add, mean_const_mul, mean_const]
    · intro i
      by_cases h : Function.update p e 1 i = 1
      · rw [h, dualProb_one]
      · exact (dualProb_pos hq (hq0 i) (lt_of_le_of_ne (hq1 i) h)).le
    · intro i
      exact (div_le_one (dualProb_den_pos hq (hq0 i) (hq1 i))).2 (by linarith [hq0 i])
  · -- a set with a positive weight
    have hb : ∀ x, (if x ∈ O then (Sum.elim (Function.update p e 1) fun _ ↦ 0 :
        BoxPlaq n ⊕ BoxLink n → ℝ) x else
          1 - (Sum.elim (Function.update p e 1) fun _ ↦ 0 : BoxPlaq n ⊕ BoxLink n → ℝ) x) ≠ 0 :=
      fun x h ↦ hO (by rw [weight, bernoulli, prod_eq_zero (mem_univ x) h, zero_mul])
    have he : .inl e ∈ O := by
      by_contra h
      exact hb (.inl e) (by rw [ite_eq_right h, Sum.elim_inl, Function.update_self, sub_self])
    have hl : ∀ l, .inr l ∉ O := fun l h ↦ hb (.inr l) (by rw [ite_eq_left h, Sum.elim_inr])
    have hcl : ∀ i, .inl i ∉ O.erase (.inl e) → i ≠ e → i ∈ closedPart O := fun i hi hie ↦ by
      simp only [closedPart, mem_filter, mem_univ, true_and]
      exact fun h ↦ hi (mem_erase.2 ⟨fun g ↦ hie (Sum.inl_injective g), h⟩)
    by_cases h : Reach plaqEnds (closedPart O) {plaqSrc e} (plaqDst e)
    · rw [ratio_plaq_of_reach (ω := closedPart O)
        (isExactSet_of_no_links fun l hl' ↦ hl l (mem_of_mem_erase hl')) (notMem_erase _ _)
          (fun i hi hi' ↦ (mem_filter.1 hi).2 (mem_of_mem_erase hi'))
            (fun h' ↦ (mem_filter.1 h').2 he) h, inv_inv, joinedAt, ite_eq_left h]
      ring
    · rw [ratio_plaq_of_not_reach hcl h, joinedAt, ite_eq_right h]
      ring

/-! ### The two extreme outsides, without open links -/

theorem mean_nonneg {E : Type*} [Fintype E] [DecidableEq E] (f : ClusterFactor E) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F : Finset E → ℝ} (hF : ∀ O, 0 ≤ F O) :
    0 ≤ mean f p F :=
  div_nonneg (sum_nonneg fun O _ ↦ mul_nonneg (hF O) (weight_nonneg hp hp1 O))
    (sum_nonneg fun O _ ↦ weight_nonneg hp hp1 O)

/-- The arithmetic of the two inverse means. -/
theorem inv_sub_inv_le {r P₁ P₂ P : ℝ} (hr : 0 ≤ r) (h1 : 0 ≤ P₁) (h2 : 0 ≤ P₂) (h : 0 ≤ P)
    (h12 : P₂ ≤ P₁ + P) : (1 + r * P₁)⁻¹ - (1 + r * P₂)⁻¹ ≤ r * P := by
  have h5 : 1 ≤ 1 + r * P₁ := le_add_of_nonneg_right (mul_nonneg hr h1)
  have h6 : 1 ≤ 1 + r * P₂ := le_add_of_nonneg_right (mul_nonneg hr h2)
  have h7 : 0 ≤ r * P := mul_nonneg hr h
  have h8 := mul_le_mul_of_nonneg_left h12 hr
  rw [inv_sub_inv (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h5 h6) h7]

open scoped Classical in
/-- **The influence of the outside without open links in the interior.** `I` are the plaquettes in
the interior, `T` contains the cubes at all other plaquettes. -/
theorem mean_ratio_sub_le {I : Finset (BoxPlaq n)} {T : Finset (Option (BoxCube n))}
    (hT : ∀ i, i ∉ I → plaqEnds i ⊆ T) {p : BoxPlaq n → ℝ} (hp : ∀ i ∈ I, 0 < p i)
    (hp1 : ∀ i ∈ I, p i < 1) {e : BoxPlaq n} (he : e ∈ I) :
    mean (groupFactor n B) (Sum.elim (Function.update (outerValues I p univ) e 0) fun _ ↦ 0)
        (ratio (groupFactor n B) (.inl e)) -
      mean (groupFactor n B) (Sum.elim (Function.update (outerValues I p ∅) e 0) fun _ ↦ 0)
        (ratio (groupFactor n B) (.inl e)) ≤
      (Nat.card B - 1) * mean (cubeFactor n B T)
        (outerValues I (fun i ↦ dualProb (Nat.card B) (p i)) ∅)
          fun ω ↦ if Reach plaqEnds ω T (plaqSrc e) then 1 else 0 := by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  set d : BoxPlaq n → ℝ := fun i ↦ dualProb (Nat.card B) (p i) with hd
  have h0 : ∀ η i, 0 ≤ outerValues I p η i := fun η i ↦ by
    unfold outerValues
    split_ifs with h1
    exacts [(hp i h1).le, zero_le_one, le_rfl]
  have h1 : ∀ η i, outerValues I p η i ≤ 1 := fun η i ↦ by
    unfold outerValues
    split_ifs with h1
    exacts [(hp1 i h1).le, le_rfl, zero_le_one]
  have hd0 : ∀ i ∈ I, 0 < d i := fun i hi ↦ dualProb_pos hq (hp i hi).le (hp1 i hi)
  have hd1 : ∀ i ∈ I, d i < 1 := fun i hi ↦ dualProb_lt_one hq (hp i hi) (hp1 i hi).le
  -- the probabilities of the dual bonds
  have e1 : Function.update (fun i ↦ dualProb (Nat.card B) (outerValues I p univ i)) e 0 =
      outerValues (I.erase e) d ∅ := funext fun i ↦ by
    by_cases hi : i = e
    · subst hi; simp [outerValues]
    · rw [Function.update_of_ne hi]
      by_cases hI : i ∈ I
      · simp [outerValues, hI, hi, hd]
      · simp [outerValues, hI, dualProb_one]
  have e2 : Function.update (fun i ↦ dualProb (Nat.card B) (outerValues I p ∅ i)) e 0 =
      outerValues (I.erase e) d Iᶜ := funext fun i ↦ by
    by_cases hi : i = e
    · subst hi; simp [outerValues, he]
    · rw [Function.update_of_ne hi]
      by_cases hI : i ∈ I
      · simp [outerValues, hI, hi, hd]
      · simp [outerValues, hI, dualProb_zero hq]
  rw [mean_ratio_eq_reach (h0 _) (h1 _), mean_ratio_eq_reach (h0 _) (h1 _), e1, e2]
  have h2 := mean_reach_le_add (G := AddChar B ℂ) (S := plaqEnds) (I := I.erase e) (η := Iᶜ)
    (p := d) (disjoint_left.2 fun i h h' ↦ mem_compl.1 h (mem_of_mem_erase h'))
    (fun i hi ↦ hd0 i (mem_of_mem_erase hi)) (fun i hi ↦ hd1 i (mem_of_mem_erase hi)) (T := T)
    (fun i hi ↦ hT i (mem_compl.1 hi)) (plaqSrc e) (plaqDst e)
  have hv0 : ∀ J : Finset (BoxPlaq n), J ⊆ I → ∀ η i, 0 ≤ outerValues J d η i := fun J hJ η i ↦ by
    unfold outerValues
    split_ifs with h
    exacts [(hd0 i (hJ h)).le, zero_le_one, le_rfl]
  have hv1 : ∀ J : Finset (BoxPlaq n), J ⊆ I → ∀ η i, outerValues J d η i ≤ 1 := fun J hJ η i ↦ by
    unfold outerValues
    split_ifs with h
    exacts [(hd1 i (hJ h)).le, le_rfl, zero_le_one]
  have hJ := erase_subset e I
  -- the bond `e` may be added
  have h3 : mean (cubeFactor n B T) (outerValues (I.erase e) d ∅)
      (fun ω ↦ if Reach plaqEnds ω T (plaqSrc e) then 1 else 0) ≤
        mean (cubeFactor n B T) (outerValues I d ∅)
          fun ω ↦ if Reach plaqEnds ω T (plaqSrc e) then 1 else 0 := by
    refine mean_le_mean (hv0 _ hJ _) (hv1 _ subset_rfl _) (fun i ↦ ?_) (monotone_reach _ _)
    by_cases hi : i ∈ I.erase e
    · simp [outerValues, hi, mem_of_mem_erase hi]
    · by_cases hI : i ∈ I
      · simp only [outerValues, hi, hI, ite_true, ite_false, notMem_empty]
        exact (hd0 i hI).le
      · simp [outerValues, hi, hI]
  exact inv_sub_inv_le (sub_nonneg.2 hq)
    (mean_nonneg _ (hv0 _ hJ _) (hv1 _ hJ _) (reach_nonneg _ _))
    (mean_nonneg _ (hv0 _ hJ _) (hv1 _ hJ _) (reach_nonneg _ _))
    (mean_nonneg _ (hv0 _ subset_rfl _) (hv1 _ subset_rfl _) (reach_nonneg _ _))
    (h2.trans (add_le_add_right h3 _))

/-! ### All outsides -/

section

variable {lo hi : Fin 3 → ℕ}

open scoped Classical in
variable (n) in
/-- The plaquettes in the interior of a sub-box. -/
def interiorPlaqs (lo hi : Fin 3 → ℕ) : Finset (BoxPlaq n) := univ.filter (InnerPlaq lo hi)

open scoped Classical in
variable (n) in
/-- The links that are not in the interior of a sub-box. -/
def outerLinks (lo hi : Fin 3 → ℕ) : Finset (BoxLink n) := univ.filter fun l ↦ ¬InnerLink lo hi l

theorem mem_interiorPlaqs {i : BoxPlaq n} : i ∈ interiorPlaqs n lo hi ↔ InnerPlaq lo hi i := by
  simp [interiorPlaqs]

theorem mem_outerLinks {l : BoxLink n} : l ∈ outerLinks n lo hi ↔ ¬InnerLink lo hi l := by
  simp [outerLinks]

open scoped Classical in
variable (n) in
/-- The plaquettes and links in the interior of a sub-box. -/
def innerCells (lo hi : Fin 3 → ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  univ.filter fun x ↦ x.elim (InnerPlaq lo hi) (InnerLink lo hi)

theorem mem_innerCells_inl {i : BoxPlaq n} :
    .inl i ∈ innerCells n lo hi ↔ InnerPlaq lo hi i := by simp [innerCells]

theorem mem_innerCells_inr {l : BoxLink n} :
    .inr l ∈ innerCells n lo hi ↔ InnerLink lo hi l := by simp [innerCells]

/-- **Open links outside change the factor by a constant**, if the plaquettes outside are open. -/
theorem groupFactor_outer_links (hn : ∀ j, hi j ≤ n j) : ∃ c : ℝ, c ≠ 0 ∧
    ∀ A ⊆ (interiorPlaqs n lo hi).map .inl, groupFactor n B (A ∪ cells (interiorPlaqs n lo hi)ᶜ
      (outerLinks n lo hi)) = c * groupFactor n B (A ∪ cells (interiorPlaqs n lo hi)ᶜ ∅) := by
  classical
  let O₀ : Finset (BoxLink n) → Finset (BoxPlaq n ⊕ BoxLink n) := cells univ
  have hc := fun O : Finset (BoxPlaq n ⊕ BoxLink n) ↦ ((groupFactor n B).pos O).ne'
  refine ⟨groupFactor n B (O₀ (outerLinks n lo hi)) / groupFactor n B (O₀ ∅),
    div_ne_zero (hc _) (hc _), fun A hA ↦ ?_⟩
  let ω : Finset (BoxPlaq n) := (interiorPlaqs n lo hi).filter fun i ↦ .inl i ∉ A
  have hAl : ∀ l, .inr l ∉ A := fun l h ↦ by simpa using hA h
  have hAi : ∀ i, .inl i ∈ A → i ∈ interiorPlaqs n lo hi := fun i h ↦ by simpa using hA h
  have hO : ∀ D, A ∪ cells (interiorPlaqs n lo hi)ᶜ D = O₀ D \ ω.map .inl := fun D ↦ by
    ext (i | l)
    · have h1 := hAi i
      simp only [O₀, cells, ω, mem_union, mem_map, mem_sdiff, mem_compl, mem_univ, mem_filter,
        Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq, reduceCtorEq,
        exists_eq_right, and_false, exists_false, or_false, true_and]
      tauto
    · simp [O₀, cells, hAl l]
  have hmem : ∀ i D, .inl i ∈ O₀ D := fun i D ↦ by simp [O₀, cells]
  have hout : ∀ ω' ⊆ ω, ∀ D i, .inl i ∉ O₀ D \ ω'.map .inl → InnerPlaq lo hi i :=
    fun ω' h D i hi' ↦ by
      have h1 : i ∈ ω' := by
        by_contra h2
        exact hi' (mem_sdiff.2 ⟨hmem i D, by simpa using h2⟩)
      exact mem_interiorPlaqs.1 (mem_filter.1 (h h1)).1
  have h1 := groupFactor_eq_comp (B := B) (O₀ := O₀ (outerLinks n lo hi)) (fun i ↦ hmem i _) ω
    fun ω' h ↦ isExactSet_of_outside hn (fun l hl ↦ mem_outerLinks.1 (by
      have := (mem_sdiff.1 hl).1
      simpa [O₀, cells] using this)) (hout ω' h _)
  have h2 := groupFactor_eq_comp (B := B) (O₀ := O₀ ∅) (fun i ↦ hmem i _) ω
    fun ω' h ↦ isExactSet_of_no_links fun l hl ↦ by simp [O₀, cells] at hl
  have h3 : (cubeCount B (∅ : Finset (BoxPlaq n)) : ℝ) ≠ 0 := by
    rw [cubeCount]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [hO, hO, div_mul_eq_mul_div, eq_div_iff (hc _)]
  refine mul_right_cancel₀ h3 ?_
  linear_combination groupFactor n B (O₀ ∅) * h1 - groupFactor n B (O₀ (outerLinks n lo hi)) * h2

/-- So the conditional mean of the quotient does not see them. -/
theorem mean_ratio_outer_links (hn : ∀ j, hi j ≤ n j) (p : BoxPlaq n ⊕ BoxLink n → ℝ)
    {e : BoxPlaq n} (he : InnerPlaq lo hi e) :
    mean (groupFactor n B) (outerValues ((interiorPlaqs n lo hi).map .inl) p
        (cells (interiorPlaqs n lo hi)ᶜ (outerLinks n lo hi))) (ratio (groupFactor n B) (.inl e)) =
      mean (groupFactor n B) (outerValues ((interiorPlaqs n lo hi).map .inl) p
        (cells (interiorPlaqs n lo hi)ᶜ ∅)) (ratio (groupFactor n B) (.inl e)) := by
  classical
  obtain ⟨c, hc, h⟩ := groupFactor_outer_links (B := B) (lo := lo) hn
  set K : Finset (BoxPlaq n ⊕ BoxLink n) := (interiorPlaqs n lo hi).map .inl with hK
  have hs : ∀ D, cells (interiorPlaqs n lo hi)ᶜ D \ K = cells (interiorPlaqs n lo hi)ᶜ D := fun D
    ↦ by
    refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun x hx hx' ↦ ?_)
    obtain ⟨i, hi', rfl⟩ := mem_map.1 hx'
    simp [cells, hi'] at hx
  let H : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ := fun O ↦
    ratio (groupFactor n B) (.inl e) (O ∩ K ∪ cells (interiorPlaqs n lo hi)ᶜ ∅)
  have hcap : ∀ A ⊆ K, ∀ D, (A ∪ cells (interiorPlaqs n lo hi)ᶜ D) ∩ K = A := fun A hA D ↦ by
    rw [union_inter_distrib_right, inter_eq_left.2 hA, ← hs D, sdiff_inter_self, union_empty]
  have heK : ∀ A ⊆ K, insert (.inl e) A ⊆ K := fun A hA ↦
    insert_subset (mem_map_of_mem _ (mem_interiorPlaqs.2 he)) hA
  rw [mean_outerValues_eq_of_agree (F := ratio (groupFactor n B) (.inl e)) (G := H) fun A hA ↦ ?_,
    mean_outerValues_eq_of_agree (F := ratio (groupFactor n B) (.inl e)) (G := H)
      (η := cells (interiorPlaqs n lo hi)ᶜ ∅) fun A hA ↦ ?_]
  · refine mean_outerValues_congr K (fun O O' hO ↦ by simp only [H, hO]) hc fun A hA ↦ ?_
    rw [hs, hs]
    exact h A hA
  · rw [hs]
    simp only [H, hcap A hA]
  · rw [hs]
    simp only [H, hcap A hA]
    rw [ratio, ratio, ← insert_union, ← insert_union, h A hA, h _ (heK A hA),
      mul_div_mul_left _ _ hc]

/-- **The bound for the open links in the interior**: the links in space, and the columns. -/
def columnBound (τ : Fin 3) (lo hi : Fin 3 → ℕ) (p : BoxPlaq n ⊕ BoxLink n → ℝ) : ℝ :=
  ∑ l ∈ innerSpaceLinks τ lo hi, p (.inr l) +
    ∑ x ∈ innerColumns τ lo hi, ∏ e ∈ columnPart τ x (lo τ) (hi τ), p e

/-- It depends on the links in the interior only. -/
theorem columnBound_congr {τ : Fin 3} {p p' : BoxPlaq n ⊕ BoxLink n → ℝ}
    (h : ∀ l, InnerLink lo hi l → p (.inr l) = p' (.inr l)) :
    columnBound τ lo hi p = columnBound τ lo hi p' := by
  classical
  refine congrArg₂ (· + ·) (sum_congr rfl fun l hl ↦ h l (mem_filter.1 hl).2.1)
    (sum_congr rfl fun x hx ↦ prod_congr rfl fun e he ↦ ?_)
  obtain ⟨k, hk, rfl⟩ := mem_image.1 he
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hk
  have hx := (mem_filter.1 hx).2.2
  refine h _ ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj : j = τ
    · subst hj
      simp only [columnLink, Function.update_self, ite_true]
      omega
    · have := hx j hj
      simp only [columnLink, Function.update_of_ne hj, hj, ite_false]
      omega
  · change lo j < (Function.update x τ _ j : ℕ) ∧ (Function.update x τ _ j : ℕ) < hi j
    rw [Function.update_of_ne (show j ≠ τ from hj)]
    exact hx j hj

variable (n) in
/-- The cubes at the plaquettes that are not in the interior, and the exterior. -/
def outerCubes (lo hi : Fin 3 → ℕ) : Finset (Option (BoxCube n)) :=
  (interiorPlaqs n lo hi)ᶜ.biUnion plaqEnds

open scoped Classical in
/-- **The influence of the outside on a plaquette `e` in the interior.** See the module docstring;
`e` itself is closed. -/
theorem plaq_influence_le {τ : Fin 3} (hτ : lo τ < hi τ) (hn : ∀ j, hi j ≤ n j)
    {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hpI : ∀ i, InnerPlaq lo hi i → 0 < p (.inl i) ∧ p (.inl i) < 1) {e : BoxPlaq n}
    (he : InnerPlaq lo hi e) (η η' : Finset (BoxPlaq n ⊕ BoxLink n)) :
    mean (groupFactor n B) (outerValues (innerCells n lo hi) (Function.update p (.inl e) 0) η')
        (ratio (groupFactor n B) (.inl e)) -
      mean (groupFactor n B) (outerValues (innerCells n lo hi) (Function.update p (.inl e) 0) η)
        (ratio (groupFactor n B) (.inl e)) ≤
      2 * columnBound τ lo hi p + (Nat.card B - 1) * mean (cubeFactor n B (outerCubes n lo hi))
        (outerValues (interiorPlaqs n lo hi) (fun i ↦ dualProb (Nat.card B) (p (.inl i))) ∅)
          fun ω ↦ if Reach plaqEnds ω (outerCubes n lo hi) (plaqSrc e) then 1 else 0 := by
  set p' := Function.update p (.inl e) 0 with hp'
  set K := innerCells n lo hi with hK
  have h0 : ∀ x, 0 ≤ p' x := fun x ↦ by
    by_cases h : x = .inl e
    · subst h; simp [hp']
    · rw [hp', Function.update_of_ne h]; exact hp x
  have h1 : ∀ x, p' x ≤ 1 := fun x ↦ by
    by_cases h : x = .inl e
    · subst h; simp [hp']
    · rw [hp', Function.update_of_ne h]; exact hp1 x
  have hq0 := outerValues_nonneg K h0
  have hq1 := outerValues_le_one K h1
  have hl : ∀ l, p' (.inr l) = p (.inr l) := fun l ↦ Function.update_of_ne (by simp) _ _
  -- the two extreme outsides
  have h2 := mean_le_mean (f := groupFactor n B) (hq0 η') (hq1 univ)
    (outerValues_mono K (subset_univ η'))
    (ratio_mono (f := groupFactor n B) (.inl e))
  have h3 := mean_le_mean (f := groupFactor n B) (hq0 ∅) (hq1 η)
    (outerValues_mono K (empty_subset η))
    (ratio_mono (f := groupFactor n B) (.inl e))
  have hbad : ∀ ζ, ∑ O, bernoulli (outerValues K p' ζ) O *
      (if HasOpenColumn τ lo hi O then 1 else 0) ≤ columnBound τ lo hi p := fun ζ ↦ by
    refine (hasOpenColumn_le hτ (hn τ) (hq0 ζ) (hq1 ζ)).trans (le_of_eq ?_)
    refine columnBound_congr fun l hl' ↦ ?_
    rw [outerValues, ite_eq_left (mem_innerCells_inr.2 hl'), hl]
  have h4 := (abs_mean_ratio_sub_le (B := B) (τ := τ) (lo := lo) (hi := hi) (hn τ) (hq0 univ)
    (hq1 univ) (D := outerLinks n lo hi)
      (fun l hl' ↦ ⟨mem_outerLinks.1 hl', by
        rw [outerValues, ite_eq_right (mt mem_innerCells_inr.1 (mem_outerLinks.1 hl')),
          ite_eq_left (mem_univ _)]⟩)
      (fun l hl' h ↦ (h (mem_outerLinks.2 hl')).elim) e).trans (hbad univ)
  have h5 := (abs_mean_ratio_sub_le (B := B) (τ := τ) (lo := lo) (hi := hi) (hn τ) (hq0 ∅)
    (hq1 ∅) (D := ∅) (fun l hl' ↦ (notMem_empty l hl').elim)
      (fun l hl' _ ↦ by
        rw [outerValues, ite_eq_right (mt mem_innerCells_inr.1 hl'),
          ite_eq_right (notMem_empty _)]) e).trans (hbad ∅)
  -- the laws without open links in the interior
  have e1 : outerValues (plaqCells n) (outerValues K p' univ) ((outerLinks n lo hi).map .inr) =
      outerValues ((interiorPlaqs n lo hi).map .inl) p'
        (cells (interiorPlaqs n lo hi)ᶜ (outerLinks n lo hi)) := funext fun x ↦ by
    rcases x with i | l
    · by_cases h : InnerPlaq lo hi i <;>
        simp [outerValues, plaqCells, hK, mem_innerCells_inl, mem_interiorPlaqs, cells, h]
    · by_cases h : InnerLink lo hi l <;>
        simp [outerValues, plaqCells, mem_outerLinks, cells, h]
  have hup : ∀ ζ i, p' (.inl i) = Function.update (fun i ↦ p (.inl i)) e 0 i ∧
      Function.update (outerValues (interiorPlaqs n lo hi) (fun i ↦ p (.inl i)) ζ) e 0 i =
        outerValues (interiorPlaqs n lo hi) (Function.update (fun i ↦ p (.inl i)) e 0) ζ i :=
    fun ζ i ↦ by
      by_cases h : i = e
      · subst h; simp [hp', outerValues, mem_interiorPlaqs, he]
      · have h' : (.inl i : BoxPlaq n ⊕ BoxLink n) ≠ .inl e := fun g ↦ h (Sum.inl_injective g)
        simp only [hp', Function.update_of_ne h, Function.update_of_ne h', outerValues, true_and]
  have e2 : outerValues ((interiorPlaqs n lo hi).map .inl) p' (cells (interiorPlaqs n lo hi)ᶜ ∅) =
      Sum.elim (Function.update (outerValues (interiorPlaqs n lo hi) (fun i ↦ p (.inl i)) univ) e 0)
        fun _ ↦ 0 := funext fun x ↦ by
    rcases x with i | l
    · rw [Sum.elim_inl, (hup univ i).2]
      by_cases h : InnerPlaq lo hi i
      · simp only [outerValues, Function.Embedding.inl_apply, mem_map, Sum.inl.injEq,
          exists_eq_right, mem_interiorPlaqs, h, ite_true]
        exact (hup univ i).1
      · simp [outerValues, mem_interiorPlaqs, cells, h]
    · simp [outerValues, cells]
  have e3 : outerValues (plaqCells n) (outerValues K p' ∅) ((∅ : Finset (BoxLink n)).map .inr) =
      Sum.elim (Function.update (outerValues (interiorPlaqs n lo hi) (fun i ↦ p (.inl i)) ∅) e 0)
        fun _ ↦ 0 := funext fun x ↦ by
    rcases x with i | l
    · rw [Sum.elim_inl, (hup ∅ i).2]
      by_cases h : InnerPlaq lo hi i
      · simp only [outerValues, plaqCells, mem_map, mem_univ, true_and,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq, ite_true, hK,
          mem_innerCells_inl.2 h, mem_interiorPlaqs.2 h]
        exact (hup ∅ i).1
      · simp [outerValues, plaqCells, hK, mem_innerCells_inl, mem_interiorPlaqs, h]
    · simp [outerValues, plaqCells]
  rw [e1, mean_ratio_outer_links hn p' he, e2] at h4
  rw [e3] at h5
  have h6 := mean_ratio_sub_le (B := B) (I := interiorPlaqs n lo hi) (T := outerCubes n lo hi)
    (fun i hi' ↦ subset_biUnion_of_mem plaqEnds (mem_compl.2 hi')) (p := fun i ↦ p (.inl i))
    (fun i hi' ↦ (hpI i (mem_interiorPlaqs.1 hi')).1) (fun i hi' ↦ (hpI i (mem_interiorPlaqs.1
      hi')).2)
    (mem_interiorPlaqs.2 he)
  have h7 := (abs_le.1 h4).2
  have h8 := (abs_le.1 h5).1
  linarith

end

end LGT.CubicCells
