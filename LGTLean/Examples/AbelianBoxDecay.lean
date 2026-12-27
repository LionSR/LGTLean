/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.BoxDecay
import LGTLean.Net.CubeDecay

/-!
# The gauge theory of a finite abelian group in two fields: the influence of a boundary

The random clusters of `LGTLean/Net/GroupShell.lean` for a finite abelian group `B` with `q`
elements, in a box of the space-time lattice with `m` steps in a unit of time (the direction `2`),
with the probabilities `LGT.AbelianFields.cellProb` that belong to the Hamiltonian

`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + s Σ_e (1 - P'_e)`

(`P_e` the mean over the shifts of a link, `Q_p` the projection to flux zero, `R_v` the projection
to charge zero, `P'_e` the projection to the value zero of a link): plaquettes in space are open
with the odds `b / m`, plaquettes in time with `q m / a`, links in time with `q m / J`, links in
space with `s / m`.

* `LGT.AbelianFields.exists_cellDecay`: **if the clusters of the dual quantum Potts model decay
  exponentially on the space-time torus for the coupling `a'`, there are `h₀, C, θ > 0` such that
  for all `0 < a ≤ a'` and `0 ≤ s ≤ h₀`, all these numbers of time steps, all boxes and all
  elements `i` the probability that `i` is open changes by at most `C w(i) e^{-θ d(i)}`, if the
  links in the surface of the box are fixed instead of free**, `d(i)` the distance from the surface
  and `w(i)` of the order of `1/m` in the interior and `1` in the surface.

No relation to the Hamiltonian is proved in this file.
-/

open Finset LGT.CubicCells LGT.SpinClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

/-! ### One element more -/

section

open FactorClusters GroupClusters

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

/-- One more constraint divides the number of the solutions by at most the order of the group. -/
theorem inv_card_le_ratio (e : BoxPlaq n ⊕ BoxLink n) (O : Finset (BoxPlaq n ⊕ BoxLink n)) :
    (Nat.card B : ℝ)⁻¹ ≤ ratio (groupFactor n B) e O := by
  obtain ⟨f, hf⟩ : ∃ f : (BoxLink n → B) →+ B, constraint B e = f.ker := by
    rcases e with p | l
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  let r : solutions (constraint B) O →+ B := f.comp (solutions (constraint B) O).subtype
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker
  have h3 : Nat.card r.ker = Nat.card (solutions (constraint B) (insert e O)) := by
    refine Nat.card_congr
      { toFun := fun σ ↦ ⟨σ.val.val, mem_solutions.2 fun x hx ↦ ?_⟩
        invFun := fun σ ↦ ⟨⟨σ.val, solutions_anti _ (subset_insert _ _) σ.property⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rcases mem_insert.1 hx with rfl | hx
      · rw [hf]; exact AddMonoidHom.mem_ker.1 σ.property
      · exact mem_solutions.1 σ.val.property x hx
    · have h4 := mem_solutions.1 σ.property e (mem_insert_self _ _)
      rw [hf] at h4
      exact AddMonoidHom.mem_ker.2 h4
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv, h3] at h1
  have h4 : Nat.card r.range ≤ Nat.card B := Nat.card_le_card_of_injective _ Subtype.val_injective
  have h5 : (Nat.card (solutions (constraint B) O) : ℝ) ≤
      Nat.card B * Nat.card (solutions (constraint B) (insert e O)) := by
    exact_mod_cast h1.le.trans (Nat.mul_le_mul_right _ h4)
  have hB : (0 : ℝ) < Nat.card B := Nat.cast_pos.2 Nat.card_pos
  have h6 : groupFactor n B O ≤ Nat.card B * groupFactor n B (insert e O) := h5
  rw [ratio, le_div_iff₀ ((groupFactor n B).pos _), inv_mul_le_iff₀ hB]
  exact h6

variable (n B) in
/-- Good shells decouple. -/
theorem goodShellsDecouple : GoodShellsDecouple (groupFactor n B) :=
  fun _ _ _ _ hn hK p _ hi _ _ hη h ↦ group_mean_congr_of_isGood hn hK p (fun _ _ hO ↦ if_congr
    ⟨fun h ↦ (mem_inter.1 (hO ▸ mem_inter.2 ⟨h, hi⟩)).1,
      fun h ↦ (mem_inter.1 (hO.symm ▸ mem_inter.2 ⟨h, hi⟩)).1⟩ rfl rfl) hη h

end

/-! ### The influence in one box, for any factor -/

section

open FactorClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p : E → ℝ}

theorem openProb_mono {p p' : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (h : ∀ e, p e ≤ p' e) (i : E) :
    FactorClusters.openProb f p i ≤ FactorClusters.openProb f p' i :=
  FactorClusters.mean_le_mean hp hp1 h fun O O' hO ↦ by
    split_ifs with h1 h2
    exacts [le_rfl, (h2 (hO h1)).elim, zero_le_one, le_rfl]

/-- **The influence of the outside of `K`** on `i`, by that of the outside of a smaller set `K'`. -/
theorem openProb_outer_sub_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {K K' : Finset E}
    (hK : K' ⊆ K) {i : E} (hi : i ∈ K') {κ φ : ℝ} (hκ : 0 < κ) (hκf : ∀ O, κ ≤ ratio f i O)
    (hφ : FactorClusters.mean f (outerValues K' (Function.update p i 0) univ) (ratio f i) -
      FactorClusters.mean f (outerValues K' (Function.update p i 0) ∅) (ratio f i) ≤ φ)
    (η η' : Finset E) :
    FactorClusters.openProb f (outerValues K p η') i -
      FactorClusters.openProb f (outerValues K p η) i ≤ κ⁻¹ ^ 2 * (p i * (1 - p i)) * φ := by
  have h1 := openProb_mono (f := f) (p := outerValues K p η') (p' := outerValues K' p univ)
    (outerValues_nonneg K hp _) (outerValues_le_one K' hp1 _) (fun e ↦ by
      by_cases h : e ∈ K'
      · simp only [outerValues, h, hK h, ite_true]; exact le_rfl
      · simp only [outerValues, h, ite_false, mem_univ, ite_true]
        exact outerValues_le_one K hp1 _ e) i
  have h2 := openProb_mono (f := f) (p := outerValues K' p ∅) (p' := outerValues K p η)
    (outerValues_nonneg K' hp _) (outerValues_le_one K hp1 _) (fun e ↦ by
      by_cases h : e ∈ K'
      · simp only [outerValues, h, hK h, ite_true]; exact le_rfl
      · simp only [outerValues, h, ite_false, notMem_empty]
        exact outerValues_nonneg K hp _ e) i
  have hv : ∀ ζ, outerValues K' p ζ i = p i := fun ζ ↦ ite_eq_left hi
  have hu : ∀ ζ, Function.update (outerValues K' p ζ) i 0 =
      outerValues K' (Function.update p i 0) ζ := fun ζ ↦ funext fun e ↦ by
    by_cases h : e = i
    · subst h
      rw [Function.update_self, outerValues, ite_eq_left hi, Function.update_self]
    · rw [Function.update_of_ne h, outerValues, outerValues, Function.update_of_ne h]
  have h3 := openProb_sub_le_ratio (f := f) (p := outerValues K' p ∅) (p' := outerValues K' p univ)
    (outerValues_nonneg K' hp _) (outerValues_le_one K' hp1 _)
    (outerValues_mono K' (empty_subset _)) (e := i) (by rw [hv, hv]) hκ hκf
  rw [hu, hu, hv] at h3
  have h4 : 0 ≤ κ⁻¹ ^ 2 * (p i * (1 - p i)) :=
    mul_nonneg (by positivity) (mul_nonneg (hp i) (sub_nonneg.2 (hp1 i)))
  have h5 := mul_le_mul_of_nonneg_left hφ h4
  linarith

end

/-! ### The probabilities -/

/-- **The probabilities of the open elements** with `m` steps in a unit of time. -/
def cellProb (n : Fin 3 → ℕ) (q a b J s : ℝ) (m : ℕ) : BoxPlaq n ⊕ BoxLink n → ℝ
  | .inl p => if p.val.2 = 2 then b / (b + m) else q / (q + a / m)
  | .inr l => if l.val.2 = 2 then q / (q + J / m) else s / (s + m)

open scoped Classical in
/-- The same with fixed links in the surface. -/
def fixedProb (n : Fin 3 → ℕ) (q a b J s : ℝ) (m : ℕ) (i : BoxPlaq n ⊕ BoxLink n) : ℝ :=
  if IsBoundaryCell i then 1 else cellProb n q a b J s m i

open scoped Classical in
/-- The weight of an element: of the order of the time step in the interior. -/
def weight (n : Fin 3 → ℕ) (q a b J s : ℝ) (m : ℕ) (i : BoxPlaq n ⊕ BoxLink n) : ℝ :=
  if IsBoundaryCell i then 1 else
    q ^ 2 * (cellProb n q a b J s m i * (1 - cellProb n q a b J s m i))

section

variable {n : Fin 3 → ℕ} {q a b J s : ℝ} {m : ℕ}

theorem cellProb_mem (hq : 1 ≤ q) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 ≤ s) (hm : 0 < m)
    (i : BoxPlaq n ⊕ BoxLink n) : 0 ≤ cellProb n q a b J s m i ∧ cellProb n q a b J s m i < 1 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∀ {x y : ℝ}, 0 ≤ x → 0 < y → 0 ≤ x / (x + y) ∧ x / (x + y) < 1 := fun hx hy ↦
    ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  have hq0 : 0 ≤ q := by linarith
  rcases i with p | l <;> simp only [cellProb] <;> split_ifs
  exacts [h1 hb.le hm0, h1 hq0 (by positivity), h1 hq0 (by positivity), h1 hs hm0]

/-- `p (1 - p)` is of the order of the time step. -/
theorem cellProb_mul_le (hq : 1 ≤ q) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 ≤ s)
    (hm : 0 < m) (i : BoxPlaq n ⊕ BoxLink n) :
    cellProb n q a b J s m i * (1 - cellProb n q a b J s m i) ≤ (a + b + J + s) / m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨h0, h1⟩ := cellProb_mem hq ha hb hJ hs hm i
  have h2 : ∀ {x : ℝ}, 0 ≤ x → x / (x + m) ≤ x / m := fun hx ↦
    div_le_div_of_nonneg_left hx hm0 (by linarith)
  have h3 : ∀ {x : ℝ}, 0 < x → 1 - q / (q + x / m) ≤ x / m := fun {x} hx ↦ by
    have h4 : 0 < x / m := by positivity
    rw [one_sub_div (by linarith), add_sub_cancel_left]
    exact div_le_self h4.le (by linarith)
  have h5 : ∀ {x : ℝ}, x ≤ a + b + J + s → x / m ≤ (a + b + J + s) / m := fun hx ↦
    div_le_div_of_nonneg_right hx hm0.le
  by_cases h6 : cellProb n q a b J s m i ≤ (a + b + J + s) / m
  · exact (mul_le_of_le_one_right h0 (by linarith)).trans h6
  · refine (mul_le_of_le_one_left (by linarith) h1.le).trans ?_
    rcases i with p | l <;> simp only [cellProb] at h6 ⊢ <;> split_ifs at h6 ⊢
    · exact absurd ((h2 hb.le).trans (h5 (by linarith))) h6
    · exact (h3 ha).trans (h5 (by linarith))
    · exact (h3 hJ).trans (h5 (by linarith))
    · exact absurd ((h2 hs).trans (h5 (by linarith))) h6

/-- The links in time are closed with at least the probability `J₂ / m`. -/
theorem linkTime_le (hq : 1 ≤ q) (hJ : 0 < J) (hm : 0 < m) :
    q / (q + J / m) ≤ 1 - 1 / m * (J / (q + J)) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : J / m ≤ J := div_le_self hJ.le hm1
  have h2 : 0 < J / m := by positivity
  have h3 : 1 - q / (q + J / m) = J / m / (q + J / m) := by
    rw [one_sub_div (by linarith), add_sub_cancel_left]
  have h4 : 1 / m * (J / (q + J)) = J / m / (q + J) := by field_simp
  have h5 : J / m / (q + J) ≤ J / m / (q + J / m) :=
    div_le_div_of_nonneg_left h2.le (by linarith) (by linarith)
  linarith

theorem hasPottsOdds {B : Type*} [AddCommGroup B] [Finite B] (ha : 0 < a) (hb : 0 < b)
    (hJ : 0 < J) (hs : 0 ≤ s) (hm : 0 < m) :
    HasPottsOdds 2 m B a b fun p ↦ cellProb n (Nat.card B) a b J s m (.inl p) := fun i ↦ by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 : 0 < cellProb n (Nat.card B) a b J s m (.inl i) := by
    simp only [cellProb]
    split_ifs <;> positivity
  refine ⟨h0, (cellProb_mem hq ha hb hJ hs hm _).2, ?_⟩
  simp only [colourOdds, cellProb]
  split_ifs <;> field_simp <;> ring

/-- The numbers for the links, in the form of `LGT.CubicCells.linkProb`. -/
theorem cellProb_link_le (hq : 1 ≤ q) (hJ : 0 < J) (hm : 0 < m) (l : BoxLink n) :
    cellProb n q a b J s m (.inr l) ≤
      linkProb 2 (Real.tanh (1 / m * (J / (q + J)))) (s / (s + m)) l := by
  simp only [cellProb, linkProb]
  split_ifs
  · have h1 : (0 : ℝ) ≤ 1 / m * (J / (q + J)) := by positivity
    have h2 := GroupElement.tanh_le_self h1
    have h3 := linkTime_le (m := m) hq hJ hm
    linarith
  · exact le_rfl

end

/-! ### The open links in one box -/

section

variable {n : Fin 3 → ℕ} {q a b J s : ℝ} {m k : ℕ}

theorem card_ball_le (hm : 0 < m) (x : BoxVertex n) :
    ∏ j, (ballHi 2 m x k j + 1 - ballLo 2 m x k j) ≤ m * (2 * k + 1) ^ 3 := by
  have h1 : ∀ j, ballHi 2 m x k j + 1 - ballLo 2 m x k j ≤ blockSide 2 m j * (2 * k + 1) :=
    fun j ↦ by
      have := blockSide_pos (τ := 2) hm j
      simp only [ballHi, ballLo]
      have h2 : blockSide 2 m j * (2 * k + 1) = 2 * (blockSide 2 m j * k) + blockSide 2 m j := by
        ring
      omega
  refine (prod_le_prod fun j _ ↦ h1 j).trans (le_of_eq ?_)
  rw [Fin.prod_univ_three]
  have h3 : blockSide 2 m 0 = 1 ∧ blockSide 2 m 1 = 1 ∧ blockSide 2 m 2 = m := ⟨rfl, rfl, rfl⟩
  rw [h3.1, h3.2.1, h3.2.2]
  ring

theorem card_innerSpaceLinks_le (hm : 0 < m) (x : BoxVertex n) :
    #(innerSpaceLinks (n := n) 2 (ballLo 2 m x k) (ballHi 2 m x k)) ≤
      3 * (m * (2 * k + 1) ^ 3) := by
  classical
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 3)) ×ˢ Fintype.piFinset fun j ↦
    Icc (ballLo 2 m x k j) (ballHi 2 m x k j)) (fun l ↦ (l.val.2, fun j ↦ (l.val.1 j : ℕ)))
      (fun l hl ↦ ?_) fun l _ l' _ h ↦ ?_).trans ?_
  · refine mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_⟩
    exact corner_of_mem_cellsIn (mem_cellsIn_inr.2 (mem_filter.1 hl).2.1.1) j
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext (congrFun h2 j)) h1)
  · rw [card_product, Fintype.card_piFinset, card_univ, Fintype.card_fin]
    simp only [Nat.card_Icc]
    exact Nat.mul_le_mul_left 3 (card_ball_le hm x)

theorem card_innerColumns_le (x : BoxVertex n) :
    #(innerColumns (n := n) 2 (ballLo 2 m x k) (ballHi 2 m x k)) ≤ (2 * k + 1) ^ 3 := by
  classical
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun j : Fin 3 ↦
    if j = 2 then {ballLo 2 m x k j} else Icc (ballLo 2 m x k j) (ballHi 2 m x k j))
      (fun y j ↦ (y j : ℕ)) (fun y hy ↦ Fintype.mem_piFinset.2 fun j ↦ ?_)
        fun y _ y' _ h ↦ funext fun j ↦ Fin.ext (congrFun h j)).trans ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    split_ifs with h
    · subst h; exact mem_singleton.2 h1
    · exact mem_Icc.2 ⟨(h2 j h).1.le, (h2 j h).2.le⟩
  · rw [Fintype.card_piFinset]
    refine (prod_le_prod (g := fun _ ↦ 2 * k + 1) fun j _ ↦ ?_).trans (by simp)
    split_ifs with h
    · simp
    · rw [Nat.card_Icc]
      have h3 : blockSide 2 m j = 1 := ite_eq_right h
      simp only [ballHi, ballLo, h3]
      omega

/-- The probability that a part of a column of `k` units of time is open. -/
theorem prod_column_le (hq : 1 ≤ q) (hJ : 0 < J) (hm : 0 < m) (y : BoxVertex n) {t t' : ℕ}
    (ht : t + m * k ≤ t') (ht' : t' ≤ n 2) :
    ∏ e ∈ columnPart 2 y t t', cellProb n q a b J s m e ≤ Real.exp (-(J / (q + J) * k)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∀ i : Fin (n 2),
      cellProb n q a b J s m (.inr (columnLink 2 y i i.isLt)) = q / (q + J / m) :=
    fun i ↦ ite_eq_left rfl
  have hq0 : 0 < q := by linarith
  have h2 : 0 ≤ q / (q + J / m) := by positivity
  have h3 : q / (q + J / m) ≤ Real.exp (-(1 / m * (J / (q + J)))) := by
    have := linkTime_le (m := m) hq hJ hm
    have := Real.add_one_le_exp (-(1 / m * (J / (q + J))))
    linarith
  have h4 : m * k ≤ #(heights (n 2) t t') := by
    have h5 : #(Ico t t') ≤ #(heights (n 2) t t') := by
      refine card_le_card_of_surjOn (fun i : Fin (n 2) ↦ (i : ℕ)) fun i hi ↦ ?_
      obtain ⟨h6, h7⟩ := mem_Ico.1 (mem_coe.1 hi)
      exact ⟨⟨i, h7.trans_le ht'⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h6, h7⟩), rfl⟩
    rw [Nat.card_Ico] at h5
    omega
  rw [prod_columnPart, prod_congr rfl fun i _ ↦ h1 i, prod_const]
  calc _ ≤ (q / (q + J / m)) ^ (m * k) := pow_le_pow_of_le_one h2 (div_le_one_of_le₀
          (by have : 0 < J / m := by positivity
              linarith) (by positivity)) h4
    _ ≤ Real.exp (-(1 / m * (J / (q + J)))) ^ (m * k) := pow_le_pow_left₀ h2 h3 _
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        field_simp

/-- The sum over the links in space. -/
theorem sum_spaceLinks_le (hs : 0 ≤ s) (hm : 0 < m) (x : BoxVertex n) :
    ∑ l ∈ innerSpaceLinks 2 (ballLo 2 m x k) (ballHi 2 m x k), cellProb n q a b J s m (.inr l) ≤
      3 * (2 * k + 1) ^ 3 * s := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∀ l ∈ innerSpaceLinks (n := n) 2 (ballLo 2 m x k) (ballHi 2 m x k),
      cellProb n q a b J s m (.inr l) ≤ s / m := fun l hl ↦ by
    have h2 : l.val.2 ≠ 2 := (mem_filter.1 hl).2.2
    simp only [cellProb, h2, ite_false]
    exact div_le_div_of_nonneg_left hs hm0 (by linarith)
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have h3 : (#(innerSpaceLinks (n := n) 2 (ballLo 2 m x k) (ballHi 2 m x k)) : ℝ) ≤
      3 * (m * (2 * k + 1) ^ 3) := by exact_mod_cast card_innerSpaceLinks_le hm x
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The bound for the open links in the interior of a sub-box. -/
theorem columnBound_ball_le (hq : 1 ≤ q) (hJ : 0 < J) (hs : 0 ≤ s) (hm : 0 < m) {x : BoxVertex n}
    (hx : IsDeep 2 m x k) :
    columnBound 2 (ballLo 2 m x k) (ballHi 2 m x k) (cellProb n q a b J s m) ≤
      3 * (2 * k + 1) ^ 3 * s + (2 * k + 1) ^ 3 * Real.exp (-(J / (q + J) * k)) := by
  classical
  refine add_le_add (sum_spaceLinks_le hs hm x) ?_
  have h1 := hx 2
  have h2 : blockSide 2 m 2 = m := rfl
  rw [h2] at h1
  refine (sum_le_card_nsmul _ _ (Real.exp (-(J / (q + J) * k))) fun y _ ↦
    prod_column_le hq hJ hm y ?_ ?_).trans ?_
  · simp only [ballHi, ballLo, h2]; omega
  · simp only [ballHi, h2]; omega
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact_mod_cast card_innerColumns_le x

end

/-! ### The influence at one scale -/

section

open FactorClusters

variable {n : Fin 3 → ℕ} {B : Type} [AddCommGroup B] [Finite B] {a b J s κ : ℝ} {m k : ℕ}

/-- **The influence of the outside of a sub-box on the element in its middle.** -/
theorem mean_ratio_ball_le (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 ≤ s) (hm : 0 < m)
    (hκ : 0 < κ) (H : TorusDecay B m a b κ) (hk : 4 ≤ k) (i : BoxPlaq n ⊕ BoxLink n)
    (hi : IsDeep 2 m (cellCorner i) k) :
    i ∈ innerCells n (ballLo 2 m (cellCorner i) k) (ballHi 2 m (cellCorner i) k) ∧
    FactorClusters.mean (groupFactor n B) (outerValues (innerCells n (ballLo 2 m (cellCorner i) k)
        (ballHi 2 m (cellCorner i) k)) (Function.update (cellProb n (Nat.card B) a b J s m) i 0)
          univ) (ratio (groupFactor n B) i) -
      FactorClusters.mean (groupFactor n B) (outerValues (innerCells n (ballLo 2 m (cellCorner i) k)
        (ballHi 2 m (cellCorner i) k)) (Function.update (cellProb n (Nat.card B) a b J s m) i 0)
          ∅) (ratio (groupFactor n B) i) ≤
      6 * (2 * k + 1) ^ 3 * s +
        4 * (2 * k + 1) ^ 3 * Real.exp (-(J / (Nat.card B + J) * k)) +
          Nat.card B * Real.exp (3 * κ) * Real.exp (-(κ / 2 * k)) := by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  have hP := cellProb_mem (n := n) hq ha hb hJ hs hm
  have hside : ∀ j, k ≤ blockSide 2 m j * k := fun j ↦
    Nat.le_mul_of_pos_left k (blockSide_pos hm j)
  have hn : ∀ j, ballHi 2 m (cellCorner i) k j ≤ n j := fun j ↦ (hi j).2.le
  have hcorner : ∀ j, ballLo 2 m (cellCorner i) k j + k ≤ (cellCorner i j : ℕ) ∧
      (cellCorner i j : ℕ) + k ≤ ballHi 2 m (cellCorner i) k j := fun j ↦ by
    have := hi j; have := hside j
    simp only [ballLo, ballHi]; omega
  have hself := mem_ballCells_self (τ := 2) hm (by omega : 0 < k) i
  have hE := Real.exp_pos (-(J / (Nat.card B + J) * k))
  have hk1 : (1 : ℝ) ≤ (2 * k + 1) ^ 3 := one_le_pow₀ (by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith)
  rcases i with p | l
  · have hin : InnerPlaq (ballLo 2 m (cellCorner (.inl p)) k) (ballHi 2 m (cellCorner (.inl p)) k)
        p := by
      refine ⟨mem_cellsIn_inl.1 hself, ?_⟩
      have h1 := hcorner p.val.2
      change _ + k ≤ (p.val.1 p.val.2 : ℕ) ∧ (p.val.1 p.val.2 : ℕ) + k ≤ _ at h1
      omega
    refine ⟨mem_innerCells_inl.2 hin, ?_⟩
    -- the cube below the plaquette
    have hcn : ∀ j, (p.val.1 j : ℕ) - (if j = p.val.2 then 1 else 0) < n j := fun j ↦ by
      have h1 := (hi j).2
      change (p.val.1 j : ℕ) + _ < _ at h1
      omega
    set c : BoxCube n := fun j ↦ ⟨_, hcn j⟩ with hc
    have hcv : ∀ j, (c j : ℕ) = (p.val.1 j : ℕ) - (if j = p.val.2 then 1 else 0) := fun _ ↦ rfl
    have hsrc : plaqSrc p = some c := side_eq_some.1.2 fun j ↦ by
      have h1 := hcorner j
      change _ + k ≤ (p.val.1 j : ℕ) ∧ _ at h1
      rw [hcv]
      split_ifs <;> omega
    obtain ⟨N, hN⟩ : ∃ N, N = (k - 4) / 2 := ⟨_, rfl⟩
    have hball : HasBall 2 (ballLo 2 m (cellCorner (.inl p)) k)
        (ballHi 2 m (cellCorner (.inl p)) k) m N c := fun j ↦ by
      have h1 := hi j
      have h2 : (if j = 2 then m else 1) = blockSide 2 m j := rfl
      have h3 := blockSide_pos (τ := 2) hm j
      have h4 : 2 * N * blockSide 2 m j + 4 * blockSide 2 m j ≤ blockSide 2 m j * k := by
        calc _ = blockSide 2 m j * (2 * N + 4) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      rw [h2, hcv]
      simp only [ballLo, ballHi, cellCorner] at h1 ⊢
      split_ifs <;> omega
    obtain ⟨M, T, hM, hT, -, -, hL⟩ := exists_isLarge hm (2 * N)
    have : NeZero M := ⟨hM.ne'⟩
    have : NeZero T := ⟨hT.ne'⟩
    have hodds := hasPottsOdds (n := n) (B := B) ha hb hJ hs hm
    have h1 := plaq_influence_le_radiusProb hn hball (B := B) hm ha hb (fun x ↦ (hP x).1)
      (fun x ↦ (hP x).2.le) (fun i _ ↦ ⟨(hodds i).1, (hodds i).2.1⟩) (fun i _ ↦ (hodds i).2.2)
        hL 0 hin hsrc ∅ univ
    refine h1.trans ?_
    have h2 := columnBound_ball_le (a := a) (b := b) (q := Nat.card B) hq hJ hs hm hi
    have h3 := H N M T hL 0
    have h4 : Real.exp (-(κ * N)) ≤ Real.exp (3 * κ) * Real.exp (-(κ / 2 * k)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (k : ℝ) ≤ 2 * N + 5 := by exact_mod_cast (by omega : k ≤ 2 * N + 5)
      nlinarith
    have h5 := mul_le_mul (sub_le_self (Nat.card B : ℝ) zero_le_one) (h3.trans h4)
      (HomogeneousClusters.radiusProb_mem_Icc (fun e ↦ SpaceTime.odds_pos (by linarith) ha hb
        (Nat.cast_pos.2 hm) e) _ _).1 (by linarith)
    have h6 := mul_nonneg (zero_le_one.trans hk1) hE.le
    linarith
  · have hv : ∀ j, ballLo 2 m (cellCorner (.inr l)) k j + k ≤ (l.val.1 j : ℕ) ∧
        (l.val.1 j : ℕ) + k ≤ ballHi 2 m (cellCorner (.inr l)) k j := hcorner
    have hin : InnerLink (ballLo 2 m (cellCorner (.inr l)) k) (ballHi 2 m (cellCorner (.inr l)) k)
        l := ⟨mem_cellsIn_inr.1 hself, fun j _ ↦ by have := hv j; omega⟩
    refine ⟨mem_innerCells_inr.2 hin, ?_⟩
    have h1 := link_influence_le (τ := 2) (hn 2) (B := B) (fun x ↦ (hP x).1)
      (fun x ↦ (hP x).2.le) hin (fun j ↦ by
        have := hv j
        change _ < (l.val.1 j : ℕ) ∧ (l.val.1 j : ℕ) < _
        omega) ∅ univ
    refine h1.trans ?_
    have h2 := sum_spaceLinks_le (q := Nat.card B) (a := a) (b := b) (J := J) (k := k) hs hm
      (cellCorner (.inr l))
    have h3 := hi 2
    have h7 : blockSide 2 m 2 = m := rfl
    rw [h7] at h3
    change m * k < (l.val.1 2 : ℕ) ∧ (l.val.1 2 : ℕ) + m * k < n 2 at h3
    have h4 := prod_column_le (q := Nat.card B) (a := a) (b := b) (s := s) (k := k) hq hJ hm
      (linkSrc l) (t := (linkSrc l 2 : ℕ)) (t' := ballHi 2 m (cellCorner (.inr l)) k 2)
        (by simp only [ballHi, h7]; exact le_rfl) (hn 2)
    have h5 := prod_column_le (q := Nat.card B) (a := a) (b := b) (s := s) (k := k) hq hJ hm
      (linkSrc l) (t := ballLo 2 m (cellCorner (.inr l)) k 2) (t' := (linkSrc l 2 : ℕ))
        (by
          simp only [ballLo, h7, cellCorner]
          change (l.val.1 2 : ℕ) - m * k + m * k ≤ (l.val.1 2 : ℕ)
          omega) (Nat.lt_succ_iff.1 (linkSrc l 2).isLt)
    have h6 : 0 ≤ (Nat.card B : ℝ) * Real.exp (3 * κ) * Real.exp (-(κ / 2 * k)) := by positivity
    have h8 := mul_le_mul_of_nonneg_right hk1 hE.le
    linarith

end

/-! ### The iteration over the shells -/

section

open FactorClusters

variable {B : Type} [AddCommGroup B] [Finite B] {b J κ : ℝ}

open scoped Classical in
/-- **Shells that are not good are rare**, for the shells between the sub-boxes with `k` and `2 k`
blocks to each side of a vertex. -/
theorem exists_rareShells (hb : 0 < b) (hJ : 0 < J) (hκ : 0 < κ) :
    ∃ h₀ C₀ c₀ : ℝ, 0 < h₀ ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ (n : Fin 3 → ℕ) (m k : ℕ), 0 < m → 0 < k →
      ∀ a, 0 < a → TorusDecay B m a b κ → ∀ s ∈ Set.Icc 0 h₀, ∀ x : BoxVertex n,
      IsDeep 2 m x (2 * k) → ∀ η,
        FactorClusters.mean (groupFactor n B) (outerValues (ballCells 2 m x (2 * k))
          (cellProb n (Nat.card B) a b J s m) η) (fun O ↦
            if O ∩ (ballCells 2 m x (2 * k) \ ballCells 2 m x k) ∈ goodShells (ballLo 2 m x k)
              (ballHi 2 m x k) (ballLo 2 m x (2 * k)) (ballHi 2 m x (2 * k)) then 0 else 1) ≤
          shellBound C₀ c₀ k := by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  obtain ⟨s₀, C, c, hs₀, hC, hc, H⟩ := exists_group_notGood_le_of_torus
    (J := J / (Nat.card B + J)) (by positivity) hb hκ 4
  refine ⟨s₀, C, c, hs₀, hC.le, hc, fun n m k hm hk a ha hdec s hs x hx η ↦ ?_⟩
  have hP := cellProb_mem (n := n) hq ha hb hJ hs.1 hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hside := blockSide_pos (τ := 2) hm
  have hlo : ∀ j N, ballLo 2 m x N j / blockSide 2 m j = x j / blockSide 2 m j - N := fun j N ↦
    Nat.sub_mul_div _ _ _
  have hhi : ∀ j N, ballHi 2 m x N j / blockSide 2 m j = x j / blockSide 2 m j + N := fun j N ↦
    Nat.add_mul_div_left _ _ (hside j)
  have hdeep : ∀ j, 2 * k ≤ (x j : ℕ) / blockSide 2 m j := fun j ↦
    (Nat.le_div_iff_mul_le (hside j)).2 (by rw [mul_comm]; exact (hx j).1.le)
  refine le_min ?_ ?_
  · refine (FactorClusters.mean_mono (G := fun _ ↦ 1) (outerValues_nonneg _ (fun e ↦ (hP e).1) _)
      (outerValues_le_one _ (fun e ↦ (hP e).2.le) _) fun O ↦ by split_ifs <;> norm_num).trans
        (FactorClusters.mean_const (outerValues_nonneg _ (fun e ↦ (hP e).1) _)
          (outerValues_le_one _ (fun e ↦ (hP e).2.le) _) 1).le
  · refine H B n (ballLo 2 m x k) (ballHi 2 m x k) (ballLo 2 m x (2 * k)) (ballHi 2 m x (2 * k)) 2 m
      k hm hk (fun j ↦ ?_) (fun j ↦ (hx j).2.le) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) s hs
        (s / (s + m)) (div_nonneg hs.1 (by linarith [hs.1])) ?_ ?_ _ (fun e ↦ (hP e).1)
          (fun e ↦ (hP e).2.le) (cellProb_link_le hq hJ hm) a ha (hasPottsOdds ha hb hJ hs.1 hm)
            hdec η
    · exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    · rw [hlo, hlo]; have := hdeep j; omega
    · rw [hhi, hhi]; omega
    · rw [hlo, hhi]; have := hdeep j; omega
    · rw [div_lt_one (by linarith [hs.1])]; linarith
    · refine (div_le_div_of_nonneg_left hs.1 hm0 (by linarith [hs.1])).trans ?_
      have : 0 ≤ s / m := div_nonneg hs.1 hm0.le
      rw [one_div_mul_eq_div]
      linarith

/-- **The influence of the surface of a box on an element decays exponentially with the distance**,
for all couplings `0 < a ≤ a'` and all `0 ≤ s ≤ h₀`, with the same constants, for all numbers `m` of
time steps for which the clusters of the dual Potts model decay with the rate `κ` at `a'`. -/
theorem exists_cellDecay {a' : ℝ} (ha' : 0 ≤ a') (hb : 0 < b) (hJ : 0 < J) (hκ : 0 < κ) :
    ∃ h₀ C θ : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ 0 < θ ∧ ∀ m : ℕ, 0 < m → TorusDecay B m a' b κ →
      ∀ a, 0 < a → a ≤ a' → ∀ s ∈ Set.Icc 0 h₀, ∀ (n : Fin 3 → ℕ) (i : BoxPlaq n ⊕ BoxLink n),
        FactorClusters.openProb (groupFactor n B) (fixedProb n (Nat.card B) a b J s m) i -
          FactorClusters.openProb (groupFactor n B) (cellProb n (Nat.card B) a b J s m) i ≤
        C * weight n (Nat.card B) a b J s m i * Real.exp (-(θ * depth 2 m (cellCorner i))) := by
  classical
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  set q : ℝ := (Nat.card B : ℝ) with hqd
  have hq0 : 0 < q := by linarith
  obtain ⟨h₁, C₀, c₀, hh₁, hC₀, hc₀, hbad⟩ := exists_rareShells (B := B) hb hJ hκ
  set w := q ^ 2 * (6 * (a' + b + J + h₁)) with hw
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨θ₀, hθ₀, K, hK, s₀, key⟩ := factor_openProb_sub_le_exp_depth (C₁ := w) hC₀ hc₀ hw0
  set c := min (J / (q + J)) (κ / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set C := 162 + q * Real.exp (3 * κ) with hCd
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨θ, hθ, hθ', k, hk, h', hh', hh'h, hφ⟩ :=
    Z2.exists_scale hC0 hc0 hK hθ₀ hh₁ (max s₀ 4)
  have hks₀ : s₀ ≤ k := (le_max_left _ _).trans hk
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  set φ := C * (h' * k ^ 3 + k ^ 3 * Real.exp (-(c * k))) with hφd
  have hφ0 : 0 ≤ φ := by positivity
  refine ⟨h', Real.exp (θ * (k + 1)) + 2 * Real.exp (c₀ / 2 * k), θ, hh', by positivity, hθ,
    fun m hm hdec a ha haa s hs n i ↦ ?_⟩
  have hs1 : s ∈ Set.Icc 0 h₁ := ⟨hs.1, hs.2.trans hh'h⟩
  have hdec' : TorusDecay B m a b κ := hdec.mono hm ha haa hb
  have hP := cellProb_mem (n := n) hq ha hb hJ hs.1 hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hF : ∀ e, cellProb n q a b J s m e ≤ fixedProb n q a b J s m e := fun e ↦ by
    unfold fixedProb; split_ifs; exacts [(hP e).2.le, le_rfl]
  have hF1 : ∀ e, fixedProb n q a b J s m e ≤ 1 := fun e ↦ by
    unfold fixedProb; split_ifs; exacts [le_rfl, (hP e).2.le]
  have hFe : ∀ e, ¬IsBoundaryCell e → fixedProb n q a b J s m e = cellProb n q a b J s m e :=
    fun e he ↦ ite_eq_right he
  have hW : ∀ e, 0 ≤ weight n q a b J s m e := fun e ↦ by
    unfold weight
    split_ifs
    exacts [zero_le_one, mul_nonneg (by positivity)
      (mul_nonneg (hP e).1 (sub_nonneg.2 (hP e).2.le))]
  have hop : ∀ (p : BoxPlaq n ⊕ BoxLink n → ℝ), (∀ e, 0 ≤ p e) → (∀ e, p e ≤ 1) → ∀ e,
      0 ≤ FactorClusters.openProb (groupFactor n B) p e ∧
        FactorClusters.openProb (groupFactor n B) p e ≤ 1 := fun p h0 h1 e ↦
    ⟨(FactorClusters.mean_const (f := groupFactor n B) h0 h1 0).ge.trans
        (FactorClusters.mean_mono h0 h1 fun O ↦ by split_ifs <;> norm_num),
      (FactorClusters.mean_mono (G := fun _ ↦ 1) h0 h1 fun O ↦ by split_ifs <;> norm_num).trans
        (FactorClusters.mean_const h0 h1 1).le⟩
  refine key θ hθ hθ' k hks₀ φ hφ0 hφ n 2 m hm (groupFactor n B) (goodShellsDecouple n B)
    (cellProb n q a b J s m) (fixedProb n q a b J s m) (weight n q a b J s m)
    (fun e ↦ (hP e).1) hF1 hF hFe hW (fun e ↦ ?_) (fun β ↦ ?_) (fun e he η η' _ ↦ ?_)
    (fun x k' hk' hx η ↦ hbad n m k' hm (by omega) a ha hdec' s hs1 x hx η) i
  · -- the influence on one element is at most its weight
    unfold weight
    split_ifs with hbd
    · have h1 := (hop _ (fun e ↦ (hP e).1.trans (hF e)) hF1 e).2
      have h2 := (hop _ (fun e ↦ (hP e).1) (fun e ↦ (hP e).2.le) e).1
      linarith
    · have h0 := fun e ↦ (hP e).1.trans (hF e)
      have h1 := openProb_sub_le_ratio (f := groupFactor n B) (p := cellProb n q a b J s m)
        (p' := fixedProb n q a b J s m) (fun e ↦ (hP e).1) hF1 hF (hFe e hbd).symm
        (inv_pos.2 hq0) (inv_card_le_ratio e)
      rw [inv_inv] at h1
      have hu : ∀ (p : BoxPlaq n ⊕ BoxLink n → ℝ), (∀ e, 0 ≤ p e) → (∀ e, p e ≤ 1) →
          ∀ i, 0 ≤ Function.update p e 0 i ∧ Function.update p e 0 i ≤ 1 := fun p h h' i ↦ by
        rw [Function.update_apply]
        split_ifs
        exacts [⟨le_rfl, zero_le_one⟩, ⟨h i, h' i⟩]
      have h2 : FactorClusters.mean (groupFactor n B)
          (Function.update (fixedProb n q a b J s m) e 0) (ratio (groupFactor n B) e) ≤ 1 :=
        (FactorClusters.mean_mono (fun i ↦ (hu _ h0 hF1 i).1) (fun i ↦ (hu _ h0 hF1 i).2)
          (ratio_le_one e)).trans (FactorClusters.mean_const (fun i ↦ (hu _ h0 hF1 i).1)
            (fun i ↦ (hu _ h0 hF1 i).2) 1).le
      have hu' := hu _ (fun e ↦ (hP e).1) (fun e ↦ (hP e).2.le)
      have h3 : 0 ≤ FactorClusters.mean (groupFactor n B)
          (Function.update (cellProb n q a b J s m) e 0) (ratio (groupFactor n B) e) :=
        (FactorClusters.mean_const (f := groupFactor n B) (fun i ↦ (hu' i).1)
          (fun i ↦ (hu' i).2) 0).ge.trans (FactorClusters.mean_mono (fun i ↦ (hu' i).1)
            (fun i ↦ (hu' i).2) (ratio_nonneg e))
      refine h1.trans (mul_le_of_le_one_right (mul_nonneg (by positivity)
        (mul_nonneg (hP e).1 (sub_nonneg.2 (hP e).2.le))) (by linarith))
  · -- the sum of the weights in a block
    have h4 : ∀ i ∈ ({i | vertexBlock 2 m (cellCorner i) = β ∧ ¬IsBoundaryCell i} :
        Finset (BoxPlaq n ⊕ BoxLink n)), weight n q a b J s m i ≤
          q ^ 2 * ((a' + b + J + h₁) / m) := fun i hi ↦ by
      rw [weight, ite_eq_right (mem_filter.1 hi).2.2]
      refine mul_le_mul_of_nonneg_left ((cellProb_mul_le hq ha hb hJ hs.1 hm i).trans ?_)
        (by positivity)
      exact div_le_div_of_nonneg_right (by linarith [hs1.2]) hm0.le
    refine (sum_le_card_nsmul _ _ _ h4).trans ?_
    rw [nsmul_eq_mul]
    have h6 : (#{i : BoxPlaq n ⊕ BoxLink n |
        vertexBlock 2 m (cellCorner i) = β ∧ ¬IsBoundaryCell i} : ℝ) ≤ 6 * m := by
      exact_mod_cast Z2.card_blockCells_le hm β
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
    rw [hw]
    field_simp
  · -- the influence at one scale
    obtain ⟨h1, h2⟩ := mean_ratio_ball_le (B := B) ha hb hJ hs.1 hm hκ hdec' hk4 e he
    have hsub : innerCells n (ballLo 2 m (cellCorner e) k) (ballHi 2 m (cellCorner e) k) ⊆
        ballCells 2 m (cellCorner e) k := fun x hx ↦ by
      rcases x with p | l
      exacts [mem_cellsIn_inl.2 (mem_innerCells_inl.1 hx).1,
        mem_cellsIn_inr.2 (mem_innerCells_inr.1 hx).1]
    have h3 := openProb_outer_sub_le (f := groupFactor n B) (fun e ↦ (hP e).1)
      (fun e ↦ (hP e).2.le) hsub h1 (inv_pos.2 hq0) (inv_card_le_ratio e) h2 η η'
    rw [inv_inv] at h3
    have hnb := not_isBoundaryCell_of_isDeep he (hsub h1)
    refine h3.trans ?_
    rw [weight, ite_eq_right hnb]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
      (mul_nonneg (hP e).1 (sub_nonneg.2 (hP e).2.le)))
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h5 : (2 * (k : ℝ) + 1) ^ 3 ≤ 27 * k ^ 3 := by
      calc _ ≤ (3 * (k : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = _ := by ring
    have h6 : Real.exp (-(J / (q + J) * k)) ≤ Real.exp (-(c * k)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))
    have h7 : Real.exp (-(κ / 2 * k)) ≤ Real.exp (-(c * k)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)))
    have hk3 : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hkr
    set E := Real.exp (-(c * k)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    set Q := q * Real.exp (3 * κ) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have e1 : 6 * (2 * (k : ℝ) + 1) ^ 3 * s ≤ 162 * (h' * k ^ 3) := by
      calc _ ≤ 6 * (27 * (k : ℝ) ^ 3) * h' := mul_le_mul (by linarith) hs.2 hs.1 (by positivity)
        _ = _ := by ring
    have e2 : 4 * (2 * (k : ℝ) + 1) ^ 3 * Real.exp (-(J / (q + J) * k)) ≤ 162 * (k ^ 3 * E) := by
      calc _ ≤ 4 * (27 * (k : ℝ) ^ 3) * E :=
            mul_le_mul (by linarith) h6 (Real.exp_nonneg _) (by positivity)
        _ ≤ _ := by have : 0 ≤ (k : ℝ) ^ 3 * E := by positivity
                    linarith
    have e3 : Q * Real.exp (-(κ / 2 * k)) ≤ Q * (k ^ 3 * E) :=
      mul_le_mul_of_nonneg_left (h7.trans (le_mul_of_one_le_left hE0.le hk3)) hQ0
    have e4 : 0 ≤ Q * (h' * k ^ 3) := by positivity
    calc _ ≤ 162 * (h' * k ^ 3) + 162 * (k ^ 3 * E) + Q * (k ^ 3 * E) := by linarith
      _ ≤ φ := by rw [hφd, hCd]; linarith

end

end LGT.AbelianFields
