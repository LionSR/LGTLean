/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Group.Constructions
import LGTLean.Net.BoxClusterMoments
import LGTLean.Net.LinePercolation

/-!
# The cluster of one link in a box

The links of the box of `LGTLean/Net/CubicCells.lean` are open independently, with the probabilities
`LGT.CubicCells.linkProb`: a link in the direction `τ` of the time with `1 - tanh (J / m)`, a link
in space with `q ≤ 2 s / m`.

* `LGT.CubicCells.vertexPos` — the position of a vertex, with the unit `m` steps in time and one
  step in space.
* `LGT.CubicCells.sum_link_reach_le` — **a link `ℓ` in space is open and connected with a vertex at
  a distance of at least `D` with a probability of at most `6 q e^{κ (1 - D)}`**, if
  `24 e^κ s (1 + J - κ) ≤ J - κ`. This holds for every set of allowed links, uniformly in the box
  and in `m`. For small `s` the condition holds with a `κ > 0` that depends on `J` only.

`LGTLean/Net/BoxClusterMoments.lean` has exponential moments for the number of the blocks that are
met by the clusters of a set of blocks. Here the factor `q`, which is of the order of the time step,
is needed: the bound is summed over all links in space of a block.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Clusters

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ} {τ : Fin 3} {m : ℕ}

/-- The two vertices of a link. -/
def linkEnds (l : BoxLink n) : Finset (BoxVertex n) := {linkSrc l, linkDst l}

theorem mem_linkEnds {l : BoxLink n} {v : BoxVertex n} :
    v ∈ linkEnds l ↔ linkSrc l = v ∨ linkDst l = v := by
  rw [linkEnds, mem_insert, mem_singleton, eq_comm, @eq_comm _ v]

/-- At a vertex there are at most two links in each direction. -/
theorem card_links_at_le (v : BoxVertex n) (A : Finset (BoxLink n)) (K : Finset (Fin 3))
    (hA : ∀ l ∈ A, l.val.2 ∈ K) : (A.filter (v ∈ linkEnds ·)).card ≤ 2 * K.card := by
  have h1 : (A.filter (v ∈ linkEnds ·)).card ≤ (K ×ˢ (univ : Finset Bool)).card :=
    card_le_card_of_injOn (linkKey v)
      (fun l hl ↦ mem_coe.2 (mem_product.2 ⟨hA l (mem_filter.1 hl).1, mem_univ _⟩))
      fun l hl l' hl' h ↦ linkKey_injOn (mem_linkEnds.1 (mem_filter.1 hl).2)
        (mem_linkEnds.1 (mem_filter.1 hl').2) h
  rw [card_product, card_univ, Fintype.card_bool] at h1
  omega

variable (τ m) in
/-- The position of a vertex, in units of the sides of a block. -/
def vertexPos (x : BoxVertex n) (i : Fin 3) : ℝ := (x i : ℕ) / (blockSide τ m i : ℝ)

/-- The length of a link. -/
theorem dist_linkEnds_le {l : BoxLink n} {v v' : BoxVertex n} (hv : v ∈ linkEnds l)
    (hv' : v' ∈ linkEnds l) :
    dist (vertexPos τ m v) (vertexPos τ m v') ≤ 1 / (blockSide τ m l.val.2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 1 / (blockSide τ m l.val.2 : ℝ) := by positivity
  have h1 : dist (vertexPos τ m (linkSrc l)) (vertexPos τ m (linkDst l)) ≤
      1 / (blockSide τ m l.val.2 : ℝ) := by
    refine (dist_pi_le_iff h0).2 fun i ↦ ?_
    by_cases hi : i = l.val.2
    · subst hi
      have h2 : ((linkDst l l.val.2 : ℕ) : ℝ) = (linkSrc l l.val.2 : ℕ) + 1 := by
        simp [linkDst, linkSrc, boxShift]
      rw [vertexPos, vertexPos, h2, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
      refine div_le_div_of_nonneg_right (le_of_eq ?_) (Nat.cast_nonneg _)
      rw [sub_add_cancel_left, abs_neg, abs_one]
    · have h2 : linkDst l i = linkSrc l i := by
        simp [linkDst, linkSrc, boxShift, Function.update_of_ne hi]
      rw [vertexPos, vertexPos, h2, dist_self]
      exact h0
  rcases mem_linkEnds.1 hv with rfl | rfl <;> rcases mem_linkEnds.1 hv' with rfl | rfl
  · rw [dist_self]; exact h0
  · exact h1
  · rw [dist_comm]; exact h1
  · rw [dist_self]; exact h0

theorem linkProb_nonneg' {δ q : ℝ} (hδ : δ ≤ 1) (hq : 0 ≤ q) (l : BoxLink n) :
    0 ≤ linkProb τ δ q l := by
  unfold linkProb
  split_ifs
  exacts [sub_nonneg.2 hδ, hq]

theorem linkProb_lt_one {δ q : ℝ} (hδ : 0 < δ) (hq : q < 1) (l : BoxLink n) :
    linkProb τ δ q l < 1 := by
  unfold linkProb
  split_ifs
  · linarith
  · exact hq

/-- The weight of independent links in the box, normalized by the one of the empty set. -/
def linkOdds (τ : Fin 3) (δ q : ℝ) (l : BoxLink n) : ℝ :=
  linkProb τ δ q l / (1 - linkProb τ δ q l)

variable (τ m) in
/-- An exponential function of the distance from `u`. -/
def distWeight (u : BoxVertex n) (κ R : ℝ) (v : BoxVertex n) : ℝ :=
  Real.exp (κ * (dist (vertexPos τ m u) (vertexPos τ m v) - R))

theorem distWeight_le {κ : ℝ} (hκ : 0 ≤ κ) (u : BoxVertex n) (R : ℝ) {l : BoxLink n}
    {v v' : BoxVertex n} (hv : v ∈ linkEnds l) (hv' : v' ∈ linkEnds l) :
    distWeight τ m u κ R v' ≤
      Real.exp (κ * (1 / (blockSide τ m l.val.2 : ℝ))) * distWeight τ m u κ R v := by
  rw [distWeight, distWeight, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := dist_triangle (vertexPos τ m u) (vertexPos τ m v) (vertexPos τ m v')
  have h2 := dist_linkEnds_le (τ := τ) (m := m) hv hv'
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hκ
  linarith

/-- The links in time. -/
def timeLinks (τ : Fin 3) : Finset (BoxLink n) := univ.filter fun l ↦ l.val.2 = τ

theorem mem_timeLinks {l : BoxLink n} : l ∈ timeLinks τ ↔ l.val.2 = τ := by simp [timeLinks]

theorem card_timeLinks_le (v : BoxVertex n) :
    ((timeLinks τ).filter (v ∈ linkEnds ·)).card ≤ 2 :=
  (card_links_at_le v _ {τ} fun _ hl ↦ mem_singleton.2 (mem_timeLinks.1 hl)).trans (by simp)

theorem card_spaceLinks_at_le (v : BoxVertex n) :
    ((timeLinks τ)ᶜ.filter (v ∈ linkEnds ·)).card ≤ 4 :=
  (card_links_at_le v _ (univ.erase τ) fun _ hl ↦ mem_erase.2
    ⟨fun h ↦ mem_compl.1 hl (mem_timeLinks.2 h), mem_univ _⟩).trans (by simp [card_erase_of_mem])

open scoped Classical in
/-- The bound with general probabilities. -/
private theorem sum_link_reach_aux {δ q ps κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hq : 0 ≤ q)
    (hq1 : q < 1) (hqs : q ≤ ps) (hκ : 0 ≤ κ)
    (hsmall : Real.exp (κ * (1 / m)) * (1 - δ) + 12 * (Real.exp κ * ps) ≤ 1)
    (D : Finset (BoxLink n)) (ℓ : BoxLink n) (R : ℝ) :
    ∑ O ∈ D.powerset with ℓ ∈ O ∧
        ∃ z ∈ {z | R ≤ dist (vertexPos τ m (linkSrc ℓ)) (vertexPos τ m z)},
        Reach linkEnds O (linkEnds ℓ) z, oddsWeight (linkOdds τ δ q) O ≤
      linkProb τ δ q ℓ * (∑ v ∈ linkEnds ℓ, 3 * distWeight τ m (linkSrc ℓ) κ R v) *
        ∑ O ∈ D.powerset, oddsWeight (linkOdds τ δ q) O := by
  have hp0 := linkProb_nonneg' (n := n) (τ := τ) hδ1 hq
  have hp1 := linkProb_lt_one (n := n) (τ := τ) hδ hq1
  have hw := oddsWeight_nonneg (a := linkOdds (n := n) τ δ q) fun l ↦
    div_nonneg (hp0 l) (by linarith [hp1 l])
  have hF := sum_subset_oddsWeight_le hp0 hp1 D
  have hT : ∀ l ∈ timeLinks (n := n) τ, linkProb τ δ q l ≤ 1 - δ := fun l hl ↦ by
    rw [linkProb, ite_eq_left (mem_timeLinks.1 hl)]
  have hTc : ∀ l ∉ timeLinks (n := n) τ, linkProb τ δ q l ≤ ps := fun l hl ↦ by
    rw [linkProb, ite_eq_right fun h ↦ hl (mem_timeLinks.2 h)]
    exact hqs
  have hft : ∀ l ∈ timeLinks (n := n) τ, ∀ v ∈ linkEnds l, ∀ v' ∈ linkEnds l,
      distWeight τ m (linkSrc ℓ) κ R v' ≤
        Real.exp (κ * (1 / m)) * distWeight τ m (linkSrc ℓ) κ R v := fun l hl v hv v' hv' ↦ by
    have h1 := distWeight_le (τ := τ) (m := m) hκ (linkSrc ℓ) R hv hv'
    rwa [blockSide, ite_eq_left (mem_timeLinks.1 hl)] at h1
  have hfs : ∀ l ∉ timeLinks (n := n) τ, ∀ v ∈ linkEnds l, ∀ v' ∈ linkEnds l,
      distWeight τ m (linkSrc ℓ) κ R v' ≤
        Real.exp κ * distWeight τ m (linkSrc ℓ) κ R v := fun l hl v hv v' hv' ↦ by
    have h1 := distWeight_le (τ := τ) (m := m) hκ (linkSrc ℓ) R hv hv'
    rwa [blockSide, ite_eq_right fun h ↦ hl (mem_timeLinks.2 h), Nat.cast_one, div_one,
      mul_one] at h1
  have key := sum_element_le_of_degree (S := linkEnds) (f := distWeight τ m (linkSrc ℓ) κ R)
    hw hp0 hF (fun e ↦ card_le_two) card_timeLinks_le
    card_spaceLinks_at_le hT hTc (by linarith) (hq.trans hqs) (Real.exp_pos _).le
    (Real.exp_pos _).le hsmall (fun v ↦ (Real.exp_pos _).le)
    (Z := {z | R ≤ dist (vertexPos τ m (linkSrc ℓ)) (vertexPos τ m z)})
    (fun v hv ↦ Real.one_le_exp (mul_nonneg hκ (sub_nonneg.2 hv))) hft hfs ℓ
  convert key

/-- The two ends of a link in space. -/
theorem sum_distWeight_le {κ : ℝ} (hκ : 0 ≤ κ) {ℓ : BoxLink n} (hℓ : ℓ.val.2 ≠ τ) (R : ℝ) :
    ∑ v ∈ linkEnds ℓ, 3 * distWeight τ m (linkSrc ℓ) κ R v ≤ 6 * Real.exp (κ * (1 - R)) := by
  have hend : ∀ v ∈ linkEnds ℓ, 3 * distWeight τ m (linkSrc ℓ) κ R v ≤
      3 * Real.exp (κ * (1 - R)) := fun v hv ↦ by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hκ))
      (by norm_num)
    have h1 := dist_linkEnds_le (τ := τ) (m := m) (mem_linkEnds.2 (.inl rfl)) hv
    rw [blockSide, ite_eq_right hℓ, Nat.cast_one, div_one] at h1
    linarith
  refine (sum_le_card_nsmul _ _ _ hend).trans ?_
  rw [nsmul_eq_mul]
  have h2 : ((linkEnds ℓ).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  have h3 := mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ 3 * Real.exp (κ * (1 - R)))
  linarith

open scoped Classical in
/-- **The cluster of a link in space.** See the module docstring. -/
theorem sum_link_reach_le (hm : 0 < m) {J s κ q : ℝ} (hJ : 0 < J) (hs : 0 ≤ s) (hκ : 0 ≤ κ)
    (hκJ : κ ≤ J) (hq : 0 ≤ q) (hq1 : q < 1) (hqs : q ≤ 2 * (1 / m * s))
    (hsmall : 24 * (Real.exp κ * s) * (1 + (J - κ)) ≤ J - κ) (D : Finset (BoxLink n))
    {ℓ : BoxLink n} (hℓ : ℓ.val.2 ≠ τ) (R : ℝ) :
    ∑ O ∈ D.powerset with ℓ ∈ O ∧
        ∃ z ∈ {z | R ≤ dist (vertexPos τ m (linkSrc ℓ)) (vertexPos τ m z)},
        Reach linkEnds O (linkEnds ℓ) z, oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) q) O ≤
      6 * q * Real.exp (κ * (1 - R)) *
        ∑ O ∈ D.powerset, oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) q) O := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm1 : (1 : ℝ) / m ≤ 1 := (div_le_one hm0).2 (by exact_mod_cast hm)
  have hδ : 0 < Real.tanh (1 / m * J) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have hδ1 : Real.tanh (1 / m * J) ≤ 1 := (Real.tanh_lt_one _).le
  have hp0 := linkProb_nonneg' (n := n) (τ := τ) hδ1 hq
  have hp1 := linkProb_lt_one (n := n) (τ := τ) hδ hq1
  refine (sum_link_reach_aux hδ hδ1 hq hq1 hqs hκ (time_factor_le (by positivity) hm1 hκJ
    (Real.exp_pos _).le hs hsmall) D ℓ R).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun O _ ↦ oddsWeight_nonneg
        (fun l ↦ div_nonneg (hp0 l) (by linarith [hp1 l])) O))
  rw [linkProb, ite_eq_right hℓ]
  exact (mul_le_mul_of_nonneg_left (sum_distWeight_le hκ hℓ R) hq).trans (le_of_eq (by ring))

end LGT.CubicCells

end
