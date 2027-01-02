/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.SignTest

/-!
# Exponential decay of the average sign from one negative weight

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links. The Wilson partition function is a sum `Z = ∑_n c_n W(n)` with
`c_n = ∏_q t^{n_q} / n_q!`, `t = β/(2N)`. The *average sign* is the quotient of `Z` and the sum of
the absolute values of the terms. The terms may be split further by finite labels at every
occupation.

The file proves: if one occupation `m` with at most `K` occupied links has the weight `-a < 0`,
coefficient included, then for every period `L` the average sign is at most `exp(-γ L^d)`, with

`γ = log(1 + 2 a e^{-2tN · 4dK}) / K²` (`signRate`), which does not depend on `L`.

*Idea of the proof.* A set of at most `K` links has at least `L^d / K²` pairwise disjoint
translates, since a maximal family of disjoint translates covers the torus by translates of a set
of differences with at most `K²` elements. Insert the translates of `m` independently and apply
the estimate `sign_test_of_disjoint` of `LGTLean/Models/DualWeights/SignTest.lean`. No
divisibility condition on `L` is needed.

## Main definitions

* `LGT.DualWeights.moveOccupation`, `LGT.DualWeights.signRate`

## Main results

* `LGT.DualWeights.exists_packing`, `LGT.DualWeights.sign_test_translates`
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ}

/-- The translation of the links by `x`. -/
def moveLink (x : TorusSite d L) : Equiv.Perm (Link d L) :=
  (Equiv.addLeft x).prodCongr (Equiv.refl _)

/-- The translation of the oriented plaquettes by `x`. -/
def moveFace (x : TorusSite d L) : Equiv.Perm (Oriented d L) :=
  ((Equiv.addLeft x).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

/-- The translate by `x` of a set of links. -/
def moveSet (x : TorusSite d L) (E : Finset (Link d L)) := E.map (moveLink x).toEmbedding

/-- The translate by `x` of an occupation: its value at `q + x` is `m q`. -/
def moveOccupation (x : TorusSite d L) (m : Occupations d L) : Occupations d L :=
  m ∘ (moveFace x).symm

theorem moveOccupation_apply (x : TorusSite d L) (m : Occupations d L) (q : Oriented d L) :
    moveOccupation x m (moveFace x q) = m q := by simp [moveOccupation]

theorem side_moveFace (x : TorusSite d L) (q : Oriented d L) (k : Fin 4) :
    side (moveFace x q).1 k = moveLink x (side q.1 k) := by
  fin_cases k <;> simp [side, moveFace, moveLink, add_assoc]

theorem mem_moveSet (x : TorusSite d L) (E : Finset (Link d L)) (e : Link d L) :
    moveLink x e ∈ moveSet x E ↔ e ∈ E := by simp [moveSet]

variable [NeZero L]

/-- The occupied links of a translate of `m` are the translates of those of `m`. -/
theorem occupiedLinks_move (x : TorusSite d L) (m : Occupations d L) :
    occupiedLinks (moveOccupation x m) = moveSet x (occupiedLinks m) := by
  ext e
  obtain ⟨e, rfl⟩ := (moveLink x).surjective e
  rw [mem_moveSet, mem_occupiedLinks, mem_occupiedLinks, ← (moveFace x).exists_congr_right]
  simp only [side_moveFace, moveOccupation_apply, Equiv.apply_eq_iff_eq]

theorem forward_move (x : TorusSite d L) (m : Occupations d L) (e : Link d L) :
    Fintype.card (Forward (facesOf (moveOccupation x m)) (moveLink x e)) =
      Fintype.card (Forward (facesOf m) e) := by
  rw [card_forward_eq_sum, card_forward_eq_sum, ← Equiv.sum_comp (moveFace x)]
  have hb (q : Oriented d L) : (moveFace x q).2 = q.2 := rfl
  simp only [moveOccupation_apply, hb, side_moveFace, Equiv.apply_eq_iff_eq]

/-- The activity of an occupation is invariant under translations. -/
theorem activity_move (N : ℕ) (t : ℝ) (x : TorusSite d L) (m : Occupations d L)
    (R : Finset (Link d L)) :
    activity N t (moveSet x R) (moveOccupation x m) = activity N t R m := by
  have hc : taylor t (moveOccupation x m) = taylor t m := by
    rw [taylor, ← Equiv.prod_comp (moveFace x)]
    simp only [moveOccupation_apply, taylor]
  rw [activity, activity, hc]
  refine congrArg ((taylor t m : ℂ) * ·) ?_
  let φ := (moveLink x).sumCongr (moveLink x)
  let F := selectedProduct (N := N) (moveSet x R) (moveOccupation x m)
  have hp := measurePreserving_piCongrLeft (α := fun _ ↦ SU N) (fun _ ↦ haar N) φ
  refine (hp.integral_comp' F).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  have hu (e) : (Equiv.piCongrLeft (fun _ ↦ SU N) φ W) (.inl (moveLink x e)) =
      W (.inl e) := Equiv.piCongrLeft_apply_apply (fun _ ↦ SU N) φ W (.inl e)
  have hv (e) : (Equiv.piCongrLeft (fun _ ↦ SU N) φ W) (.inr (moveLink x e)) =
      W (.inr e) := Equiv.piCongrLeft_apply_apply (fun _ ↦ SU N) φ W (.inr e)
  simp only [MeasurableEquiv.coe_piCongrLeft, F, selectedProduct]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [kernelProduct, moveSet, prod_map, Equiv.coe_toEmbedding, forward_move, hu, hv]
  rw [traceProduct, ← Equiv.prod_comp (moveFace x)]
  refine prod_congr rfl fun q _ ↦ ?_
  have hb : (moveFace x q).2 = q.2 := rfl
  simp only [moveOccupation_apply, splitTrace_eq, hb, side_moveFace, forwardField,
    mem_moveSet, hu, hv]

/-- **Disjoint translates.** A set `E` of at most `K` links, `K > 0`, has pairwise disjoint
translates by the elements of a set `s` of sites with `|s| K² ≥ L^d`. -/
theorem exists_packing (E : Finset (Link d L)) {K : ℕ} (hK : 0 < K) (hE : #E ≤ K) :
    ∃ s : Finset (TorusSite d L), (s : Set (TorusSite d L)).PairwiseDisjoint (fun x ↦ moveSet x E) ∧
      L ^ d ≤ #s * K ^ 2 := by
  classical
  have hu : #(univ : Finset (TorusSite d L)) = L ^ d := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  by_cases he : E.Nonempty
  · let packs := (univ : Finset (TorusSite d L)).powerset.filter fun s : Finset (TorusSite d L) ↦
      (s : Set (TorusSite d L)).PairwiseDisjoint (fun x ↦ moveSet x E)
    have hp (s : Finset (TorusSite d L)) : s ∈ packs ↔
        (s : Set (TorusSite d L)).PairwiseDisjoint (fun x ↦ moveSet x E) := by simp [packs]
    obtain ⟨s, hs, hmax⟩ := exists_max_image packs card
      ⟨∅, (hp _).mpr (by simp)⟩
    have hd := (hp _).mp hs
    let D (y : TorusSite d L) := (E ×ˢ E).image fun a ↦ y + a.1.1 - a.2.1
    have hcov : (univ : Finset (TorusSite d L)) ⊆ s.biUnion D := by
      intro x _
      by_contra h
      have hxs : x ∉ s := by
        intro hx
        obtain ⟨e, he⟩ := he
        exact h (mem_biUnion.mpr ⟨x, hx, mem_image.mpr
          ⟨(e, e), mem_product.mpr ⟨he, he⟩, add_sub_cancel_right _ _⟩⟩)
      have hnew : insert x s ∈ packs := by
        rw [hp, coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hd, fun y hy _ ↦ disjoint_left.mpr ?_⟩
        intro e hx hy'
        obtain ⟨f, hf, rfl⟩ := mem_map.mp hx
        obtain ⟨g, hg, hgf⟩ := mem_map.mp hy'
        have heq : y + g.1 = x + f.1 := congrArg Prod.fst hgf
        exact h (mem_biUnion.mpr ⟨y, hy, mem_image.mpr
          ⟨(g, f), mem_product.mpr ⟨hg, hf⟩, (sub_eq_iff_eq_add.mpr heq)⟩⟩)
      have hle := hmax _ hnew
      rw [card_insert_of_notMem hxs] at hle
      omega
    refine ⟨s, hd, hu.symm.le.trans ((card_le_card hcov).trans
      (card_biUnion_le_card_mul _ _ _ fun y _ ↦ ?_))⟩
    exact card_image_le.trans (by rw [card_product, sq]; exact Nat.mul_le_mul hE hE)
  · rw [not_nonempty_iff_eq_empty.mp he]
    refine ⟨univ, fun _ _ _ _ _ ↦ by simp [moveSet], ?_⟩
    rw [hu]
    exact Nat.le_mul_of_pos_right _ (by positivity)

/-- The rate `γ = log(1 + 2 a δ) / K²` of the decay of the average sign per site, for a negative
weight `-a` on at most `K` links, with `δ = e^{-2tN · 4dK}` (`deletionFactor`). -/
def signRate (N d K : ℕ) (t a : ℝ) : ℝ :=
  Real.log (1 + 2 * a * deletionFactor N d K t) / (K : ℝ) ^ 2

/-- The rate is positive for `K > 0` and `a > 0`. -/
theorem signRate_pos {K : ℕ} (hK : 0 < K) {t a : ℝ} (ha : 0 < a) :
    0 < signRate N d K t a := by
  unfold signRate deletionFactor
  apply div_pos (Real.log_pos _) (by positivity)
  exact lt_add_of_pos_right _ (by positivity)

open Classical in
/-- **From one negative weight to exponential decay.** Let `m` be an occupation with at most `K`
occupied links whose activity, with a set `R` of selected links, is `-a < 0`, and let the factor
of the series `A` satisfy `a(m' + n) = a(n)` for all translates `m'` of `m`. Let the weights
`w n r`, with labels `r`, be such that for every set `T` of translations and every `n` that agrees
with the translates of `m` near them, the sum of `w n r` over the labels with the properties
`P i`, `i ∈ T`, is `splitWeight` for the translates of `R`. If the terms are summable, then the
sum of their absolute values is positive, and `Z` divided by it is at most `exp(-γ L^d)`, with
`γ = signRate N d K t a`. -/
theorem sign_test_translates {B : Occupations d L → Type*} [∀ n, Fintype (B n)]
    {t a : ℝ} {K : ℕ} (A : WilsonSeries N d L t) (ht : 0 ≤ t) (ha : 0 < a) (hK : 0 < K)
    (m : Occupations d L) (R : Finset (Link d L))
    (hR : R ⊆ occupiedLinks m) (hk : #(occupiedLinks m) ≤ K)
    (hm : activity N t R m = -(a : ℂ))
    (hA : ∀ i n, A.factor (moveOccupation i m + n) = A.factor n)
    (w : ∀ n, B n → ℂ) (P : TorusSite d L → ∀ n, B n → Prop)
    (hs : Summable fun n ↦ ∑ r, ‖(taylor t n : ℂ) * (A.factor n * w n r)‖)
    (hw : ∀ T : Finset (TorusSite d L), ∀ n,
      (∀ i ∈ T, Prescribed (incident (occupiedLinks (moveOccupation i m))) (moveOccupation i m) n) →
      (∑ r, if ∀ i ∈ T, P i n r then w n r else 0) =
        splitWeight N (T.biUnion fun i ↦ moveSet i R) n) :
    0 < (∑' n, ∑ r, ‖(taylor t n : ℂ) * (A.factor n * w n r)‖) ∧
      A.Z ∅ / (∑' n, ∑ r, ‖(taylor t n : ℂ) * (A.factor n * w n r)‖) ≤
        Real.exp (-(signRate N d K t a * (L : ℝ) ^ d)) := by
  obtain ⟨s, hd, hcard⟩ := exists_packing _ hK hk
  have h := sign_test_of_disjoint s A ht ha.le (fun i ↦ moveOccupation i m)
    (fun i ↦ moveSet i R) (K := K)
    (fun i ↦ by rw [occupiedLinks_move]; exact map_subset_map.mpr hR)
    (fun i ↦ by rw [occupiedLinks_move, moveSet, card_map]; exact hk)
    (by simpa only [occupiedLinks_move] using hd)
    (fun i ↦ (activity_move N t i m R).trans hm) hA w P hs (fun T _ n hn ↦ by
      rw [← hw T n hn]
      exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl)
  let D := 1 + 2 * a * deletionFactor N d K t
  have hD : 1 < D := by unfold D deletionFactor; exact lt_add_of_pos_right _ (by positivity)
  have hp := (mul_pos (pow_pos (zero_lt_one.trans hD) #s) (A.pos _)).trans_le h
  have hl : signRate N d K t a * (L : ℝ) ^ d ≤ (#s : ℝ) * Real.log D := by
    rw [signRate, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 2)]
    calc _ ≤ Real.log D * ((#s : ℝ) * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Real.log_pos hD).le
      _ = _ := by ring
  refine ⟨hp, le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hl))⟩
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans hD), ← one_div,
    div_le_div_iff₀ hp (by positivity : 0 < D ^ #s), one_mul, mul_comm]
  exact h

end LGT.DualWeights
