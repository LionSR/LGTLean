/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Forests
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Optimal splitting after a cost per occupied link

The exterior Casimir in the normalization of arXiv:hep-lat/0107007v2,
Appendix A.3, (56)–(59), is `C(q) = (N+1) q (N-q) / (2 N)`. For the
spectral enclosure, each occupied link is charged `w C(q) - r`. Splitting
the flux now earns more than one deduction of `r`. How much can it save?

The exact minimum over arbitrary lists of labels summing to `q` is the
smaller of the unsplit price and the price of `min(q,N-q)` fundamental
strings of the same orientation. The proof is discrete. These two prices
bound the optimum from above by construction. Their minimum is concave
away from zero, including the neighbors of zero where the original
discounted Casimir can fail concavity. Hence redistributing charge between
any two occupied links cannot improve on merging them at the new price.
This is an optimization of a spectral bound, not an exact magnetic spectrum.
-/

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {w r : ℝ} {q : ZMod N}

/-- Least cost over splittings of a residue when every occupied link
receives a deduction `r`. The neutral label costs zero. -/
def effectiveFluxCost (w r : ℝ) (q : ZMod N) : ℝ :=
  if q = 0 then 0 else
    min (w * fluxCost q - r) (q.valMinAbs.natAbs * (w * fundamentalCasimir (Fin N) - r))

omit [NeZero N] in
theorem effectiveFluxCost_zero (w r : ℝ) : effectiveFluxCost w r (0 : ZMod N) = 0 :=
  ite_eq_left rfl

theorem effectiveFluxCost_neg (w r : ℝ) (q : ZMod N) :
    effectiveFluxCost w r (-q) = effectiveFluxCost w r q := by
  simp only [effectiveFluxCost, neg_eq_zero, fluxCost_neg, ZMod.natAbs_valMinAbs_neg]

private theorem val_one_of_ne_zero (hq : q ≠ 0) : (1 : ZMod N).val = 1 := by
  have := mt (ZMod.val_eq_zero q).mp hq
  have := q.val_lt
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

theorem effectiveFluxCost_one (hN : 2 ≤ N) (w r : ℝ) :
    effectiveFluxCost w r (1 : ZMod N) = w * fundamentalCasimir (Fin N) - r := by
  have h₁ : (1 : ZMod N).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
  have h : (1 : ZMod N) ≠ 0 := fun h ↦ by simp [h] at h₁
  rw [effectiveFluxCost, ite_eq_right h, fluxCost, ZMod.valMinAbs_natAbs_eq_min, h₁,
    exteriorCasimir_one, min_eq_left (show 1 ≤ N - 1 by omega), Nat.cast_one, one_mul, min_self]

omit [NeZero N] in
theorem effectiveFluxCost_le_units (w r : ℝ) (q : ZMod N) :
    effectiveFluxCost w r q ≤ q.valMinAbs.natAbs * (w * fundamentalCasimir (Fin N) - r) := by
  by_cases h : q = 0
  · simp [h, effectiveFluxCost_zero]
  exact (ite_eq_right h).le.trans (min_le_right _ _)

theorem effectiveFluxCost_le (w r : ℝ) (q : ZMod N) :
    effectiveFluxCost w r q ≤ w * fluxCost q - if q = 0 then 0 else r := by
  by_cases h : q = 0
  · simp [h, effectiveFluxCost_zero, fluxCost_zero]
  rw [effectiveFluxCost, ite_eq_right h, ite_eq_right h]
  exact min_le_left _ _

private theorem valMinAbs_concavity (hq : q ≠ 0) :
    (q + 1).valMinAbs.natAbs + (q - 1).valMinAbs.natAbs ≤ 2 * q.valMinAbs.natAbs := by
  have h₀ := mt (ZMod.val_eq_zero q).mp hq
  have hn := q.val_lt
  have h₁ := val_one_of_ne_zero hq
  have hsub : (q - 1).val = q.val - 1 := by rw [ZMod.val_sub (by omega), h₁]
  simp only [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_add, h₁, hsub]
  rcases lt_or_eq_of_le (show q.val + 1 ≤ N by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [h, Nat.mod_self]
    omega

/-- The lower envelope remains concave at the first and last residues.
This holds up to the entire one-link energy. -/
theorem effectiveFluxCost_concavity (hw : 0 ≤ w) (hr : r ≤ w * fundamentalCasimir (Fin N))
    (hq : q ≠ 0) :
    effectiveFluxCost w r (q + 1) + effectiveFluxCost w r (q - 1) ≤
      2 * effectiveFluxCost w r q := by
  have hN : 2 ≤ N := by
    have := mt (ZMod.val_eq_zero q).mp hq
    have := q.val_lt
    omega
  have hu : effectiveFluxCost w r (q + 1) + effectiveFluxCost w r (q - 1) ≤
      2 * (q.valMinAbs.natAbs * (w * fundamentalCasimir (Fin N) - r)) := by
    refine (add_le_add (effectiveFluxCost_le_units w r _)
      (effectiveFluxCost_le_units w r _)).trans ?_
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast valMinAbs_concavity hq) (sub_nonneg.mpr hr)
  have h₁ : (1 : ZMod N).valMinAbs.natAbs = 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min, val_one_of_ne_zero hq]
    omega
  by_cases hp : q + 1 = 0
  · rw [eq_neg_of_add_eq_zero_left hp, effectiveFluxCost_neg, effectiveFluxCost_one hN]
    rwa [eq_neg_of_add_eq_zero_left hp, ZMod.natAbs_valMinAbs_neg, h₁, Nat.cast_one, one_mul] at hu
  by_cases hm : q - 1 = 0
  · rw [sub_eq_zero.mp hm, effectiveFluxCost_one hN]
    rwa [sub_eq_zero.mp hm, h₁, Nat.cast_one, one_mul] at hu
  conv_rhs =>
    rw [effectiveFluxCost, ite_eq_right hq, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min ?_ hu
  have h := add_le_add (effectiveFluxCost_le w r (q + 1)) (effectiveFluxCost_le w r (q - 1))
  rw [ite_eq_right hp, ite_eq_right hm] at h
  refine h.trans ?_
  have hdiff := fluxCost_second_difference q hq
  have hcurv : 0 ≤ w * (((N : ℝ) + 1) / N) := by positivity
  linarith only [congrArg (w * ·) hdiff, hcurv]

/-- On a cycle, concavity off the origin and vanishing at the origin imply
subadditivity. Among the cheapest splittings of `x+y` take the one with smallest
first residue. If both parts are nonzero, shifting one unit in either direction
is just as cheap, contradicting minimality of that residue. -/
private theorem add_le_of_concave {f : ZMod N → ℝ} (h₀ : f 0 = 0)
    (hc : ∀ q, q ≠ 0 → f (q + 1) + f (q - 1) ≤ 2 * f q) (x y : ZMod N) :
    f (x + y) ≤ f x + f y := by
  let z := x + y
  let F (u : ZMod N) := f u + f (z - u)
  obtain ⟨u, _, hu⟩ := Set.exists_min_image Set.univ F (Set.toFinite _) Set.univ_nonempty
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image {p | F p = F u} ZMod.val
    (Set.toFinite _) ⟨u, rfl⟩
  change F p = F u at hp
  have h (t : ZMod N) : F p ≤ F t := hp.le.trans (hu t (Set.mem_univ _))
  have hall : F p ≤ f x + f y := by simpa only [F, z, add_sub_cancel_left] using h x
  by_cases h₁ : p = 0
  · simpa [F, z, h₁, h₀] using hall
  by_cases h₂ : z - p = 0
  · unfold F at hall
    rw [h₂, h₀, add_zero, ← sub_eq_zero.mp h₂] at hall
    exact hall
  have hs : F (p + 1) + F (p - 1) ≤ 2 * F p := by
    unfold F
    rw [show z - (p + 1) = z - p - 1 by abel, show z - (p - 1) = z - p + 1 by abel]
    linarith only [hc p h₁, hc _ h₂]
  have he : F (p - 1) = F u := (le_antisymm (by linarith only [hs, h (p + 1)])
    (h (p - 1))).trans hp
  have hle := hmin (p - 1) he
  have hp₀ := mt (ZMod.val_eq_zero p).mp h₁
  have h1 := val_one_of_ne_zero h₁
  rw [ZMod.val_sub (by omega), h1] at hle
  omega

theorem effectiveFluxCost_add_le (hw : 0 ≤ w) (hr : r ≤ w * fundamentalCasimir (Fin N))
    (x y : ZMod N) :
    effectiveFluxCost w r (x + y) ≤ effectiveFluxCost w r x + effectiveFluxCost w r y :=
  add_le_of_concave (effectiveFluxCost_zero _ _) (fun _ ↦ effectiveFluxCost_concavity hw hr) x y

theorem effectiveFluxCost_nonneg (hw : 0 ≤ w) (hr : r ≤ w * fundamentalCasimir (Fin N))
    (q : ZMod N) : 0 ≤ effectiveFluxCost w r q := by
  have h := effectiveFluxCost_add_le hw hr q (-q)
  rw [add_neg_cancel, effectiveFluxCost_zero, effectiveFluxCost_neg] at h
  linarith only [h]

/-- No partition of the total charge has a smaller total discounted electric price. -/
theorem effectiveFluxCost_sum_le {I : Type*} (hw : 0 ≤ w)
    (hr : r ≤ w * fundamentalCasimir (Fin N)) (s : Finset I) (x : I → ZMod N) :
    effectiveFluxCost w r (∑ i ∈ s, x i) ≤
      ∑ i ∈ s, (w * fluxCost (x i) - if x i = 0 then 0 else r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [effectiveFluxCost_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (effectiveFluxCost_add_le hw hr _ _).trans
      (add_le_add (effectiveFluxCost_le _ _ _) ih)

/-- **Exact optimization over all splittings.** An unsplit charge or a collection
of fundamental charges of common sign attains the bound, even though all numbers,
signs and sizes of summands are allowed. The summands are central residues. -/
theorem isLeast_effectiveFluxCost (hw : 0 ≤ w) (hr : r ≤ w * fundamentalCasimir (Fin N))
    (q : ZMod N) :
    IsLeast {t : ℝ | ∃ (n : ℕ) (x : Fin n → ZMod N), (∑ i, x i) = q ∧
      (∑ i, (w * fluxCost (x i) - if x i = 0 then 0 else r)) = t}
      (effectiveFluxCost w r q) := by
  refine ⟨?_, ?_⟩
  · by_cases hq : q = 0
    · exact ⟨0, Fin.elim0, by simp [hq], by simp [hq, effectiveFluxCost_zero]⟩
    rw [effectiveFluxCost, ite_eq_right hq]
    rcases min_choice (w * fluxCost q - r)
        (q.valMinAbs.natAbs * (w * fundamentalCasimir (Fin N) - r)) with h | h
    · rw [h]
      exact ⟨1, fun _ ↦ q, by simp, by simp [hq]⟩
    rw [h]
    have h₁ := val_one_of_ne_zero hq
    have hone : (1 : ZMod N) ≠ 0 := fun h ↦ by simp [h] at h₁
    have hcost : fluxCost (1 : ZMod N) = fundamentalCasimir (Fin N) := by
      rw [fluxCost, h₁, exteriorCasimir_one]
    have hn := ZMod.natCast_natAbs_valMinAbs q
    split at hn
    · exact ⟨q.valMinAbs.natAbs, fun _ ↦ 1, by simp [hn],
        by simp [hone, hcost, nsmul_eq_mul, mul_sub]⟩
    · exact ⟨q.valMinAbs.natAbs, fun _ ↦ -1, by simp [hn],
        by simp [hone, fluxCost_neg, hcost, nsmul_eq_mul, mul_sub]⟩
  · rintro _ ⟨n, x, rfl, rfl⟩
    exact effectiveFluxCost_sum_le hw hr _ _

/-- Particle and antiparticle have the same Casimir. -/
theorem fluxCost_eq_minAbs (q : ZMod N) :
    fluxCost q = exteriorCasimir N q.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  rcases min_choice q.val (N - q.val) with hm | hm
  · rw [hm]; rfl
  · rw [hm, exteriorCasimir_reflect q.val_lt.le]; rfl

/-- Factorization of the difference between the two competitors. For
`m = min(q, N-q) > 1`, the change of minimizer occurs at `2r = w m (N+1)/N`. -/
theorem units_sub_fluxCost (w r : ℝ) (q : ZMod N) :
    q.valMinAbs.natAbs * (w * fundamentalCasimir (Fin N) - r) - (w * fluxCost q - r) =
      ((q.valMinAbs.natAbs : ℝ) - 1) *
        (w * (((N : ℝ) + 1) / N) * q.valMinAbs.natAbs / 2 - r) := by
  rw [fluxCost_eq_minAbs q, ← exteriorCasimir_one]
  unfold exteriorCasimir
  rw [Nat.cast_one]
  ring

/-- Once the flux is large enough, the error is only one deduction per link,
regardless of the size of the Casimir. -/
theorem effectiveFluxCost_eq_sub (hq : q ≠ 0)
    (hr : 2 * r ≤ w * (((N : ℝ) + 1) / N) * q.valMinAbs.natAbs) :
    effectiveFluxCost w r q = w * fluxCost q - r := by
  have hm : (1 : ℝ) ≤ q.valMinAbs.natAbs := by
    have := mt (ZMod.val_eq_zero q).mp hq
    have := q.val_lt
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact_mod_cast (show 1 ≤ min q.val (N - q.val) by omega)
  rw [effectiveFluxCost, ite_eq_right hq]
  refine min_eq_left (sub_nonneg.mp ?_)
  rw [units_sub_fluxCost]
  exact mul_nonneg (sub_nonneg.mpr hm) (by linarith only [hr])

/-! ### Multiple fragments -/

omit [NeZero N] in
private theorem capped_triangle {I : Type*} {s : Finset I} {x : I → ZMod N}
    (hx : ∀ i ∈ s, x i ≠ 0) (hs : 2 ≤ s.card) (he : ∑ i ∈ s, x i = q)
    (hm : 2 ≤ q.valMinAbs.natAbs) :
    q.valMinAbs.natAbs ≤ ∑ i ∈ s, min (x i).valMinAbs.natAbs (q.valMinAbs.natAbs - 1) := by
  classical
  by_cases h : ∀ i ∈ s, (x i).valMinAbs.natAbs ≤ q.valMinAbs.natAbs - 1
  · rw [Finset.sum_congr rfl (fun i hi ↦ min_eq_left (h i hi)), ← he]
    exact Finset.le_sum_of_subadditive (fun u : ZMod N ↦ u.valMinAbs.natAbs) (by simp)
        (fun a b ↦ (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)) s x
  push Not at h
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp
    (show 0 < (s.erase i).card by rw [Finset.card_erase_of_mem hi]; omega)
  have hj' : (x j).valMinAbs.natAbs ≠ 0 := by
    simpa using hx j (Finset.mem_of_mem_erase hj)
  rw [← Finset.add_sum_erase _ _ hi, min_eq_right hi'.le]
  have hle := Finset.single_le_sum
    (f := fun j ↦ min (x j).valMinAbs.natAbs (q.valMinAbs.natAbs - 1))
    (fun _ _ ↦ Nat.zero_le _) hj
  omega

/-- A supporting line through the prices of one unit and of `m-1` units, made
constant beyond `m-1`. Its intercept is the binding margin per fragment. -/
private theorem capped_affine_le {t n m M : ℝ} (ht : 0 ≤ t) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hn' : 2 * n ≤ M) (hm' : 2 * m ≤ M) (hr : r ≤ t * (m - 1)) :
    t * (M - m) * min n (m - 1) + (t * (m - 1) - r) ≤
      min (t * n * (M - n) - r) (n * (t * (M - 1) - r)) := by
  let u := min n (m - 1)
  have hu : u ≤ n := min_le_left _ _
  have hv : u ≤ m - 1 := min_le_right _ _
  have hu' : 1 ≤ u := le_min hn (by linarith)
  refine le_min ?_ ?_
  · have h := mul_nonneg ht (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ M - n - u by linarith))
      (mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ m - 1 - u by linarith)))
    linarith only [h]
  · have h₁ := mul_nonneg (mul_nonneg ht (show 0 ≤ M - m by linarith)) (sub_nonneg.mpr hu)
    have h₂ := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hr)
    linarith only [h₁, h₂]

/-- **Uniform penalty per fragment.** Suppose the total charge has absolute
residue `m ≥ 2`, and split it into any number of nonzero charges, with no sign or
size restrictions. If `r ≤ w (N+1)(m-1)/(2N)`, the effective sum pays the *bare*
Casimir of the total charge plus the displayed margin for each fragment.
The estimate is sharp for a split into `m` fundamental charges of common sign. -/
theorem fluxCost_add_card_mul_le_sum_effectiveFluxCost {I : Type*} {s : Finset I}
    {x : I → ZMod N} (hw : 0 ≤ w) (hx : ∀ i ∈ s, x i ≠ 0) (hs : 2 ≤ s.card)
    (he : ∑ i ∈ s, x i = q) (hm : 2 ≤ q.valMinAbs.natAbs)
    (hr : r ≤ w * (((N : ℝ) + 1) / N) / 2 * ((q.valMinAbs.natAbs : ℝ) - 1)) :
    w * fluxCost q + s.card * (w * (((N : ℝ) + 1) / N) / 2 *
      ((q.valMinAbs.natAbs : ℝ) - 1) - r) ≤ ∑ i ∈ s, effectiveFluxCost w r (x i) := by
  let t := w * (((N : ℝ) + 1) / N) / 2
  let m : ℝ := q.valMinAbs.natAbs
  have ht : 0 ≤ t := by unfold t; positivity
  have hm' : 2 ≤ m := by unfold m; exact_mod_cast hm
  have hhalf (u : ZMod N) : 2 * (u.valMinAbs.natAbs : ℝ) ≤ N := by
    exact_mod_cast (show 2 * u.valMinAbs.natAbs ≤ N by
      have := ZMod.natAbs_valMinAbs_le u
      omega)
  have hcost (u : ZMod N) : w * fluxCost u =
      t * u.valMinAbs.natAbs * (N - (u.valMinAbs.natAbs : ℝ)) := by
    rw [fluxCost_eq_minAbs]
    unfold exteriorCasimir t
    ring
  have hone : w * fundamentalCasimir (Fin N) = t * (N - 1) := by
    rw [← exteriorCasimir_one]
    unfold exteriorCasimir t
    rw [Nat.cast_one]
    ring
  let b (i : I) := min (x i).valMinAbs.natAbs (q.valMinAbs.natAbs - 1)
  have hb : m ≤ ∑ i ∈ s, (b i : ℝ) := by
    rw [← Nat.cast_sum]
    unfold m b
    exact_mod_cast capped_triangle hx hs he hm
  calc
    _ = t * (N - m) * m + s.card * (t * (m - 1) - r) := by rw [hcost]; unfold m t; ring
    _ ≤ t * (N - m) * (∑ i ∈ s, (b i : ℝ)) + s.card * (t * (m - 1) - r) := by
      have h : 2 * m ≤ N := hhalf q
      exact add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg ht (by linarith))) le_rfl
    _ = ∑ i ∈ s, (t * (N - m) * b i + (t * (m - 1) - r)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hn : (1 : ℝ) ≤ (x i).valMinAbs.natAbs := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (show (x i).valMinAbs.natAbs ≠ 0 by simpa using hx i hi)
      rw [effectiveFluxCost, ite_eq_right (hx i hi), hcost, hone]
      unfold b
      rw [Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_one]
      exact capped_affine_le ht hn hm' (hhalf _) (hhalf _) hr

end LGT.RepFunctions
