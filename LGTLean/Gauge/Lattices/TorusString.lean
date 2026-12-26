/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A straight string of flux on the torus is a local minimum of the energy

The links of the torus `(ℤ/L)^D` carry labels, with an energy `c ≥ 0` and a charge `κ` in an abelian
group. The label `O` has energy and charge zero, all others have at least the energy `c₁ > 0`, and
`F` is the only label with the charge `κ_F ≠ 0` and an energy below `c₁ + c₂`. The *reference* is
`F` on the `r` links of a straight segment in the direction `i₀` and `O` elsewhere.

Let `lam`, `lam'` be two configurations of labels that agree outside a set `X` of links, let `lam`
be the reference in `X`, **and let both be arbitrary outside `X`**. Let `kap' - kap`, the difference
of the charges, have no divergence. If `2 r < L`, then `lam' = lam`, or the energy of `lam'` is
higher by at least `min(c₁, c₂)` (`LGT.TorusString.eq_or_le_sum`).

*Proof.* The flux `w` of the difference of the charges through the planes `x_{i₀} = t` does not
depend on `t`. If `w = 0`, a plane in which the link of the string is in `X` contains a link of `X`
with a label `≠ O`, so the energy does not decrease. If it increases by less than `min(c₁, c₂)`,
there is exactly one such link in each of these planes and none elsewhere, with the label `F`. If it
is not the link of the string, the difference of the charges continues along its line through all
planes, also those outside the segment. If `w ≠ 0`, there is a link with a label `≠ O` in each of
the `L - r` planes outside the segment.

The file belongs to the paper argument `docs/conjectures/string_lifetime.md` (Lemma 1).
-/

open Finset Function

namespace LGT

namespace TorusString

variable {D L : ℕ} [NeZero L] {Q ι : Type*} [AddCommGroup Q]

/-- The link belongs to the segment of length `r` that starts at `x` in the direction `i₀`. -/
def OnString (x : Fin D → ZMod L) (i₀ : Fin D) (r : ℕ) (e : (Fin D → ZMod L) × Fin D) : Prop :=
  e.2 = i₀ ∧ (∀ i ≠ i₀, e.1 i = x i) ∧ (e.1 i₀ - x i₀).val < r

/-- The divergence at a vertex. -/
def div (j : (Fin D → ZMod L) × Fin D → Q) (v : Fin D → ZMod L) : Q :=
  ∑ i, (j (v, i) - j (v - Pi.single i 1, i))

/-- The flux through the plane `x_{i₀} = t`. -/
def planeFlux (i₀ : Fin D) (j : (Fin D → ZMod L) × Fin D → Q) (t : ZMod L) : Q :=
  ∑ v with v i₀ = t, j (v, i₀)

/-- **The flux through the planes is constant.** -/
theorem planeFlux_eq (i₀ : Fin D) {j : (Fin D → ZMod L) × Fin D → Q} (hj : ∀ v, div j v = 0)
    (t t' : ZMod L) : planeFlux i₀ j t = planeFlux i₀ j t' := by
  have h1 : ∀ t, planeFlux i₀ j t = planeFlux i₀ j (t - 1) := fun t ↦ by
    have h2 : ∑ v : Fin D → ZMod L with v i₀ = t, div j v = 0 := sum_eq_zero fun v _ ↦ hj v
    simp only [div] at h2
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i₀)] at h2
    have h3 : ∀ i ∈ univ.erase i₀, ∑ v : Fin D → ZMod L with v i₀ = t,
        (j (v, i) - j (v - Pi.single i 1, i)) = 0 := fun i hi ↦ by
      rw [sum_sub_distrib, sub_eq_zero]
      refine (sum_bij' (fun v _ ↦ v - Pi.single i 1) (fun v _ ↦ v + Pi.single i 1)
        (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v _ ↦ sub_add_cancel _ _)
        (fun v _ ↦ add_sub_cancel_right _ _) fun v _ ↦ rfl).symm
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi).symm, sub_zero]
        exact (mem_filter.1 hv).2
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi).symm, add_zero]
        exact (mem_filter.1 hv).2
    rw [sum_eq_zero h3, add_zero, sum_sub_distrib, sub_eq_zero] at h2
    rw [planeFlux, h2, planeFlux]
    refine sum_bij' (fun v _ ↦ v - Pi.single i₀ 1) (fun v _ ↦ v + Pi.single i₀ 1)
      (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v _ ↦ sub_add_cancel _ _)
      (fun v _ ↦ add_sub_cancel_right _ _) fun v _ ↦ rfl
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Pi.sub_apply, Pi.single_eq_same, (mem_filter.1 hv).2]
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Pi.add_apply, Pi.single_eq_same, (mem_filter.1 hv).2, sub_add_cancel]
  have h4 : ∀ (n : ℕ) t, planeFlux i₀ j t = planeFlux i₀ j (t - n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      rw [ih, h1]
      congr 1
      push_cast
      ring
  rw [h4 (t - t').val t, ZMod.natCast_zmod_val, sub_sub_cancel]

variable [DecidableEq ι] {c : ι → ℝ} {κ : ι → Q} {O F : ι} {c₁ c₂ : ℝ}

/-- **The energy of the straight string cannot be lowered locally.** -/
theorem eq_or_le_sum (hc0 : c O = 0) (hcF : c F = c₁) (hc1 : 0 < c₁) (hc : ∀ J ≠ O, c₁ ≤ c J)
    (hκ0 : κ O = 0) (hκF : κ F ≠ 0) (hu : ∀ J, κ J = κ F → J ≠ F → c₁ + c₂ ≤ c J)
    {x : Fin D → ZMod L} {i₀ : Fin D} {r : ℕ} (hr : 2 * r < L)
    {lam lam' : (Fin D → ZMod L) × Fin D → ι} {X : Finset ((Fin D → ZMod L) × Fin D)}
    (hF : ∀ e ∈ X, OnString x i₀ r e → lam e = F) (hO : ∀ e ∈ X, ¬ OnString x i₀ r e → lam e = O)
    (hX : ∀ e ∉ X, lam' e = lam e) (hdiv : ∀ v, div (fun e ↦ κ (lam' e) - κ (lam e)) v = 0) :
    lam' = lam ∨ min c₁ c₂ ≤ ∑ e ∈ X, (c (lam' e) - c (lam e)) := by
  classical
  set j : (Fin D → ZMod L) × Fin D → Q := fun e ↦ κ (lam' e) - κ (lam e) with hj
  have hjX : ∀ e ∉ X, j e = 0 := fun e he ↦ by rw [hj]; simp only [hX e he, sub_self]
  have hOF : O ≠ F := fun h ↦ hκF (h ▸ hκ0)
  have hneg : (-1 : ZMod L).val = L - 1 := by
    obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    subst hn
    exact ZMod.val_neg_one n
  -- the links with flux
  set Z := X.filter fun e ↦ lam e ≠ O with hZ
  set Z' := X.filter fun e ↦ lam' e ≠ O with hZ'
  have hZs : ∀ e ∈ Z, OnString x i₀ r e := fun e he ↦ by
    by_contra h
    exact (mem_filter.1 he).2 (hO e (mem_filter.1 he).1 h)
  have hZF : ∀ e ∈ Z, lam e = F := fun e he ↦ hF e (mem_filter.1 he).1 (hZs e he)
  have hnn : ∀ J, 0 ≤ c J := fun J ↦ by
    by_cases h : J = O
    · rw [h, hc0]
    · exact hc1.le.trans (hc J h)
  have hE : ∑ e ∈ X, c (lam e) = c₁ * #Z := by
    rw [← sum_filter_add_sum_filter_not X fun e ↦ lam e ≠ O, sum_congr rfl fun e he ↦ by
      rw [hZF e he, hcF], sum_eq_zero (s := X.filter fun e ↦ ¬ lam e ≠ O) fun e he ↦ by
        rw [not_not.1 (mem_filter.1 he).2, hc0]]
    rw [sum_const, nsmul_eq_mul, add_zero, mul_comm]
  have hE' : ∑ e ∈ X, c (lam' e) = ∑ e ∈ Z', c (lam' e) := by
    rw [← sum_filter_add_sum_filter_not X fun e ↦ lam' e ≠ O,
      sum_eq_zero (s := X.filter fun e ↦ ¬ lam' e ≠ O) fun e he ↦ by
        rw [not_not.1 (mem_filter.1 he).2, hc0], add_zero]
  have hE1 : c₁ * #Z' ≤ ∑ e ∈ Z', c (lam' e) := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun e he ↦ hc _ (mem_filter.1 he).2
  rw [sum_sub_distrib, hE, hE']
  -- the planes of the links of the string are different
  have hplane : ∀ e, OnString x i₀ r e → ∀ e', OnString x i₀ r e' → e.1 i₀ = e'.1 i₀ → e = e' :=
    fun e he e' he' h ↦ Prod.ext (funext fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi, h]
      · rw [he.2.1 i hi, he'.2.1 i hi]) (he.1.trans he'.1.symm)
  have hZr : #Z ≤ r := by
    have h1 : #(Z.image fun e ↦ (e.1 i₀ - x i₀).val) = #Z := card_image_of_injOn
      fun e he e' he' h ↦ hplane e (hZs e he) e' (hZs e' he')
        (sub_left_injective (ZMod.val_injective L h))
    rw [← h1]
    refine (card_le_card fun s hs ↦ ?_).trans (card_range r).le
    obtain ⟨e, he, rfl⟩ := mem_image.1 hs
    exact mem_range.2 (hZs e he).2.2
  by_cases hw : planeFlux i₀ j (x i₀) = 0
  swap
  · -- the difference winds around the torus
    right
    have h1 : ∀ t : ZMod L, ∃ e ∈ X, e.1 i₀ = t ∧ e.2 = i₀ ∧ j e ≠ 0 := fun t ↦ by
      by_contra! h
      refine hw ((planeFlux_eq i₀ hdiv _ t).trans (sum_eq_zero fun v hv ↦ ?_))
      by_cases he : (v, i₀) ∈ X
      · exact h _ he (mem_filter.1 hv).2 rfl
      · exact hjX _ he
    choose f hfX hft hf2 hfj using h1
    have h2 : L - r ≤ #Z' := by
      have h3 : ((univ : Finset (ZMod L)).filter fun t ↦ ¬ (t - x i₀).val < r).image f ⊆ Z' :=
        fun e he ↦ by
          obtain ⟨t, ht, rfl⟩ := mem_image.1 he
          refine mem_filter.2 ⟨hfX t, fun h ↦ hfj t ?_⟩
          have h4 : lam (f t) = O := hO _ (hfX t) fun h5 ↦ (mem_filter.1 ht).2 (by
            rw [← hft t]
            exact h5.2.2)
          rw [hj]
          simp only [h, h4, sub_self]
      have h4 : Injective f := fun t t' h ↦ by rw [← hft t, ← hft t', h]
      have h5 : #((univ : Finset (ZMod L)).filter fun t ↦ (t - x i₀).val < r) ≤ r := by
        have h6 : #(((univ : Finset (ZMod L)).filter fun t ↦ (t - x i₀).val < r).image
            fun t ↦ (t - x i₀).val) = #((univ : Finset (ZMod L)).filter fun t ↦
              (t - x i₀).val < r) := card_image_of_injective _ fun t t' h ↦
          sub_left_injective (ZMod.val_injective L h)
        rw [← h6]
        refine (card_le_card fun s hs ↦ ?_).trans (card_range r).le
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
        exact mem_range.2 (mem_filter.1 ht).2
      have h6 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod L)))
        fun t ↦ (t - x i₀).val < r
      rw [card_univ, ZMod.card] at h6
      have h7 := card_le_card h3
      rw [card_image_of_injective _ h4] at h7
      omega
    have h3 : (#Z : ℝ) + 1 ≤ #Z' := by
      have : #Z + 1 ≤ #Z' := by omega
      exact_mod_cast this
    have h4 := mul_le_mul_of_nonneg_left h3 hc1.le
    exact (min_le_left _ _).trans (by linarith)
  -- no net flux: every plane of a link of the string in `X` has a link with flux
  have hplaneX : ∀ t, ∑ v : Fin D → ZMod L with v i₀ = t,
      (κ (lam' (v, i₀)) - κ (lam (v, i₀))) = 0 :=
    fun t ↦ (planeFlux_eq i₀ hdiv t (x i₀)).trans hw
  have h1 : ∀ e ∈ Z, ∃ e' ∈ Z', e'.1 i₀ = e.1 i₀ ∧ e'.2 = i₀ := fun e he ↦ by
    by_contra! h
    have h2 := hplaneX (e.1 i₀)
    have hes := hZs e he
    have hee : (e.1, i₀) = e := Prod.ext rfl hes.1.symm
    rw [sum_eq_single_of_mem (s := univ.filter fun v : Fin D → ZMod L ↦ v i₀ = e.1 i₀) e.1
      (mem_filter.2 ⟨mem_univ _, rfl⟩) fun v hv hne ↦ ?_] at h2
    · have h3 : lam' e = O := by
        by_contra h4
        exact h e (mem_filter.2 ⟨(mem_filter.1 he).1, h4⟩) rfl hes.1
      rw [hee, h3, hZF e he, hκ0, zero_sub, neg_eq_zero] at h2
      exact hκF h2
    · by_cases hvX : (v, i₀) ∈ X
      · have h3 : lam' (v, i₀) = O := by
          by_contra h4
          exact h _ (mem_filter.2 ⟨hvX, h4⟩) (mem_filter.1 hv).2 rfl
        have h5 : lam (v, i₀) = O := hO _ hvX fun h6 ↦ hne
          (congrArg Prod.fst (hplane _ h6 e hes (mem_filter.1 hv).2))
        rw [h3, h5, sub_self]
      · rw [hX _ hvX, sub_self]
  choose! f hfZ hft hf2 using h1
  have hfinj : Set.InjOn f Z := fun e he e' he' h ↦ hplane e (hZs e he) e' (hZs e' he') (by
    rw [← hft e he, ← hft e' he', h])
  have hsub : Z.image f ⊆ Z' := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    exact hfZ e' he'
  have hcard : #Z ≤ #Z' := by
    rw [← card_image_of_injOn hfinj]
    exact card_le_card hsub
  rcases hcard.lt_or_eq with hlt | heq
  · right
    have h3 : (#Z : ℝ) + 1 ≤ #Z' := by exact_mod_cast hlt
    have h4 := mul_le_mul_of_nonneg_left h3 hc1.le
    exact (min_le_left _ _).trans (by linarith)
  have himg : Z.image f = Z' := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hfinj, heq])
  -- the only link with flux in its plane has the charge of `F`
  have hκ1 : ∀ e ∈ Z, κ (lam' (f e)) = κ F := fun e he ↦ by
    have hes := hZs e he
    have hee : (e.1, i₀) = e := Prod.ext rfl hes.1.symm
    have hfe : ((f e).1, i₀) = f e := Prod.ext rfl (hf2 e he).symm
    have h2 := hplaneX (e.1 i₀)
    rw [sum_sub_distrib, sub_eq_zero] at h2
    have h3 : ∑ v : Fin D → ZMod L with v i₀ = e.1 i₀ ∧ (v, i₀) ∈ X, κ (lam' (v, i₀)) =
        ∑ v : Fin D → ZMod L with v i₀ = e.1 i₀ ∧ (v, i₀) ∈ X, κ (lam (v, i₀)) := by
      rw [← filter_filter]
      rw [← sum_filter_add_sum_filter_not _ fun v ↦ (v, i₀) ∈ X,
        ← sum_filter_add_sum_filter_not (univ.filter fun v : Fin D → ZMod L ↦ v i₀ = e.1 i₀)
          (fun v ↦ (v, i₀) ∈ X) fun v ↦ κ (lam (v, i₀))] at h2
      have h4 : ∑ v ∈ univ.filter fun v : Fin D → ZMod L ↦ v i₀ = e.1 i₀ with (v, i₀) ∉ X,
          κ (lam' (v, i₀)) = ∑ v ∈ univ.filter fun v : Fin D → ZMod L ↦ v i₀ = e.1 i₀ with
            (v, i₀) ∉ X, κ (lam (v, i₀)) :=
        sum_congr rfl fun v hv ↦ by rw [hX _ (mem_filter.1 hv).2]
      rw [h4] at h2
      exact add_right_cancel h2
    rw [sum_eq_single_of_mem (f e).1, sum_eq_single_of_mem e.1, hfe, hee, hZF e he] at h3
    · exact h3
    · exact mem_filter.2 ⟨mem_univ _, rfl, by rw [hee]; exact (mem_filter.1 he).1⟩
    · intro v hv hne
      obtain ⟨-, hv1, hv2⟩ := mem_filter.1 hv
      rw [hO _ hv2 fun h6 ↦ hne (congrArg Prod.fst (hplane _ h6 e hes hv1)), hκ0]
    · exact mem_filter.2 ⟨mem_univ _, hft e he, by rw [hfe]; exact (mem_filter.1 (hfZ e he)).1⟩
    · intro v hv hne
      obtain ⟨-, hv1, hv2⟩ := mem_filter.1 hv
      have h4 : lam' (v, i₀) = O := by
        by_contra h5
        have h6 : (v, i₀) ∈ Z.image f := himg ▸ mem_filter.2 ⟨hv2, h5⟩
        obtain ⟨e', he', h7⟩ := mem_image.1 h6
        have h8 : e' = e := hplane e' (hZs e' he') e hes (by
          rw [← hft e' he', h7]
          exact hv1)
        rw [h8] at h7
        exact hne (congrArg Prod.fst h7).symm
      rw [h4, hκ0]
  by_cases hall : ∀ e ∈ Z, lam' (f e) = F
  swap
  · -- one label is not `F`
    right
    push Not at hall
    obtain ⟨e, he, hne⟩ := hall
    have h2 := hu _ (hκ1 e he) hne
    have h3 : c₁ * #Z' + c₂ ≤ ∑ e ∈ Z', c (lam' e) := by
      rw [← add_sum_erase _ _ (hfZ e he)]
      have h4 : c₁ * #(Z'.erase (f e)) ≤ ∑ e ∈ Z'.erase (f e), c (lam' e) := by
        rw [mul_comm, ← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun e he ↦ hc _ (mem_filter.1 (mem_of_mem_erase he)).2
      have h5 : (#(Z'.erase (f e)) : ℝ) + 1 = #Z' := by
        exact_mod_cast card_erase_add_one (hfZ e he)
      rw [← h5]
      linarith
    rw [← heq] at h3
    exact (min_le_right _ _).trans (by linarith)
  left
  -- the links with flux are those of the string
  have hdir : ∀ e, e.2 ≠ i₀ → j e = 0 := fun e he ↦ by
    by_cases heX : e ∈ X
    · have h2 : lam e = O := hO e heX fun h ↦ he h.1
      have h3 : lam' e = O := by
        by_contra h4
        have h5 : e ∈ Z.image f := himg ▸ mem_filter.2 ⟨heX, h4⟩
        obtain ⟨e', he', rfl⟩ := mem_image.1 h5
        exact he (hf2 e' he')
      rw [hj]
      simp only [h2, h3, sub_self]
    · exact hjX e heX
  have hline : ∀ v, j (v, i₀) = j (v - Pi.single i₀ 1, i₀) := fun v ↦ by
    have h2 := hdiv v
    rw [div, sum_eq_single i₀ (fun i _ hi ↦ by
      rw [hdir (v, i) hi, hdir (v - Pi.single i 1, i) hi, sub_zero])
      (fun h ↦ (h (mem_univ _)).elim), sub_eq_zero] at h2
    exact h2
  have hline' : ∀ (n : ℕ) v, j (v, i₀) = j (v - n • Pi.single i₀ 1, i₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [ih, hline, succ_nsmul, sub_sub]
  have hfe : ∀ e ∈ Z, f e = e := fun e he ↦ by
    by_contra hne
    have hfs : ¬ OnString x i₀ r (f e) := fun h ↦ hne (hplane _ h e (hZs e he) (hft e he))
    have hfe' : ((f e).1, i₀) = f e := Prod.ext rfl (hf2 e he).symm
    have h2 : j (f e) = κ F := by
      rw [hj]
      simp only [hall e he, hO _ (mem_filter.1 (hfZ e he)).1 hfs, hκ0, sub_zero]
    -- the plane before the segment
    set n := ((f e).1 i₀ - (x i₀ - 1)).val with hn
    set v := (f e).1 - n • Pi.single i₀ (1 : ZMod L) with hv
    have h3 : j (v, i₀) = κ F := by rw [hv, ← hline', hfe', h2]
    have hvi : v i₀ = x i₀ - 1 := by
      rw [hv, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, hn,
        ZMod.natCast_zmod_val, sub_sub_cancel]
    have h4 : (v, i₀) ∈ X := by
      by_contra h5
      exact hκF (h3.symm.trans (hjX _ h5))
    have h5 : ¬ OnString x i₀ r (v, i₀) := fun h ↦ by
      have h6 := h.2.2
      rw [show (v, i₀).1 i₀ = x i₀ - 1 from hvi, sub_sub_cancel_left] at h6
      omega
    have h6 : lam' (v, i₀) ≠ O := fun h ↦ hκF (by
      rw [← h3, hj]
      simp only [h, hO _ h4 h5, sub_self])
    have h7 : (v, i₀) ∈ Z.image f := himg ▸ mem_filter.2 ⟨h4, h6⟩
    obtain ⟨e', he', h8⟩ := mem_image.1 h7
    have h9 := (hZs e' he').2.2
    rw [← hft e' he', h8, show (v, i₀).1 i₀ = x i₀ - 1 from hvi, sub_sub_cancel_left] at h9
    omega
  have hZZ : Z' = Z := by
    rw [← himg]
    exact (image_congr hfe).trans image_id
  funext e
  by_cases heX : e ∈ X
  · by_cases heZ : e ∈ Z
    · have h2 := hall e heZ
      rw [hfe e heZ] at h2
      rw [h2, hZF e heZ]
    · have h2 : lam e = O := by
        by_contra h
        exact heZ (mem_filter.2 ⟨heX, h⟩)
      have h3 : lam' e = O := by
        by_contra h
        exact heZ (hZZ ▸ mem_filter.2 ⟨heX, h⟩)
      rw [h2, h3]
  · exact hX e heX

end TorusString

end LGT
