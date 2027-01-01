/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.HardCoreGas

/-!
# Decay of correlations in a gas of disjoint sets

Let `Z_w(S)` be the partition function of the gas of disjoint subsets of `S` with the activities `w`
(`LGT.ProductVacuum.gasPartition`), let `|w J| ≤ u J` with small `u`, and let `d` be a function on
the sites with `d x ≤ d y + |J|` for `x`, `y` in a set `J` with `u J ≠ 0`, such as the distance to
a set of sites if these `J` are connected.

* `LGT.ProductVacuum.IsSmallActivity.norm_ratio_sub_ratio_le`: **the influence of distant
  activities.** If `w` and `w'` differ only on sets that contain a site with `d ≤ 0`, the ratios
  `Z(S \ {e}) / Z(S)` differ by at most `2 e^{-κ d(e)}`.
* `LGT.ProductVacuum.IsSmallActivity.norm_mul_sub_mul_le`: **two sources.** Let the activities `w₁₀`
  and `w₁₁` arise from `w₀₀` and `w₀₁` by a change on sets that meet `A`, and `w₀₁`, `w₁₁` from
  `w₀₀`, `w₁₀` by a change on sets that contain a site with `d ≤ 0`, and let `d ≥ ℓ` on `A`. Then
  `|Z₁₁ Z₀₀ - Z₁₀ Z₀₁| ≤ C(|A|) e^{-κ ℓ} |Z₀₀| |Z₀₁|`. For sources that insert observables this is
  the decay of their correlations.

The smallness condition is `Σ_{J ∋ e} u(J) |J| e^{(a + κ) |J|} ≤ e^{-2a}/2`, in addition to
`LGT.ProductVacuum.IsSmallActivity`.

*Proof.* `Z(S)/Z(S \ {e}) = 1 + Σ_{J ∋ e} w(J) Z(S \ J)/Z(S \ {e})`, where the last factor is a
product of ratios for smaller sets of sites. This gives the first statement by induction on the
number of sites. No logarithm of the partition function and no series is used.

This file mentions no gauge theory and no quantum mechanics; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace ProductVacuum

variable {α : Type*} [DecidableEq α] {𝕜 : Type*} [NormedField 𝕜] {u : Finset α → ℝ} {a κ : ℝ}
  {S T : Finset α} {w w' : Finset α → 𝕜} {d : α → ℝ}

/-- The partition function depends only on the activities of the subsets. -/
theorem gasPartition_congr (h : ∀ J ⊆ S, w J = w' J) : gasPartition w S = gasPartition w' S :=
  sum_congr rfl fun _ hF ↦ prod_congr rfl fun J hJ ↦ h J ((mem_disjointFamilies.1 hF).1 J hJ)

namespace IsSmallActivity

variable (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J) (hw' : ∀ J, ‖w' J‖ ≤ u J)

include h hw

/-- Adding one site at most doubles the partition function. -/
theorem norm_gasPartition_le_two_mul_erase {e : α} (he : e ∈ S) :
    ‖gasPartition w S‖ ≤ 2 * ‖gasPartition w (S.erase e)‖ := by
  have h1 : ∀ J ∈ S.powerset.filter (e ∈ ·), ‖w J * gasPartition w (S \ J)‖ ≤
      u J * Real.exp (a * (J.card - 1)) * ‖gasPartition w (S.erase e)‖ := fun J hJ ↦ by
    obtain ⟨hJS, heJ⟩ := mem_filter.1 hJ
    have h2 : S \ J = S.erase e \ J.erase e := by
      ext x
      simp only [mem_sdiff, mem_erase]
      by_cases hx : x = e
      · simp [hx, heJ]
      · simp [hx]
    have h3 := (h.mono (erase_subset e S)).norm_gasPartition_sdiff_le hw
      (erase_subset_erase e (mem_powerset.1 hJS))
    rw [← h2, card_erase_of_mem heJ, Nat.cast_pred (card_pos.2 ⟨e, heJ⟩)] at h3
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hw J) h3 (norm_nonneg _) (h.nonneg J)
  rw [gasPartition_eq_erase_add w S e]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_sum_le_of_le _ h1
  rw [← sum_mul] at h4
  have h5 := mul_le_mul_of_nonneg_right (h.sum_le e he) (norm_nonneg (gasPartition w (S.erase e)))
  have h6 := mul_nonneg (Real.exp_pos (-a)).le (norm_nonneg (gasPartition w (S.erase e)))
  linarith

theorem norm_gasPartition_le_two_pow_mul_sdiff (hT : T ⊆ S) :
    ‖gasPartition w S‖ ≤ 2 ^ T.card * ‖gasPartition w (S \ T)‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T he ih =>
    obtain ⟨heS, hTS⟩ := insert_subset_iff.1 hT
    have h1 := (h.mono (sdiff_subset (t := T))).norm_gasPartition_le_two_mul_erase hw
      (mem_sdiff.2 ⟨heS, he⟩)
    rw [sdiff_insert, card_insert_of_notMem he, pow_succ, mul_assoc]
    exact (ih hTS).trans (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem norm_ratio_le (hT : T ⊆ S) :
    ‖gasPartition w (S \ T) / gasPartition w S‖ ≤ Real.exp (a * T.card) := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h.gasPartition_ne_zero hw))]
  exact h.norm_gasPartition_sdiff_le hw hT

include hw'

/-- The ratios for a set of sites, from those for one site. -/
private theorem norm_ratio_sdiff_sub_le (ha : 0 ≤ a) {ε : α → ℝ} (hε : ∀ e, 0 ≤ ε e)
    (hr : ∀ S' ⊆ S, ∀ e ∈ S', ‖gasPartition w (S'.erase e) / gasPartition w S' -
      gasPartition w' (S'.erase e) / gasPartition w' S'‖ ≤ ε e) (hT : T ⊆ S) :
    ‖gasPartition w (S \ T) / gasPartition w S - gasPartition w' (S \ T) / gasPartition w' S‖ ≤
      Real.exp (a * T.card) * ∑ e ∈ T, ε e := by
  induction T using Finset.induction_on with
  | empty =>
    simp [div_self (h.gasPartition_ne_zero hw), div_self (h.gasPartition_ne_zero hw')]
  | insert e T he ih =>
    obtain ⟨heS, hTS⟩ := insert_subset_iff.1 hT
    have hsub : S \ T ⊆ S := sdiff_subset
    have heT : e ∈ S \ T := mem_sdiff.2 ⟨heS, he⟩
    have n1 := (h.mono hsub).gasPartition_ne_zero hw
    have n2 := (h.mono hsub).gasPartition_ne_zero hw'
    have h1 := hr _ hsub e heT
    have h2 := ih hTS
    have h3 := (h.mono hsub).norm_ratio_le hw (singleton_subset_iff.2 heT)
    rw [sdiff_singleton_eq_erase, card_singleton, Nat.cast_one, mul_one] at h3
    have h4 := h.norm_ratio_le hw' hTS
    rw [sdiff_insert, sum_insert he, card_insert_of_notMem he]
    set x := gasPartition w ((S \ T).erase e) / gasPartition w (S \ T)
    set x' := gasPartition w' ((S \ T).erase e) / gasPartition w' (S \ T)
    set y := gasPartition w (S \ T) / gasPartition w S
    set y' := gasPartition w' (S \ T) / gasPartition w' S
    have e1 : gasPartition w ((S \ T).erase e) / gasPartition w S = x * y :=
      (div_mul_div_cancel₀ n1).symm
    have e2 : gasPartition w' ((S \ T).erase e) / gasPartition w' S = x' * y' :=
      (div_mul_div_cancel₀ n2).symm
    rw [e1, e2, show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hs : 0 ≤ ∑ e ∈ T, ε e := sum_nonneg fun e _ ↦ hε e
    have h5 : Real.exp (a * T.card) ≤ Real.exp (a * (T.card + 1 : ℕ)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha)
      push_cast
      linarith
    have hεe := hε e
    calc _ ≤ Real.exp a * (Real.exp (a * T.card) * ∑ e ∈ T, ε e) +
          ε e * Real.exp (a * T.card) := by gcongr
      _ = Real.exp (a * (T.card + 1 : ℕ)) * ∑ e ∈ T, ε e + ε e * Real.exp (a * T.card) := by
          rw [← mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ Real.exp (a * (T.card + 1 : ℕ)) * ∑ e ∈ T, ε e +
          ε e * Real.exp (a * (T.card + 1 : ℕ)) := by
          gcongr
      _ = _ := by ring

/-- **The influence of distant activities on the ratios.** -/
theorem norm_ratio_sub_ratio_le (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hsmall : ∀ e ∈ S, ∑ J ∈ S.powerset.filter (e ∈ ·), u J * J.card *
      Real.exp ((a + κ) * J.card) ≤ Real.exp (-(2 * a)) / 2)
    (hd : ∀ J ⊆ S, u J ≠ 0 → ∀ x ∈ J, ∀ y ∈ J, d x ≤ d y + J.card)
    (hdiff : ∀ J ⊆ S, w J ≠ w' J → ∃ x ∈ J, d x ≤ 0) {e : α} (he : e ∈ S) :
    ‖gasPartition w (S.erase e) / gasPartition w S -
      gasPartition w' (S.erase e) / gasPartition w' S‖ ≤ 2 * Real.exp (-(κ * d e)) := by
  induction S using Finset.strongInduction generalizing e with
  | H S ih =>
    have hlt := erase_ssubset he
    have hS₀ := h.mono hlt.subset
    have hstep : ∀ S' ⊆ S.erase e, ∀ x ∈ S', ‖gasPartition w (S'.erase x) / gasPartition w S' -
        gasPartition w' (S'.erase x) / gasPartition w' S'‖ ≤ 2 * Real.exp (-(κ * d x)) :=
      fun S' hS' x hx ↦ by
        have hS'S := hS'.trans hlt.subset
        refine ih S' (hS'.trans_ssubset hlt) (h.mono hS'S) (fun y hy ↦ ?_)
          (fun J hJ ↦ hd J (hJ.trans hS'S)) (fun J hJ ↦ hdiff J (hJ.trans hS'S)) hx
        refine (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (powerset_mono.2 hS'S)) fun J _ _ ↦ ?_).trans
            (hsmall y (hS'S hy))
        have := h.nonneg J
        positivity
    set Z := gasPartition w S with hZ
    set Z' := gasPartition w' S with hZ'
    set Y := gasPartition w (S.erase e) with hY
    set Y' := gasPartition w' (S.erase e) with hY'
    have nZ : Z ≠ 0 := h.gasPartition_ne_zero hw
    have nZ' : Z' ≠ 0 := h.gasPartition_ne_zero hw'
    have nY : Y ≠ 0 := hS₀.gasPartition_ne_zero hw
    have nY' : Y' ≠ 0 := hS₀.gasPartition_ne_zero hw'
    -- one set of the gas at `e`
    have hsd : ∀ J, e ∈ J → S \ J = S.erase e \ J.erase e := fun J heJ ↦ by
      ext x
      simp only [mem_sdiff, mem_erase]
      by_cases hx : x = e
      · simp [hx, heJ]
      · simp [hx]
    have hterm : ∀ J ∈ S.powerset.filter (e ∈ ·),
        ‖w J * (gasPartition w (S \ J) / Y) - w' J * (gasPartition w' (S \ J) / Y')‖ ≤
          u J * J.card * Real.exp ((a + κ) * J.card) * (4 * Real.exp (-(κ * d e))) :=
      fun J hJ ↦ by
        obtain ⟨hJS, heJ⟩ := mem_filter.1 hJ
        rw [mem_powerset] at hJS
        have hu := h.nonneg J
        rcases eq_or_ne (u J) 0 with h0 | h0
        · have h1 : w J = 0 := norm_le_zero_iff.1 (h0 ▸ hw J)
          have h2 : w' J = 0 := norm_le_zero_iff.1 (h0 ▸ hw' J)
          simp [h1, h2, h0]
        have hcard : (1 : ℝ) ≤ J.card := by exact_mod_cast card_pos.2 ⟨e, heJ⟩
        have hsub := erase_subset_erase e hJS
        have hle : Real.exp (a * (J.erase e).card) ≤ Real.exp (a * J.card) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast card_erase_le) ha)
        rw [hsd J heJ]
        have hR := (hS₀.norm_ratio_le hw hsub).trans hle
        have hD := hS₀.norm_ratio_sdiff_sub_le hw hw' ha
          (ε := fun x ↦ 2 * Real.exp (-(κ * d x))) (fun x ↦ by positivity) hstep hsub
        set R := gasPartition w (S.erase e \ J.erase e) / Y
        set R' := gasPartition w' (S.erase e \ J.erase e) / Y'
        -- the first part: the activities differ
        have h1 : ‖w J - w' J‖ ≤ 2 * u J * (Real.exp (κ * J.card) * Real.exp (-(κ * d e))) := by
          by_cases hJJ : w J = w' J
          · rw [hJJ, sub_self, norm_zero]
            positivity
          · obtain ⟨x, hx, hx0⟩ := hdiff J hJS hJJ
            have h2 := hd J hJS h0 e heJ x hx
            have h3 : 1 ≤ Real.exp (κ * J.card) * Real.exp (-(κ * d e)) := by
              rw [← Real.exp_add]
              refine Real.one_le_exp ?_
              have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : d x + J.card ≤ J.card)) hκ
              linarith
            calc _ ≤ 2 * u J * 1 := by
                  linarith [norm_sub_le (w J) (w' J), hw J, hw' J]
              _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        -- the second part: the ratios differ
        have h4 : ∑ x ∈ J.erase e, 2 * Real.exp (-(κ * d x)) ≤
            J.card * (2 * (Real.exp (κ * J.card) * Real.exp (-(κ * d e)))) := by
          refine (sum_le_card_nsmul _ _ (2 * (Real.exp (κ * J.card) * Real.exp (-(κ * d e))))
            fun x hx ↦ ?_).trans ?_
          · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left (hd J hJS h0 e heJ x (mem_of_mem_erase hx)) hκ
            linarith
          · rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (by positivity)
        have h5 : ‖R - R'‖ ≤ Real.exp (a * J.card) *
            (J.card * (2 * (Real.exp (κ * J.card) * Real.exp (-(κ * d e))))) :=
          hD.trans (mul_le_mul hle h4 (sum_nonneg fun x _ ↦ by positivity) (Real.exp_pos _).le)
        rw [show w J * R - w' J * R' = (w J - w' J) * R + w' J * (R - R') by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h6 : Real.exp ((a + κ) * J.card) = Real.exp (a * J.card) * Real.exp (κ * J.card) := by
          rw [← Real.exp_add]
          ring_nf
        calc _ ≤ 2 * u J * (Real.exp (κ * J.card) * Real.exp (-(κ * d e))) *
              Real.exp (a * J.card) + u J * (Real.exp (a * J.card) *
                (J.card * (2 * (Real.exp (κ * J.card) * Real.exp (-(κ * d e)))))) :=
              add_le_add (mul_le_mul h1 hR (norm_nonneg _) (by positivity))
                (mul_le_mul (hw' J) h5 (norm_nonneg _) hu)
          _ = (1 + J.card) * (2 * u J * Real.exp ((a + κ) * J.card) *
                Real.exp (-(κ * d e))) := by rw [h6]; ring
          _ ≤ (J.card + J.card) * (2 * u J * Real.exp ((a + κ) * J.card) *
                Real.exp (-(κ * d e))) := by gcongr
          _ = _ := by ring
    -- the inverse ratios
    have hinv : ∀ v : Finset α → 𝕜, gasPartition v (S.erase e) ≠ 0 →
        gasPartition v S / gasPartition v (S.erase e) =
          1 + ∑ J ∈ S.powerset.filter (e ∈ ·), v J *
            (gasPartition v (S \ J) / gasPartition v (S.erase e)) := fun v hv ↦ by
      rw [gasPartition_eq_erase_add v S e, add_div, div_self hv, div_eq_mul_inv, sum_mul]
      exact congrArg (1 + ·) (sum_congr rfl fun J _ ↦ by rw [div_eq_mul_inv, mul_assoc])
    have h7 : ‖Z / Y - Z' / Y'‖ ≤ Real.exp (-(2 * a)) * (2 * Real.exp (-(κ * d e))) := by
      rw [hZ, hZ', hY, hY', hinv w nY, hinv w' nY', add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine (norm_sum_le_of_le _ hterm).trans ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (hsmall e he) (by positivity)).trans (le_of_eq ?_)
      ring
    have h8 : Y / Z - Y' / Z' = -(Y / Z * (Y' / Z') * (Z / Y - Z' / Y')) := by
      field_simp
      ring
    have h9 := h.norm_ratio_le hw (singleton_subset_iff.2 he)
    have h10 := h.norm_ratio_le hw' (singleton_subset_iff.2 he)
    rw [sdiff_singleton_eq_erase, card_singleton, Nat.cast_one, mul_one] at h9 h10
    rw [h8, norm_neg, norm_mul, norm_mul]
    calc _ ≤ Real.exp a * Real.exp a * (Real.exp (-(2 * a)) * (2 * Real.exp (-(κ * d e)))) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, show a + a + -(2 * a) = 0 by ring,
            Real.exp_zero, one_mul]

omit hw hw'

/-- **Two distant sources**: the partition functions with both, one or none of them nearly
factorize. -/
theorem norm_mul_sub_mul_le (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hsmall : ∀ e ∈ S, ∑ J ∈ S.powerset.filter (e ∈ ·), u J * J.card *
      Real.exp ((a + κ) * J.card) ≤ Real.exp (-(2 * a)) / 2)
    (hd : ∀ J ⊆ S, u J ≠ 0 → ∀ x ∈ J, ∀ y ∈ J, d x ≤ d y + J.card)
    {w₀₀ w₁₀ w₀₁ w₁₁ : Finset α → 𝕜} (h₀₀ : ∀ J, ‖w₀₀ J‖ ≤ u J) (h₁₀ : ∀ J, ‖w₁₀ J‖ ≤ u J)
    (h₀₁ : ∀ J, ‖w₀₁ J‖ ≤ u J) (h₁₁ : ∀ J, ‖w₁₁ J‖ ≤ u J) {A : Finset α} (hA : A ⊆ S)
    (hA₀ : ∀ J, Disjoint J A → w₁₀ J = w₀₀ J) (hA₁ : ∀ J, Disjoint J A → w₁₁ J = w₀₁ J)
    (hB₀ : ∀ J ⊆ S, w₀₁ J ≠ w₀₀ J → ∃ x ∈ J, d x ≤ 0)
    (hB₁ : ∀ J ⊆ S, w₁₁ J ≠ w₁₀ J → ∃ x ∈ J, d x ≤ 0) {l : ℝ} (hl : ∀ x ∈ A, l ≤ d x) :
    ‖gasPartition w₁₁ S * gasPartition w₀₀ S - gasPartition w₁₀ S * gasPartition w₀₁ S‖ ≤
      4 * A.card * 8 ^ A.card * Real.exp (3 * a * A.card) * Real.exp (-(κ * l)) *
        (‖gasPartition w₀₀ S‖ * ‖gasPartition w₀₁ S‖) := by
  have hsub : S \ A ⊆ S := sdiff_subset
  have key : ∀ {v v' : Finset α → 𝕜}, (∀ J, ‖v J‖ ≤ u J) → (∀ J, ‖v' J‖ ≤ u J) →
      (∀ J ⊆ S, v J ≠ v' J → ∃ x ∈ J, d x ≤ 0) →
      ‖gasPartition v S / gasPartition v (S \ A) - gasPartition v' S / gasPartition v' (S \ A)‖ ≤
        2 ^ A.card * 2 ^ A.card * (Real.exp (a * A.card) *
          (A.card * (2 * Real.exp (-(κ * l))))) := fun {v v'} hv hv' hvv ↦ by
    have n1 := h.gasPartition_ne_zero hv
    have n2 := h.gasPartition_ne_zero hv'
    have n3 := (h.mono hsub).gasPartition_ne_zero hv
    have n4 := (h.mono hsub).gasPartition_ne_zero hv'
    have h1 := h.norm_ratio_sdiff_sub_le hv hv' ha (ε := fun x ↦ 2 * Real.exp (-(κ * d x)))
      (fun x ↦ by positivity) (fun S' hS' x hx ↦ (h.mono hS').norm_ratio_sub_ratio_le hv hv' ha hκ
        (fun y hy ↦ (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (powerset_mono.2 hS')) fun J _ _ ↦ by
            have := h.nonneg J
            positivity).trans (hsmall y (hS' hy)))
        (fun J hJ ↦ hd J (hJ.trans hS')) (fun J hJ ↦ hvv J (hJ.trans hS')) hx) hA
    have h2 : ∑ x ∈ A, 2 * Real.exp (-(κ * d x)) ≤ A.card * (2 * Real.exp (-(κ * l))) := by
      refine (sum_le_card_nsmul _ _ (2 * Real.exp (-(κ * l))) fun x hx ↦ ?_).trans_eq
        (nsmul_eq_mul _ _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left (hl x hx) hκ))) zero_le_two
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have h4 : ∀ {v : Finset α → 𝕜}, (∀ J, ‖v J‖ ≤ u J) →
        ‖gasPartition v S / gasPartition v (S \ A)‖ ≤ 2 ^ A.card := fun {v} hv ↦ by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ((h.mono hsub).gasPartition_ne_zero hv))]
      exact h.norm_gasPartition_le_two_pow_mul_sdiff hv hA
    have h5 : gasPartition v S / gasPartition v (S \ A) -
        gasPartition v' S / gasPartition v' (S \ A) =
          -(gasPartition v S / gasPartition v (S \ A) *
            (gasPartition v' S / gasPartition v' (S \ A)) *
              (gasPartition v (S \ A) / gasPartition v S -
                gasPartition v' (S \ A) / gasPartition v' S)) := by
      field_simp
      ring
    rw [h5, norm_neg, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (h4 hv) (h4 hv') (norm_nonneg _) (by positivity)) h3
      (norm_nonneg _) (by positivity)
  have hdisj : ∀ J ⊆ S \ A, Disjoint J A := fun J hJ ↦
    disjoint_of_subset_left hJ sdiff_disjoint
  have e1 : gasPartition w₁₁ (S \ A) = gasPartition w₀₁ (S \ A) :=
    gasPartition_congr fun J hJ ↦ hA₁ J (hdisj J hJ)
  have e2 : gasPartition w₁₀ (S \ A) = gasPartition w₀₀ (S \ A) :=
    gasPartition_congr fun J hJ ↦ hA₀ J (hdisj J hJ)
  have k1 := key h₁₁ h₁₀ hB₁
  have k2 := key h₀₁ h₀₀ hB₀
  have n1 := (h.mono hsub).gasPartition_ne_zero h₀₁
  have n2 := (h.mono hsub).gasPartition_ne_zero h₀₀
  have b1 := h.norm_gasPartition_sdiff_le h₀₁ hA
  have b2 := h.norm_gasPartition_sdiff_le h₀₀ hA
  have b3 : ‖gasPartition w₀₀ S / gasPartition w₀₀ (S \ A)‖ ≤ 2 ^ A.card := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 n2)]
    exact h.norm_gasPartition_le_two_pow_mul_sdiff h₀₀ hA
  have b4 : ‖gasPartition w₁₀ S / gasPartition w₀₀ (S \ A)‖ ≤ 2 ^ A.card := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 n2), ← e2]
    exact h.norm_gasPartition_le_two_pow_mul_sdiff h₁₀ hA
  rw [e1, e2] at k1
  set P := gasPartition w₀₁ (S \ A)
  set P' := gasPartition w₀₀ (S \ A)
  have e3 : gasPartition w₁₁ S * gasPartition w₀₀ S - gasPartition w₁₀ S * gasPartition w₀₁ S =
      P * P' * ((gasPartition w₁₁ S / P - gasPartition w₁₀ S / P') * (gasPartition w₀₀ S / P') -
        gasPartition w₁₀ S / P' * (gasPartition w₀₁ S / P - gasPartition w₀₀ S / P')) := by
    field_simp
    ring
  set ϑ := (2 : ℝ) ^ A.card * 2 ^ A.card * (Real.exp (a * A.card) *
    (A.card * (2 * Real.exp (-(κ * l))))) with hϑ
  rw [e3, norm_mul, norm_mul]
  have h6 : ‖(gasPartition w₁₁ S / P - gasPartition w₁₀ S / P') * (gasPartition w₀₀ S / P') -
      gasPartition w₁₀ S / P' * (gasPartition w₀₁ S / P - gasPartition w₀₀ S / P')‖ ≤
        ϑ * 2 ^ A.card + 2 ^ A.card * ϑ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  calc _ ≤ Real.exp (a * A.card) * ‖gasPartition w₀₁ S‖ * (Real.exp (a * A.card) *
        ‖gasPartition w₀₀ S‖) * (ϑ * 2 ^ A.card + 2 ^ A.card * ϑ) := by gcongr
    _ = _ := by
        have h7 : (8 : ℝ) ^ A.card = 2 ^ A.card * 2 ^ A.card * 2 ^ A.card := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        have h8 : Real.exp (3 * a * A.card) =
            Real.exp (a * A.card) * Real.exp (a * A.card) * Real.exp (a * A.card) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        rw [hϑ, h7, h8]
        ring

end IsSmallActivity

end ProductVacuum

end LGT

end
