/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPottsDuality
import LGTLean.Net.TwistedPottsLevels

/-!
# Local operators of an abelian gauge theory in the dual Potts model

The gauge theory of a finite abelian group `G` with `q` elements on the `L × L` torus, and the
duality map `D_γ` from the functions of the dual spins to the flux sector `γ`
(`LGTLean/Examples/AbelianPottsDuality.lean`). Let `R` be a set of links and `A` any operator on the
links in `R`, given by its matrix elements (`LGT.AbelianPotts.localOperator`). A link of `R` lies
between two plaquettes that are away from the seam (`LGT.AbelianPotts.IsBulkLink`).

* `LGT.AbelianPotts.dot_localOperator_eq_zero`: **`⟨D_γ φ, A D_γ' φ'⟩ = 0` for `γ ≠ γ'`**, for all
  `φ` and `φ'`.
* `LGT.AbelianPotts.norm_dot_localOperator_sub_le`: if the means of the operators "multiply with a
  function `F` of the spins away from the seam, then multiply the spins with `t`" in two real
  functions `φ` and `φ'` differ by at most `ε`, for `0 ≤ F ≤ 1`, and the matrix elements of `A` are
  at most one, then `⟨D_γ φ, A D_γ φ⟩` and `⟨D_1 φ', A D_1 φ'⟩` differ by at most
  `q^{3|R|} q^{#links + 1} ε`.

*Proof.* In `D_γ φ` the value `g_e` of a link has the character `(ratio of the two spins at e) ·
(seam at e)`. The sum over the links outside of `R` leaves the pairs `s`, `s'` of configurations for
which these characters are equal there. For `γ ≠ γ'` there are none: the products of the ratios
along the first row and the first column are one. For `γ = γ'` one has `s' = s t`, where the ratios
of `t` are one outside of `R`. There are at most `q^{|R| + 1}` such `t`, and the rest depends on the
ratios of `s` in `R` only.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### Operators on a set of links -/

/-- The configuration that is `h` in `R` and `y` outside. -/
def join (R : Finset (TorusLink L L)) (h : {e // e ∈ R} → G) (y : {e // e ∉ R} → G) :
    TorusLink L L → G := fun e ↦ if he : e ∈ R then h ⟨e, he⟩ else y ⟨e, he⟩

/-- **The operator on the links in `R`** with the matrix elements `a`. -/
def localOperator (R : Finset (TorusLink L L)) (a : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ)
    (f : (TorusLink L L → G) → ℂ) (g : TorusLink L L → G) : ℂ :=
  ∑ h, a (fun e ↦ g e) h * f (join R h fun e ↦ g e)

/-- The link lies between two plaquettes away from the seam. -/
def IsBulkLink (e : TorusLink L L) : Prop :=
  IsBulk e.1 ∧ IsBulk (if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1))

variable {R : Finset (TorusLink L L)}

theorem dot_localOperator (a : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ)
    (f f' : (TorusLink L L → G) → ℂ) : dot f (localOperator R a f') =
      ∑ x, ∑ h, a x h * ∑ y, (starRingEnd ℂ) (f (join R x y)) * f' (join R h y) := by
  have h1 : ∀ x y, (fun e : {e // e ∈ R} ↦ join R x y e : {e // e ∈ R} → G) = x := fun x y ↦
    funext fun e ↦ dite_eq_left e.property
  have h2 : ∀ x y, (fun e : {e // e ∉ R} ↦ join R x y e : {e // e ∉ R} → G) = y := fun x y ↦
    funext fun e ↦ dite_eq_right e.property
  calc dot f (localOperator R a f') = ∑ p : ({e // e ∈ R} → G) × ({e // e ∉ R} → G),
        (starRingEnd ℂ) (f (join R p.1 p.2)) * localOperator R a f' (join R p.1 p.2) :=
        (Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ R) fun _ ↦ G).symm _ _ fun p ↦ rfl).symm
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [localOperator, h1, h2, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun h _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- The character at a link. -/
def linkChar (γ : Dual G × Dual G) (s : ZMod L × ZMod L → Dual G) (e : TorusLink L L) : Dual G :=
  ratio s e * seam γ e

open scoped Classical in
/-- **The sum over the links outside of `R`.** -/
theorem sum_outside (γ γ' : Dual G × Dual G) (φ φ' : (ZMod L × ZMod L → Dual G) → ℂ)
    (x h : {e // e ∈ R} → G) :
    ∑ y, (starRingEnd ℂ) (dualMap γ φ (join R x y)) * dualMap γ' φ' (join R h y) =
      ∑ s, ∑ s', (starRingEnd ℂ) (φ s) * φ' s' *
        (∏ e : {e // e ∈ R}, (starRingEnd ℂ) (chr (linkChar γ s e) (x e)) *
          chr (linkChar γ' s' e) (h e)) *
        if ∀ e ∉ R, linkChar γ s e = linkChar γ' s' e then
          (Fintype.card G : ℂ) ^ Fintype.card {e // e ∉ R} else 0 := by
  have h1 : ∀ (γ : Dual G × Dual G) (s : ZMod L × ZMod L → Dual G) (x : {e // e ∈ R} → G)
      (y : {e // e ∉ R} → G), phase γ s (join R x y) =
        (∏ e : {e // e ∈ R}, chr (linkChar γ s e) (x e)) *
          ∏ e : {e // e ∉ R}, chr (linkChar γ s e) (y e) := fun γ s x y ↦ by
    refine (phase_eq γ s _).trans ((Fintype.prod_subtype_mul_prod_subtype (· ∈ R)
      fun e ↦ chr (linkChar γ s e) (join R x y e)).symm.trans (congrArg₂ (· * ·) ?_ ?_))
    · refine prod_congr (by ext; simp) fun (e : {e // e ∈ R}) _ ↦ ?_
      exact congrArg (chr (linkChar γ s e)) (dite_eq_left e.property)
    · refine prod_congr (by ext; simp) fun (e : {e // e ∉ R}) _ ↦ ?_
      exact congrArg (chr (linkChar γ s e)) (dite_eq_right e.property)
  have h2 : ∀ s s' : ZMod L × ZMod L → Dual G, ∑ y : {e // e ∉ R} → G,
      (starRingEnd ℂ) (∏ e : {e // e ∉ R}, chr (linkChar γ s e) (y e)) *
        ∏ e : {e // e ∉ R}, chr (linkChar γ' s' e) (y e) =
          if ∀ e ∉ R, linkChar γ s e = linkChar γ' s' e then
            (Fintype.card G : ℂ) ^ Fintype.card {e // e ∉ R} else 0 := fun s s' ↦ by
    have h3 : ∀ y : {e // e ∉ R} → G,
        (starRingEnd ℂ) (∏ e : {e // e ∉ R}, chr (linkChar γ s e) (y e)) *
          ∏ e : {e // e ∉ R}, chr (linkChar γ' s' e) (y e) =
            ∏ e : {e // e ∉ R}, chr ((linkChar γ s e)⁻¹ * linkChar γ' s' e) (y e) := fun y ↦ by
      rw [map_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun e _ ↦ by rw [conj_chr, ← inv_chr, ← mul_chr]
    simp only [h3]
    rw [← Fintype.prod_sum fun (e : {e // e ∉ R}) (g : G) ↦
      chr ((linkChar γ s e)⁻¹ * linkChar γ' s' e) g]
    simp only [sum_chr, prod_ite_zero, prod_const, card_univ, inv_mul_eq_one]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
    exact ⟨fun h e he ↦ h ⟨e, he⟩ (mem_univ _), fun h e _ ↦ h e e.property⟩
  have h4 : ∀ y : {e // e ∉ R} → G,
      (starRingEnd ℂ) (dualMap γ φ (join R x y)) * dualMap γ' φ' (join R h y) =
        ∑ s, ∑ s', (starRingEnd ℂ) (φ s * phase γ s (join R x y)) *
          (φ' s' * phase γ' s' (join R h y)) := fun y ↦ by
    rw [dualMap_apply, dualMap_apply, map_sum, sum_mul_sum]
  simp only [h4]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [← h2, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [h1, h1, prod_mul_distrib, map_mul, map_mul, ← map_prod]
  ring

/-! ### Different sectors -/

/-- The product of the ratios along a cycle. -/
theorem prod_ratio_row (s : ZMod L × ZMod L → Dual G) (y : ZMod L) :
    ∏ x, ratio s ((x, y), true) = 1 := by
  change ∏ x, s (x - 1, y) * (s (x, y))⁻¹ = 1
  rw [prod_mul_distrib, prod_inv_distrib, mul_inv_eq_one]
  exact Fintype.prod_equiv (Equiv.subRight (1 : ZMod L)) _ (fun x ↦ s (x, y)) fun x ↦ rfl

theorem prod_ratio_column (s : ZMod L × ZMod L → Dual G) (x : ZMod L) :
    ∏ y, ratio s ((x, y), false) = 1 := by
  change ∏ y, s (x, y) * (s (x, y - 1))⁻¹ = 1
  rw [prod_mul_distrib, prod_inv_distrib, mul_inv_eq_one]
  exact (Fintype.prod_equiv (Equiv.subRight (1 : ZMod L)) _ (fun y ↦ s (x, y)) fun y ↦ rfl).symm

theorem isBulkLink_ne_zero {e : TorusLink L L} (h : IsBulkLink e) : e.1.1 ≠ 0 ∧ e.1.2 ≠ 0 := by
  obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩⟩, -⟩ := h
  constructor
  · intro h3
    rw [h3, ZMod.val_zero] at h1
    omega
  · intro h3
    rw [h3, ZMod.val_zero] at h2
    omega

/-- **The twist can be read off outside of `R`.** -/
theorem eq_of_linkChar_eq (hR : ∀ e ∈ R, IsBulkLink e) {γ γ' : Dual G × Dual G}
    {s s' : ZMod L × ZMod L → Dual G} (h : ∀ e ∉ R, linkChar γ s e = linkChar γ' s' e) :
    γ = γ' := by
  have h1 : ∀ x : ZMod L, ((x, (0 : ZMod L)), true) ∉ R := fun x hx ↦
    (isBulkLink_ne_zero (hR _ hx)).2 rfl
  have h2 : ∀ y : ZMod L, (((0 : ZMod L), y), false) ∉ R := fun y hy ↦
    (isBulkLink_ne_zero (hR _ hy)).1 rfl
  have h3 : ∀ (γ : Dual G × Dual G) (s : ZMod L × ZMod L → Dual G),
      ∏ x, linkChar γ s ((x, 0), true) = γ.2 := fun γ s ↦ by
    simp only [linkChar, prod_mul_distrib, prod_ratio_row, one_mul]
    simp [seam]
  have h4 : ∀ (γ : Dual G × Dual G) (s : ZMod L × ZMod L → Dual G),
      ∏ y, linkChar γ s ((0, y), false) = γ.1 := fun γ s ↦ by
    simp only [linkChar, prod_mul_distrib, prod_ratio_column, one_mul]
    simp [seam]
  refine Prod.ext ?_ ?_
  · rw [← h4 γ s, ← h4 γ' s']
    exact Fintype.prod_congr _ _ fun y ↦ h _ (h2 y)
  · rw [← h3 γ s, ← h3 γ' s']
    exact Fintype.prod_congr _ _ fun x ↦ h _ (h1 x)

/-- **Local operators do not connect different flux sectors.** -/
theorem dot_localOperator_eq_zero (hR : ∀ e ∈ R, IsBulkLink e)
    (a : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ) {γ γ' : Dual G × Dual G} (hγ : γ ≠ γ')
    (φ φ' : (ZMod L × ZMod L → Dual G) → ℂ) :
    dot (dualMap γ φ) (localOperator R a (dualMap γ' φ')) = 0 := by
  classical
  rw [dot_localOperator]
  refine sum_eq_zero fun x _ ↦ sum_eq_zero fun h _ ↦ ?_
  rw [sum_outside, sum_eq_zero, mul_zero]
  refine fun s _ ↦ sum_eq_zero fun s' _ ↦ ?_
  rw [ite_eq_right fun h' ↦ hγ (eq_of_linkChar_eq hR h'), mul_zero]

/-! ### One sector -/

theorem ratio_mul_mul (s t : ZMod L × ZMod L → Dual G) (e : TorusLink L L) :
    ratio (s * t) e = ratio s e * ratio t e := by
  unfold ratio
  split_ifs <;> simp only [Pi.mul_apply, mul_inv] <;> exact mul_mul_mul_comm _ _ _ _

theorem linkChar_of_isBulkLink {e : TorusLink L L} (h : IsBulkLink e) (γ : Dual G × Dual G)
    (s : ZMod L × ZMod L → Dual G) : linkChar γ s e = ratio s e := by
  obtain ⟨h1, h2⟩ := isBulkLink_ne_zero h
  simp [linkChar, seam, h1, h2]

theorem norm_chr (χ : Dual G) (g : G) : ‖chr χ g‖ = 1 := by
  have h1 : (starRingEnd ℂ) (chr χ g) * chr χ g = 1 := by
    rw [conj_chr, mul_comm, chr_mul_chr_inv]
  have h2 := congrArg norm h1
  rw [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [norm_nonneg (chr χ g)]

variable (G) in
open scoped Classical in
/-- The configurations with the ratio one outside of `R`. -/
def innerShifts (R : Finset (TorusLink L L)) : Finset (ZMod L × ZMod L → Dual G) :=
  univ.filter fun t ↦ ∀ e ∉ R, ratio t e = 1

theorem card_innerShifts_le (R : Finset (TorusLink L L)) :
    (innerShifts G R).card ≤ Fintype.card G ^ (R.card + 1) := by
  classical
  have h1 : (innerShifts G R).card ≤
      (univ : Finset (Dual G × ({e // e ∈ R} → Dual G))).card := by
    refine card_le_card_of_injOn (fun t ↦ (t 0, fun e ↦ ratio t e)) (fun _ _ ↦ mem_univ _)
      fun t ht t' ht' h ↦ ?_
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
    have h4 : ratio t' = ratio t := funext fun e ↦ by
      by_cases he : e ∈ R
      · exact (congrFun h3 ⟨e, he⟩).symm
      · rw [(mem_filter.1 ht).2 e he, (mem_filter.1 ht').2 e he]
    obtain ⟨k, rfl⟩ := ratio_eq_iff.1 h4
    have h5 : k = 1 := by
      have h6 : t 0 = k * t 0 := h2
      exact mul_eq_right.1 h6.symm
    funext v
    rw [h5, one_mul]
  refine h1.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, card_dual, Fintype.card_coe, pow_succ']

open scoped Classical in
/-- The phase of the ratios in `R`. -/
def innerPhase (x h : {e // e ∈ R} → G) (t : ZMod L × ZMod L → Dual G)
    (ρ : {e // e ∈ R} → Dual G) : ℂ :=
  ∏ e, (starRingEnd ℂ) (chr (ρ e) (x e)) * chr (ρ e * ratio t e) (h e)

theorem norm_innerPhase (x h : {e // e ∈ R} → G) (t : ZMod L × ZMod L → Dual G)
    (ρ : {e // e ∈ R} → Dual G) : ‖innerPhase x h t ρ‖ = 1 := by
  rw [innerPhase, norm_prod]
  exact prod_eq_one fun e _ ↦ by rw [norm_mul, RCLike.norm_conj, norm_chr, norm_chr, one_mul]

open scoped Classical in
/-- The indicator function of given ratios in `R`. -/
def ratioInd (ρ : {e // e ∈ R} → Dual G) (s : ZMod L × ZMod L → Dual G) : ℝ :=
  if (fun e : {e // e ∈ R} ↦ ratio s e) = ρ then 1 else 0

/-- **The sum over the links outside of `R`, in one sector.** -/
theorem sum_outside_self (hR : ∀ e ∈ R, IsBulkLink e) (γ : Dual G × Dual G)
    (φ : (ZMod L × ZMod L → Dual G) → ℝ) (x h : {e // e ∈ R} → G) :
    ∑ y, (starRingEnd ℂ) (dualMap γ (fun s ↦ (φ s : ℂ)) (join R x y)) *
        dualMap γ (fun s ↦ (φ s : ℂ)) (join R h y) =
      (Fintype.card G : ℂ) ^ Fintype.card {e // e ∉ R} * ∑ t ∈ innerShifts G R,
        ∑ ρ : {e // e ∈ R} → Dual G, innerPhase x h t ρ *
          ((∑ s, ratioInd ρ s * (φ (s * t) * φ s) : ℝ) : ℂ) := by
  classical
  rw [sum_outside]
  calc _ = ∑ s, ∑ t, (φ s : ℂ) * φ (s * t) * innerPhase x h t (fun e ↦ ratio s e) *
        if ∀ e ∉ R, ratio t e = 1 then (Fintype.card G : ℂ) ^ Fintype.card {e // e ∉ R} else 0 := by
        refine sum_congr rfl fun s _ ↦ (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t ↦ ?_).symm
        have h1 : (∀ e ∉ R, linkChar γ s e = linkChar γ (s * t) e) ↔ ∀ e ∉ R, ratio t e = 1 := by
          refine forall₂_congr fun e _ ↦ ?_
          rw [linkChar, linkChar, ratio_mul_mul, mul_left_inj, eq_comm, mul_eq_left]
        have h2 : innerPhase x h t (fun e ↦ ratio s e) = ∏ e : {e // e ∈ R},
            (starRingEnd ℂ) (chr (linkChar γ s e) (x e)) * chr (linkChar γ (s * t) e) (h e) := by
          refine prod_congr rfl fun e _ ↦ ?_
          rw [linkChar_of_isBulkLink (hR e e.property), linkChar_of_isBulkLink (hR e e.property),
            ratio_mul_mul]
        simp only [Equiv.coe_mulLeft, h1, h2, Complex.conj_ofReal]
    _ = _ := by
        rw [sum_comm, innerShifts, sum_filter, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        split_ifs with h1
        · rw [mul_sum]
          have h2 : ∀ s, (φ s : ℂ) * φ (s * t) * innerPhase x h t (fun e ↦ ratio s e) =
              ∑ ρ : {e // e ∈ R} → Dual G, innerPhase x h t ρ *
                ((ratioInd ρ s * (φ (s * t) * φ s) : ℝ) : ℂ) := fun s ↦ by
            rw [sum_eq_single (fun e : {e // e ∈ R} ↦ ratio s e) (fun ρ _ hρ ↦ by
              rw [ratioInd, ite_eq_right hρ.symm, zero_mul, Complex.ofReal_zero, mul_zero])
                fun h ↦ (h (mem_univ _)).elim, ratioInd, ite_eq_left rfl]
            push_cast
            ring
          simp only [h2, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun ρ _ ↦ ?_
          push_cast
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun s _ ↦ by ring
        · simp

/-- **Local operators see little of the sector.** See the module docstring. -/
theorem norm_dot_localOperator_sub_le (hR : ∀ e ∈ R, IsBulkLink e)
    {a : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ} (ha : ∀ x h, ‖a x h‖ ≤ 1)
    (γ γ' : Dual G × Dual G) {φ φ' : (ZMod L × ZMod L → Dual G) → ℝ} {ε : ℝ}
    (hε : ∀ (F : (ZMod L × ZMod L → Dual G) → ℝ) (t : ZMod L × ZMod L → Dual G), (∀ s, 0 ≤ F s) →
      (∀ s, F s ≤ 1) → (∀ s s', (∀ p, IsBulk p → s p = s' p) → F s = F s') →
        |∑ s, F s * (φ (s * t) * φ s) - ∑ s, F s * (φ' (s * t) * φ' s)| ≤ ε) :
    ‖dot (dualMap γ fun s ↦ (φ s : ℂ)) (localOperator R a (dualMap γ fun s ↦ (φ s : ℂ))) -
      dot (dualMap γ' fun s ↦ (φ' s : ℂ)) (localOperator R a (dualMap γ' fun s ↦ (φ' s : ℂ)))‖ ≤
        (Fintype.card G : ℝ) ^ (3 * R.card) *
          (Fintype.card G : ℝ) ^ (Fintype.card (TorusLink L L) + 1) * ε := by
  classical
  have hq0 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε (fun _ ↦ 0) 1 (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    fun _ _ _ ↦ rfl)
  -- the function of the ratios
  have hloc : ∀ (ρ : {e // e ∈ R} → Dual G) (t : ZMod L × ZMod L → Dual G),
      |∑ s, ratioInd ρ s * (φ (s * t) * φ s) - ∑ s, ratioInd ρ s * (φ' (s * t) * φ' s)| ≤ ε :=
    fun ρ t ↦ by
      refine hε (ratioInd ρ) t (fun s ↦ ?_) (fun s ↦ ?_) fun s s' h ↦ ?_
      · unfold ratioInd; split_ifs <;> norm_num
      · unfold ratioInd; split_ifs <;> norm_num
      · have h1 : (fun e : {e // e ∈ R} ↦ ratio s e) = fun e : {e // e ∈ R} ↦ ratio s' e :=
          funext fun e ↦ by
            obtain ⟨h2, h3⟩ := hR e e.property
            unfold ratio
            split_ifs with h4
            · rw [ite_eq_left h4] at h3
              rw [h _ h2, h _ h3]
            · rw [ite_eq_right h4] at h3
              rw [h _ h2, h _ h3]
        rw [ratioInd, ratioInd, h1]
  -- one pair of configurations in `R`
  have key : ∀ x h : {e // e ∈ R} → G,
      ‖(∑ y, (starRingEnd ℂ) (dualMap γ (fun s ↦ (φ s : ℂ)) (join R x y)) *
          dualMap γ (fun s ↦ (φ s : ℂ)) (join R h y)) -
        ∑ y, (starRingEnd ℂ) (dualMap γ' (fun s ↦ (φ' s : ℂ)) (join R x y)) *
          dualMap γ' (fun s ↦ (φ' s : ℂ)) (join R h y)‖ ≤
        (Fintype.card G : ℝ) ^ Fintype.card {e // e ∉ R} *
          ((Fintype.card G : ℝ) ^ (R.card + 1) * ((Fintype.card G : ℝ) ^ R.card * ε)) :=
      fun x h ↦ by
    rw [sum_outside_self hR, sum_outside_self hR, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_pow,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (pow_nonneg hq0 _)
    refine (sum_le_card_nsmul _ _ ((Fintype.card G : ℝ) ^ R.card * ε) fun t _ ↦ ?_).trans ?_
    · rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ε fun ρ _ ↦ ?_).trans (le_of_eq ?_))
      · rw [← mul_sub, norm_mul, norm_innerPhase, one_mul, ← Complex.ofReal_sub, Complex.norm_real]
        exact hloc ρ t
      · rw [card_univ, Fintype.card_fun, card_dual, Fintype.card_coe, nsmul_eq_mul]
        push_cast
        rfl
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_innerShifts_le R
  rw [dot_localOperator, dot_localOperator, ← sum_sub_distrib]
  set C := (Fintype.card G : ℝ) ^ Fintype.card {e // e ∉ R} *
    ((Fintype.card G : ℝ) ^ (R.card + 1) * ((Fintype.card G : ℝ) ^ R.card * ε)) with hC
  have hcard : (Fintype.card ({e // e ∈ R} → G) : ℝ) = (Fintype.card G : ℝ) ^ R.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
    push_cast
    rfl
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((Fintype.card G : ℝ) ^ R.card * C)
    fun x _ ↦ ?_).trans (le_of_eq ?_))
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C fun h _ ↦ ?_).trans (le_of_eq ?_))
    · rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha x h)).trans (key x h)
    · rw [card_univ, nsmul_eq_mul, hcard]
  · have h1 : Fintype.card (TorusLink L L) = R.card + Fintype.card {e // e ∉ R} := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      exact (Nat.add_sub_of_le (card_le_univ R)).symm
    rw [card_univ, nsmul_eq_mul, hcard, hC, h1]
    ring

end LGT.AbelianPotts

end
