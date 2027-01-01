/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# The energy of a seam at the critical coupling, if the even states have a gap

The quantum Ising model on `(ℤ/L)²`, `L` odd. Suppose that the finite criterion fails for all
couplings `a' > a`; this holds at the critical coupling. If the even states have a gap `g` at `a`
that does not depend on `L`, then the energy of antiperiodic boundary conditions is larger than
`C L e^{-cL}` for all constants `C`, `c > 0` and all large odd `L`
(`LGT.Ising.eventually_lt_seam_energy`).

*Proof.* For `|a' - a| ≤ δ` the ground states at `a` and `a'` differ by `O(L² δ/g)` in the square of
the norm (`LGT.Ising.HasEvenGap.one_sub_overlap_le`), and the even states have at `a'` a gap of at
least `g/2`. By `LGT.Ising.pow_le_groundPair` at `a' > a` all pairs of spins have at `a'`, and with
a small `δ` also at `a₁ = a - δ`, a correlation of at least `κ`. Then
`LGT.Ising.sectorEigenvalue_le_of_order` between `a₁` and `a` bounds the energy of the seam from
below by a constant times `g κ⁴/L`. The time `J` of `pow_le_groundPair` is `ε L` with a small `ε`,
so `κ` is at least `e^{-ε' L}` with a small `ε'`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter LGT.FieldResponse
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l : ℕ} [NeZero l]

/-! ### Two couplings -/

section Overlap

variable {a a' b g δ : ℝ} {i₀ i₁ : (Fin 2 → ZMod l) → ℤ₂}

/-- The ground states at two couplings. -/
def overlap (l : ℕ) [NeZero l] (a a' b : ℝ) (i₀ i₁ : (Fin 2 → ZMod l) → ℤ₂) : ℝ :=
  (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient
    ((isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenfunction i₁) i₀

variable (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
  (hi₁ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenvalues i ≤
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenvalues i₁)

include hi₁ in
/-- The energy of one ground state at the other coupling. -/
theorem le_form_of_abs_sub_le (hδ : |a' - a| ≤ δ) :
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀ - 4 * l ^ 2 * δ ≤
      form (periodicMatrix l a b)
        ((isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenfunction i₁) := by
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have hM' := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b
  set v := hM.eigenfunction i₀ with hv
  set v' := hM'.eigenfunction i₁ with hv'
  have hv1 : ∑ U, v U ^ 2 = 1 := sum_eigenfunction_sq a b i₀
  have hv1' : ∑ U, v' U ^ 2 = 1 := sum_eigenfunction_sq a' b i₁
  have h1 : form (periodicMatrix l a b) v = hM.eigenvalues i₀ := by
    have h2 := hM.energy_eigenfunction i₀
    rw [← hv, hv1, mul_one] at h2
    exact h2
  have h1' : form (periodicMatrix l a' b) v' = hM'.eigenvalues i₁ := by
    have h2 := hM'.energy_eigenfunction i₁
    rw [← hv', hv1', mul_one] at h2
    exact h2
  have h3 : form (periodicMatrix l a' b) v ≤ hM'.eigenvalues i₁ := by
    have h4 := form_le_top (l := l) (a := a') (b := b)
      ⟨⟨i₁, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi₁ j⟩ v
    rwa [hv1, mul_one] at h4
  have hl : (0 : ℝ) ≤ 4 * l ^ 2 := by positivity
  rcases le_total a a' with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at hδ
    have h4 := (form_periodicMatrix_mono (l := l) (b := b) h v').1
    have h5 := (form_periodicMatrix_mono (l := l) (b := b) h v).2
    rw [hv1, mul_one] at h5
    have h6 := mul_le_mul_of_nonneg_left hδ hl
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at hδ
    have h4 := (form_periodicMatrix_mono (l := l) (b := b) h v').2
    have h5 := (form_periodicMatrix_mono (l := l) (b := b) h v).1
    rw [hv1', mul_one] at h4
    have h6 := mul_le_mul_of_nonneg_left hδ hl
    linarith

include hi₀ hi₁ in
/-- **The ground states at two couplings** are close if the even states have a gap. -/
theorem HasEvenGap.one_sub_overlap_le (h : HasEvenGap l a b g) (hb : 0 < b)
    (hδ : |a' - a| ≤ δ) : g * (1 - overlap l a a' b i₀ i₁ ^ 2) ≤ 4 * l ^ 2 * δ := by
  have heven := (twistedMatrix_top (l := l) (fun _ ↦ 1) a' hb hi₁).2
  have h1 := h.form_even_le hb hi₀ heven
  have h2 := le_form_of_abs_sub_le (i₀ := i₀) hi₁ hδ
  rw [sum_eigenfunction_sq a' b i₁, mul_one] at h1
  change _ ≤ _ - g * (1 - overlap l a a' b i₀ i₁ ^ 2) at h1
  linarith

theorem sq_groundPair_sub_le (p q : Fin 2 → ZMod l) :
    (groundPair l a b i₀ p q - groundPair l a' b i₁ p q) ^ 2 ≤
      4 * (1 - overlap l a a' b i₀ i₁ ^ 2) := by
  set v := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ with hv
  set v' := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenfunction i₁ with hv'
  have hv1 : ∑ U, v U ^ 2 = 1 := sum_eigenfunction_sq a b i₀
  have hv1' : ∑ U, v' U ^ 2 = 1 := sum_eigenfunction_sq a' b i₁
  have hs : overlap l a a' b i₀ i₁ = ∑ U, v U * v' U := rfl
  have h1 : groundPair l a b i₀ p q - groundPair l a' b i₁ p q =
      ∑ U, (pairSign p q U * (v U - v' U)) * (v U + v' U) := by
    rw [groundPair, groundPair, ← sum_sub_distrib]
    exact sum_congr rfl fun U _ ↦ by ring
  have h2 : ∑ U, (pairSign p q U * (v U - v' U)) ^ 2 = 2 - 2 * overlap l a a' b i₀ i₁ := by
    have h3 : ∀ U, (pairSign p q U * (v U - v' U)) ^ 2 = v U ^ 2 + v' U ^ 2 - 2 * (v U * v' U) :=
      fun U ↦ by rw [mul_pow, sq_pairSign]; ring
    simp only [h3, sum_sub_distrib, sum_add_distrib, ← mul_sum, hv1, hv1', hs]
    ring
  have h3 : ∑ U, (v U + v' U) ^ 2 = 2 + 2 * overlap l a a' b i₀ i₁ := by
    have h4 : ∀ U, (v U + v' U) ^ 2 = v U ^ 2 + v' U ^ 2 + 2 * (v U * v' U) := fun U ↦ by ring
    simp only [h4, sum_add_distrib, ← mul_sum, hv1, hv1', hs]
    ring
  rw [h1]
  refine (sq_sum_mul_le _ _).trans (le_of_eq ?_)
  rw [h2, h3]
  ring

/-- **The gap of the even states at a slightly larger coupling.** -/
theorem HasEvenGap.of_le (h : HasEvenGap l a b g) (hb : 0 < b) (hg : 0 < g) (haa : a ≤ a')
    (hδ : a' - a ≤ δ) (hδg : 16 * l ^ 2 * δ ≤ g) : HasEvenGap l a' b (g / 2) := by
  intro i₁ hi₁ f hf hf0
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hM.eigenvalues
  have hδ' : |a' - a| ≤ δ := by rwa [abs_of_nonneg (sub_nonneg.2 haa)]
  have h1 := h.one_sub_overlap_le hi₀ hi₁ hb hδ'
  set s := overlap l a a' b i₀ i₁ with hs
  set v := hM.eigenfunction i₀ with hv
  set v' := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenfunction i₁ with hv'
  have hv1 : ∑ U, v U ^ 2 = 1 := sum_eigenfunction_sq a b i₀
  have hv1' : ∑ U, v' U ^ 2 = 1 := sum_eigenfunction_sq a' b i₁
  have hs' : s = ∑ U, v U * v' U := rfl
  set F := ∑ U, f U ^ 2 with hF
  have hF0 : 0 ≤ F := sum_nonneg fun U _ ↦ sq_nonneg _
  -- the component of `f` along the old ground state
  have h2 : hM.realCoefficient f i₀ ^ 2 ≤ (1 - s ^ 2) * F := by
    have h3 : hM.realCoefficient f i₀ = ∑ U, (v U - s * v' U) * f U := by
      have h4 : ∑ U, v' U * f U = 0 := hf0
      have h5 : ∀ U, (v U - s * v' U) * f U = v U * f U - s * (v' U * f U) := fun U ↦ by ring
      simp only [h5, sum_sub_distrib, ← mul_sum, h4, mul_zero, sub_zero]
      rfl
    have h4 : ∑ U, (v U - s * v' U) ^ 2 = 1 - s ^ 2 := by
      have h5 : ∀ U, (v U - s * v' U) ^ 2 = v U ^ 2 + s ^ 2 * v' U ^ 2 - 2 * s * (v U * v' U) :=
        fun U ↦ by ring
      simp only [h5, sum_sub_distrib, sum_add_distrib, ← mul_sum, hv1, hv1', ← hs']
      ring
    rw [h3, ← h4]
    exact sq_sum_mul_le _ _
  have h3 := h.form_even_le hb hi₀ hf
  have h4 := (form_periodicMatrix_mono (l := l) (b := b) haa f).1
  -- the largest eigenvalues
  have h5 : hM.eigenvalues i₀ ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenvalues i₁ + 4 * l ^ 2 * δ := by
    have h6 := (form_periodicMatrix_mono (l := l) (b := b) haa v).2
    have h7 := form_le_top (l := l) (a := a') (b := b)
      ⟨⟨i₁, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi₁ j⟩ v
    have h8 := hM.energy_eigenfunction i₀
    rw [← hv, hv1, mul_one] at h8
    change form _ _ = _ at h8
    rw [hv1, mul_one] at h6 h7
    have h9 := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 4 * l ^ 2)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h2 hg.le
  have h7 := mul_le_mul_of_nonneg_right h1 hF0
  have h8 := mul_le_mul_of_nonneg_right h5 hF0
  have h9 := mul_le_mul_of_nonneg_right hδg hF0
  linarith

end Overlap

/-! ### From the ground state to the seam -/

/-- **The energy of the seam from the correlations of the ground state** at a smaller coupling. -/
theorem sectorEigenvalue_le_of_groundPair {a₁ a₂ b c : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₁ < a₂)
    (hb : 0 < b) (hc : 0 < c) {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a₁ b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a₁ b).eigenvalues i₀)
    (h : ∀ p q, c < groundPair l a₁ b i₀ p q) {Λ : ℝ}
    (hΛ : IsGreatest (Set.range (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a₂
      b).eigenvalues) Λ) {s : Fin 2 → ℤˣ} {ν : Fin 2} (hs : s ν = -1) (i) :
    sectorEigenvalue (L := l) a₂ b s i ≤ Λ - (a₂ - a₁) * (2 * c ^ 2) * l := by
  refine sectorEigenvalue_le_of_order l ha₁ ha₂ hb hc ?_ hΛ hs i
  have h1 : ∀ᶠ T : ℕ in atTop, ∀ p q, c < thermalPair l a₁ b T p q :=
    eventually_all.2 fun p ↦ eventually_all.2 fun q ↦
      (tendsto_thermalPair hb hi₀ p q).eventually_const_lt (h p q)
  filter_upwards [h1, eventually_gt_atTop 0] with T hT hT0
  have h2 : ∀ᶠ m : ℕ in atTop, ∀ p q, c < timePair l (T * (m + 1) - 1 + 1) (stepTime b m)
      (a₁ / (m + 1)) (columnEquiv l _ (p, 0)) (columnEquiv l _ (q, 0)) :=
    eventually_all.2 fun p ↦ eventually_all.2 fun q ↦
      (tendsto_timePair a₁ b hT0 p q).eventually_const_lt (hT p q)
  filter_upwards [h2] with m hm N _ hN u v huv
  have key : ∀ (N : ℕ) [NeZero N], N = T * (m + 1) - 1 + 1 → ∀ p q : Fin 2 → ZMod l,
      c < timePair l N (stepTime b m) (a₁ / (m + 1)) (pt l N p 0) (pt l N q 0) := by
    intro N _ hN p q
    subst hN
    exact hm p q
  have h3 := key N (hN.trans (time_eq hT0 m).symm) (fun μ ↦ u (some μ)) fun μ ↦ v (some μ)
  have h7 : ∀ (p q : Fin 2 → ZMod l) (z : ZMod N), timePair l N (stepTime b m) (a₁ / (m + 1))
      (pt l N p z) (pt l N q z) =
        timePair l N (stepTime b m) (a₁ / (m + 1)) (pt l N p 0) (pt l N q 0) := fun p q z ↦ by
    have h8 := timePair_add (l := l) (N := N) (stepTime b m) (a₁ / (m + 1)) p q 0 0 0 z
    rwa [add_zero, add_zero, zero_add] at h8
  have h4 := h7 (fun μ ↦ u (some μ)) (fun μ ↦ v (some μ)) (u none)
  have h5 : pt l N (fun μ ↦ u (some μ)) (u none) = u := (columnEquiv l N).apply_symm_apply u
  have h6 : pt l N (fun μ ↦ v (some μ)) (u none) = v := by
    rw [huv]
    exact (columnEquiv l N).apply_symm_apply v
  rw [h5, h6] at h4
  rw [h4]
  exact h3.le

/-- **One torus.** The energy of the seam at `a`, if the criterion fails above `a` and the even
states have a gap. -/
theorem seam_energy_ge {a β g θ : ℝ} (ha : 0 < a) (hβ : β < 0)
    (hno : ∀ a' > a, ¬ HasFiniteCriterion a' β) (hg : 0 < g) {K : ℕ} (hK : 2 ≤ K)
    (hgap : HasEvenGap (2 * K + 1) a (-(2 * β)) g) {J : ℕ} (hJ : 0 < J)
    (hgJ : Real.exp (-(g / 2 * J)) ≤ (1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2)) ^ 2 / 2)
    (hθ : 0 < θ) (hθ1 : θ ≤ Real.exp (-(2 * -(2 * β) * J)) /
      (96 * ((2 * K + 1 : ℕ) : ℝ) ^ 2 * J * (a + 2)))
    (hθ2 : θ ≤ (1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2)) ^ 2 / 2)
    (hsmall : g ≤ 256 * ((2 * K + 1 : ℕ) : ℝ) ^ 2 * min a 1) {Λ : ℝ}
    (hΛ : IsGreatest (Set.range (isHermitian_twistedMatrix (l := 2 * K + 1) (fun _ ↦ 1) a
      (-(2 * β))).eigenvalues) Λ) {s : Fin 2 → ℤˣ} {ν : Fin 2} (hs : s ν = -1) :
    ∀ i, sectorEigenvalue (L := 2 * K + 1) a (-(2 * β)) s i ≤
      Λ - g * θ ^ 32 / (2048 * ((2 * K + 1 : ℕ) : ℝ)) := by
  set l := 2 * K + 1 with hl
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
  set κ := θ ^ 8 with hκ
  have hθle : θ ≤ 1 := by
    refine hθ2.trans ?_
    have h1 : 1 / (8 * (l : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h2 : (1 / (8 * (l : ℝ) ^ 2)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hκ0 : 0 < κ := pow_pos hθ 8
  have hκ1 : κ ≤ 1 := pow_le_one₀ hθ.le hθle
  set δ := g * κ ^ 2 / (256 * (l : ℝ) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have hδ1 : δ ≤ min a 1 := by
    rw [hδ, div_le_iff₀ (by positivity)]
    have h1 : g * κ ^ 2 ≤ g := mul_le_of_le_one_right hg.le hκ2
    linarith
  have hδa : δ ≤ a := hδ1.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 := hδ1.trans (min_le_right _ _)
  have hδl : 16 * (l : ℝ) ^ 2 * δ = g * κ ^ 2 / 16 := by
    rw [hδ]
    field_simp
    norm_num
  -- the three ground states
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) (a - δ) b).eigenvalues
  obtain ⟨i₂, hi₂⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) (a + δ) b).eigenvalues
  have hgap2 : HasEvenGap l (a + δ) b (g / 2) :=
    hgap.of_le hb hg (by linarith) (δ := δ) (by linarith) (by
      rw [hδl]
      have := mul_le_of_le_one_right hg.le hκ2
      linarith)
  have hpair := pow_le_groundPair (a := a + δ) (by linarith) hβ (hno _ (by linarith)) hK hi₂ hgap2
    hJ hgJ hθ.le (hθ1.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))) hθ2
  have hdiff : ∀ {a' : ℝ} {i'}, (∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a'
      b).eigenvalues i ≤ (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a' b).eigenvalues i') →
      |a' - a| ≤ δ → ∀ p q, |groundPair l a b i₀ p q - groundPair l a' b i' p q| ≤ κ / 4 := by
    intro a' i' hi' hδ' p q
    have h1 := hgap.one_sub_overlap_le hi₀ hi' hb hδ'
    have h2 := sq_groundPair_sub_le (l := l) (a := a) (a' := a') (b := b) (i₀ := i₀) (i₁ := i') p q
    refine abs_le_of_sq_le_sq (h2.trans ?_) (by positivity)
    have h3 : g * (4 * (1 - overlap l a a' b i₀ i' ^ 2)) ≤ g * (κ / 4) ^ 2 := by linarith
    exact le_of_mul_le_mul_left h3 hg
  intro i
  have h1 := sectorEigenvalue_le_of_groundPair (l := l) (a₁ := a - δ) (a₂ := a) (c := κ / 4)
    (by linarith) (by linarith) hb (by positivity) hi₁ (fun p q ↦ by
      have h2 := hdiff hi₁ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]) p q
      have h3 := hdiff hi₂ (by rw [add_sub_cancel_left, abs_of_pos hδ0]) p q
      have h4 := hpair p q
      rw [abs_le] at h2 h3
      have h5 : κ ≤ groundPair l (a + δ) b i₂ p q := h4
      linarith [h2.1, h2.2, h3.1, h3.2]) hΛ hs i
  refine h1.trans (le_of_eq ?_)
  rw [sub_sub_cancel, hδ, hκ]
  field_simp
  ring

/-- Powers against an exponential. -/
theorem eventually_pow_mul_exp_lt (n : ℕ) {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ n * Real.exp (-(c * L)) < D := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop n hc).bound (c := D / 2) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1] with L h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have := Real.exp_pos (c * L)
  nlinarith

set_option maxRecDepth 2000 in
/-- **The energy of a seam is not exponentially small** if the finite criterion fails above `a` and
the even states have a gap at `a`, for all large odd `L`. -/
theorem eventually_lt_seam_energy {a β g c : ℝ} (C : ℝ) (ha : 0 < a) (hβ : β < 0)
    (hno : ∀ a' > a, ¬ HasFiniteCriterion a' β) (hg : 0 < g) (hc : 0 < c) :
    ∀ᶠ K : ℕ in atTop, HasEvenGap (2 * K + 1) a (-(2 * β)) g → ∀ Λ : ℝ,
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := 2 * K + 1) (fun _ ↦ 1) a
        (-(2 * β))).eigenvalues) Λ → ∀ (s : Fin 2 → ℤˣ) (ν : Fin 2), s ν = -1 → ∀ i,
          sectorEigenvalue (L := 2 * K + 1) a (-(2 * β)) s i <
            Λ - C * (2 * K + 1 : ℕ) * Real.exp (-(c * (2 * K + 1 : ℕ))) := by
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  set ε := min 1 (c / (128 * b)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : 64 * b * ε ≤ c / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (c / (128 * b)))
      (by positivity : 0 ≤ 64 * b)
    refine h1.trans (le_of_eq ?_)
    field_simp
    norm_num
  set A := Real.exp (-(2 * b)) / (192 * (a + 2)) with hA
  have hA0 : 0 < A := by positivity
  have hlim : Tendsto (fun K : ℕ ↦ 2 * K + 1) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ by omega : ∀ K, K ≤ 2 * K + 1) tendsto_id
  have e1 := hlim.eventually (eventually_pow_mul_exp_lt 4 (c := g / 2 * ε) (D := 1 / 128)
    (by positivity) (by norm_num))
  have e2 := hlim.eventually (eventually_pow_mul_exp_lt 130 (c := c / 2)
    (D := g * A ^ 32 / (2048 * (|C| + 1))) (by positivity) (by positivity))
  have e3 := (tendsto_natCast_atTop_atTop.comp hlim).eventually
    (eventually_ge_atTop (max 1 (g / (256 * min a 1))))
  filter_upwards [e1, e2, e3, eventually_ge_atTop 2] with K h1 h2 h3 hK hgap Λ hΛ s ν hs i
  set l : ℝ := ((2 * K + 1 : ℕ) : ℝ) with hl
  have hl1 : 1 ≤ l := (le_max_left _ _).trans h3
  have hl2 : g / (256 * min a 1) ≤ l := (le_max_right _ _).trans h3
  have hl0 : 0 < l := by linarith
  have hm0 : 0 < min a 1 := lt_min ha one_pos
  set J := ⌊ε * l⌋₊ + 1 with hJ
  have hJ1 : ε * l ≤ J := by
    rw [hJ]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hJ2 : (J : ℝ) ≤ ε * l + 1 := by
    rw [hJ]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ ε * l)]
  have hJl : (J : ℝ) ≤ 2 * l := by
    linarith only [hJ2, hl1, mul_le_mul_of_nonneg_right hε1 hl0.le]
  set θ := A * Real.exp (-(2 * b * ε * l)) / l ^ 4 with hθ
  have hθ0 : 0 < θ := by positivity
  have hτ : (1 / (8 * l ^ 2)) ^ 2 / 2 = 1 / 128 / l ^ 4 := by
    field_simp
    norm_num
  have hl4 : 0 < l ^ 4 := by positivity
  have h4 := seam_energy_ge ha hβ hno hg hK hgap (J := J) (Nat.succ_pos _) (θ := θ) (by
      rw [← hl, hτ, le_div_iff₀ hl4]
      have h5 : Real.exp (-(g / 2 * J)) ≤ Real.exp (-(g / 2 * ε * l)) :=
        Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hJ1 hg.le])
      have h6 := mul_le_mul_of_nonneg_right h5 hl4.le
      rw [mul_comm (Real.exp (-(g / 2 * ε * l)))] at h6
      exact h6.trans h1.le) hθ0 (by
      rw [← hl, ← hbdef]
      have hJ0 : (0 : ℝ) < J := by positivity
      have h5 : Real.exp (-(2 * b)) * Real.exp (-(2 * b * ε * l)) ≤ Real.exp (-(2 * b * J)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hJ2 hb.le])
      have h6 : θ = Real.exp (-(2 * b)) * Real.exp (-(2 * b * ε * l)) /
          (192 * (a + 2) * l ^ 4) := by
        rw [hθ, hA]
        field_simp
      rw [h6]
      refine div_le_div₀ (Real.exp_pos _).le h5 (by positivity) ?_
      have h7 : 96 * l ^ 2 * J * (a + 2) ≤ 96 * l ^ 2 * (2 * l) * (a + 2) := by gcongr
      refine h7.trans ?_
      have h8 : l ^ 3 ≤ l ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a + 2)]) (by
      rw [← hl, hτ, hθ]
      refine div_le_div_of_nonneg_right ?_ hl4.le
      have h5 : Real.exp (-(2 * b * ε * l)) ≤ 1 := Real.exp_le_one_iff.2 (by
        rw [neg_nonpos]; positivity)
      have h6 : A ≤ 1 / 128 := by
        rw [hA, div_le_iff₀ (by positivity)]
        have h7 : Real.exp (-(2 * b)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith
      calc _ ≤ A * 1 := mul_le_mul_of_nonneg_left h5 hA0.le
        _ ≤ _ := by linarith) (by
      rw [← hl]
      rw [div_le_iff₀ (by positivity)] at hl2
      have h5 : l ≤ l ^ 2 := by nlinarith only [hl1]
      linarith only [hl2, mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 256 * min a 1)]) hΛ hs i
  refine h4.trans_lt (sub_lt_sub_left ?_ Λ)
  rw [← hl]
  -- the comparison of the exponentials
  have h5 : θ ^ 32 = A ^ 32 * Real.exp (-(64 * b * ε * l)) / l ^ 128 := by
    rw [hθ, div_pow, mul_pow, ← Real.exp_natCast_mul, ← pow_mul]
    congr 3
    push_cast
    ring
  have h6 : Real.exp (-(c / 2 * l)) ≤ Real.exp (-(64 * b * ε * l)) :=
    Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right hεc hl0.le])
  have h7 : Real.exp (-(c * l)) = Real.exp (-(c / 2 * l)) * Real.exp (-(c / 2 * l)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE := Real.exp_pos (-(c / 2 * l))
  have hC : 0 < |C| + 1 := by positivity
  rw [lt_div_iff₀ (by positivity)] at h2
  rw [h5, lt_div_iff₀ (by positivity)]
  have h8 : g * (A ^ 32 * Real.exp (-(c / 2 * l)) / l ^ 128) ≤
      g * (A ^ 32 * Real.exp (-(64 * b * ε * l)) / l ^ 128) := by gcongr
  refine lt_of_lt_of_le ?_ h8
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), h7]
  have h9 : C * l * (Real.exp (-(c / 2 * l)) * Real.exp (-(c / 2 * l))) * (2048 * l) * l ^ 128 =
      C * (l ^ 130 * Real.exp (-(c / 2 * l)) * 2048 * Real.exp (-(c / 2 * l))) := by ring
  rw [h9]
  have h10 : C * (l ^ 130 * Real.exp (-(c / 2 * l)) * 2048 * Real.exp (-(c / 2 * l))) ≤
      (|C| + 1) * (l ^ 130 * Real.exp (-(c / 2 * l)) * 2048 * Real.exp (-(c / 2 * l))) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  refine h10.trans_lt ?_
  have h11 := mul_lt_mul_of_pos_right h2 hE
  calc _ = l ^ 130 * Real.exp (-(c / 2 * l)) * (2048 * (|C| + 1)) * Real.exp (-(c / 2 * l)) := by
        ring
    _ < g * A ^ 32 * Real.exp (-(c / 2 * l)) := h11
    _ = _ := by ring

end LGT.Ising

end
