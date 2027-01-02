/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldCut
import LGTLean.Net.LevelPersistence

/-!
# At a crossing each of the two parts persists for a long time

The theory in two fields of a finite group on any finite lattice with `N` links. Cut the
configurations of the links at the density `1/2` of the links equal to one: few of them
(confinement) or most of them (the Higgs regime).

* `LGT.TwoFieldCut.norm_field_sub_le`: the Hamiltonians for two fields differ at most by
  `N |h - h'|`.
* `LGT.TwoFieldCut.exists_part_lowest`: the lowest state of a part of the configurations.
* `LGT.TwoFieldCut.IsCrossing.persistence`: **let `h` be a crossing with the error `δ`, and let at
  most two levels be below `E₀ + g`, `2 δ < g`. Then the lowest state `f` of each of the two parts
  stays near itself**: if the field at the time `t` is `η t`, and `ψ` is a solution of the
  Schrödinger equation with `ψ 0 = f`, then
  `‖ψ t - e^{-i E₀ t} f‖ ≤ 2 √(δ/g) + 2 δ t + N ∫₀ᵗ |η - h|`. The weight of the other part in `ψ t`
  is at most the square of this.

This is not a statement on a passage from one side of a transition to the other, and not one for the
infinite volume.
-/

open Finset Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LGT.TwoFieldCut

open GroupElement CutLevels

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x} {a b J h : ℝ}

/-! ### The change of the field -/

theorem norm_sub_unitPart_le (e : E) (f : EuclideanSpace ℂ (E → G)) :
    ‖f - unitPart e f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun g _ ↦ ?_
  rw [PiLp.sub_apply, unitPart_apply]
  split_ifs
  · simp
  · rw [sub_zero]

/-- **Two fields.** -/
theorem norm_field_sub_le (h h' : ℝ) (f : EuclideanSpace ℂ (E → G)) :
    ‖twoFieldHamiltonian Λ plaq a b J h f - twoFieldHamiltonian Λ plaq a b J h' f‖ ≤
      Fintype.card E * |h - h'| * ‖f‖ := by
  have h1 : twoFieldHamiltonian Λ plaq a b J h f - twoFieldHamiltonian Λ plaq a b J h' f =
      ((h - h' : ℝ) : ℂ) • ∑ e, (f - unitPart e f) := by
    simp only [twoFieldHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    push_cast
    rw [sub_smul]
    abel
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑ e : E, (f - unitPart e f)‖ ≤ Fintype.card E * ‖f‖ := by
    refine (norm_sum_le_of_le _ fun e _ ↦ norm_sub_unitPart_le e f).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ |h - h'| * (Fintype.card E * ‖f‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

/-! ### The lowest state of a part -/

/-- **The lowest state of a part of the configurations.** -/
theorem exists_part_lowest {A : Set (E → G)} (hA : A.Nonempty) :
    ∃ f : EuclideanSpace ℂ (E → G), ‖f‖ = 1 ∧ (∀ g ∉ A, f g = 0) ∧
      RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ =
        totalCoupling V E P a b J h - cutTop (eventMatrix Λ plaq a b J h) A ∧
      ∀ f' : EuclideanSpace ℂ (E → G), (∀ g ∉ A, f' g = 0) →
        (totalCoupling V E P a b J h - cutTop (eventMatrix Λ plaq a b J h) A) * ‖f'‖ ^ 2 ≤
          RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ := by
  classical
  obtain ⟨v, hv, h1, -⟩ := exists_cutTop (eventMatrix Λ plaq a b J h) hA
  have hn : ∀ f : EuclideanSpace ℂ (E → G), ‖f‖ ^ 2 = ∑ g, (f g).re ^ 2 + ∑ g, (f g).im ^ 2 :=
    fun f ↦ by
      rw [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
  have hE : ∀ f : EuclideanSpace ℂ (E → G),
      RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ = totalCoupling V E P a b J h *
        ‖f‖ ^ 2 - (form (eventMatrix Λ plaq a b J h) (fun g ↦ (f g).re) +
          form (eventMatrix Λ plaq a b J h) fun g ↦ (f g).im) := fun f ↦ by
    refine (re_inner_twoFieldHamiltonian (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J)
      (h := h) f).trans ?_
    simp only [form, sum_add_distrib]
  have hv1 : ‖realState v‖ ^ 2 = 1 := by
    rw [hn]
    simp [realState, hv.1]
  refine ⟨realState v, ?_, fun g hg ↦ by simp [realState, hv.2 g hg], ?_, fun f' hf' ↦ ?_⟩
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv1
  · rw [hE, hv1, ← h1]
    have h2 : form (eventMatrix Λ plaq a b J h) (fun g ↦ ((realState v) g).im) = 0 := by
      simp [form, realState]
    have h3 : (fun g ↦ ((realState v) g).re) = v := by
      funext g
      simp [realState]
    rw [h2, h3]
    ring
  · rw [hE]
    have h2 := form_le (eventMatrix Λ plaq a b J h) hA (u := fun g ↦ (f' g).re)
      fun g hg ↦ by simp [hf' g hg]
    have h3 := form_le (eventMatrix Λ plaq a b J h) hA (u := fun g ↦ (f' g).im)
      fun g hg ↦ by simp [hf' g hg]
    have h4 := hn f'
    rw [h4]
    linarith

omit [Group G] [DecidableEq G] in
open scoped Classical in
/-- The weight of the other part. -/
theorem sum_notMem_le {A : Set (E → G)} {f ψ : EuclideanSpace ℂ (E → G)}
    (hf : ∀ g ∉ A, f g = 0) (c : ℂ) :
    ∑ g with g ∉ A, ‖ψ g‖ ^ 2 ≤ ‖ψ - c • f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (le_of_eq (sum_congr rfl fun g hg ↦ ?_))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ ↦ sq_nonneg _)
  rw [PiLp.sub_apply, PiLp.smul_apply, hf g (mem_filter.1 hg).2, smul_zero, sub_zero]

/-! ### Persistence -/

variable (G Λ plaq a b J h) in
open scoped Classical in
/-- **Each of the two parts persists at the field `h`**, with the error `δ` and the gap `g`: the
lowest state `f` of a part changes only slowly, also for a field `η` that depends on the time. -/
def Persists (δ g : ℝ) : Prop :=
  ∃ E₀ : ℝ, (∃ f₀ : EuclideanSpace ℂ (E → G), IsLowestTwoField Λ plaq a b J h E₀ f₀) ∧
    ∀ A : Set (E → G), A = low G E ∨ A = high G E →
      ∃ f : EuclideanSpace ℂ (E → G), ‖f‖ = 1 ∧ (∀ g ∉ A, f g = 0) ∧
        (∀ f' : EuclideanSpace ℂ (E → G), (∀ g ∉ A, f' g = 0) →
          RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ * ‖f'‖ ^ 2 ≤
            RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ) ∧
        ∀ η : ℝ → ℝ, Continuous η → ∀ ψ : ℝ → EuclideanSpace ℂ (E → G),
          (∀ t, HasDerivAt ψ
            (-Complex.I • twoFieldHamiltonian Λ plaq a b J (η t) (ψ t)) t) →
          ψ 0 = f → ∀ t : ℝ, 0 ≤ t → ∀ B : ℝ,
          B = 2 * √(δ / g) + 2 * δ * t + Fintype.card E * ∫ x in (0 : ℝ)..t, |η x - h| →
          ‖ψ t - Complex.exp (-(Complex.I * E₀ * t)) • f‖ ≤ B ∧
            ∑ g with g ∉ A, ‖ψ t g‖ ^ 2 ≤ B ^ 2

/-- **Each of the two parts persists at a crossing.** -/
theorem IsCrossing.persistence [Nontrivial G] {δ g : ℝ} (H : IsCrossing G Λ plaq a b J h δ)
    (hE : 0 < Fintype.card E) (hδ : 0 ≤ δ) (hg : 2 * δ < g)
    (htwo : ∀ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h E₀ f →
      ∀ W : Submodule ℂ (EuclideanSpace ℂ (E → G)),
        (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ <
          (E₀ + g) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2) : Persists G Λ plaq a b J h δ g := by
  classical
  obtain ⟨hcut, E₀, f₀, hf₀, hpart, W, hW, hWl⟩ := H
  refine ⟨E₀, ⟨f₀, hf₀⟩, fun A hA ↦ ?_⟩
  have hne : A.Nonempty := by
    rcases hA with rfl | rfl
    exacts [low_nonempty, high_nonempty hE]
  have hEA : totalCoupling V E P a b J h - cutTop (eventMatrix Λ plaq a b J h) A ≤ E₀ + δ := by
    rcases hA with rfl | rfl
    · exact hpart
    · rw [← hcut]
      exact hpart
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_part_lowest (Λ := Λ) (plaq := plaq) (a := a) (b := b)
    (J := J) (h := h) hne
  refine ⟨f, hf1, hf2, by rw [hf3]; exact hf4, fun η hη ψ hψ h0 t ht B hB ↦ ?_⟩
  have h1 := LevelPersistence.norm_persist_le
    (isSymmetric_twoFieldHamiltonian (G := G) Λ plaq a b J h) hf₀.lowest hg (by positivity) hW hWl
    (htwo E₀ f₀ hf₀) hf1 (hf3.trans_le hEA) (A := fun t ↦ twoFieldHamiltonian Λ plaq a b J (η t))
    (fun t ↦ isSymmetric_twoFieldHamiltonian (G := G) Λ plaq a b J (η t))
    (r := fun t ↦ Fintype.card E * |η t - h|) (by fun_prop)
    (fun t x ↦ norm_field_sub_le (η t) h x) (fun t ↦ by positivity) hψ h0 ht
  rw [intervalIntegral.integral_const_mul, ← hB] at h1
  exact ⟨h1, (sum_notMem_le hf2 _).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)⟩

end LGT.TwoFieldCut

end
