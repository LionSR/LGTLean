/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldCut
import LGTLean.Net.LevelPersistence

/-!
# The lowest state of a part of the configurations stays near itself

The theory in two fields of a finite group on any finite lattice, with `N` links. Cut the
configurations of the links at the density `1/2` of the links with `g_e = 1`, as in
`LGTLean/Models/PureGauge/TwoFieldCut.lean`.

* `LGT.TwoFieldCut.norm_field_sub_le`: the Hamiltonians for two fields differ at most by
  `N |h - h'|`.
* `LGT.TwoFieldCut.exists_part_lowest`: the lowest state of a set of configurations.
* `LGT.TwoFieldCut.exists_persistent`: **at a field `h` at which the two parts have the same lowest
  energy, the lowest state `f` of each part stays near itself.** Let the intermediate densities have
  at most the part `ε` of the weight in the ground state, let `C` be the sum of all couplings, and
  let at most two levels be below `E₀ + g`, with `2 C ε < g`. If the field at the time `t` is `η t`,
  and `ψ` solves the Schrödinger equation with `ψ 0 = f`, then
  `‖ψ t - e^{-i E₀ t} f‖ ≤ 2 √(C ε / g) + 2 C ε t + N ∫₀ᵗ |η - h|`.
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

theorem norm_sub_unitPart_le (e : E)
    (f : EuclideanSpace ℂ (E → G)) : ‖f - unitPart e f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun g _ ↦ ?_
  rw [PiLp.sub_apply, unitPart_apply]
  split_ifs
  · simp
  · rw [sub_zero]

/-- **Two fields.** -/
theorem norm_field_sub_le (Λ : Lattice V E) (plaq : P → Σ x, Λ.Path x x) (a b J h h' : ℝ)
    (f : EuclideanSpace ℂ (E → G)) :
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
  have hn : ∀ f : EuclideanSpace ℂ (E → G),
      ‖f‖ ^ 2 = ∑ g, (f g).re ^ 2 + ∑ g, (f g).im ^ 2 := fun f ↦ by
    rw [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hE : ∀ f : EuclideanSpace ℂ (E → G), RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ =
      totalCoupling V E P a b J h * ‖f‖ ^ 2 -
        (form (eventMatrix Λ plaq a b J h) (fun g ↦ (f g).re) +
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

/-! ### The persistence -/

open scoped Classical in
/-- **The lowest state of each part persists** at a field at which the two parts have the same
lowest energy. -/
theorem exists_persistent [Nontrivial G] {D : ℕ} {ε g : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hD : 1 ≤ D) (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D)
    (hDE : 4 * D ≤ Fintype.card E) (hε0 : 0 ≤ ε)
    (hε : ∀ (l : ℝ) (Ω : (E → G) → ℝ), (∀ g, 0 < Ω g) →
      eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω →
        ∑ g with g ∈ middle G E 4, Ω g ^ 2 ≤ ε * ∑ g, Ω g ^ 2)
    (hcut : cutTop (eventMatrix Λ plaq a b J h) (low G E) =
      cutTop (eventMatrix Λ plaq a b J h) (high G E))
    (htwo : ∀ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h E₀ f →
      ∀ W : Submodule ℂ (EuclideanSpace ℂ (E → G)), (∀ f ∈ W, f ≠ 0 →
        RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ < (E₀ + g) * ‖f‖ ^ 2) →
      Module.finrank ℂ W ≤ 2)
    (hcost : 2 * (totalCoupling V E P a b J h * ε) < g) :
    ∃ E₀ : ℝ, (∃ f₀, IsLowestTwoField (G := G) Λ plaq a b J h E₀ f₀) ∧
      ∀ A : Set (E → G), A = low G E ∨ A = high G E →
        ∃ f : EuclideanSpace ℂ (E → G), ‖f‖ = 1 ∧ (∀ g ∉ A, f g = 0) ∧
          (∀ f' : EuclideanSpace ℂ (E → G), (∀ g ∉ A, f' g = 0) →
            RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ * ‖f'‖ ^ 2 ≤
              RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ) ∧
          ∀ η : ℝ → ℝ, Continuous η → ∀ ψ : ℝ → EuclideanSpace ℂ (E → G),
            (∀ t, HasDerivAt ψ (-Complex.I • twoFieldHamiltonian Λ plaq a b J (η t) (ψ t)) t) →
            ψ 0 = f → ∀ t : ℝ, 0 ≤ t → ∀ B : ℝ,
            B = 2 * √(totalCoupling V E P a b J h * ε / g) +
              2 * (totalCoupling V E P a b J h * ε) * t +
                Fintype.card E * ∫ x in (0 : ℝ)..t, |η x - h| →
            ‖ψ t - Complex.exp (-(Complex.I * E₀ * t)) • f‖ ≤ B ∧
              ∑ g with g ∉ A, ‖ψ t g‖ ^ 2 ≤ B ^ 2 := by
  have hA0 : (low G E).Nonempty := low_nonempty
  have hB0 : (high G E).Nonempty := high_nonempty (by omega)
  have hAB : Disjoint (low G E) (high G E) := Set.disjoint_left.2 fun _ h h' ↦ h' h
  obtain ⟨l, Ω, hΩ, hl⟩ : ∃ (l : ℝ) (Ω : (E → G) → ℝ), (∀ g, 0 < Ω g) ∧
      eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω := exists_pos_eigenvector ha hb hJ hh
  have hlo := isLowest_realState ha.le hb hJ hh hΩ hl
  set c := totalCoupling V E P a b J h * ε with hc
  have hc0 : 0 ≤ c := mul_nonneg (by unfold totalCoupling; positivity) hε0
  have hg0 : 0 < g := by linarith
  have h5 : ∀ A : Set (E → G), A = low G E ∨ A = high G E →
      l - c ≤ cutTop (eventMatrix Λ plaq a b J h) A := by
    rcases (parts_cutTop ha.le hb hJ hh hD hv hDE hΩ hl (hε l Ω hΩ hl)).2.2 with h4 | h4 <;>
      rintro A (rfl | rfl)
    exacts [h4, h4.trans_eq hcut, h4.trans_eq hcut.symm, h4]
  obtain ⟨W, hW, hWl⟩ :=
    exists_plane ha hb hJ hh hΩ hl hA0 hB0 hAB (h5 _ (.inl rfl)) (h5 _ (.inr rfl))
  refine ⟨_, ⟨_, hlo⟩, fun A hA ↦ ?_⟩
  have hne : A.Nonempty := by rcases hA with rfl | rfl <;> assumption
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_part_lowest (Λ := Λ) (plaq := plaq) (a := a) (b := b)
    (J := J) (h := h) hne
  refine ⟨f, hf1, hf2, by rw [hf3]; exact hf4, fun η hη ψ hψ h0 t ht B hB ↦ ?_⟩
  have h1 := LevelPersistence.norm_persist_le (isSymmetric_twoFieldHamiltonian (G := G) Λ plaq
    a b J h) hlo.lowest hcost (by positivity) hW hWl (htwo _ _ hlo) hf1
    (ε := c) (hf3.trans_le (by linarith [h5 A hA]))
    (A := fun t ↦ twoFieldHamiltonian Λ plaq a b J (η t))
    (fun t ↦ isSymmetric_twoFieldHamiltonian (G := G) Λ plaq a b J (η t))
    (r := fun t ↦ Fintype.card E * |η t - h|) (by fun_prop)
    (fun t x ↦ norm_field_sub_le Λ plaq a b J (η t) h x) (fun t ↦ by positivity) hψ h0 ht
  rw [intervalIntegral.integral_const_mul, ← hB] at h1
  exact ⟨h1, (sum_notMem_le hf2 _).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)⟩

end LGT.TwoFieldCut

end
