/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldRounding
import LGTLean.Net.LevelPersistence

/-!
# At the crossing each regime persists for an exponentially long time

The theory in two fields of a finite group of large order on the `L × L` torus, `L = 2 ℓ`, at the
field `h_L` of `LGT.GroupElement.exists_rounded_transition`. Cut the configurations of the links at
the density `1/2` of the links equal to one: few of them (confinement) or most of them (the Higgs
regime).

* `LGT.GroupElement.norm_field_sub_le`: the Hamiltonians for two fields differ at most by
  `2 L² |h - h'|`.
* `LGT.GroupElement.exists_persistent_regimes`: **the lowest state `f` of each of the two parts
  stays near itself**: if the field at the time `t` is `η t`, and `ψ` is a solution of the
  Schrödinger equation with `ψ 0 = f`, then
  `‖ψ t - e^{-i E₀ t} f‖ ≤ 2 √(ε/g) + 2 ε t + 2 L² ∫₀ᵗ |η - h_L|`, with `g = s / (2 ^ 18 K)` and
  `ε = 3 (2 a + b + J + 2 h_L) L⁴ e^{-L/16}`. The weight of the other part in `ψ t` is at most the
  square of this.

So at the field `h_L` itself a state of one regime stays there for times much shorter than `1/ε`,
which is exponentially large in `L`. This is not a statement on a passage from one side of the
transition to the other, and not one for the infinite volume.

The couplings satisfy `s ≤ a, b, J`, `a, J ≤ K s` and `s ≤ K (2 a - b)`, and the order of the group
is at least a number that depends on `K` only.
-/

open Finset Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells CutLevels

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L] {a b J h : ℝ}

/-! ### The change of the field -/

theorem norm_sub_unitPart_le (e : (ZMod L × ZMod L) × Bool)
    (f : EuclideanSpace ℂ (LinkConf G L)) : ‖f - unitPart e f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun g _ ↦ ?_
  rw [PiLp.sub_apply, unitPart_apply]
  split_ifs
  · simp
  · rw [sub_zero]

/-- **Two fields.** -/
theorem norm_field_sub_le (h h' : ℝ) (f : EuclideanSpace ℂ (LinkConf G L)) :
    ‖torusTwoFieldHamiltonian G L a b J h f - torusTwoFieldHamiltonian G L a b J h' f‖ ≤
      2 * (L : ℝ) ^ 2 * |h - h'| * ‖f‖ := by
  have h1 : torusTwoFieldHamiltonian G L a b J h f - torusTwoFieldHamiltonian G L a b J h' f =
      ((h - h' : ℝ) : ℂ) • ∑ e, (f - unitPart e f) := by
    simp only [twoFieldHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    push_cast
    rw [sub_smul]
    abel
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑ e : (ZMod L × ZMod L) × Bool, (f - unitPart e f)‖ ≤ 2 * (L : ℝ) ^ 2 * ‖f‖ := by
    refine (norm_sum_le_of_le _ fun e _ ↦ norm_sub_unitPart_le e f).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  calc _ ≤ |h - h'| * (2 * (L : ℝ) ^ 2 * ‖f‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

/-! ### The lowest state of a part -/

/-- **The lowest state of a part of the configurations.** -/
theorem exists_part_lowest {A : Set (LinkConf G L)} (hA : A.Nonempty) :
    ∃ f : EuclideanSpace ℂ (LinkConf G L), ‖f‖ = 1 ∧ (∀ g ∉ A, f g = 0) ∧
      RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ =
        linkConstant L a b J h - cutTop (linkMatrix G L a b J h) A ∧
      ∀ f' : EuclideanSpace ℂ (LinkConf G L), (∀ g ∉ A, f' g = 0) →
        (linkConstant L a b J h - cutTop (linkMatrix G L a b J h) A) * ‖f'‖ ^ 2 ≤
          RCLike.re ⟪f', torusTwoFieldHamiltonian G L a b J h f'⟫_ℂ := by
  obtain ⟨v, hv, h1, -⟩ := exists_cutTop (linkMatrix G L a b J h) hA
  have hn : ∀ f : EuclideanSpace ℂ (LinkConf G L),
      ‖f‖ ^ 2 = ∑ g, (f g).re ^ 2 + ∑ g, (f g).im ^ 2 := fun f ↦ by
    rw [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hE : ∀ f : EuclideanSpace ℂ (LinkConf G L),
      RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ = linkConstant L a b J h * ‖f‖ ^ 2 -
        (form (linkMatrix G L a b J h) (fun g ↦ (f g).re) +
          form (linkMatrix G L a b J h) fun g ↦ (f g).im) := fun f ↦ by
    refine (re_inner_twoFieldHamiltonian (Λ := squareTorus L) (plaq := squareTorusPlaquettes L)
      (a := a) (b := b) (J := J) (h := h) f).trans ?_
    simp only [form, sum_add_distrib]
  have hv1 : ‖realState v‖ ^ 2 = 1 := by
    rw [hn]
    simp [realState, hv.1]
  refine ⟨realState v, ?_, fun g hg ↦ by simp [realState, hv.2 g hg], ?_, fun f' hf' ↦ ?_⟩
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv1
  · rw [hE, hv1, ← h1]
    have h2 : form (linkMatrix G L a b J h) (fun g ↦ ((realState v) g).im) = 0 := by
      simp [form, realState]
    have h3 : (fun g ↦ ((realState v) g).re) = v := by
      funext g
      simp [realState]
    rw [h2, h3]
    ring
  · rw [hE]
    have h2 := form_le (linkMatrix G L a b J h) hA (u := fun g ↦ (f' g).re)
      fun g hg ↦ by simp [hf' g hg]
    have h3 := form_le (linkMatrix G L a b J h) hA (u := fun g ↦ (f' g).im)
      fun g hg ↦ by simp [hf' g hg]
    have h4 := hn f'
    rw [h4]
    linarith

open scoped Classical in
/-- The weight of the other part. -/
theorem sum_notMem_le {A : Set (LinkConf G L)} {f ψ : EuclideanSpace ℂ (LinkConf G L)}
    (hf : ∀ g ∉ A, f g = 0) (c : ℂ) :
    ∑ g with g ∉ A, ‖ψ g‖ ^ 2 ≤ ‖ψ - c • f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (le_of_eq (sum_congr rfl fun g hg ↦ ?_))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ ↦ sq_nonneg _)
  rw [PiLp.sub_apply, PiLp.smul_apply, hf g (mem_filter.1 hg).2, smul_zero, sub_zero]

end Torus

open scoped Classical in
/-- **Each regime persists at the crossing** for a time that is exponentially long in `L`. -/
theorem exists_persistent_regimes {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - 1 / 128) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * (1 / 128) * (y - x)) ∧
      0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - h_c| < δ ∧
        (∀ h : ℝ, 0 ≤ h → s / (2 ^ 16 * K * (2 * ℓ) ^ 2) ≤ |h - h_L| →
          HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
        ∃ E₀ : ℝ, (∃ f₀, IsLowest (G := G) (L := 2 * ℓ) a b J h_L E₀ f₀) ∧
          ∀ A : Set (LinkConf G (2 * ℓ)), A = {g | oneCard g ≤ (2 * ℓ) ^ 2} ∨
              A = {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2} →
            ∃ f : EuclideanSpace ℂ (LinkConf G (2 * ℓ)), ‖f‖ = 1 ∧ (∀ g ∉ A, f g = 0) ∧
              (∀ f' : EuclideanSpace ℂ (LinkConf G (2 * ℓ)), (∀ g ∉ A, f' g = 0) →
                RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h_L f⟫_ℂ * ‖f'‖ ^ 2 ≤
                  RCLike.re ⟪f', torusTwoFieldHamiltonian G (2 * ℓ) a b J h_L f'⟫_ℂ) ∧
              ∀ η : ℝ → ℝ, Continuous η → ∀ ψ : ℝ → EuclideanSpace ℂ (LinkConf G (2 * ℓ)),
                (∀ t, HasDerivAt ψ
                  (-Complex.I • torusTwoFieldHamiltonian G (2 * ℓ) a b J (η t) (ψ t)) t) →
                ψ 0 = f → ∀ t : ℝ, 0 ≤ t → ∀ B : ℝ,
                B = 2 * √(cutCost ℓ a b J h_L / (s / (2 ^ 18 * K))) +
                  2 * cutCost ℓ a b J h_L * t + 2 * (2 * ℓ) ^ 2 * ∫ x in (0 : ℝ)..t, |η x - h_L| →
                ‖ψ t - Complex.exp (-(Complex.I * E₀ * t)) • f‖ ≤ B ∧
                  ∑ g with g ∉ A, ‖ψ t g‖ ^ 2 ≤ B ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := exists_rounded_levels hK
  refine ⟨max q₁ 2, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  obtain ⟨e, h_c, he, hj1, hj2, hc0, hc1, hc2⟩ :=
    hq₁ G ((le_max_left _ _).trans hG) s a b J hs hsa hsb hsJ haK hJK hab
  refine ⟨e, h_c, he, hj1, hj2, hc0, hc1, fun δ hδ ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hc2 (min δ s) (lt_min hδ hs)
  have hK0 : 0 < K := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have : Nontrivial G :=
    Fintype.one_lt_card_iff_nontrivial.1 (by have := (le_max_right _ _).trans hG; omega)
  set g := s / (2 ^ 18 * K) with hg
  have hg0 : 0 < g := by positivity
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((tendsto_cutCost a b J (h_c + s)).eventually
    (gt_mem_nhds (half_pos hg0)))
  refine ⟨max L₁ (2 * ℓ₀), fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h_L, hL0, hLc, hgap, hcut, E₀, f₀, hf₀, hpart, ⟨W, hW, hWl⟩, htwo⟩ :=
    hL₁ ℓ ((le_max_left _ _).trans hℓ)
  refine ⟨h_L, hL0, hLc.trans_le (min_le_left _ _), hgap, E₀, ⟨f₀, hf₀⟩, fun A hA ↦ ?_⟩
  have hc0 : 0 ≤ cutCost ℓ a b J h_L := by unfold cutCost; positivity
  have hcost : 2 * cutCost ℓ a b J h_L < g := by
    have h1 := hℓ₀ ℓ (by have := (le_max_right _ _).trans hℓ; omega)
    have h2 : cutCost ℓ a b J h_L ≤ cutCost ℓ a b J (h_c + s) := by
      have h3 := (abs_lt.1 (hLc.trans_le (min_le_right _ _))).2
      unfold cutCost
      gcongr
      linarith
    linarith
  have hne : A.Nonempty := by
    rcases hA with rfl | rfl
    exacts [nonempty_low, nonempty_high]
  have hE : linkConstant (2 * ℓ) a b J h_L - cutTop (linkMatrix G (2 * ℓ) a b J h_L) A ≤
      E₀ + cutCost ℓ a b J h_L := by
    rcases hA with rfl | rfl
    · exact hpart
    · rw [← hcut]
      exact hpart
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_part_lowest (a := a) (b := b) (J := J) (h := h_L) hne
  refine ⟨f, hf1, hf2, by rw [hf3]; exact hf4, fun η hη ψ hψ h0 t ht B hB ↦ ?_⟩
  have h1 := LevelPersistence.norm_persist_le
    (isSymmetric_twoFieldHamiltonian (G := G) (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))
      a b J h_L) hf₀.lowest hcost (by positivity) hW (fun f hf ↦ (hWl f hf).trans_eq (by
        rw [cutCost, show -(2 * (ℓ : ℝ) / 16) = -(ℓ / 8) by ring]
        ring)) htwo hf1 (hf3.trans_le hE)
    (A := fun t ↦ torusTwoFieldHamiltonian G (2 * ℓ) a b J (η t))
    (fun t ↦ isSymmetric_twoFieldHamiltonian (G := G) (squareTorus (2 * ℓ))
      (squareTorusPlaquettes (2 * ℓ)) a b J (η t))
    (r := fun t ↦ 2 * (2 * (ℓ : ℝ)) ^ 2 * |η t - h_L|) (by fun_prop)
    (fun t x ↦ by
      have h2 := norm_field_sub_le (a := a) (b := b) (J := J) (η t) h_L x
      push_cast at h2
      exact h2) (fun t ↦ by positivity) hψ h0 ht
  rw [intervalIntegral.integral_const_mul, ← hB] at h1
  exact ⟨h1, (sum_notMem_le hf2 _).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)⟩

end LGT.GroupElement

end
