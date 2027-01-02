/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeEnergy

/-!
# Four nearly equal levels for every distribution of static charges

Consider `H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the `L × L` torus, where `A_v` is the
product of the `X_e` at the vertex `v` and static charges `s` are given eigenvalues
`A_v = s_v = ±1`, for `0 < κ < l |β|`, `l` the critical value. Let `s` be static charges with
`Π_v s_v = 1`. The states with these charges are spanned by four classes, given by the values of
the 't Hooft loops around the torus (`LGT.Z2.iSup_chargeClass`), and `H` preserves each of them.
**The lowest levels of the four classes differ by at most `C e^{-c L}`, and in every class all
other levels are at least `g` higher**, with the same constants for all large `L`, all charges,
also with a positive density, and all `J` (`LGT.Z2.exists_chargeLevels`). Without charges these
are the four levels of the topological order.

*Proof.* The gap is `LGT.Z2.exists_chargeClass_gap`. The energy is a sum of `3 L²` local terms.
The means of each of them in the lowest states of two classes differ by an exponentially small
amount, since the charges are the same (`LGT.Z2.exists_inner_sub_le_of_hasSignedMeans`).

**Limits.** Nothing is said about how the levels of different distributions of charges compare,
about `κ ≥ l |β|`, or about a second field.
-/

open Finset ManyBody

open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

/-- **The lowest levels of the classes are exponentially close**, for the same charges: let the
finite criterion for the decay of the correlations of the dual Ising model hold at `(a, β)`. The
lowest energies in two classes, given by values `w`, `w'` of the 't Hooft loops, differ by at most
`C e^{-c L}` on all large tori, for all charges and all `J`. -/
theorem exists_classLevels_sub_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : ∃ (C c : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (J : ℝ) (s : ZMod L × ZMod L → ℤˣ) (w w' : ℤˣ × ℤˣ)
        (E E' : ℝ) (ψ ψ'), IsLowestClassState L a (-(2 * β)) J s w E ψ →
          IsLowestClassState L a (-(2 * β)) J s w' E' ψ' → |E - E'| ≤ C * Real.exp (-(c * L)) := by
  obtain ⟨C, κ, L₀, hC, hκ, H⟩ := exists_inner_sub_le_of_hasSignedMeans ha hβ h
  have hb : 0 < -(2 * β) := by linarith
  set B : ℝ := (2 * a + -(2 * β)) * (C * 5 ^ 4 * Real.exp (5 * κ)) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * (32 / κ ^ 2), κ / 4, max L₀ 9, by positivity, by positivity,
    fun L _ hL J s w w' E E' ψ ψ' hψ hψ' ↦ ?_⟩
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL9 : 9 ≤ L := (le_max_right _ _).trans hL
  have hloc : ∀ u, |originEnergy a (-(2 * β)) (torusMean (translate u ψ)) -
      originEnergy a (-(2 * β)) (torusMean (translate u ψ'))| ≤ B * Real.exp (-(κ / 2 * L)) :=
    fun u ↦ by
      rw [hB, mul_assoc]
      refine abs_originEnergy_sub_le ha hb.le fun G F hG hF ↦ ?_
      refine (H L L hL0 hL0 ((L - 5) / 2) 1 (by omega) (by omega) (by omega) _ _ (fun _ _ ↦ rfl)
        _ _ ((hψ.hasSignedMeans hb).translate hb u) ((hψ'.hasSignedMeans hb).translate hb u)
        G F hG hF).trans ?_
      have h1 : (L : ℝ) ≤ 2 * (((L - 5) / 2 - (1 + 1) : ℕ) : ℝ) + 10 := by
        exact_mod_cast (by omega : L ≤ 2 * ((L - 5) / 2 - (1 + 1)) + 10)
      have h2 : Real.exp (-(κ * (((L - 5) / 2 - (1 + 1) : ℕ) : ℝ))) ≤
          Real.exp (5 * κ) * Real.exp (-(κ / 2 * L)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      rw [mul_assoc (C * 5 ^ 4)]
      push_cast at h2 ⊢
      norm_num at h2 ⊢
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hE := energy_eq_sum (by omega) (Submodule.mem_inf.1 hψ.mem).1 hψ.norm_eq hψ.energy
  have hE' := energy_eq_sum (by omega) (Submodule.mem_inf.1 hψ'.mem).1 hψ'.norm_eq hψ'.energy
  rw [hE, hE', sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ ↦ hloc u).trans ?_)
  rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  have h1 := Real.quadratic_le_exp_of_nonneg (x := κ / 4 * L) (by positivity)
  have h2 : (L : ℝ) ^ 2 ≤ 32 / κ ^ 2 * Real.exp (κ / 4 * L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h3 : 0 ≤ κ / 4 * L := by positivity
    nlinarith
  have h3 : Real.exp (-(κ / 2 * L)) = Real.exp (-(κ / 4 * L)) * Real.exp (-(κ / 4 * L)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (κ / 4 * L) * Real.exp (-(κ / 4 * L)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(κ / 4 * L))).le
  rw [mul_assoc, h4, mul_one] at h5
  calc ((L * L : ℕ) : ℝ) * (B * Real.exp (-(κ / 2 * L)))
      = B * ((L : ℝ) ^ 2 * Real.exp (-(κ / 4 * L))) * Real.exp (-(κ / 4 * L)) := by
        rw [h3]; push_cast; ring
    _ ≤ B * (32 / κ ^ 2) * Real.exp (-(κ / 4 * L)) := by gcongr

/-- The levels of the four classes, from the finite criterion. -/
theorem exists_chargeLevels_of_criterion {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) :
    ∃ (C c g : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < g ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (J : ℝ) (s : ZMod L × ZMod L → ℤˣ), ∏ v, s v = 1 →
        ∃ (E : ℤˣ × ℤˣ → ℝ)
          (ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
          (∀ w, IsLowestClassState L a (-(2 * β)) J s w (E w) (ψ w)) ∧
          (∀ w w', |E w - E w'| ≤ C * Real.exp (-(c * L))) ∧
          ∀ w, ∀ φ ∈ chargeClass L s w, φ ≠ 0 → ∀ μ : ℂ,
            twoFieldHamiltonian L a ((-(2 * β) : ℝ) : ℂ) J (0 : ℝ) φ = μ • φ →
              ∃ x : ℝ, μ = x ∧ (x = E w ∧ φ ∈ Submodule.span ℂ {ψ w} ∨ E w + g ≤ x) := by
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨C, c, L₀, hC, hc, Hclose⟩ := exists_classLevels_sub_le ha hβ h
  obtain ⟨g, L₁, hg, hgap⟩ := exists_uniform_signed_gap ha hβ h
  refine ⟨C, c, g, max L₀ L₁, hC, hc, hg, fun L _ hL J s hs ↦ ?_⟩
  have h0 : ∀ φ, twoFieldHamiltonian L a (-(2 * β) : ℝ) J (0 : ℝ) φ =
      toricCodeFieldHamiltonian L a (-(2 * β) : ℝ) J φ := fun φ ↦ by
    rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul, LinearMap.sub_apply,
      LinearMap.zero_apply, sub_zero]
  choose E ψ hψ hψ0 hψE hlow using
    fun w ↦ chargeClass_gap hb hg (hgap L ((le_max_right _ _).trans hL)) J hs w
  have hn : ∀ w, ‖torusState L (ψ w)‖ ≠ 0 := fun w h ↦ hψ0 w (torusState_injective (by
    rw [norm_eq_zero.1 h, torusState,
      show linkFun (0 : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) = 0 from
        map_zero linkFunHom, map_zero]))
  set z : ℤˣ × ℤˣ → ℂ := fun w ↦ ((‖torusState L (ψ w)‖⁻¹ : ℝ) : ℂ) with hz
  have hz0 : ∀ w, z w ≠ 0 := fun w ↦ Complex.ofReal_ne_zero.2 (inv_ne_zero (hn w))
  have hstate : ∀ w, IsLowestClassState L a (-(2 * β)) J s w (E w) (z w • ψ w) := fun w ↦ by
    refine ⟨Submodule.smul_mem _ _ (hψ w), ?_, ?_, fun φ hφ hφ0 E' hE' ↦ ?_⟩
    · rw [torusState, linkFun_smul, map_smul, norm_smul, hz, Complex.norm_real, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (hn w)
    · rw [map_smul, h0, hψE, smul_comm]
    · obtain ⟨x, hx, h2⟩ := hlow w φ hφ hφ0 E' (by rw [← h0, hE'])
      obtain rfl := Complex.ofReal_injective hx
      rcases h2 with h2 | h2
      · exact h2.1.ge
      · linarith
  refine ⟨E, fun w ↦ z w • ψ w, hstate, fun w w' ↦
    Hclose L ((le_max_left _ _).trans hL) J s w w' _ _ _ _ (hstate w) (hstate w'),
    fun w φ hφ hφ0 μ hμ ↦ ?_⟩
  obtain ⟨x, hx, h2⟩ := hlow w φ hφ hφ0 μ (by rw [← h0, hμ])
  refine ⟨x, hx, h2.imp_left fun h3 ↦ ⟨h3.1, ?_⟩⟩
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hz0 w))]
  exact h3.2

/-- **Four nearly equal levels with a gap above them for every distribution of static charges**, up
to the critical point. -/
theorem exists_chargeLevels : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ (C c g : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < g ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (J : ℝ) (s : ZMod L × ZMod L → ℤˣ), ∏ v, s v = 1 →
        ∃ (E : ℤˣ × ℤˣ → ℝ)
          (ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
          (∀ w, IsLowestClassState L a (2 * |β|) J s w (E w) (ψ w)) ∧
          (∀ w w', |E w - E w'| ≤ C * Real.exp (-(c * L))) ∧
          ∀ w, ∀ φ ∈ chargeClass L s w, φ ≠ 0 → ∀ μ : ℂ,
            twoFieldHamiltonian L a ((2 * |β| : ℝ) : ℂ) J (0 : ℝ) φ = μ • φ →
              ∃ x : ℝ, μ = x ∧ (x = E w ∧ φ ∈ Submodule.span ℂ {ψ w} ∨ E w + g ≤ x)) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  rw [show 2 * |β| = -(2 * β) by rw [abs_of_neg hβ, mul_neg]]
  exact exists_chargeLevels_of_criterion ha.le hβ hcrit

end LGT.Z2

end
