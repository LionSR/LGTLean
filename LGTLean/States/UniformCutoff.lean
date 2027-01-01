/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PlanarEntropy
import LGTLean.States.PlanarAmplification

/-!
# One cutoff for all links of a finite region

Let `Ω` be an invariant ground state, with a gap `Δ` on the functions that are invariant under a
local symmetry and with exponential tails of the heights (`LGT.LocalCutoff.IsPlanarGroundState`), of
a planar Hamiltonian (`LGT.LocalCutoff.IsPlanarHamiltonian`) with links in a finite region of the
plane of extension at most `n`. Cut the height of **every** link at `⌈log n⌉`. The Hamiltonian that
remains has an invariant ground state `Φ`, with a gap of at least `Δ/2` on the invariant functions,
and `‖Ω - Φ‖ ≤ n^{-s}`, for every power `s` and
`n ≥ n₀(s)`. The entropies of `Φ` and of the normalized restriction of `Ω` to any larger box differ
by at most `n^{-s}` on **every** set of links, and so do the mutual informations
(`LGT.LocalCutoff.exists_uniform_cutoff`).

In `LGTLean.States.PlanarEntropy` the cutoff grows with the distance from a point, the region may
have any size, and the entropies are compared near this point. Here all links have the same finite
set of states, as is needed for a tensor network with one physical dimension, and the size of the
region enters.

**The gap is a hypothesis.** The statements mention no gauge theory.
-/

open LGT.FluxTail LGT.BoxEntropy Matrix ManyBody Filter
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-- The common height `⌈log n⌉` of the cutoff. -/
def uniformHeight (n : ℕ) : ℕ := ⌈Real.log n⌉₊

theorem log_le_uniformHeight (n : ℕ) : Real.log n ≤ uniformHeight n := Nat.le_ceil _

theorem uniformHeight_le_two_mul {n : ℕ} (hn : 1 ≤ n) : (uniformHeight n : ℝ) ≤ 2 * n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 := Nat.ceil_lt_add_one (Real.log_nonneg h1)
  have h5 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
  rw [uniformHeight]
  linarith

theorem exists_le_uniformHeight (M₀ : ℕ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → M₀ ≤ uniformHeight n := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (Real.exp M₀)
  refine ⟨max n₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have h1 : Real.exp M₀ ≤ n := hn₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have h2 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).2 h1
  exact_mod_cast h2.trans (log_le_uniformHeight n)

/-- **One cutoff for all links.** For all bounds `D`, every gap `Δ > 0`, every power `s` and all
numbers `p ≥ 2 (s + a + 3) + 3` and `m` there is `n₀` with the following property. Let `Ω` be a
ground state of a planar Hamiltonian with the bounds `D`, on links in a finite region of extension
at most `n`, `n ≥ n₀`, that is invariant under a local symmetry, with the gap `Δ` on the invariant
functions and with the tails `e^{-p M}`, `M ≥ m` (`LGT.LocalCutoff.IsPlanarGroundState`). The
Hamiltonian with the height of every link cut off at `⌈log n⌉` has an invariant ground state `Φ`,
with a gap of at least `Δ / 2` on the invariant functions, and `‖Ω - Φ‖ ≤ n^{-s}`. For every set `B`
of links and every box `s'` that contains the cutoff, the entropy on `B` of the normalized
restriction of `Ω` to `s'` differs from the entropy on `B` of `Φ` by at most `n^{-s}`, and so does
the mutual information `I(B : J)`, for every set `J` of links disjoint from `B`. **The gap `Δ` is a
hypothesis.** -/
theorem exists_uniform_cutoff (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) {p : ℕ}
    (hp : 2 * (s + D.a + 3) + 3 ≤ p) (m : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ {𝔼 κ P W : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [DecidableEq κ] [Fintype P] [Fintype W] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
      {o : κ} {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → extent Λ ≤ n → IsPlanarHamiltonian D pos T S f u o →
      ∀ hΩ : IsPlanarGroundState D pos T f u 𝒰 Sg p m Ω E₀ Δ,
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ states f (uniformHeight n))),
        IsInvariantGroundState (hΩ.symmetry.boxSymmetry fun _ ↦ uniformHeight n)
          (boxMatrix (boxConfig fun _ : 𝔼 ↦ states f (uniformHeight n))
            (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) Φ E₁ (Δ / 2) ∧
        ‖Ω - boxIncl (boxConfig fun _ : 𝔼 ↦ states f (uniformHeight n)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
        ∀ (B : Finset 𝔼) (s' : 𝔼 → Finset κ), (∀ e, states f (uniformHeight n) ⊆ s' e) →
            |regionEntropy (boxState Ω s') B - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ ∧
            ∀ J : Finset 𝔼, Disjoint B J →
              |regionMutualInformation (boxState Ω s') B J - regionMutualInformation Φ B J| ≤
                ((n : ℝ) ^ s)⁻¹ := by
  -- the distance `n^{-2 (s + a + 3)}`
  set σ : ℕ := 2 * (s + D.a + 3) with hσ
  obtain ⟨n₂, hn₂1, hn₂⟩ := exists_le_uniformHeight m
  have hτ := D.τ_nonneg
  set Y : ℝ := 2 + 4 * (D.n * D.τ) / Δ with hY
  have hY2 : 2 ≤ Y := by
    have : 0 ≤ 4 * (D.n * D.τ) / Δ := by positivity
    linarith
  set K : ℝ := 9 * D.b * (D.logStates * 3 ^ D.a) with hK
  have hK0 : 0 ≤ K := by have := D.logStates_nonneg; positivity
  have hC2 := two_le_transferConst D.a
  have hC0 : 0 ≤ transferConst D.a := by linarith
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (max (9 * (D.b : ℝ) * Y) (transferConst D.a * 8 * (1 + K)))
  refine ⟨max n₂ (max n₃ 2), (le_max_right _ _).trans (le_max_right _ _),
    fun n hn 𝔼 κ P W _ _ _ _ _ Λ pos T S f u o 𝒰 Sg Ω E₀ hne hext h hΩ ↦ ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn2, hn3, hn4⟩ := hn
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn4
  have hN1 : (1 : ℝ) ≤ n := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  have hn₃' : max (9 * (D.b : ℝ) * Y) (transferConst D.a * 8 * (1 + K)) ≤ n :=
    hn₃.trans (by exact_mod_cast hn3)
  set H := uniformHeight n with hH
  have hlogH : Real.log n ≤ H := log_le_uniformHeight n
  set δ : ℝ := ((n : ℝ) ^ σ)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [hδ, one_div]
    refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) ≤ n ^ 1 := by rw [pow_one]; exact hN2
      _ ≤ n ^ σ := pow_le_pow_right₀ hN1 (by omega)
  have hcard (B : Finset 𝔼) : (B.card : ℝ) ≤ 9 * D.b * n ^ 2 := by
    obtain ⟨e₀⟩ := hne
    exact_mod_cast card_le_of_supDist_pos_le h.card_pos_le (by omega) (c := (pos e₀).val)
      fun e _ ↦ (supDist_le_extent (pos e) (pos e₀)).trans hext
  -- the tails of the links
  have hlink (e : 𝔼) (j : ℕ) : ‖cut {k : 𝔼 → κ | H + j < f (k e)} Ω‖ ≤
      ((n : ℝ) ^ (σ + 3))⁻¹ * Real.exp (-(j / 4 : ℝ)) := by
    have hσp : ((σ + 3 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
    refine (hΩ.norm_cut_le e _ ((hn₂ n hn2).trans (Nat.le_add_right _ _))).trans
      (le_trans (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hσp (Nat.cast_nonneg (H + j))))) ?_)
    have h2 : Real.exp (-(((σ + 3 : ℕ) : ℝ) * Real.log n)) = ((n : ℝ) ^ (σ + 3))⁻¹ := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hN0]
    rw [← h2, ← Real.exp_add, Real.exp_le_exp]
    have h3 : (1 : ℝ) ≤ ((σ + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ σ + 3)
    have h5 := mul_le_mul_of_nonneg_left hlogH (zero_le_one.trans h3)
    have h6 : (j : ℝ) / 4 ≤ ((σ + 3 : ℕ) : ℝ) * j := by
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast at h5 h6 ⊢
    linarith
  have hsumB (B : Finset 𝔼) (j : ℕ) : ∑ e ∈ B, ‖cut {k : 𝔼 → κ | H + j < f (k e)} Ω‖ ≤
      δ / Y * Real.exp (-(j / 4 : ℝ)) := by
    refine (Finset.sum_le_card_nsmul B _ _ fun e _ ↦ hlink e j).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc (B.card : ℝ) * ((n : ℝ) ^ (σ + 3))⁻¹ ≤ 9 * D.b * n ^ 2 * ((n : ℝ) ^ (σ + 3))⁻¹ := by
          gcongr
          exact hcard B
      _ = 9 * D.b * Y / n * (δ / Y) := by
        rw [hδ, pow_add]
        field_simp
      _ ≤ 1 * (δ / Y) := by
        gcongr
        rw [div_le_one hN0]
        exact (le_max_left _ _).trans hn₃'
      _ = _ := one_mul _
  -- the ground state of the truncated Hamiltonian
  set w : ℝ := δ / Y with hw
  have hw0 : 0 ≤ w := by positivity
  have hsum : ∑ e, ‖cut (aboveHeight f (fun _ ↦ H) e) Ω‖ ≤ w := by
    have h1 := hsumB Finset.univ 0
    simpa [aboveHeight] using h1
  have hsplit : δ = 2 * w + 4 * (D.n * D.τ * w) / Δ := by
    have h1 : w * Y = δ := div_mul_cancel₀ δ (by linarith)
    rw [← h1, hY]
    ring
  have hpos : 0 ≤ 4 * (D.n * D.τ * w) / Δ := by positivity
  obtain ⟨E₁, Φ, hΦg, hd⟩ := hΩ.symmetry.exists_isInvariantGroundState_of_tails h hΔ hΩ.ground
    (M := fun _ ↦ H) hsum (by linarith) (by rw [← div_le_one hΔ]; linarith)
  have hΦ := hΦg.norm_eq_one
  replace hd := hd.trans hsplit.symm.le
  refine ⟨E₁, Φ, hΦg, hd.trans ?_, fun B s' hs' ↦ ?_⟩
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by omega))
  have htailB (j : ℕ) : ‖cut {k : 𝔼 → κ | ∃ e ∈ B, H + j < f (k e)} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ)) := by
    refine ((norm_cut_le_sum B (S := fun e ↦ {k : 𝔼 → κ | H + j < f (k e)})
      (fun l hl ↦ hl) Ω).trans (hsumB B j)).trans ?_
    gcongr
    exact div_le_div_of_nonneg_left hδ0.le two_pos hY2
  -- the logarithm of the dimension of `B`
  have hdim (j : ℕ) : ∑ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ H + j).card ≤
      K * (n : ℝ) ^ (D.a + 2) * (1 + j) ^ D.a := by
    have h1 : ∀ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ H + j).card ≤
        D.logStates * 3 ^ D.a * (n : ℝ) ^ D.a * (1 + j) ^ D.a := fun e _ ↦ by
      refine (h.log_card_le_pow e fun l hl ↦ (Finset.mem_filter.1 hl).2).trans ?_
      have h2 := uniformHeight_le_two_mul (by omega : 1 ≤ n)
      rw [← hH] at h2
      have h3 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h5 : 1 + ((H + j : ℕ) : ℝ) ≤ 3 * n * (1 + j) := by
        push_cast
        nlinarith
      have h6 := D.logStates_nonneg
      calc _ ≤ D.logStates * (3 * n * (1 + j)) ^ D.a := by gcongr
        _ = _ := by rw [mul_pow, mul_pow]; ring
    refine (Finset.sum_le_card_nsmul B _ _ h1).trans ?_
    have h6 := D.logStates_nonneg
    rw [nsmul_eq_mul]
    calc _ ≤ 9 * D.b * (n : ℝ) ^ 2 * (D.logStates * 3 ^ D.a * (n : ℝ) ^ D.a * (1 + j) ^ D.a) := by
          gcongr
          exact hcard B
      _ = _ := by rw [hK, pow_add]; ring
  have hsqrt : √δ = ((n : ℝ) ^ (s + D.a + 3))⁻¹ := by
    rw [hδ, Real.sqrt_inv, hσ, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  have hhalf := ((norm_cut_compl_le_norm_sub Ω Φ).trans hd).trans hδhalf
  have hD0 : 0 ≤ K * (n : ℝ) ^ (D.a + 2) := by positivity
  have hfin {C : ℝ} (hC0' : 0 ≤ C) (hC : C ≤ 8) :
      transferConst D.a * C * √δ * (1 + K * (n : ℝ) ^ (D.a + 2)) ≤ ((n : ℝ) ^ s)⁻¹ := by
    have h1 : 1 + K * (n : ℝ) ^ (D.a + 2) ≤ (1 + K) * (n : ℝ) ^ (D.a + 2) := by
      have := one_le_pow₀ (n := D.a + 2) hN1
      linarith
    rw [hsqrt]
    calc _ ≤ transferConst D.a * 8 * ((n : ℝ) ^ (s + D.a + 3))⁻¹ *
          ((1 + K) * (n : ℝ) ^ (D.a + 2)) := by gcongr
      _ = transferConst D.a * 8 * (1 + K) / n * ((n : ℝ) ^ s)⁻¹ := by
        rw [show s + D.a + 3 = s + (D.a + 2) + 1 by ring, pow_succ, pow_add _ s]
        field_simp
      _ ≤ 1 * ((n : ℝ) ^ s)⁻¹ := by
        gcongr
        rw [div_le_one hN0]
        exact (le_max_right _ _).trans hn₃'
      _ = _ := one_mul _
  have hM : ∀ e ∈ B, ∀ l ∈ states f H, f l ≤ H := fun e _ l hl ↦ h.mem_states.1 hl
  exact ⟨(abs_regionEntropy_boxState_sub_le (M := fun _ ↦ H) hΩ.ground.norm_eq_one hΦ hd hhalf B hM
      htailB hD0 hs' hdim).trans (hfin (by norm_num) (by norm_num)),
    fun J hBJ ↦ (abs_regionMutualInformation_boxState_sub_le (M := fun _ ↦ H)
      hΩ.ground.norm_eq_one hΦ hd hhalf hBJ hM htailB hD0 hs' hdim).trans
        (hfin (by norm_num) le_rfl)⟩

end LocalCutoff

end LGT

end
