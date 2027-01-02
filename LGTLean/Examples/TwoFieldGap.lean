/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldLevels

/-!
# One ground state with a gap away from the transition, for finite groups of large order

Let `G` be a finite group with `q` elements, abelian or not, on the `L × L` torus, with the
Hamiltonian in two fields `LGT.GroupElement.torusTwoFieldHamiltonian`. The energies of confinement
and of the Higgs regime in the simplest states are equal at the field `h* = (2 a + J - b) / 2`.

* `LGT.GroupElement.hasGap_of_finrank_le_one`: a bound on the number of the levels as a gap.
* `LGT.GroupElement.exists_gap`: **for every `K` there is `q₀` such that for every finite group with
  at least `q₀` elements, all couplings `a`, `b`, `J ≥ s > 0` with `a, J ≤ K s` and
  `2 a - b ≥ s / K`, every `h ≥ 0` with `|h - h*| ≥ s q^(-1/200)` and every even `L ≥ 2` there is
  one ground state, with a gap of at least `min (s / K) |h - h*| / 2 ^ 17`.** The bound does not
  depend on `L` and `q`.

The proof uses two copies of the history, and only the cells of the regime with the lower energy are
good. The other regime costs energy in each cell.

The window `|h - h*| < s q^(-1/200)` contains the field `h_c` of the corner of the energy. There
`LGT.GroupElement.exists_two_levels` gives at most two levels, and for `h ≠ h_c` and large even `L`
there is one, see `LGTLean/Examples/TwoFieldOneLevel.lean`.
-/

open Finset Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **One level means a gap.** -/
theorem hasGap_of_finrank_le_one {L : ℕ} [NeZero L] {a b J h g E₀ : ℝ} (hg : 0 < g)
    {f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)} (hf : IsLowest a b J h E₀ f)
    (H : ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)),
      (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ <
        (E₀ + g) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 1) : HasGap G L a b J h g := by
  refine ⟨E₀, f, hf, fun f' hort ↦ ?_⟩
  by_contra! hlt
  set T := torusTwoFieldHamiltonian G L a b J h with hT
  have hf' : f' ≠ 0 := fun h0 ↦ by
    rw [h0] at hlt
    simp at hlt
  have hort' : ⟪f', f⟫_ℂ = 0 := inner_eq_zero_symm.1 hort
  have h1 : ⟪f, T f⟫_ℂ = ((E₀ * ‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [hf.energy, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ⟪f', T f⟫_ℂ = 0 := by rw [hf.energy, inner_smul_right, hort', mul_zero]
  have h3 : ⟪f, T f'⟫_ℂ = 0 := by
    rw [← isSymmetric_twoFieldHamiltonian (G := G) (squareTorus L) (squareTorusPlaquettes L) a b J h
      f f']
    exact inner_eq_zero_symm.1 h2
  have hind : LinearIndependent ℂ ![f, f'] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i ↦ ?_) fun i j hij ↦ ?_
    · fin_cases i
      exacts [hf.ne_zero, hf']
    · fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hort, hort', (hij rfl).elim]
  have h4 := finrank_span_eq_card hind
  have h5 := H (Submodule.span ℂ (Set.range ![f, f'])) fun x hx hx0 ↦ ?_
  · rw [h4] at h5
    simp at h5
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at hx
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hx
  have hn : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [RCLike.mul_conj]
    push_cast
    rfl
  have h6 : RCLike.re ⟪c • f + d • f', T (c • f + d • f')⟫_ℂ =
      ‖c‖ ^ 2 * (E₀ * ‖f‖ ^ 2) + ‖d‖ ^ 2 * RCLike.re ⟪f', T f'⟫_ℂ := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, h1, h2, h3, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← mul_assoc, hn, hn, ← Complex.ofReal_mul, map_add]
    exact congrArg₂ (· + ·) (Complex.ofReal_re _) (Complex.re_ofReal_mul _ _)
  have h7 : ‖c • f + d • f'‖ ^ 2 = ‖c‖ ^ 2 * ‖f‖ ^ 2 + ‖d‖ ^ 2 * ‖f'‖ ^ 2 := by
    have h8 := norm_add_sq (𝕜 := ℂ) (c • f) (d • f')
    rw [inner_smul_left, inner_smul_right, hort, mul_zero, mul_zero, map_zero, mul_zero, add_zero,
      norm_smul, norm_smul, mul_pow, mul_pow] at h8
    exact h8
  rw [h6, h7]
  have hfn : 0 < ‖f‖ ^ 2 := by have := norm_pos_iff.2 hf.ne_zero; positivity
  by_cases hd : d = 0
  · have hc : 0 < ‖c‖ ^ 2 := by
      have : c ≠ 0 := fun hc ↦ hx0 (by rw [hc, hd, zero_smul, zero_smul, add_zero])
      have := norm_pos_iff.2 this
      positivity
    rw [hd, norm_zero]
    have := mul_pos hc hfn
    nlinarith
  · have hd' : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd; positivity
    have h9 := mul_lt_mul_of_pos_left hlt hd'
    have h10 : 0 ≤ ‖c‖ ^ 2 * ‖f‖ ^ 2 := by positivity
    nlinarith

variable {ℓ : ℕ} [NeZero ℓ]

/-- **One ground state with a gap** on a torus of even size, if the energy inequality holds with
only one of the regimes. -/
theorem hasGap_torus {κ : Bool} {t a b J h τ M g E₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (hE : ∀ᶠ r : ℕ in atTop, HasEnergy G ℓ (RegimeKind fun κ' ↦ κ' = κ) (τ * a / 2) (τ * b / 2)
      (τ * J / 2) (τ * h / 2) r) (hg : 0 < g) (hsmall : 39690 * Real.exp (7 / 2 * (g * τ)) ≤ t)
    {f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)}
    (hf : IsLowest a b J h E₀ f) : HasGap G (2 * ℓ) a b J h g := by
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (G := G) (Λ := squareTorus (2 * ℓ))
    (plaq := squareTorusPlaquettes (2 * ℓ)) ha hb hJ.le hh
  have h1 := lowest_eq_sub ha.le hb hJ.le hh hΩ hl hf.ne_zero hf.energy hf.lowest
  have h2 := chainBound_torus (n := 1) one_le_two hτ ha hb hJ hh H hE hg.le hsmall hΩ hl
  rw [h1] at h2
  refine hasGap_of_finrank_le_one hg hf fun W hW ↦ ?_
  exact finrank_le_of_chainBound one_pos (EventHistory.fewKinds_one κ) ha hb hJ.le hh
    linkList_ne_nil Z2.squareTorus_connected hf.ne_zero hf.energy hf.lowest hg hτ h2 W
      (by simpa using hW)

end Torus

/-- The conditions on the order of the group. -/
theorem exists_order_gap {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    (1 : ℝ) < q ∧ 39690 * (q : ℝ) ^ (1 / 2048 : ℝ) ≤ (q : ℝ) ^ (1 / 1024 : ℝ) ∧
      51 * (8 * K * Real.log q * (K + (q : ℝ) ^ (1 / 200 : ℝ))) ≤
        ((q : ℝ) ^ (1 / 1024 : ℝ)) ^ 8 := by
  obtain ⟨q₁, hq₁⟩ := exists_order_two_levels hK
  have hK0 : 0 < K := by linarith
  have h2 : ∀ᶠ q : ℕ in atTop, ‖Real.log q‖ ≤ (816 * K ^ 2)⁻¹ * ‖(q : ℝ) ^ (1 / 400 : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).def
        (by positivity : 0 < (816 * K ^ 2)⁻¹))
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1 h2
  refine ⟨max q₁ q₂, fun q hq ↦ ?_⟩
  obtain ⟨h3, h4, -⟩ := hq₁ q ((le_max_left _ _).trans hq)
  have h5 := hq₂ q ((le_max_right _ _).trans hq)
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨h3, h4, ?_⟩
  have h6 : ((q : ℝ) ^ (1 / 1024 : ℝ)) ^ 8 = (q : ℝ) ^ (1 / 128 : ℝ) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 1024 : ℝ)) 8, ← Real.rpow_mul hq0.le]
    norm_num
  have hlq : 0 ≤ Real.log q := Real.log_nonneg h3.le
  rw [Real.norm_of_nonneg hlq, Real.norm_of_nonneg (by positivity)] at h5
  have h7 : 0 < 816 * K ^ 2 := by positivity
  have h8 := mul_le_mul_of_nonneg_left h5 h7.le
  rw [mul_inv_cancel_left₀ h7.ne'] at h8
  set Q := (q : ℝ) ^ (1 / 200 : ℝ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow h3.le (by norm_num)
  have h9 : K + Q ≤ 2 * K * Q := by nlinarith
  rw [h6]
  calc _ ≤ 51 * (8 * K * Real.log q * (2 * K * Q)) := by gcongr
    _ = 816 * K ^ 2 * Real.log q * Q := by ring
    _ ≤ (q : ℝ) ^ (1 / 400 : ℝ) * Q := by gcongr
    _ = (q : ℝ) ^ (1 / 400 + 1 / 200 : ℝ) := by rw [hQ, Real.rpow_add hq0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h3.le (by norm_num)

/-- **One ground state with a gap outside of a small window.** -/
theorem exists_gap {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∀ h : ℝ, 0 ≤ h → s / (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) ≤ |h - (2 * a + J - b) / 2| →
    ∀ (ℓ : ℕ) [NeZero ℓ],
      HasGap G (2 * ℓ) a b J h (min (s / K) |h - (2 * a + J - b) / 2| / 2 ^ 17) := by
  obtain ⟨q₀, hq₀⟩ := exists_order_gap hK
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h hh hwin ℓ _ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hq₀ _ hG
  obtain ⟨E₀, f, hf, -⟩ := exists_groundEnergy_two_fields (G := G) (L := 2 * ℓ)
    (by have := NeZero.pos ℓ; omega)
    (hs.trans_le hsa).le (hs.trans_le hsb).le (hs.trans_le hsJ).le hh
  set q : ℝ := (Fintype.card G : ℝ) with hq
  set lq := Real.log q with hlq
  set Q := q ^ (1 / 200 : ℝ) with hQ
  set y := h - (2 * a + J - b) / 2 with hy
  have hq0 : 0 < q := by linarith
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hlq0 : 0 < lq := Real.log_pos h1
  have hK0 : 0 < K := by linarith
  have hy0 : 0 < |y| := (by positivity : 0 < s / Q).trans_le hwin
  set μ := min (s / K) |y| with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) hy0
  have hμK : K * μ ≤ s := by
    have := mul_le_mul_of_nonneg_left (min_le_left (s / K) |y|) hK0.le
    rwa [mul_div_cancel₀ _ hK0.ne'] at this
  have hμy : μ ≤ |y| := min_le_right _ _
  have hμs : μ ≤ s := (le_mul_of_one_le_left hμ0.le hK).trans hμK
  have hsμ : s ≤ (K + Q) * μ := by
    rcases min_choice (s / K) |y| with h4 | h4
    · have h5 : s = K * μ := by rw [hμ, h4]; field_simp
      nlinarith
    · have h5 : s ≤ μ * Q := by rw [hμ, h4]; exact (div_le_iff₀ hQ0).1 hwin
      nlinarith
  set τ := 16 * lq / μ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτμ : τ * μ = 16 * lq := by rw [hτ]; field_simp
  have e0 : ∀ c, μ ≤ c → 16 * lq ≤ τ * c := fun c hc ↦
    hτμ ▸ mul_le_mul_of_nonneg_left hc hτ0.le
  have e1 : ∀ c, s ≤ c → 8 * lq ≤ τ * c / 2 := fun c hc ↦ by
    have := e0 c (hμs.trans hc)
    linarith
  have e2 : ∀ c, c ≤ K * s → τ * c / 2 ≤ 8 * K * lq * (K + Q) := fun c hc ↦ by
    have h4 : τ * c ≤ τ * (K * ((K + Q) * μ)) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hsμ hK0.le)) hτ0.le
    have h5 : τ * (K * ((K + Q) * μ)) = K * (K + Q) * (16 * lq) := by rw [← hτμ]; ring
    linarith
  have H : IsLarge G (q ^ (1 / 1024 : ℝ)) (τ * a / 2) (τ * b / 2) (τ * J / 2)
      (8 * K * lq * (K + Q)) :=
    { one_le := Real.one_le_rpow h1.le (by norm_num)
      card := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num; exact hq
      links := e1 a hsa
      links_le := e2 a haK
      vertices := e1 J hsJ
      vertices_le := e2 J hJK
      plaquettes := by have := e1 b hsb; linarith
      size := h3 }
  have hd : μ ≤ 2 * a - b := le_of_mul_le_mul_left (hμK.trans hab) hK0
  have e3 := e0 _ hd
  have e4 : τ * (2 * a - b) = 2 * (τ * a) - τ * b := by ring
  have hsmall : 39690 * Real.exp (7 / 2 * (μ / 2 ^ 17 * τ)) ≤ q ^ (1 / 1024 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h2
    rw [Real.rpow_def_of_pos hq0]
    refine Real.exp_le_exp.2 ?_
    have h4 : μ / 2 ^ 17 * τ = lq / 2 ^ 13 := by
      rw [div_mul_eq_mul_div, mul_comm μ, hτμ]
      ring
    rw [h4]
    change _ ≤ lq * _
    linarith
  have ha0 := hs.trans_le hsa
  have hb0 := hs.trans_le hsb
  have hJ0 := hs.trans_le hsJ
  have e5 : τ * y = τ * h - τ * a - τ * J / 2 + τ * b / 2 := by rw [hy]; ring
  rcases le_total 0 y with hy1 | hy1
  · -- the Higgs regime
    have e6 := e0 y (by rwa [abs_of_nonneg hy1] at hμy)
    refine hasGap_torus (κ := true) hτ0 ha0 hb0.le hJ0 hh H (.of_forall fun r ↦ ?_) (by positivity)
      hsmall hf
    refine hasEnergy_higgs (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
      (Nat.cast_nonneg r)
    · change τ * J / 2 + 4 * lq ≤ _
      linarith
    · change 2 * (τ * a / 2) + τ * J / 2 + 4 * lq ≤ _
      linarith
  · -- confinement
    have e6 := e0 (-y) (by rwa [abs_of_nonpos hy1] at hμy)
    refine hasGap_torus (κ := false) hτ0 ha0 hb0.le hJ0 hh H
      (eventually_hasEnergy_confinement (by positivity) (by positivity) (by positivity)
        (by positivity) ?_ ?_) (by positivity) hsmall hf
    · change τ * b / 2 + 4 * lq < _
      linarith
    · change τ * b / 2 + 2 * (τ * h / 2) + 4 * lq < _
      linarith

end LGT.GroupElement

end
