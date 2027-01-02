/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeChains

/-!
# At most two low levels of a gauge theory with matter in every dimension

Let `G` be a finite group, abelian or not, on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`, and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on all states of the links: the gauge theory with a matter field with values in `G`, in the unitary
gauge, `h` the coupling of the hops of the matter.

* `LGT.Hypercubic.exists_two_levels`: **for every `d ≥ 2` and `K ≥ 1` there are `c > 0` and `q₀`
  such that for every finite group with at least `q₀` elements, all couplings `a, b, J ≥ s > 0`
  with `a, J ≤ K s` and `d a - d (d - 1) / 2 b ≥ s / K`, every `h ≥ 0` and every `ℓ ≥ 1`, a space
  of states with energies below `E₀ + c s` has dimension at most two.** The number `c` does not
  depend on `ℓ`, on the group or on `h`, and the field of the corner of the energy is included.

The last condition on the couplings says that the topologically ordered state has a larger energy
per vertex than the confined one; for `d = 2` it is `2 a - b ≥ s / K`. Without it
the states with topological order are expected to be low, too.

*Proof.* Cubes that are neither confined nor in the Higgs phase are improbable
(`LGT.Hypercubic.sum_off_le`). So chains of such cubes through long times have a small weight
(`LGT.Hypercubic.chainBound_cube`), and `LGT.GroupElement.finrank_le_two` applies.

**What is not proved.** That there is only one level away from the corner. The torus has an even
size, and `c` and `q₀` are not computed.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory MatterVariables

/-- **Topological order has a smaller weight than confinement**, for long times and short steps. -/
theorem eventually_order {d D : ℕ} {σ a b v q : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hv : 0 < v)
    (hq : 1 ≤ q) (hqa : d * (σ * a) ≤ q)
    (h : 4 * Real.exp 1 / v ≤ Real.exp (σ * (d * a - D * b))) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop,
      q ^ (d + 1) * ((1 + σ * a / (r * q)) ^ d * Real.exp (σ * b / r) ^ D) ^ (2 * m * r) ≤
        v ^ (2 * m) * ((1 + q * (σ * a / (r * q))) ^ d) ^ (2 * m * r) := by
  have hq0 : 0 < q := by linarith
  have h1 : ∀ᶠ m : ℕ in atTop, q ^ (d + 1) ≤ 2 ^ (2 * m) := by
    have h2 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ 2) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [h2.eventually (eventually_ge_atTop (q ^ (d + 1)))] with m hm
    rwa [pow_mul]
  have h2 : ∀ᶠ r : ℕ in atTop, Real.exp (d * (σ * a)) / 2 ≤ ((1 + σ * a / r) ^ r) ^ d := by
    have h3 := (Real.tendsto_one_add_div_pow_exp (σ * a)).pow d
    rw [← Real.exp_natCast_mul] at h3
    exact (h3.eventually (lt_mem_nhds (half_lt_self (Real.exp_pos _)))).mono fun _ h ↦ h.le
  filter_upwards [h1] with m hm
  filter_upwards [h2, eventually_gt_atTop 0] with r hr hr0
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  have h3 : (1 + σ * a / (r * q)) ^ r ≤ Real.exp (σ * a / q) := by
    have h4 := Real.add_one_le_exp (σ * a / (r * q))
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le h4) r).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  have h4 : ((1 + σ * a / (r * q)) ^ d * Real.exp (σ * b / r) ^ D) ^ r ≤
      Real.exp 1 * Real.exp (σ * (D * b)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d, pow_mul]
    refine mul_le_mul ((pow_le_pow_left₀ (by positivity) h3 d).trans ?_) (le_of_eq ?_)
      (by positivity) (by positivity)
    · rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      rw [← mul_div_assoc, div_le_one hq0]
      exact hqa
    · rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp
  have h5 : q * (σ * a / (r * q)) = σ * a / r := by field_simp
  have h6 : 2 * (Real.exp 1 * Real.exp (σ * (D * b))) ≤ v * (Real.exp (d * (σ * a)) / 2) := by
    rw [div_le_iff₀ hv] at h
    have h7 : Real.exp (d * (σ * a)) = Real.exp (σ * (d * a - D * b)) * Real.exp (σ * (D * b)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_right h (Real.exp_pos (σ * (D * b))).le
    linarith
  rw [h5, mul_comm (2 * m) r, pow_mul _ r, pow_mul _ r, ← pow_mul _ d r, mul_comm d r,
    pow_mul _ r d]
  calc _ ≤ 2 ^ (2 * m) * (Real.exp 1 * Real.exp (σ * (D * b))) ^ (2 * m) :=
        mul_le_mul hm (pow_le_pow_left₀ (by positivity) h4 _) (by positivity) (by positivity)
    _ = (2 * (Real.exp 1 * Real.exp (σ * (D * b)))) ^ (2 * m) := (mul_pow _ _ _).symm
    _ ≤ (v * (Real.exp (d * (σ * a)) / 2)) ^ (2 * m) := pow_le_pow_left₀ (by positivity) h6 _
    _ = v ^ (2 * m) * (Real.exp (d * (σ * a)) / 2) ^ (2 * m) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

/-- **Cubes that are off are improbable for groups of large order.** The length of a half slab is
`T / s`. -/
theorem exists_offBound {d : ℕ} (hd : 2 ≤ d) {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ T : ℝ, 0 < T ∧ ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      q₀ ≤ Fintype.card G → ∀ {s a b J h : ℝ}, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s →
      J ≤ K * s → s ≤ K * (d * a - squaresPerVertex d * b) → 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ],
      ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero m] [NeZero r],
        OffBound G ℓ hd (T / s) a b J h (2 * t) m r := by
  have hv : 0 < t ^ 2 := pow_pos ht 2
  have hK0 : 0 < K := by linarith
  obtain ⟨T, hT, hT₀, q₀, hq₀⟩ := exists_costs hd K hv (K * Real.log (4 * Real.exp 1 / t ^ 2))
  refine ⟨T, hT, max q₀ (max 1 ⌈d * (T * K)⌉₊), fun G _ _ _ hG s a b J h hs hsa hsb hsJ haK hJK hab
    hh ℓ _ ↦ ?_⟩
  have hG1 := (le_max_left _ _).trans ((le_max_right _ _).trans hG)
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG1
  have ha := hs.trans_le hsa
  have hσ : 0 < T / s := div_pos hT hs
  have hσa : T / s * a ≤ T * K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left haK hT.le
  have hqa : d * (T / s * a) ≤ Fintype.card G := by
    refine (mul_le_mul_of_nonneg_left hσa (Nat.cast_nonneg d)).trans ((Nat.le_ceil _).trans ?_)
    exact Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hG))
  have hD : (Fintype.card (Plane d) : ℝ) = squaresPerVertex d := by
    have h1 : (2 * Fintype.card (Plane d) : ℝ) = d * ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_card_plane (d := d)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    unfold squaresPerVertex
    linarith
  have hord := eventually_order (d := d) (D := Fintype.card (Plane d)) (b := b) hσ ha hv hq hqa (by
    rw [hD, ← Real.log_le_iff_le_exp (by positivity)]
    refine le_of_mul_le_mul_left (hT₀.trans ?_) hK0
    calc T = T / s * s := (div_mul_cancel₀ T hs.ne').symm
      _ ≤ T / s * (K * (d * a - squaresPerVertex d * b)) := mul_le_mul_of_nonneg_left hab hσ.le
      _ = _ := by ring)
  filter_upwards [hq₀ _ ((le_max_left _ _).trans hG) hs hsa hsb hsJ haK hJK hh, hord] with m h1 h2
  filter_upwards [h1, h2] with r h3 h4 _ _ S
  obtain ⟨A, B, Λ, w, ε, z, θ, ξl, ξv, H, hΛ, hcost⟩ := h3
  have hk : (linkDegree d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold linkDegree; omega)
  have hη : Real.exp (T / s * h / (r * linkDegree d)) ^ linkDegree d =
      Real.exp (T / s * h / r) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  have hJ := hs.le.trans hsJ
  have hbad := fun S ↦ sum_bad_le (G := G) (ℓ := ℓ) (m := m) hd H hΛ S
  rw [hη] at hbad
  have h0 : 0 ≤ badCost (Fintype.card G) d m r (T / s * a / (r * Fintype.card G))
      (T / s * J / (r * Fintype.card G)) w ε z θ := by
    have := H.x_nonneg
    have := H.y_nonneg
    have := H.ε_nonneg
    have := H.θ_nonneg
    have := one_pos.trans_le H.one_le_w
    unfold badCost
    positivity
  have hb0 := hs.le.trans hsb
  refine sum_off_le hd H.x_nonneg H.y_nonneg (Real.exp_pos _).le (Real.exp_pos _).le ht.le ht1
    (fun S ↦ (hbad S).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hcost _) ?_))
      (fun S ↦ sum_order_le hd H.x_nonneg H.y_nonneg (Real.one_le_exp (by positivity))
        (Real.one_le_exp (by positivity)) hv.le h4 S) S
  exact sum_nonneg fun g _ ↦ slabWeight_nonneg hσ.le ha.le hJ g

/-- **At most two low levels, for every field `h ≥ 0` and in every dimension `d ≥ 2`.** See the
module docstring. -/
theorem exists_two_levels {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ h : ℝ, 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ)
      (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
      IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f →
      ∀ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
          (hypercubicSquares (2 * ℓ) d) a b J h f⟫_ℂ < (E₀ + c * s) * ‖f‖ ^ 2) →
        Module.finrank ℂ W ≤ 2 := by
  have he := Real.exp_pos 1
  have hΔ0 : (0 : ℝ) < nearCount d := by unfold nearCount; positivity
  have hΔ : (1 : ℝ) ≤ nearCount d := by
    have h1 : 1 ≤ nearCount d := Nat.one_le_iff_ne_zero.2 (by unfold nearCount; positivity)
    exact_mod_cast h1
  set t : ℝ := 1 / (2 * nearCount d * Real.exp 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  obtain ⟨T, hT, q₀, hq₀⟩ := exists_offBound hd hK ht0 ht1
  refine ⟨1 / (14 * T), by positivity, q₀,
    fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h hh ℓ _ E₀ f hf W hW ↦ ?_⟩
  have ha := hs.trans_le hsa
  have hJ := hs.trans_le hsJ
  have hb := hs.le.trans hsb
  have hσ : 0 < T / s := div_pos hT hs
  set g := s / (7 * T) with hg
  have hg0 : 0 < g := by positivity
  have hgσ : 7 * (g * (T / s)) = 1 := by rw [hg]; field_simp
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) ha hb hJ.le hh
  have h1 := lowest_eq_sub ha.le hb hJ.le hh hΩ hl hf.ne_zero hf.energy hf.lowest
  have h2 := chainBound_cube (hd := hd) (u := 2 * t) hσ ha hb hJ hh (by positivity) hg0.le (by
    rw [hgσ, ht]
    refine le_of_eq ?_
    field_simp) ((hq₀ G hG hs hsa hsb hsJ haK hJK hab hh ℓ).mono fun m hm _ ↦ hm.mono
      fun r hr _ ↦ hr) hΩ hl
  rw [h1] at h2
  refine finrank_le_two ha hb hJ.le hh linkList_ne_nil hypercubicTorus_connected hf.ne_zero
    hf.energy hf.lowest hg0 (by positivity) h2 W fun f hfW hf0 ↦ (hW f hfW hf0).trans_eq ?_
  congr 2
  rw [hg]
  field_simp
  norm_num

end LGT.Hypercubic

end
