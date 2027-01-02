/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeChains
import LGTLean.Models.PureGauge.PureInMatter
import LGTLean.Net.GapOfLevels

/-!
# The low levels of a gauge theory with matter in every dimension

Let `G` be a finite group, abelian or not, on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`, and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on all states of the links: the gauge theory with a matter field with values in `G`, in the unitary
gauge, `h` the coupling of the hops of the matter. Per vertex the simple states have the energies
`D b + d h` (confinement), `d a + J` (Higgs) and `d a + d h` (topological order), with
`D = d(d-1)/2`. The first two are equal at the field `h* = (d a + J - D b) / d`. Let
`a, b, J ≥ s > 0`, `a, J ≤ K s` and `d a - D b ≥ s / K`, so that topological order has a larger
energy than confinement.

* `LGT.Hypercubic.exists_gap`: **for every `d ≥ 2` there is `c > 0`, and for every `K` there is
  `q₀`, such that for every finite group with at least `q₀` elements, every `h ≥ 0` with
  `|h - h*| ≥ s |G| ^ (-1/10)` and every `ℓ ≥ 1` there is one ground state, with a gap of at least
  `c min (s / K) |h - h*|`.**
* `LGT.Hypercubic.exists_two_levels`: **for every `h ≥ 0`, also inside this window, at most two
  levels are below `E₀ + c s / K`.**

The bounds do not depend on `ℓ` or on the group. So there is a gap on both sides of the line between
confinement and the Higgs regime, up to a window that shrinks with the order of the group, and at
most two levels in the window.

*Proof.* Take slabs of a length `T / μ`, with `μ` the least of `s / K` and `|h - h*|`. Then cubes
that are in none of the allowed phases are improbable: each phase that is not allowed has a larger
energy, by at least `μ`, than one that is (`LGT.Hypercubic.exists_offBound`). Both confinement and
the Higgs phase are allowed in the second theorem, and three copies of the history are used; only
the one with the lower energy in the first theorem, with two copies. Chains of cubes that are off
have a small weight (`LGT.Hypercubic.chainBound_cube`), and
`LGT.GroupElement.finrank_le_of_chainBound` applies.

**What is not proved.** In the window, that there is only one level for all `h` but one. The torus
has an even size, and `c` and `q₀` are not computed.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory MatterVariables

/-! ### The weights of the phases -/

/-- The energy that a phase gains for each vertex. -/
def phaseRate (d : ℕ) (a b J h : ℝ) : Phase → ℝ
  | .order => squaresPerVertex d * b + J
  | .confined => d * a + J
  | .higgs => squaresPerVertex d * b + d * h

theorem card_plane_eq {d : ℕ} (hd : 2 ≤ d) : (Fintype.card (Plane d) : ℝ) = squaresPerVertex d := by
  have h1 : (2 * Fintype.card (Plane d) : ℝ) = d * ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_plane (d := d)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
  unfold squaresPerVertex
  linarith

theorem one_add_pow_le {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 0 < r) :
    (1 + t / r) ^ r ≤ Real.exp t := by
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le
    (Real.add_one_le_exp (t / r))) r).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

section Weights

variable {d : ℕ} {σ a b J h q : ℝ}

/-- The weight of a slab in a phase, from above. -/
theorem upperWeight_pow_le (hd : 2 ≤ d) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hq : 0 < q)
    (hqa : d * (σ * a) ≤ q) (hqJ : σ * J ≤ q) (τ : Phase) {r : ℕ} (hr : 0 < r) :
    upperWeight d q (σ * a / (r * q)) (σ * J / (r * q)) (Real.exp (σ * b / r))
      (Real.exp (σ * h / r)) τ ^ r ≤ Real.exp 2 * Real.exp (σ * phaseRate d a b J h τ) := by
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hexp : ∀ (c : ℝ) (n : ℕ), (Real.exp (c / r) ^ n) ^ r = Real.exp (n * c) := fun c n ↦ by
    rw [← pow_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hcast : ∀ c : ℝ, c / (r * q) = c / q / r := fun c ↦ by field_simp
  have hmul : ∀ c : ℝ, q * (c / (r * q)) = c / r := fun c ↦ by field_simp
  have e1 : ((1 + σ * a / (r * q)) ^ d) ^ r ≤ Real.exp 1 := by
    rw [← pow_mul, mul_comm d r, pow_mul, hcast]
    refine (pow_le_pow_left₀ (by positivity) (one_add_pow_le (by positivity) hr) d).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by rw [← mul_div_assoc, div_le_one hq]; exact hqa)
  have e2 : (1 + σ * J / (r * q)) ^ r ≤ Real.exp 1 := by
    rw [hcast]
    exact (one_add_pow_le (by positivity) hr).trans (Real.exp_le_exp.2 ((div_le_one hq).2 hqJ))
  have e3 : ((1 + q * (σ * a / (r * q))) ^ d) ^ r ≤ Real.exp (d * (σ * a)) := by
    rw [← pow_mul, mul_comm d r, pow_mul, hmul, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (one_add_pow_le (by positivity) hr) d
  have e4 : (1 + q * (σ * J / (r * q))) ^ r ≤ Real.exp (σ * J) := by
    rw [hmul]
    exact one_add_pow_le (by positivity) hr
  have hD := card_plane_eq hd
  have f1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have f2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  cases τ with
  | order =>
    have h1 : Real.exp (σ * phaseRate d a b J h .order) =
        Real.exp (Fintype.card (Plane d) * (σ * b)) * Real.exp (σ * J) := by
      rw [← Real.exp_add, hD, phaseRate]
      congr 1
      ring
    rw [upperWeight, conPart, mul_pow, mul_pow, hexp, h1, f2]
    calc _ ≤ Real.exp (Fintype.card (Plane d) * (σ * b)) *
          (Real.exp 1 * Real.exp 1 * Real.exp (σ * J)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (e1.trans ?_) e4 (by positivity)
            (by positivity)) (Real.exp_pos _).le
          exact le_mul_of_one_le_left (Real.exp_pos 1).le f1
      _ = _ := by ring
  | confined =>
    have h1 : Real.exp (σ * phaseRate d a b J h .confined) =
        Real.exp (d * (σ * a)) * Real.exp (σ * J) := by
      rw [← Real.exp_add, phaseRate]
      congr 1
      ring
    rw [upperWeight, conPart, one_mul, mul_pow, h1]
    refine (mul_le_mul e3 e4 (by positivity) (by positivity)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_two)
  | higgs =>
    have h1 : Real.exp (σ * phaseRate d a b J h .higgs) =
        Real.exp (Fintype.card (Plane d) * (σ * b)) * Real.exp (d * (σ * h)) := by
      rw [← Real.exp_add, hD, phaseRate]
      congr 1
      ring
    rw [upperWeight, conPart, mul_pow, mul_pow, mul_pow, hexp, hexp, h1, f2]
    calc _ ≤ Real.exp (Fintype.card (Plane d) * (σ * b)) * Real.exp (d * (σ * h)) *
          (Real.exp 1 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (by positivity) (by positivity))
            (by positivity)
      _ = _ := by ring

/-- The weight of a slab in a phase, for short steps. -/
theorem tendsto_lowerWeight_pow (hd : 2 ≤ d) (hq : 0 < q) (τ : Phase) :
    Tendsto (fun r : ℕ ↦ lowerWeight d q (σ * a / (r * q)) (σ * J / (r * q))
      (Real.exp (σ * b / r)) (Real.exp (σ * h / r)) τ ^ r) atTop
        (𝓝 (Real.exp (σ * phaseRate d a b J h τ))) := by
  have hD := card_plane_eq hd
  have hexp : ∀ (c : ℝ) (n r : ℕ), 0 < r → (Real.exp (c / r) ^ n) ^ r = Real.exp (n * c) :=
    fun c n r hr ↦ by
      have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr
      rw [← pow_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp
  have hmul : ∀ (c : ℝ) (r : ℕ), 0 < r → q * (c / (r * q)) = c / r := fun c r hr ↦ by
    have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr
    field_simp
  have hJ := Real.tendsto_one_add_div_pow_exp (σ * J)
  have ha := (Real.tendsto_one_add_div_pow_exp (σ * a)).pow d
  cases τ with
  | order =>
    have h1 : Real.exp (σ * phaseRate d a b J h .order) =
        Real.exp (Fintype.card (Plane d) * (σ * b)) * Real.exp (σ * J) := by
      rw [← Real.exp_add, hD, phaseRate]
      congr 1
      ring
    rw [h1]
    refine (hJ.const_mul _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [lowerWeight, conPart, mul_pow, hexp _ _ _ hr, hmul _ _ hr]
  | confined =>
    have h1 : Real.exp (σ * phaseRate d a b J h .confined) =
        Real.exp (σ * a) ^ d * Real.exp (σ * J) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, phaseRate]
      congr 1
      ring
    rw [h1]
    refine (ha.mul hJ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [lowerWeight, conPart, one_mul, mul_pow, hmul _ _ hr, hmul _ _ hr]
    ring
  | higgs =>
    have h1 : Real.exp (σ * phaseRate d a b J h .higgs) =
        Real.exp (Fintype.card (Plane d) * (σ * b)) * Real.exp (d * (σ * h)) := by
      rw [← Real.exp_add, hD, phaseRate]
      congr 1
      ring
    rw [h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [lowerWeight, conPart, mul_pow, hexp _ _ _ hr, hexp _ _ _ hr]

/-- **A phase with a smaller rate has a smaller weight**, for long times and short steps. -/
theorem eventually_phase (hd : 2 ≤ d) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hq : 1 ≤ q)
    (hqa : d * (σ * a) ≤ q) (hqJ : σ * J ≤ q) {v : ℝ} (hv : 0 < v) {τ τ' : Phase}
    (H : 4 * Real.exp 2 / v ≤
      Real.exp (σ * (phaseRate d a b J h τ' - phaseRate d a b J h τ))) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop,
      q ^ (d + 1) * upperWeight d q (σ * a / (r * q)) (σ * J / (r * q)) (Real.exp (σ * b / r))
        (Real.exp (σ * h / r)) τ ^ (2 * m * r) ≤
      v ^ (2 * m) * lowerWeight d q (σ * a / (r * q)) (σ * J / (r * q)) (Real.exp (σ * b / r))
        (Real.exp (σ * h / r)) τ' ^ (2 * m * r) := by
  have hq0 : 0 < q := by linarith
  have h1 : ∀ᶠ m : ℕ in atTop, q ^ (d + 1) ≤ 2 ^ (2 * m) := by
    have h2 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ 2) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [h2.eventually (eventually_ge_atTop (q ^ (d + 1)))] with m hm
    rwa [pow_mul]
  have h2 := (tendsto_lowerWeight_pow (σ := σ) (a := a) (b := b) (J := J) (h := h) hd hq0
    τ').eventually (lt_mem_nhds (half_lt_self (Real.exp_pos _)))
  have h3 : 2 * (Real.exp 2 * Real.exp (σ * phaseRate d a b J h τ)) ≤
      v * (Real.exp (σ * phaseRate d a b J h τ') / 2) := by
    rw [div_le_iff₀ hv, mul_sub, Real.exp_sub, div_mul_eq_mul_div,
      le_div_iff₀ (Real.exp_pos _)] at H
    linarith
  filter_upwards [h1] with m hm
  filter_upwards [h2, eventually_gt_atTop 0] with r hr hr0
  have h4 := upperWeight_pow_le (b := b) (h := h) hd hσ ha hJ hq0 hqa hqJ τ hr0
  have h5 : 0 ≤ upperWeight d q (σ * a / (r * q)) (σ * J / (r * q)) (Real.exp (σ * b / r))
      (Real.exp (σ * h / r)) τ := by
    have := conPart_nonneg (d := d) (Real.exp_pos (σ * b / r)).le (Real.exp_pos (σ * h / r)).le τ
    cases τ <;> unfold upperWeight <;> positivity
  rw [mul_comm (2 * m) r, pow_mul _ r, pow_mul _ r]
  calc _ ≤ 2 ^ (2 * m) * (Real.exp 2 * Real.exp (σ * phaseRate d a b J h τ)) ^ (2 * m) :=
        mul_le_mul hm (pow_le_pow_left₀ (pow_nonneg h5 _) h4 _) (by positivity) (by positivity)
    _ = (2 * (Real.exp 2 * Real.exp (σ * phaseRate d a b J h τ))) ^ (2 * m) :=
        (mul_pow _ _ _).symm
    _ ≤ (v * (Real.exp (σ * phaseRate d a b J h τ') / 2)) ^ (2 * m) :=
        pow_le_pow_left₀ (by positivity) h3 _
    _ = v ^ (2 * m) * (Real.exp (σ * phaseRate d a b J h τ') / 2) ^ (2 * m) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr.le _) (by positivity)

end Weights

/-! ### Cubes that are off -/

/-- **Cubes that are in no allowed phase are improbable for groups of large order**, if each phase
that is not allowed has a rate that is smaller by `μ` than that of an allowed one. The length of a
half slab is `T / μ`, and `T` depends on `d` and `t` only. -/
theorem exists_offBound {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ T : ℝ, 0 < T ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
      (K : ℝ), 1 ≤ K → K ^ 8 ≤ c₀ * Fintype.card G → ∀ {μ a b J h : ℝ}, 0 < μ → μ ≤ a → μ ≤ b →
      μ ≤ J → a ≤ K * μ → J ≤ K * μ → 0 ≤ h → ∀ ok : Bool → Prop,
      (∀ τ, IsForbidden ok τ → ∃ κ, ok κ ∧
        μ ≤ phaseRate d a b J h (phaseOf κ) - phaseRate d a b J h τ) →
      ∀ (ℓ : ℕ) [NeZero ℓ], ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero m] [NeZero r],
        OffBound G ℓ ok hd (T / μ) a b J h (8 * t) m r := by
  have hv : 0 < t ^ 4 := pow_pos ht 4
  obtain ⟨T, hT, hT₀, c₁, hc₁, H⟩ := exists_costs hd hv (Real.log (4 * Real.exp 2 / t ^ 4))
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨T, hT, min c₁ (1 / (d * T)), lt_min hc₁ (by positivity),
    fun G _ _ _ K hK hKq μ a b J h hμ hμa hμb hμJ haK hJK hh ok hok ℓ _ ↦ ?_⟩
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have ha := hμ.le.trans hμa
  have hb := hμ.le.trans hμb
  have hJ := hμ.le.trans hμJ
  have hσ : 0 < T / μ := div_pos hT hμ
  have hTK : d * (T * K) ≤ Fintype.card G := by
    have h1 : K ≤ K ^ 8 := le_self_pow₀ hK (by norm_num)
    have h2 := h1.trans (hKq.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq0.le))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
    linarith
  have hσK : ∀ c, c ≤ K * μ → T / μ * c ≤ T * K := fun c hc ↦ by
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc hT.le
  have hqa : d * (T / μ * a) ≤ Fintype.card G :=
    (mul_le_mul_of_nonneg_left (hσK a haK) hd0.le).trans hTK
  have hqJ : T / μ * J ≤ Fintype.card G :=
    ((hσK J hJK).trans (le_mul_of_one_le_left (by positivity) hd1)).trans hTK
  have hphase : ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ τ, IsForbidden ok τ → ∃ τ',
      (Fintype.card G : ℝ) ^ (d + 1) * upperWeight d (Fintype.card G)
        (T / μ * a / (r * Fintype.card G)) (T / μ * J / (r * Fintype.card G))
          (Real.exp (T / μ * b / r)) (Real.exp (T / μ * h / r)) τ ^ (2 * m * r) ≤
      (t ^ 4) ^ (2 * m) * lowerWeight d (Fintype.card G) (T / μ * a / (r * Fintype.card G))
        (T / μ * J / (r * Fintype.card G)) (Real.exp (T / μ * b / r)) (Real.exp (T / μ * h / r))
          τ' ^ (2 * m * r) := by
    have h1 : ∀ τ : Phase, ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, IsForbidden ok τ → ∃ τ',
        (Fintype.card G : ℝ) ^ (d + 1) * upperWeight d (Fintype.card G)
          (T / μ * a / (r * Fintype.card G)) (T / μ * J / (r * Fintype.card G))
            (Real.exp (T / μ * b / r)) (Real.exp (T / μ * h / r)) τ ^ (2 * m * r) ≤
        (t ^ 4) ^ (2 * m) * lowerWeight d (Fintype.card G) (T / μ * a / (r * Fintype.card G))
          (T / μ * J / (r * Fintype.card G)) (Real.exp (T / μ * b / r)) (Real.exp (T / μ * h / r))
            τ' ^ (2 * m * r) := fun τ ↦ by
      by_cases hτ : IsForbidden ok τ
      · obtain ⟨κ, -, h2⟩ := hok τ hτ
        refine (eventually_phase (b := b) (h := h) hd hσ.le ha hJ hq hqa hqJ hv (τ := τ)
          (τ' := phaseOf κ) ?_).mono fun m hm ↦ hm.mono fun r hr _ ↦ ⟨_, hr⟩
        rw [← Real.log_le_iff_le_exp (by positivity)]
        calc _ ≤ T := hT₀
          _ = T / μ * μ := (div_mul_cancel₀ T hμ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hσ.le
      · exact .of_forall fun m ↦ .of_forall fun r h ↦ (hτ h).elim
    filter_upwards [eventually_all.2 h1] with m hm
    filter_upwards [eventually_all.2 hm] with r hr using hr
  filter_upwards [H _ K Fintype.card_pos hK (hKq.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) hq0.le)) hμ hμa hμb hμJ haK hJK hh, hphase] with m h1 h2
  filter_upwards [h1, h2] with r h3 h4 _ _ S
  obtain ⟨A, B, Λ, w, ε, z, θ, ξl, ξv, H, hΛ, hcost⟩ := h3
  have hk : (linkDegree d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold linkDegree; omega)
  have hη : Real.exp (T / μ * h / (r * linkDegree d)) ^ linkDegree d =
      Real.exp (T / μ * h / r) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  have hbad := fun S ↦ sum_bad_le (G := G) (ℓ := ℓ) (m := m) hd H hΛ S
  rw [hη] at hbad
  have h0 : 0 ≤ badCost (Fintype.card G) d m r (T / μ * a / (r * Fintype.card G))
      (T / μ * J / (r * Fintype.card G)) w ε z θ := by
    have := H.x_nonneg
    have := H.y_nonneg
    have := H.ε_nonneg
    have := H.θ_nonneg
    have := one_pos.trans_le H.one_le_w
    unfold badCost
    positivity
  refine sum_off_le hd H.x_nonneg H.y_nonneg (Real.exp_pos _).le (Real.exp_pos _).le ht.le ht1
    (fun c hc S ↦ ?_) S
  cases c with
  | none =>
    refine (hbad S).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hcost _) ?_)
    exact sum_nonneg fun g _ ↦ slabWeight_nonneg hσ.le ha hJ g
  | some τ =>
    obtain ⟨τ', h5⟩ := h4 τ (hc τ rfl)
    exact sum_phase_le hd H.x_nonneg H.y_nonneg (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity)) hv.le h5 S

/-! ### The levels -/

/-- **The number of the low levels**, for a set of allowed phases. -/
theorem exists_levels {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (K : ℝ), 1 ≤ K →
    K ^ 8 ≤ c₀ * Fintype.card G → ∀ {μ a b J h : ℝ}, 0 < μ → μ ≤ a → μ ≤ b → μ ≤ J →
    a ≤ K * μ → J ≤ K * μ → 0 ≤ h → ∀ (ok : Bool → Prop) (n : ℕ), 0 < n → n ≤ 2 →
    FewKinds ok n → (∀ τ, IsForbidden ok τ → ∃ κ, ok κ ∧
      μ ≤ phaseRate d a b J h (phaseOf κ) - phaseRate d a b J h τ) →
    ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
      IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f →
      ∀ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
          (hypercubicSquares (2 * ℓ) d) a b J h f⟫_ℂ < (E₀ + c * μ / n) * ‖f‖ ^ 2) →
        Module.finrank ℂ W ≤ n := by
  have he := Real.exp_pos 1
  have hΔ0 : (0 : ℝ) < nearCount d := by unfold nearCount; positivity
  have hΔ : (1 : ℝ) ≤ nearCount d := by
    have h1 : 1 ≤ nearCount d := Nat.one_le_iff_ne_zero.2 (by unfold nearCount; positivity)
    exact_mod_cast h1
  set t : ℝ := 1 / (8 * nearCount d * Real.exp 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  obtain ⟨T, hT, c₀, hc₀, H⟩ := exists_offBound hd ht0 ht1
  refine ⟨1 / (7 * T), by positivity, c₀, hc₀, fun G _ _ _ K hK hKq μ a b J h hμ hμa hμb hμJ haK hJK
    hh ok n hn hn2 hkinds hok ℓ _ E₀ f hf W hW ↦ ?_⟩
  have ha := hμ.trans_le hμa
  have hJ := hμ.trans_le hμJ
  have hb := hμ.le.trans hμb
  have hσ : 0 < T / μ := div_pos hT hμ
  set g := 1 / (7 * T) * μ with hg
  have hg0 : 0 < g := by positivity
  have hgσ : 7 * (g * (T / μ)) = 1 := by rw [hg]; field_simp
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) ha hb hJ.le hh
  have h1 := lowest_eq_sub ha.le hb hJ.le hh hΩ hl hf.ne_zero hf.energy hf.lowest
  have h2 := chainBound_cube (ok := ok) (n := n) (hd := hd) (u := 8 * t) hn2 hσ ha hb hJ hh
    (by positivity) hg0.le (by
      rw [hgσ, ht]
      refine le_of_eq ?_
      field_simp) ((H G K hK hKq hμ hμa hμb hμJ haK hJK hh ok hok ℓ).mono fun m hm _ ↦ hm.mono
        fun r hr _ ↦ hr) hΩ hl
  rw [h1] at h2
  exact finrank_le_of_chainBound hn hkinds ha hb hJ.le hh linkList_ne_nil hypercubicTorus_connected
    hf.ne_zero hf.energy hf.lowest hg0 (by positivity) h2 W hW

/-- **At most two low levels, for every field `h ≥ 0` and in every dimension `d ≥ 2`.** The number
`c` depends on `d` only. -/
theorem exists_two_levels {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ h : ℝ, 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ)
      (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
      IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f →
      ∀ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
          (hypercubicSquares (2 * ℓ) d) a b J h f⟫_ℂ < (E₀ + c * (s / K)) * ‖f‖ ^ 2) →
        Module.finrank ℂ W ≤ 2 := by
  obtain ⟨c, hc, c₀, hc₀, H⟩ := exists_levels hd
  refine ⟨c / 2, by positivity, fun K hK ↦ ⟨⌈(K * K) ^ 8 / c₀⌉₊, fun G _ _ _ hG s a b J hs hsa hsb
    hsJ haK hJK hab h hh ℓ _ E₀ f hf W hW ↦ ?_⟩⟩
  have hK0 : 0 < K := by linarith
  have hμs : s / K ≤ s := div_le_self hs.le hK
  have hKs : K * K * (s / K) = K * s := by field_simp
  refine H G (K * K) (one_le_mul_of_one_le_of_one_le hK hK) ?_ (div_pos hs hK0) (hμs.trans hsa)
    (hμs.trans hsb) (hμs.trans hsJ) (hKs ▸ haK) (hKs ▸ hJK) hh (fun _ ↦ True) 2 two_pos le_rfl
      fewKinds_two (fun τ hτ ↦ ?_) ℓ E₀ f hf W fun f hfW hf0 ↦ (hW f hfW hf0).trans_eq ?_
  · rw [← div_le_iff₀' hc₀]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hG)
  · cases τ with
    | order =>
      refine ⟨false, trivial, ?_⟩
      rw [div_le_iff₀' hK0]
      change s ≤ K * (d * a + J - (squaresPerVertex d * b + J))
      linarith
    | confined => exact absurd rfl (hτ false trivial)
    | higgs => exact absurd rfl (hτ true trivial)
  · push_cast
    ring

/-- The order of the group from which on the window is as needed. -/
theorem exists_order_window {c₀ : ℝ} (hc₀ : 0 < c₀) (K : ℝ) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    (1 : ℝ) ≤ q ∧ (K * (K + (q : ℝ) ^ (1 / 10 : ℝ))) ^ 8 ≤ c₀ * q := by
  have hq := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : ∀ᶠ q : ℕ in atTop, (K * (|K| + 1)) ^ 8 / c₀ ≤ (q : ℝ) ^ (1 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp hq).eventually (eventually_ge_atTop _)
  obtain ⟨q₀, h2⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  refine ⟨q₀, fun q hq ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h2 q hq
  have h5 : (1 : ℝ) ≤ q := by exact_mod_cast h4
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨h5, ?_⟩
  set Q := (q : ℝ) ^ (1 / 10 : ℝ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow h5 (by norm_num)
  have h6 : |K + Q| ≤ (|K| + 1) * Q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by linarith : 0 < Q)]
    nlinarith [abs_nonneg K]
  have h7 : (K * (K + Q)) ^ 8 ≤ (K * (|K| + 1)) ^ 8 * Q ^ 8 := by
    have h8 : (K * (K + Q)) ^ 8 = (|K| * |K + Q|) ^ 8 := by
      rw [← abs_mul]
      exact (Even.pow_abs (by decide) _).symm
    have h9 : (K * (|K| + 1)) ^ 8 = (|K| * (|K| + 1)) ^ 8 := by
      rw [mul_pow, mul_pow, Even.pow_abs (by decide) K]
    rw [h8, h9, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (abs_nonneg K)
  have h8 : Q ^ 8 * (q : ℝ) ^ (1 / 5 : ℝ) = q := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    norm_num
  rw [div_le_iff₀ hc₀] at h3
  calc _ ≤ (K * (|K| + 1)) ^ 8 * Q ^ 8 := h7
    _ ≤ (q : ℝ) ^ (1 / 5 : ℝ) * c₀ * Q ^ 8 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = c₀ * (Q ^ 8 * (q : ℝ) ^ (1 / 5 : ℝ)) := by ring
    _ = _ := by rw [h8]

/-- **One ground state with a gap outside of a small window, in every dimension `d ≥ 2`.** The
number `c` depends on `d` only. See the module docstring. -/
theorem exists_gap {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ h : ℝ, 0 ≤ h →
    s / (Fintype.card G : ℝ) ^ (1 / 10 : ℝ) ≤ |h - (d * a + J - squaresPerVertex d * b) / d| →
    ∀ (ℓ : ℕ) [NeZero ℓ], ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
      IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f ∧
      ∀ f' : EuclideanSpace ℂ (Link (2 * ℓ) d → G), ⟪f, f'⟫_ℂ = 0 →
        (E₀ + c * min (s / K) |h - (d * a + J - squaresPerVertex d * b) / d|) * ‖f'‖ ^ 2 ≤
          RCLike.re ⟪f', twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J h f'⟫_ℂ := by
  obtain ⟨c, hc, c₀, hc₀, H⟩ := exists_levels hd
  refine ⟨c, hc, fun K hK ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := exists_order_window hc₀ K
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h hh hwin ℓ _ ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ := hq₀ _ hG
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hK0 : 0 < K := by linarith
  have hq0 : (0 : ℝ) < Fintype.card G := by linarith
  set Q := (Fintype.card G : ℝ) ^ (1 / 10 : ℝ) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  set y := h - (d * a + J - squaresPerVertex d * b) / d with hy
  have hdy : d * y = squaresPerVertex d * b + d * h - (d * a + J) := by rw [hy]; field_simp; ring
  have hy0 : 0 < |y| := (by positivity : 0 < s / Q).trans_le hwin
  set μ := min (s / K) |y| with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) hy0
  have hμK : K * μ ≤ s := by
    have := mul_le_mul_of_nonneg_left (min_le_left (s / K) |y|) hK0.le
    rwa [mul_div_cancel₀ _ hK0.ne'] at this
  have hμy : μ ≤ d * |y| := (min_le_right _ _).trans (le_mul_of_one_le_left (abs_nonneg y) hd1)
  have hμs : μ ≤ s := (le_mul_of_one_le_left hμ0.le hK).trans hμK
  have hμd : μ ≤ d * a - squaresPerVertex d * b := le_of_mul_le_mul_left (hμK.trans hab) hK0
  have hsμ : s ≤ (K + Q) * μ := by
    rcases min_choice (s / K) |y| with h4 | h4
    · have h5 : s = K * μ := by rw [hμ, h4]; field_simp
      nlinarith
    · have h5 : s ≤ μ * Q := by rw [hμ, h4]; exact (div_le_iff₀ hQ0).1 hwin
      nlinarith
  have hKK : ∀ c, c ≤ K * s → c ≤ K * (K + Q) * μ := fun c hc ↦ by
    rw [mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hsμ hK0.le)
  -- the phase with the lower energy
  obtain ⟨κ, hκ⟩ : ∃ κ : Bool, ∀ τ, IsForbidden (fun κ' ↦ κ' = κ) τ → ∃ κ', κ' = κ ∧
      μ ≤ phaseRate d a b J h (phaseOf κ') - phaseRate d a b J h τ := by
    rcases le_total 0 y with hy1 | hy1
    · rw [abs_of_nonneg hy1] at hμy
      refine ⟨true, fun τ hτ ↦ ⟨true, rfl, ?_⟩⟩
      cases τ with
      | order =>
        change μ ≤ squaresPerVertex d * b + d * h - (squaresPerVertex d * b + J)
        linarith
      | confined =>
        change μ ≤ squaresPerVertex d * b + d * h - (d * a + J)
        linarith
      | higgs => exact absurd rfl (hτ true rfl)
    · rw [abs_of_nonpos hy1] at hμy
      refine ⟨false, fun τ hτ ↦ ⟨false, rfl, ?_⟩⟩
      cases τ with
      | order =>
        change μ ≤ d * a + J - (squaresPerVertex d * b + J)
        linarith
      | confined => exact absurd rfl (hτ false rfl)
      | higgs =>
        change μ ≤ d * a + J - (squaresPerVertex d * b + d * h)
        linarith
  obtain ⟨E₀, f, hf⟩ := exists_isLowestTwoField (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) a b J h
  refine ⟨E₀, f, hf, fun f' hort ↦ le_inner_of_finrank_le_one
    (isSymmetric_twoFieldHamiltonian _ _ a b J h) (by positivity) hf.ne_zero hf.energy
      (fun W hW ↦ ?_) hort⟩
  exact H G (K * (K + Q)) (one_le_mul_of_one_le_of_one_le hK (by linarith)) hq2 hμ0 (hμs.trans hsa)
    (hμs.trans hsb) (hμs.trans hsJ) (hKK a haK) (hKK J hJK) hh (fun κ' ↦ κ' = κ) 1 one_pos
      one_le_two (fewKinds_one κ) hκ ℓ E₀ f hf W (by simpa using hW)

end LGT.Hypercubic

end
