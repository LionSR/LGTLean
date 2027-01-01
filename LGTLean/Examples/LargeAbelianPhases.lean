/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTopologicalOrder
import LGTLean.Examples.HistoryDecay
import LGTLean.Examples.LargeGroupTransition

/-!
# The corner is the critical point, for large abelian groups

`LGT.AbelianPotts.exists_corner_eq_critical`: **for every finite abelian gauge group of large order,
the coupling where the energy per plaquette has a corner is the critical point of the dual random
clusters**. There is topological order for every `b > b_c`, and the clusters have long-range order
for every `0 < b < b_c`.

*Proof.* The corner is `LGT.GroupElement.exists_corner_large_group`. Its slopes give the decay of
the clusters above `b_c` and the absence of decay below it (`LGTLean/Examples/HistoryDecay.lean`),
and the consequences of both for the gauge theory and the clusters are in
`LGT.AbelianPotts.exists_criticalCoupling`.

**What is not proved here.** For `b < b_c` the theorem has no gap, no uniqueness of the lowest level
and no string tension; these are in `LGT.AbelianPotts.exists_phase_diagram`. That
`LGT.AbelianPotts.HasTopologicalOrder` fails there is in
`LGTLean/Examples/LargeAbelianOrder.lean`. It says nothing at `b = b_c`. No value of the order `q₀`
is given.
-/

open Finset Function Filter Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TorusDensity HistoryCells

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **The corner and the topological order are about one Hamiltonian and one space of states**: that
of `LGT.GroupElement.IsGroundState` and that of `LGT.AbelianPotts.HasTopologicalOrder` agree. -/
theorem torusProjectionHamiltonian_eq (L : ℕ) [NeZero L] (a b : ℝ) :
    torusProjectionHamiltonian G L a b =
        projectionHamiltonian G (rectangularTorus L L) (AbelianDuality.torusPlaquettes L L) a b ∧
      torusPhysical G L = (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical :=
  ⟨rfl, rfl⟩

/-- Another unit of time. -/
theorem isTop_scale {L : ℕ} [NeZero L] {a b l c : ℝ} {φ : ((ZMod L × ZMod L) × Bool → G) → ℝ}
    (h : LinkPotential.IsTop a (fun h ↦ b * flatNumber L h) l φ) :
    LinkPotential.IsTop (c * a) (fun h ↦ c * b * flatNumber L h) (c * l) φ := by
  refine ⟨h.pos, fun g ↦ ?_⟩
  have h2 := h.op_eq g
  rw [VariableRates.op, ← Finset.mul_sum] at h2 ⊢
  rw [mul_assoc c l, ← h2]
  ring

section Slopes

variable {a : ℝ} {e : ℝ → ℝ} {b_c : ℝ}

/-- The energies give the eigenvalues in the unit of time of the slabs. -/
theorem exists_tops (ha : 0 < a)
    (he : ∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) :
    ∃ l : ℝ → ℕ → ℝ, (∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G))
        (fun h ↦ 4 * Real.log (Fintype.card G) / a * b * flatNumber L h) (l b L) φ) ∧
      ∀ b b', 0 ≤ b → 0 ≤ b' → Tendsto (fun L : ℕ ↦ (l b' L - l b L) / (L : ℝ) ^ 2) atTop
        (𝓝 (4 * Real.log (Fintype.card G) / a * (b' - b - (e b' - e b)))) := by
  classical
  set c := 4 * Real.log (Fintype.card G) / a with hc
  have hca : c * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  have h1 : ∀ (b : ℝ) (L : ℕ), ∃ E₀ : ℝ, ∀ [NeZero L], ∃ φ,
      IsGroundState (G := G) (L := L) a b E₀ φ := fun b L ↦ by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact ⟨0, fun {h} ↦ absurd rfl h.ne⟩
    · have : NeZero L := ⟨hL.ne'⟩
      obtain ⟨E₀, φ, h, -⟩ := exists_isGroundState G L a b
      exact ⟨E₀, ⟨φ, h⟩⟩
  choose E₀ hE using h1
  refine ⟨fun b L ↦ c * (2 * a * L ^ 2 + b * L ^ 2 - E₀ b L), fun b L _ ↦ ?_, fun b b' hb hb' ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := hE b L
    obtain ⟨ψ, hψ⟩ := hφ.isTop ha
    exact ⟨ψ, hca ▸ isTop_scale hψ⟩
  · have h2 := (he b' hb' (E₀ b') fun L _ _ ↦ hE b' L).sub (he b hb (E₀ b) fun L _ _ ↦ hE b L)
    refine ((h2.const_sub (b' - b)).const_mul c).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    field_simp
    ring

/-- The ratio of the couplings at a parameter of the curve. -/
theorem ratio_eq (ha : 0 < a) {β b₀ : ℝ} (hβ : 0 < β) (hb₀ : 0 < b₀) (A : ℝ) :
    A * (β * Real.exp (-(Real.log (a / b₀) / 2))) / (β * Real.exp (Real.log (a / b₀) / 2)) =
      A / a * b₀ := by
  have h1 : Real.exp (Real.log (a / b₀) / 2) * Real.exp (Real.log (a / b₀) / 2) = a / b₀ := by
    rw [← Real.exp_add, add_halves, Real.exp_log (div_pos ha hb₀)]
  have h2 := Real.exp_pos (Real.log (a / b₀) / 2)
  rw [Real.exp_neg]
  calc _ = A / (Real.exp (Real.log (a / b₀) / 2) * Real.exp (Real.log (a / b₀) / 2)) := by
        field_simp
    _ = _ := by
        rw [h1]
        field_simp

theorem log_lt (ha : 0 < a) {b b₀ : ℝ} (hb : 0 < b) (h : b < b₀) :
    Real.log (a / b₀) / 2 < Real.log (a / b) / 2 :=
  div_lt_div_of_pos_right (Real.log_lt_log (div_pos ha (hb.trans h))
    (div_lt_div_of_pos_left ha hb h)) two_pos

variable (hG : IsLargeOrder (Fintype.card G)) (ha : 0 < a)
  (he : ∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) (hac : a < b_c)
include hG ha he hac

/-- **Decay above the corner.** `β` is the parameter of the curve; only `a / b` matters. -/
theorem decays_of_lt (hslope : ∀ x y, b_c < x → x < y → e y - e x ≤ 1 / 4 * (y - x)) {β b : ℝ}
    (hβ : 0 < β) (hb : b_c < b) :
    SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) β β (Real.log (a / b) / 2) := by
  obtain ⟨l, h1, h2⟩ := exists_tops ha he
  have hlg := hG.log_pos
  set c := 4 * Real.log (Fintype.card G) / a with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  set δ := (b - b_c) / 5 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hbδ : b = b_c + 5 * δ := by rw [hδ]; ring
  have hbc : 0 < b_c := ha.trans hac
  have hr := ratio_eq ha hβ (b₀ := b_c + 4 * δ) (by linarith) (4 * Real.log (Fintype.card G))
  rw [← hc] at hr
  rw [card_dual]
  refine decays_of_slope hG hβ hβ (t₀ := Real.log (a / (b_c + 4 * δ)) / 2)
    (b := c * (b_c + 3 * δ)) (b' := c * (b_c + δ)) (h1 _) (h1 _)
      (h2 (b_c + δ) (b_c + 3 * δ) (by linarith) (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) hc0) ?_ ?_ ?_ ?_ ?_
  · rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    linarith [hslope (b_c + δ) (b_c + 3 * δ) (by linarith) (by linarith)]
  · rw [← hca]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  · rw [hr]
    exact mul_lt_mul_of_pos_left (by linarith) hc0
  · rw [hr]
    nlinarith
  · exact log_lt ha (by linarith) (by linarith)

/-- **No decay below the corner.** -/
theorem not_decays_of_lt
    (hslope : ∀ x y, 0 ≤ x → x < y → y < b_c → 3 / 4 * (y - x) ≤ e y - e x) {β b : ℝ}
    (hβ : 0 < β) (hb0 : 0 < b) (hb : b < b_c) :
    ¬ SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) β β (Real.log (a / b) / 2) := by
  obtain ⟨l, h1, h2⟩ := exists_tops ha he
  have hlg := hG.log_pos
  set c := 4 * Real.log (Fintype.card G) / a with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  set m := max a b with hm
  have hma : a ≤ m := le_max_left _ _
  have hmb : b ≤ m := le_max_right _ _
  have hmc : m < b_c := max_lt hac hb
  set δ := (b_c - m) / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hbδ : b_c = m + 8 * δ := by rw [hδ]; ring
  have hr := ratio_eq ha hβ (b₀ := m + 3 * δ) (by linarith) (4 * Real.log (Fintype.card G))
  rw [← hc] at hr
  rw [card_dual]
  refine not_decays_of_slope hG hβ hβ (t₀ := Real.log (a / (m + 3 * δ)) / 2)
    (b := c * (m + 4 * δ)) (b' := c * (m + 7 * δ)) (h1 _) (h1 _)
      (h2 (m + 4 * δ) (m + 7 * δ) (by linarith) (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) hc0) ?_ ?_ ?_ ?_ ?_
  · rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    linarith [hslope (m + 4 * δ) (m + 7 * δ) (by linarith) (by linarith) (by linarith)]
  · rw [← hca]
    nlinarith
  · rw [hr]
    nlinarith
  · rw [hr]
    exact mul_lt_mul_of_pos_left (by linarith) hc0
  · exact log_lt ha hb0 (by linarith)

end Slopes

/-! ### The two sides of the corner -/

/-- **The corner of the energy is the critical point of the topological order**, for every finite
abelian gauge group of large order `q`, in two space dimensions.

Let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a > 0`, on the `L × L` torus. There are `C` and `q₀`,
which do not depend on the group, such that with `ε = C q ^ (-1/1792) ≤ 1/4` the following holds for
all finite abelian `G` with `q ≥ q₀` elements. The lowest energy per plaquette of the
gauge-invariant states has a limit `e(b)`, and there is one coupling `b_c`, with
`|b_c - 2 a| ≤ 4 a / √q`, such that

* all slopes of `e` before `b_c` are at least `1 - ε`, and all slopes after `b_c` at most `ε`: the
  energy per plaquette has a corner at `b_c`, and a first-order transition is meant in this sense
  only;
* for **every** `b > b_c` the theory has topological order (`LGT.AbelianPotts.HasTopologicalOrder`:
  `q²` levels, one for each flux through the two cycles, a gap above them that does not depend on
  the size, and no local operator in the bulk distinguishes the levels), and the dual random
  clusters decay exponentially (`LGT.SpaceTime.Decays`);
* for **every** `0 < b < b_c` these clusters do not decay, and have long-range order with a wired
  boundary: at every distance the probability of a connection is at least some `κ > 0`, for all
  large numbers of time steps in a unit of time and all large tori.

So `b_c` is the point where the decay of the clusters ends. The constants of the topological order
and `κ` depend on `G`, `a` and `b`. For `b < b_c` neither a gap nor a string tension is proved here,
and nothing is said on `b = b_c`. No value of `q₀` is given. -/
theorem exists_corner_eq_critical : ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧
    (∀ q : ℕ, q₀ ≤ q → C * (q : ℝ) ^ (-(1 / 1792) : ℝ) ≤ 1 / 4) ∧
    ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, ε = C * (Fintype.card G : ℝ) ^ (-(1 / 1792) : ℝ) → ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ,
      (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
      ∃ b_c : ℝ, a < b_c ∧ |b_c - 2 * a| ≤ 4 * a / √(Fintype.card G) ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c → (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, b_c < x → x < y → e y - e x ≤ ε * (y - x)) ∧
        (∀ b, b_c < b → HasTopologicalOrder G a b ∧
          SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) ∧
        ∀ b, 0 < b → b < b_c →
          ¬ SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2) ∧
          ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, ∀ᶠ m : ℕ in atTop, ∀ (M T : ℕ) [NeZero M] [NeZero T],
            SpaceTime.IsLarge M T ((m : ℝ) + 1) (2 * n : ℕ) →
              κ ≤ SpaceTime.curveProb (Dual G) 2 M T (Fintype.card (Dual G)) b b (m + 1) n
                (Real.log (a / b) / 2) := by
  obtain ⟨C, q₀, hC, hq₀, H⟩ := exists_corner_large_group
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1 eventually_isLargeOrder
  refine ⟨C, max q₀ q₁, hC, fun q hq ↦ hq₀ q ((le_max_left _ _).trans hq),
    fun G _ _ _ hG ε hε a ha ↦ ?_⟩
  have hε4 : ε ≤ 1 / 4 := hε ▸ hq₀ _ ((le_max_left _ _).trans hG)
  have hL := hq₁ _ ((le_max_right _ _).trans hG)
  obtain ⟨e, he, -, b_c, hac, hbc, h1, h2, -⟩ := H G ((le_max_left _ _).trans hG) ε hε a ha
  have hbc0 : 0 < b_c := ha.trans hac
  have h1' : ∀ x y, 0 ≤ x → x < y → y < b_c → 3 / 4 * (y - x) ≤ e y - e x := fun x y hx hxy hy ↦
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans (h1 x y hx hxy hy)
  have h2' : ∀ x y, b_c < x → x < y → e y - e x ≤ 1 / 4 * (y - x) := fun x y hx hxy ↦
    (h2 x y hx hxy).trans (mul_le_mul_of_nonneg_right hε4 (by linarith))
  -- a parameter between two points of the curve, as a coupling
  have hpar : ∀ {b b₀ : ℝ}, 0 < b → 0 < b₀ → Real.log (a * b / b₀ / b) / 2 =
      Real.log (a / b₀) / 2 := fun {b b₀} hb hb₀ ↦ by
    congr 2
    field_simp
  refine ⟨e, he, b_c, hac, hbc, h1, h2, fun b hb ↦ ⟨?_, ?_⟩, fun b hb0 hb ↦ ⟨?_, ?_⟩⟩
  · have hb0 : 0 < b := hbc0.trans hb
    obtain ⟨ac, -, h3, h4⟩ := exists_criticalCoupling (G := G) hb0
    set b₀ := (b_c + b) / 2 with hb₀
    have hb₀1 : b_c < b₀ := by rw [hb₀]; linarith
    have hb₀2 : b₀ < b := by rw [hb₀]; linarith
    have hb₀0 : 0 < b₀ := hbc0.trans hb₀1
    have h5 : a < a * b / b₀ := by
      rw [lt_div_iff₀ hb₀0]
      exact mul_lt_mul_of_pos_left hb₀2 ha
    refine (h3 a ha ?_).1
    by_contra! h6
    obtain ⟨κ, -, h7⟩ := h4 (a * b / b₀) (h6.trans_lt h5)
    refine (h7 (a * b / b₀) (h6.trans_lt h5) le_rfl).1 ?_
    rw [hpar hb0 hb₀0]
    exact decays_of_lt hL ha he hac h2' hb0 hb₀1
  · exact decays_of_lt hL ha he hac h2' (hbc0.trans hb) hb
  · exact not_decays_of_lt hL ha he hac h1' hb0 hb0 hb
  · obtain ⟨ac, -, h3, h4⟩ := exists_criticalCoupling (G := G) hb0
    set b₀ := (b_c + b) / 2 with hb₀
    have hb₀1 : b₀ < b_c := by rw [hb₀]; linarith
    have hb₀2 : b < b₀ := by rw [hb₀]; linarith
    have hb₀0 : 0 < b₀ := hb0.trans hb₀2
    have h5 : a * b / b₀ < a := by
      rw [div_lt_iff₀ hb₀0]
      exact mul_lt_mul_of_pos_left hb₀2 ha
    have h6 : ac < a := by
      by_contra! h6
      have h7 := (h3 (a * b / b₀) (by positivity) (h5.trans_le h6)).2
      rw [hpar hb0 hb₀0] at h7
      exact not_decays_of_lt hL ha he hac h1' hb0 hb₀0 hb₀1 h7
    obtain ⟨κ, hκ, h7⟩ := h4 a h6
    exact ⟨κ * (a - ac), mul_pos hκ (sub_pos.2 h6), (h7 a h6 le_rfl).2⟩

end LGT.AbelianPotts

end
