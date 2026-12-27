/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTwoFieldDuality
import LGTLean.Examples.AbelianTwoFieldPlane

/-!
# The infinite plane near the other axis, for every finite abelian gauge group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` as in
`LGTLean/Examples/AbelianTwoFieldPlane.lean`, now for small `a`.

* `LGT.AbelianFields.exists_twoFieldPlaneState_axes`: with the critical ratio `λ` of the
  topological order at `h = 0`, for all `b, J > 0`: near the axis `h = 0` up to `a < λ b`, and
  **near the axis `a = 0` up to `h < λ J`**, the matrix elements of every quasi-local operator in
  the `q²` levels of the tori converge to `ω(X) δ_ij`, with one state `ω` of the infinite plane
  and the gap of the tori in its Hilbert space (`LGT.AbelianFields.HasPlaneLevels`).

*Proof.* The Fourier transform on the links (`LGT.AbelianFields.fourier_twoFieldOperator`) maps a
product of characters and a translation near the origin to one near the origin, with a phase that
does not depend on the torus. So its mean in the levels converges, by the theorem for the group of
the characters (`LGT.AbelianFields.exists_tendsto_twoPoint`).
-/

open Finset Filter ManyBody
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement GroupPlane
open Z2 (crossingLink torusShift torusWindow)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The link of the plane that crosses a link of the dual lattice. -/
def planeCrossing (x : 𝔼) : 𝔼 :=
  if x.2 then ((x.1.1, x.1.2 + 1), false) else ((x.1.1 + 1, x.1.2), true)

/-- One coordinate at the seam of the torus. -/
theorem shift_symm_cases {L r : ℕ} [NeZero L] (hL : 2 * r + 8 < L) (x : ℤ) :
    (torusShift L).symm x + 1 = x ∨
      r < x.natAbs ∧ r < ((torusShift L).symm x + 1).natAbs := by
  by_cases hx : x.natAbs ≤ r + 1
  · left
    rw [Z2.torusShift_symm_eq L (by omega), sub_add_cancel]
  · by_cases hy : ((torusShift L).symm x + 1).natAbs ≤ r
    · left
      rw [← Z2.torusShift_eq L (x := (torusShift L).symm x) (by omega), Equiv.apply_symm_apply]
    · exact .inr ⟨by omega, by omega⟩

/-- **The crossing links on the plane and on the torus** agree for functions that are trivial far
from the origin. -/
theorem planeCrossing_planeLink {X : Type*} [One X] {L r : ℕ} [NeZero L] (hL : 2 * r + 8 < L)
    {w : 𝔼 → X} (hw : ∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) (e : TorusLink L L) :
    w (planeCrossing (planeLink L e)) = w (planeLink L ((crossingLink L).symm e)) := by
  obtain ⟨e, rfl⟩ := (crossingLink L).surjective e
  rw [Equiv.symm_apply_apply]
  obtain ⟨v, d⟩ := e
  have hfar : ∀ x : 𝔼, r < x.1.1.natAbs ∨ r < x.1.2.natAbs → w x = 1 := fun x hx ↦ by
    by_contra h
    have := hw x h
    omega
  cases d
  · change w (planeCrossing (planeLink L ((v.1, v.2 - 1), true))) = w (planeLink L (v, false))
    rw [planeLink_apply, planeLink_apply, ← torusShift_symm_planeVertex_snd]
    change w (((planeVertex L v).1, (torusShift L).symm (planeVertex L v).2 + 1), false) = _
    rcases shift_symm_cases hL (planeVertex L v).2 with h | ⟨h1, h2⟩
    · rw [h]
    · rw [hfar _ (.inr h2), hfar _ (.inr h1)]
  · change w (planeCrossing (planeLink L ((v.1 - 1, v.2), false))) = w (planeLink L (v, true))
    rw [planeLink_apply, planeLink_apply, ← torusShift_symm_planeVertex_fst]
    change w (((torusShift L).symm (planeVertex L v).1 + 1, (planeVertex L v).2), true) = _
    rcases shift_symm_cases hL (planeVertex L v).1 with h | ⟨h1, h2⟩
    · rw [h]
    · rw [hfar _ (.inl h2), hfar _ (.inl h1)]

/-- The characters of the transformed operator on the plane. -/
def planeDualChar (w : 𝔼 → G) (x : 𝔼) : Dual (Dual G) :=
  evalChar (if x.2 then (w (planeCrossing x))⁻¹ else w (planeCrossing x))

/-- The translation of the transformed operator on the plane. -/
def planeDualShift (χ : 𝔼 → Dual G) (x : 𝔼) : Dual G :=
  if x.2 then χ (planeCrossing x) else (χ (planeCrossing x))⁻¹

theorem orient_crossing {A : Type*} [Group A] {L : ℕ} [NeZero L] (e : TorusLink L L) (x : A) :
    orient ((crossingLink L).symm e) x = if e.2 then x else x⁻¹ := by
  obtain ⟨v, d⟩ := e
  cases d <;> rfl

theorem dualChar_planeLink {L r : ℕ} [NeZero L] (hL : 2 * r + 8 < L) {w : 𝔼 → G}
    (hw : ∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) :
    dualChar (fun e : TorusLink L L ↦ w (planeLink L e)) =
      fun e ↦ planeDualChar w (planeLink L e) := by
  funext e
  rw [dualChar, orient_crossing, planeDualChar, planeCrossing_planeLink hL hw]
  obtain ⟨v, d⟩ := e
  cases d
  · exact congrArg evalChar (inv_inv _)
  · rfl

theorem dualShift_planeLink {L r : ℕ} [NeZero L] (hL : 2 * r + 8 < L) {χ : 𝔼 → Dual G}
    (hχ : ∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) :
    dualShift (fun e : TorusLink L L ↦ χ (planeLink L e)) =
      fun e ↦ planeDualShift χ (planeLink L e) := by
  funext e
  rw [dualShift, orient_crossing, planeDualShift, planeCrossing_planeLink hL hχ]
  rfl

/-- The phase does not depend on the torus. -/
theorem exists_pairing_eq (χ : 𝔼 → Dual G) (w : 𝔼 → G) {r : ℕ}
    (hw : ∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) : ∃ z : ℂ,
      ∀ (L : ℕ) [NeZero L], 2 * r + 8 < L →
        pairing (dualShift fun e : TorusLink L L ↦ χ (planeLink L e))
          (fun e : TorusLink L L ↦ w (planeLink L e))⁻¹ = z := by
  let B : Finset 𝔼 := (Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r) ×ˢ univ
  refine ⟨∏ x ∈ B, chr (χ x) (w x)⁻¹, fun L _ hL ↦ ?_⟩
  have h1 : pairing (dualShift fun e : TorusLink L L ↦ χ (planeLink L e))
      (fun e : TorusLink L L ↦ w (planeLink L e))⁻¹ =
        ∏ e : TorusLink L L, chr (χ (planeLink L e)) (w (planeLink L e))⁻¹ := by
    rw [pairing]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [dualShift, Equiv.symm_apply_apply, chr_orient, orient_orient, Pi.inv_apply]
  rw [h1, ← prod_map univ (planeLink L) fun x ↦ chr (χ x) (w x)⁻¹, univ_map_planeLink]
  symm
  refine prod_subset (fun x hx ↦ ?_) fun x _ hx ↦ ?_
  · obtain ⟨h2, -⟩ := mem_product.1 hx
    obtain ⟨h3, h4⟩ := mem_product.1 h2
    rw [mem_Icc] at h3 h4
    exact Z2.mem_torusWindow L (by omega) (by omega)
  · have h2 : w x = 1 := by
      by_contra h
      obtain ⟨h3, h4⟩ := hw x h
      exact hx (mem_product.2 ⟨mem_product.2 ⟨mem_Icc.2 (by omega), mem_Icc.2 (by omega)⟩,
        mem_univ _⟩)
    rw [h2, inv_one, chr_one]

theorem planeCrossing_near {r : ℕ} {x : 𝔼}
    (h : (planeCrossing x).1.1.natAbs ≤ r ∧ (planeCrossing x).1.2.natAbs ≤ r) :
    x.1.1.natAbs ≤ r + 1 ∧ x.1.2.natAbs ≤ r + 1 := by
  obtain ⟨⟨y, z⟩, d⟩ := x
  cases d
  · change (y + 1).natAbs ≤ r ∧ z.natAbs ≤ r at h
    dsimp only
    omega
  · change y.natAbs ≤ r ∧ (z + 1).natAbs ≤ r at h
    dsimp only
    omega

/-- **The means in the levels near the other axis converge.** -/
theorem exists_tendsto_dualMean {a b J h : ℝ}
    (hlim : ∀ (r : ℕ) (χ : 𝔼 → Dual (Dual G)) (w : 𝔼 → Dual G),
      (∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) →
      (∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) → ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)],
      Tendsto L atTop atTop → ∃ z : ℂ, Tendsto (fun n ↦ twoPoint h J b a
        (insMatrix (fun e ↦ χ (planeLink (L n) e)) fun e ↦ w (planeLink (L n) e)) 1)
          atTop (𝓝 z)) (r : ℕ) (χ : 𝔼 → Dual G) (w : 𝔼 → G)
    (hχ : ∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r)
    (hw : ∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) : ∃ z : ℂ, Tendsto (fun n ↦ dualMean a b J h
      (fun e ↦ χ (planeLink (L n) e)) fun e ↦ w (planeLink (L n) e)) atTop (𝓝 z) := by
  obtain ⟨p, hp⟩ := exists_pairing_eq χ w hw
  obtain ⟨z, hz⟩ := hlim (r + 1) (planeDualChar w) (planeDualShift χ)
    (fun e he ↦ planeCrossing_near (hw _ fun h1 ↦ he (by
      rw [planeDualChar, h1, inv_one, ite_self, evalChar_one])))
    (fun e he ↦ planeCrossing_near (hχ _ fun h1 ↦ he (by
      rw [planeDualShift, h1, inv_one, ite_self]))) L hL
  refine ⟨p * z, (hz.const_mul p).congr' ?_⟩
  filter_upwards [hL.eventually_gt_atTop (2 * r + 8)] with n hn
  rw [dualMean, hp (L n) hn, dualChar_planeLink hn hw, dualShift_planeLink hn hχ]

/-- **The plane near the other axis**, where the clusters of the Potts model with `|G|` colours
decay, for a multiple of the Hamiltonian. -/
theorem exists_hasPlaneLevels_dual {h' b J r κ : ℝ} (hr : 0 < r)
    (H : SpaceTime.HasDecay (Dual (Dual G)) 2 (r * h') (r * J) κ) (hh' : 0 < h') (hb : 0 < b)
    (hJ : 0 < J) (hκ : 0 < κ) : ∃ a₀ C c g : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
      ∀ h ∈ Set.Ioc 0 h', ∀ a ∈ Set.Icc 0 a₀, HasPlaneLevels G a b J h C c g := by
  obtain ⟨h₁, c, hh₁, hc, L₀, hlev⟩ := exists_shiftLevels_dual (b := r * b) H (by positivity)
    (by positivity) (by positivity) hκ
  obtain ⟨h₂, hh₂, hlim⟩ := exists_tendsto_twoPoint (J := r * b) H (by positivity)
    (by positivity) (by positivity) hκ
  have hh₀ : 0 < min h₁ h₂ := lt_min hh₁ hh₂
  refine ⟨min h₁ h₂ / r, 1 / r, c, c / r, by positivity, by positivity, hc, by positivity,
    fun h hh a ha ↦ ?_⟩
  have hh1 : r * h ∈ Set.Ioc 0 (r * h') := ⟨mul_pos hr hh.1, mul_le_mul_of_nonneg_left hh.2 hr.le⟩
  have ha3 : r * a ≤ min h₁ h₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ hr).1 ha.2
  have ha4 : 0 ≤ r * a := mul_nonneg hr.le ha.1
  have hL : Tendsto (fun n ↦ L₀ + n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₀ + n + 1) tendsto_id
  choose E₀ E ψ h1 h2 h3 using fun n : ℕ ↦ hlev (L₀ + n + 1) (by omega) (r * h) hh1 (r * a)
    ⟨ha4, ha3.trans (min_le_left _ _)⟩
  have h4 := fun n ↦ (h2 n).of_mul hr
  obtain ⟨ω, hω, hgap⟩ := exists_isGappedState_twoField hc (by positivity) hL h1 h4
    fun S₀ X hX ↦ exists_tendsto_inner_levels
      (M := fun _ u f ↦ dualMean (r * a) (r * b) (r * J) (r * h) u f) hc hL h3
      (fun R χ w hχ hw ↦ exists_tendsto_dualMean
        (hlim (r * h) hh1 (r * a) ⟨ha4, ha3.trans (min_le_right _ _)⟩) R χ w hχ hw
          (fun n ↦ L₀ + n + 1) hL) S₀ hX
  exact ⟨L₀, ψ, _, _, ω, h1, h4, hω, hgap⟩

variable (G) in
/-- **One gapped state of the infinite plane near both axes, up to the critical points, for every
finite abelian gauge group.** There is a number `λ > 0`, the critical ratio of the topological order
at `h = 0`, such that for all `b, J > 0` the `q²` low levels of the tori converge to one gapped
state of the infinite plane (`LGT.AbelianFields.HasPlaneLevels`), with one set of constants,

* for `0 < a ≤ a'` and `0 ≤ h ≤ h₀`, for every `a' < λ b`;
* for `0 < h ≤ h'` and `0 ≤ a ≤ a₀`, for every `h' < λ J`. -/
theorem exists_twoFieldPlaneState_axes [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧
    (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ b J : ℝ, 0 < b → 0 < J →
      (∀ a' : ℝ, 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < c ∧ 0 < g ∧
        ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasPlaneLevels G a b J h C c g) ∧
      ∀ h' : ℝ, 0 < h' → h' < lam * J → ∃ a₀ C c g : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∀ h ∈ Set.Ioc 0 h', ∀ a ∈ Set.Icc 0 a₀, HasPlaneLevels G a b J h C c g := by
  obtain ⟨lam, hlam, H⟩ := exists_criticalRatio_scaled G
  refine ⟨lam, hlam, fun a b ha hb ↦ (H b hb).1 a ha, fun b J hb hJ ↦
    ⟨fun a' ha' hlt ↦ ?_, fun h' hh' hlt ↦ ?_⟩⟩
  · obtain ⟨r, κ, hr, hκ, h1⟩ := (H b hb).2 a' ha' hlt
    exact exists_hasPlaneLevels hr h1 ha' hb hJ hκ
  · obtain ⟨r, κ, hr, hκ, h1⟩ := (H J hJ).2 h' hh' hlt
    exact exists_hasPlaneLevels_dual hr (h1.congr_card (by
      rw [AddChar.card_eq (α := Additive (Dual G)), Fintype.card_additive])) hh' hb hJ hκ

end LGT.AbelianFields

end
