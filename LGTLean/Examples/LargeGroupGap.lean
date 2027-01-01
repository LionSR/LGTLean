/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupTransition
import LGTLean.Net.LinkResponse
import Mathlib.Analysis.Convex.Continuous

/-!
# A low physical excitation in a shrinking interval about the corner

For `H = a ∑ (1 - P_e) + b ∑ (1 - Q_p)` on the square torus, the first-order transition
of `exists_corner_large_group` forces two distinct physical levels with a separation of
order at most `L^(-1/2)` somewhere within `O(1/L)` of the same corner. Both levels are
invariant under multiplication by every flat field in the centre of the group.

Historical motivation for the cyclic case: J. B. Kogut and D. K. Sinclair, Phys. Rev. D
**23**, 2967 (1981), §§II–III, in particular the series estimates (3.5) in 2+1 dimensions.
The finite-size spectral bound is a separate result. It neither places the small gap at
the limiting coupling itself nor counts all the low levels there.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function Filter Topology

noncomputable section

namespace LGT.GroupElement

open LinkPotential TorusDensity HistoryCells

variable {G : Type*} [Group G] {L : ℕ} [NeZero L]

local notation "Link" => (ZMod L × ZMod L) × Bool
local notation "State" => PureState ℂ G (ZMod L × ZMod L) Link

/-- Only the two plaquettes containing the updated link can change. -/
theorem flatNumber_update (hL : 2 ≤ L) (x : Link → G) (e : Link) (y : G) :
    (flatNumber L x - flatNumber L (update x e y)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
  classical
  let N := fun i : Link ↦ if i = e then (1 : ℝ) else 0
  have he : ∑ p, ∑ i ∈ plaquetteLinks p, N i = 2 := by
    rw [sum_sum_sideSet hL]
    simp [N]
  have h : |flatNumber L x - flatNumber L (update x e y)| ≤ 2 := by
    rw [flatNumber, flatNumber, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (he ▸ ?_ : _ ≤ (2 : ℝ))
    refine sum_le_sum fun p _ ↦ ?_
    by_cases h : e ∈ plaquetteLinks p
    · simp [N, h]
      split_ifs <;> norm_num
    · have h1 : Flat p x ↔ Flat p (update x e y) :=
        flat_congr fun i hi ↦ (update_of_ne (show i ≠ e from fun he ↦ h (he ▸ hi)) y x).symm
      simp [h1, N, h]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)

variable [Fintype G]

/-- Multiplication by a flat central field is a permutation symmetry at every coupling. -/
theorem op_mul_central (a b : ℝ) {w : Link → G} (hc : ∀ i g, Commute (w i) g)
    (hw : ∀ p, Flat p w) (f : (Link → G) → ℝ) :
    op a (fun x ↦ b * flatNumber L x) (f ∘ Equiv.mulLeft w) =
      op a (fun x ↦ b * flatNumber L x) f ∘ Equiv.mulLeft w := by
  classical
  funext x
  have h1 : flatNumber L (w * x) = flatNumber L x := by
    have H : ∀ i j, (w * x) i * (w * x) j = w i * w j * (x i * x j) := fun i j ↦ by
      simp only [Pi.mul_apply]
      rw [mul_assoc, ← mul_assoc (x i), (hc j (x i)).eq.symm, mul_assoc (w j), mul_assoc]
    have hh : ∀ p, Flat p (w * x) ↔ Flat p x := fun p ↦ by
      rw [flat_iff, flat_iff, H, H, (flat_iff p w).mp (hw p), mul_right_inj]
    simp only [flatNumber, hh]
  have h2 : ∀ e, mean e (f ∘ Equiv.mulLeft w) x = mean e f (w * x) := fun e ↦ by
    rw [mean, mean]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (w e)) _ _ fun y ↦ congrArg f ?_
    funext j
    by_cases hj : j = e
    · subst j
      simp
    · simp [hj]
  simp only [op, VariableRates.op, h2, comp_apply, show Equiv.mulLeft w x = w * x from rfl, h1]

variable [DecidableEq G] {a b E : ℝ}

/-- The trivial sector of the symmetry under flat central fields. -/
def IsCenterInvariant (φ : State) : Prop :=
  ∀ w : Link → G, (∀ i g, Commute (w i) g) → (∀ p, Flat p w) →
    ∀ x, groupFun G _ _ φ (w * x) = groupFun G _ _ φ x

theorem IsGroundState.isCenterInvariant {φ : State} (h : IsGroundState a b E φ)
    (ha : 0 < a) : IsCenterInvariant φ := by
  obtain ⟨u, hu⟩ := h.isTop ha
  obtain ⟨z, hz⟩ := h.exists_eq_mul ha hu
  intro w hc hw x
  change waveEquiv G _ _ φ (w * x) = waveEquiv G _ _ φ x
  have h1 : u (w * x) = u x := congrFun (hu.perm_eq ha _ (op_mul_central a b hc hw)) x
  rw [hz, hz, h1]

/-- A physical eigenstate strictly above the ground energy in the same central sector. -/
def HasLowExcitation (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b r : ℝ) : Prop :=
  ∃ (E₀ E₁ : ℝ) (φ ψ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
    IsGroundState a b E₀ φ ∧ IsCenterInvariant φ ∧ ψ ∈ torusPhysical G L ∧ ψ ≠ 0 ∧
    IsCenterInvariant ψ ∧ torusProjectionHamiltonian G L a b ψ = (E₁ : ℂ) • ψ ∧
    E₀ < E₁ ∧ (E₁ - E₀) ^ 2 < r

/-- **Finite-size secant test.** Three finite-volume ground energies suffice to
locate a low excitation in the open interval between the two outer couplings. -/
theorem exists_lowExcitation_of_secants {E₀ : ℝ → ℝ} (ha : 0 < a) (hL : 2 ≤ L)
    (hE : ∀ b, ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ b) φ)
    {c w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (h : 16 * a * (L : ℝ) ^ 2 * w ^ 2 < r * (2 * E₀ c - E₀ (c + w) - E₀ (c - w))) :
    ∃ b, |b - c| < w ∧ HasLowExcitation G L a b r := by
  let p := fun b ↦ 2 * a * L ^ 2 + b * L ^ 2 - E₀ b
  have hp : ∀ b, ∃ u : (Link → G) → ℝ, IsTop a (fun x ↦ b * flatNumber L x) (p b) u :=
    fun b ↦ by
      obtain ⟨φ, hφ⟩ := hE b
      exact hφ.isTop ha
  obtain ⟨b, hb, z, hz, hz', f, hf, he, hs⟩ := exists_level_of_secants (c := c) ha hp
    (flatNumber_update hL) hw (Real.sqrt_pos.mpr hr) (by
      rw [Real.sq_sqrt hr.le, card_squareTorus_links _]
      dsimp [p]
      linarith only [h])
  obtain ⟨φ, hφ⟩ := hE b
  let U := waveEquiv G (ZMod L × ZMod L) Link
  let x : EuclideanSpace ℂ (Link → G) := WithLp.toLp 2 fun g ↦ (f g : ℂ)
  let ψ := U.symm x
  let E₁ := 2 * a * L ^ 2 + b * L ^ 2 - z
  have hx : ∀ g, groupFun G _ _ ψ g = (f g : ℂ) := fun g ↦
    congrFun (congrArg WithLp.ofLp (U.apply_symm_apply x)) g
  refine ⟨b, hb, E₀ b, E₁, φ, ψ, hφ, hφ.isCenterInvariant ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_torusPhysical_iff]
    intro k g
    let σ : Equiv.Perm (Link → G) := {
      toFun := gaugeAct (Λ := squareTorus L) k
      invFun := gaugeAct (Λ := squareTorus L) k⁻¹
      left_inv := fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one]
      right_inv := fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one] }
    rw [hx, hx]
    exact congrArg Complex.ofReal (congrFun (hs σ fun t u ↦ funext (op_gaugeAct a t u k)) g)
  · intro h0
    apply hf
    funext g
    have := hx g
    rw [h0, map_zero, Pi.zero_apply] at this
    exact Complex.ofReal_eq_zero.mp this.symm
  · intro w hc hw g
    rw [hx, hx]
    exact congrArg Complex.ofReal (congrFun (hs (Equiv.mulLeft w)
      fun t ↦ op_mul_central a t hc hw) g)
  · apply U.injective
    change waveEquiv G _ _ (projectionHamiltonian _ _ _ _ _ (U.symm x)) = _
    rw [waveEquiv_projectionHamiltonian, map_smul]
    change waveHamiltonian _ _ _ _ (U (U.symm x)) = (E₁ : ℂ) • U (U.symm x)
    rw [U.apply_symm_apply]
    ext g
    rw [waveHamiltonian_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := he g
    rw [op, VariableRates.op, ← Finset.mul_sum] at h1
    simp only [mean] at h1
    have h1 := congrArg Complex.ofReal h1
    dsimp [x, E₁]
    push_cast at h1 ⊢
    linear_combination -h1
  · dsimp [E₁, p] at *
    linarith only [hz']
  · have h1 : |E₁ - E₀ b| < √r := by
      dsimp [p] at hz hz'
      dsimp [E₁]
      rw [abs_lt]
      constructor <;> linarith only [hz, hz']
    simpa [Real.sq_sqrt hr.le] using pow_lt_pow_left₀ h1 (abs_nonneg _) (by decide : 2 ≠ 0)

/-- **Uniform surface error for the physical energy.** In particular,
on `0 ≤ b ≤ B` the error per plaquette is at most `2B/L`. -/
theorem abs_energy_sub_le_of_tendsto {E₀ : ℕ → ℝ} {e : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hE : ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∃ φ, IsGroundState (G := G) (L := M) a b (E₀ M) φ)
    (he : Tendsto (fun M ↦ E₀ M / (M : ℝ) ^ 2) atTop (𝓝 e)) (hL : 2 ≤ L) :
    |E₀ L - e * (L : ℝ) ^ 2| ≤ b * (2 * L - 1) := by
  let l := fun M : ℕ ↦ 2 * a * M ^ 2 + b * M ^ 2 - E₀ M
  have hl : ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      ∃ φ : ((ZMod M × ZMod M) × Bool → G) → ℝ,
        IsTop a (fun h ↦ b * flatNumber M h) (l M) φ := fun M _ hM ↦ by
    obtain ⟨φ, hφ⟩ := hE M hM
    exact hφ.isTop ha
  have hp : Tendsto (fun M ↦ l M / (M : ℝ) ^ 2) atTop (𝓝 (2 * a + b - e)) := by
    refine (he.const_sub (2 * a + b)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have h : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    dsimp [l]
    field_simp
  have h := abs_sub_le_of_tendsto ha hb hl hp hL
  have hL0 : 0 < (L : ℝ) ^ 2 := by positivity
  rw [div_sub' hL0.ne', abs_div, abs_of_pos hL0, div_le_div_iff_of_pos_right hL0] at h
  dsimp [l] at h
  rw [abs_sub_comm]
  convert h using 2
  ring

/-- **A corner forces a small physical gap in a shrinking window.** `δ` is any
positive lower bound on the jump in slope in the centered secant sense. The size
condition ensures that the entire window lies at positive coupling. -/
theorem exists_lowExcitation_of_corner {e : ℝ → ℝ} {c δ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ)
    (he : ∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (M : ℕ) [NeZero M], 2 ≤ M →
      ∃ φ, IsGroundState (G := G) (L := M) a b (E₀ M) φ) →
        Tendsto (fun M ↦ E₀ M / (M : ℝ) ^ 2) atTop (𝓝 (e b)))
    (hjump : ∀ w, 0 < w → w < c → δ * w ≤ 2 * e c - e (c + w) - e (c - w))
    (hL : 2 ≤ L) (hsize : 16 < δ * L) :
    ∃ b, |b - c| < 16 * c / (δ * L) ∧
      HasLowExcitation G L a b (512 * a * c / (δ ^ 2 * L)) := by
  obtain ⟨E₀, hE⟩ := exists_groundEnergies G a
  let w := 16 * c / (δ * L)
  have hw : 0 < w := by unfold w; positivity
  have hcw : w < c := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have hbound : ∀ x, 0 ≤ x → |E₀ x L - e x * (L : ℝ) ^ 2| ≤ x * (2 * L - 1) :=
    fun x hx ↦ by
      have h : ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∃ φ,
          IsGroundState (G := G) (L := M) a x (E₀ x M) φ := fun M _ _ ↦ hE x M
      exact abs_energy_sub_le_of_tendsto ha hx h (he x hx _ h) hL
  have h1 : δ * w * (L : ℝ) ^ 2 = 16 * c * L := by
    unfold w
    field_simp
  have h2 : 8 * c * L < 2 * E₀ c L - E₀ (c + w) L - E₀ (c - w) L := by
    linarith only [hc, h1, mul_le_mul_of_nonneg_right (hjump w hw hcw) (sq_nonneg (L : ℝ)),
      (abs_le.mp (hbound c hc.le)).1, (abs_le.mp (hbound (c + w) (by positivity))).2,
      (abs_le.mp (hbound (c - w) (sub_nonneg.mpr hcw.le))).2]
  have hr : 0 < 512 * a * c / (δ ^ 2 * L) := by positivity
  refine exists_lowExcitation_of_secants (E₀ := fun b ↦ E₀ b L) ha hL (fun b ↦ hE b L)
    hw hr (lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left h2 hr))
  field_simp
  ring

/-- **At large group order, a low physical excitation near the transition, for every
side length greater than 32.** The limiting energy and the corner are those of
`exists_corner_large_group`. The finite-volume coupling can depend on the side length. -/
theorem exists_lowExcitation_large_group : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a : ℝ, 0 < a → ∃ (e : ℝ → ℝ) (c : ℝ), a < c ∧ |c - 2 * a| ≤ 4 * a / √(Fintype.card G) ∧
      (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (M : ℕ) [NeZero M], 2 ≤ M →
        ∃ φ, IsGroundState (G := G) (L := M) a b (E₀ M) φ) →
          Tendsto (fun M ↦ E₀ M / (M : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
      (∀ x y, 0 ≤ x → x < y → y < c → 3 / 4 * (y - x) ≤ e y - e x) ∧
      (∀ x y, c < x → x < y → e y - e x ≤ 1 / 4 * (y - x)) ∧
      ¬ DifferentiableAt ℝ e c ∧
      ∀ (L : ℕ) [NeZero L], 32 < L → ∃ b, |b - c| < 32 * c / L ∧
        HasLowExcitation G L a b (2048 * a * c / L) := by
  obtain ⟨C, q₀, -, hC, h⟩ := exists_corner_large_group
  refine ⟨q₀, fun G _ _ _ hG a ha ↦ ?_⟩
  obtain ⟨e, he, hconc, c, hac, hc, h1, h2, h3, -⟩ := h G hG _ rfl a ha
  have hε := hC _ hG
  refine ⟨e, c, hac, hc, he, fun x y hx hy hz ↦ ?_, fun x y hx hy ↦ ?_, h3, fun L _ hL ↦ ?_⟩
  · nlinarith [h1 x y hx hy hz]
  · nlinarith [h2 x y hx hy]
  have hc0 := ha.trans hac
  have hcont : ContinuousAt e c := hconc.continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds (by rw [interior_Ici]; exact hc0))
  obtain ⟨hleft, hright⟩ := corner_slopes_at hcont h1 h2
  have hj : ∀ w, 0 < w → w < c → 1 / 2 * w ≤ 2 * e c - e (c + w) - e (c - w) := by
    intro w hw hcw
    linarith only [hleft (c - w) (by linarith) (by linarith), hright (c + w) (by linarith),
      mul_le_mul_of_nonneg_right hε hw.le]
  have hL' : (32 : ℝ) < L := by exact_mod_cast hL
  convert exists_lowExcitation_of_corner ha hc0 (by norm_num : (0 : ℝ) < 1 / 2)
    he hj (L := L) (by omega) (by linarith) using 1
  funext b
  ring_nf

end LGT.GroupElement

end
