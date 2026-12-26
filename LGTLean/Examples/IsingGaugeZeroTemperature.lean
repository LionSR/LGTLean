/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeWeakElectric

/-!
# Confinement at zero temperature in the `ℤ₂` gauge theory

`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β < 0`, with the Gauss law on the tori
`(ℤ/L)²`. Let `E₀` be the lowest energy without charges and `E_{xy}` that with static charges at
`x ≠ y`.

* **One threshold** (`LGT.GroupElement.exists_zeroTemperature_threshold`). There is `l ∈ (0, ∞)`
  such that `E_{xy} - E₀ ≥ σ |x-y| - C`, `σ > 0`, uniformly in `L`, for every `a > l |β|`, and for
  no `a < l |β|`. For `a ≤ |β|/64` the energy is bounded, for all tori and all positions of the
  charges (`LGT.GroupElement.hasBoundedEnergy_of_le`).
* **Monotonicity** (`LGT.GroupElement.energy_mono`), in any dimension: `E_{xy} - E₀` does not
  decrease if `a` increases or `|β|` decreases.

*Proof.* The monotonicity is that of the partition functions
(`LGT.GroupElement.sum_exp_pair_mul_le`) in the limit of low temperatures. Linear confinement for a
strong electric term is `LGT.GroupElement.hasMagneticStringTension`. The bounded energy is that of
`LGTLean/Examples/IsingGaugeWeakElectric.lean`.

**Scope.** Here only the absence of a linear bound that is uniform in `L` is proved for
`|β|/64 < a < l |β|`. That the energy is bounded up to a sharp critical value, with linear
confinement on large tori above it, is `LGT.GroupElement.exists_sharp_zeroTemperature_transition`
in `LGTLean/Examples/IsingGaugeLinear.lean`. Whether the two numbers agree is not known here: above
the critical value the linear bound is not proved to be uniform in `L`.
-/

open Finset Filter
open scoped TensorProduct Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising YangMills

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-- **Linear confinement at zero temperature**: `E_{xy} - E₀ ≥ σ |x-y| - C`, `σ > 0`, on all tori
`(ℤ/L)^d`. -/
def HasLinearEnergy (d : ℕ) (a β : ℝ) : Prop :=
  ∃ σ C : ℝ, 0 < σ ∧ ∀ (L : ℕ) [NeZero L] {x y : Fin d → ZMod L}, x ≠ y →
    ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
      {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))}
      {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
      IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ →
      IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω →
      ∀ E₀ E₁ : ℝ, IsLeast (Set.range ω₀) E₀ → IsLeast (Set.range ω) E₁ →
        σ * latticeDist y x - C ≤ E₁ - E₀

variable {d L : ℕ} [NeZero L] {a β a' β' : ℝ} {x y : Fin d → ZMod L}

theorem exists_isLeast_range {J : Type*} [Fintype J] [Nonempty J] (ω : J → ℝ) :
    ∃ E, IsLeast (Set.range ω) E := by
  obtain ⟨j, hj⟩ := Finite.exists_min ω
  exact ⟨ω j, ⟨j, rfl⟩, fun _ ⟨i, hi⟩ ↦ hi ▸ hj i⟩

/-- There are gauge-invariant states with two charges. -/
theorem nonempty_of_isTorusPairEnergies {J : Type*} [Fintype J] (hxy : x ≠ y)
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    (h : IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω) : Nonempty J := by
  have hL : 1 < L := by
    by_contra! hL
    have hL1 : L = 1 := le_antisymm hL (Nat.pos_of_ne_zero (NeZero.ne L))
    subst hL1
    exact hxy (Subsingleton.elim _ _)
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨l⟩ := QuantumDouble.hypercubicTorus_connected (L := L) x y
  exact nonempty_of_isFixedEigenbasis_pair (cyclicCharge_mem_unitaryGroup 2) hxy l h

/-- **The energy of two charges increases with the electric and decreases with the magnetic
coupling**: `E'_{xy} - E'₀ ≤ c (E_{xy} - E₀)` if `a' ≤ c a` and `c β ≥ β'`, `c > 0`. -/
theorem energy_mono {c : ℝ} (hc : 0 < c) (hxy : x ≠ y) (ha' : 0 < a') (haa : a' ≤ c * a)
    (hβ : β ≤ 0) (hββ : β' ≤ c * β) {J₀ J J₀' J' : Type*} [Fintype J₀] [Fintype J] [Fintype J₀']
    [Fintype J']
    {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ}
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    {φ₀' : J₀' → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω₀' : J₀' → ℝ}
    {φ' : J' → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω' : J' → ℝ}
    (h₀ : IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀)
    (h : IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω)
    (h₀' : IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a' β' φ₀' ω₀')
    (h' : IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a' β' x y φ' ω')
    {E₀ E₁ E₀' E₁' : ℝ} (hE₀ : IsLeast (Set.range ω₀) E₀) (hE₁ : IsLeast (Set.range ω) E₁)
    (hE₀' : IsLeast (Set.range ω₀') E₀') (hE₁' : IsLeast (Set.range ω') E₁') :
    E₁' - E₀' ≤ c * (E₁ - E₀) := by
  obtain ⟨⟨i₀, rfl⟩, hm₀⟩ := hE₀
  obtain ⟨⟨j₀, rfl⟩, -⟩ := hE₁
  have hcard : 0 < (Fintype.card J₀ : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  refine sub_le_of_frequently hE₀' hE₁' (M := Fintype.card J₀) hcard (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h1 := sum_exp_pair_mul_le (β₀ := c * T) (β₀' := T) hxy (mul_pos hT ha')
    (by nlinarith) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hβ) (by nlinarith) h₀ h h₀' h'
  have h2 : Real.exp (-(c * T * ω j₀)) ≤ ∑ j, Real.exp (-(c * T * ω j)) :=
    single_le_sum (f := fun j ↦ Real.exp (-(c * T * ω j))) (fun _ _ ↦ (Real.exp_pos _).le)
      (mem_univ j₀)
  have h3 : ∑ i, Real.exp (-(c * T * ω₀ i)) ≤
      Fintype.card J₀ * Real.exp (-(c * T * ω₀ i₀)) := by
    refine (sum_le_sum fun i _ ↦ Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hm₀ ⟨i, rfl⟩) (by positivity)))).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hZ' : 0 ≤ ∑ i, Real.exp (-(T * ω₀' i)) := sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hW' : 0 ≤ ∑ j, Real.exp (-(T * ω' j)) := sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h4 := (mul_le_mul_of_nonneg_right h2 hZ').trans
    (h1.trans (mul_le_mul_of_nonneg_left h3 hW'))
  have h5 : Real.exp (-(c * (ω j₀ - ω₀ i₀) * T)) =
      Real.exp (-(c * T * ω j₀)) * Real.exp (c * T * ω₀ i₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : Real.exp (-(c * T * ω₀ i₀)) * Real.exp (c * T * ω₀ i₀) = 1 := by
    rw [← Real.exp_add]
    simp
  have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (c * T * ω₀ i₀)).le
  rw [h5]
  calc _ = Real.exp (-(c * T * ω j₀)) * (∑ i, Real.exp (-(T * ω₀' i))) *
        Real.exp (c * T * ω₀ i₀) := by ring
    _ ≤ _ := h7
    _ = Fintype.card J₀ * (∑ j, Real.exp (-(T * ω' j))) *
        (Real.exp (-(c * T * ω₀ i₀)) * Real.exp (c * T * ω₀ i₀)) := by ring
    _ = _ := by rw [h6, mul_one]

/-- **Linear confinement persists** if the electric coupling increases in units of the magnetic
one. -/
theorem HasLinearEnergy.mono (h : HasLinearEnergy d a' β') {c : ℝ} (hc : 0 < c) (ha' : 0 < a')
    (haa : a' ≤ c * a) (hβ : β ≤ 0) (hββ : β' ≤ c * β) : HasLinearEnergy d a β := by
  obtain ⟨σ, C, hσ, h⟩ := h
  refine ⟨σ / c, C / c, by positivity, fun L _ x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ E₀ E₁ hE₀ hE₁ ↦
    ?_⟩
  obtain ⟨J₀', J', _, _, φ₀', φ', ω₀', ω', h₀', h₁'⟩ := exists_torusEnergies_two d L a' β' x y
  have := nonempty_of_isTorusEnergies h₀'
  have := nonempty_of_isTorusPairEnergies hxy h₁'
  obtain ⟨E₀', hE₀'⟩ := exists_isLeast_range ω₀'
  obtain ⟨E₁', hE₁'⟩ := exists_isLeast_range ω'
  have h1 := h L hxy h₀' h₁' E₀' E₁' hE₀' hE₁'
  have h2 := energy_mono hc hxy ha' haa hβ hββ h₀ h₁ h₀' h₁' hE₀ hE₁ hE₀' hE₁'
  have h3 : σ / c * latticeDist y x - C / c = (σ * latticeDist y x - C) / c := by ring
  rw [h3, div_le_iff₀ hc]
  linarith

/-- Linear confinement for a strong electric term, in any dimension. -/
theorem exists_hasLinearEnergy (d : ℕ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {a β : ℝ}, 0 < a → |β| ≤ x₀ * a → HasLinearEnergy d a β := by
  obtain ⟨z, hz, h1⟩ := (cyclicCharge_center 2 le_rfl).2
  obtain ⟨ζ, hζ⟩ := (cyclicCharge_center 2 le_rfl).1 z hz
  obtain ⟨σ, c, x₀, y₀, hσ, -, hx₀, -, h⟩ := hasMagneticStringTension
    (isLaplaceWeight_cyclicWeight 2) (closure_cyclicWeight 2) (cyclicCharge_mem_unitaryGroup 2)
    ⟨z, hz, ζ, fun h ↦ h1 (by rw [hζ, h, one_smul]), hζ⟩ d
  refine ⟨x₀, hx₀, fun {a β} ha hβ ↦ ⟨a * σ, a * c, by positivity,
    fun L _ x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ E₀ E₁ hE₀ hE₁ ↦ ?_⟩⟩
  have hL : 1 < L := by
    by_contra! hL
    have hL1 : L = 1 := le_antisymm hL (Nat.pos_of_ne_zero (NeZero.ne L))
    subst hL1
    exact hxy (Subsingleton.elim _ _)
  have h2 := (h ha hβ L hL hxy h₀ h₁).2 E₀ E₁ hE₀ hE₁
  linarith

/-- A bounded energy excludes linear confinement. -/
theorem HasBoundedEnergy.not_hasLinearEnergy {a β : ℝ} (h : HasBoundedEnergy a β) :
    ¬ HasLinearEnergy 2 a β := by
  rintro ⟨σ, C', hσ, h'⟩
  obtain ⟨C, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + C') / σ)
  set L := 2 * (n + 1) + 1 with hL
  set x : Fin 2 → ZMod L := 0 with hx
  set y : Fin 2 → ZMod L := Pi.single 0 ((n + 1 : ℕ) : ZMod L) with hy
  have hd : latticeDist y x = n + 1 := by
    rw [latticeDist_comm, latticeDist, Fin.sum_univ_two]
    have h1 : torusDist (x 0) (y 0) = n + 1 := by
      have h2 := torusDist_add_natCast (0 : ZMod L) (n := n + 1) (by omega)
      rwa [zero_add] at h2
    have h2 : torusDist (x 1) (y 1) = 0 := torusDist_self _
    rw [h1, h2]
  have hxy : x ≠ y := fun h ↦ by
    rw [h, latticeDist_self] at hd
    omega
  obtain ⟨J₀, J, _, _, φ₀, φ, ω₀, ω, h₀, h₁⟩ := exists_torusEnergies_two 2 L a β x y
  have := nonempty_of_isTorusEnergies h₀
  have := nonempty_of_isTorusPairEnergies hxy h₁
  obtain ⟨E₀, hE₀⟩ := exists_isLeast_range ω₀
  obtain ⟨E₁, hE₁⟩ := exists_isLeast_range ω
  have h1 := h L hxy h₀ h₁ E₀ E₁ hE₀ hE₁
  have h2 := h' L hxy h₀ h₁ E₀ E₁ hE₀ hE₁
  rw [hd] at h2
  rw [div_lt_iff₀ hσ] at hn
  push_cast at h2
  nlinarith

/-- **The confining couplings at zero temperature are a half-line.** For the `ℤ₂` gauge theory
`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β < 0`, with the Gauss law on the tori
`(ℤ/L)²`, there is a number `l ∈ (0, ∞)` such that for the lowest energies with and without static
charges at `x ≠ y`

* for `a > l |β|`: `E_{xy} - E₀ ≥ σ |x-y| - C`, `σ > 0`, uniformly in `L`;
* for `a < l |β|` there is no such bound;
* for `a ≤ |β|/64` the energy is bounded: `E_{xy} - E₀ ≤ C` for all `L`, `x` and `y`.

See `LGT.GroupElement.exists_sharp_zeroTemperature_transition` for the sharp transition. -/
theorem exists_zeroTemperature_threshold : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (l * |β| < a → HasLinearEnergy 2 a β) ∧ (a < l * |β| → ¬ HasLinearEnergy 2 a β) ∧
      (64 * a ≤ |β| → HasBoundedEnergy a β) := by
  obtain ⟨x₀, hx₀, hlin⟩ := exists_hasLinearEnergy 2
  have hbdd : ∀ {a β : ℝ}, 0 < a → β < 0 → 64 * a ≤ |β| → HasBoundedEnergy a β :=
    fun ha hβ h ↦ hasBoundedEnergy_of_le ha.le hβ (by rwa [abs_of_neg hβ] at h)
  set A : Set ℝ := {s | 0 < s ∧ HasLinearEnergy 2 s (-1)} with hA
  have hne : A.Nonempty := ⟨x₀⁻¹, inv_pos.2 hx₀, hlin (inv_pos.2 hx₀) (by
    rw [abs_neg, abs_one, mul_inv_cancel₀ hx₀.ne'])⟩
  have hlow : ∀ s ∈ A, 1 / 64 ≤ s := fun s hs ↦ by
    by_contra! h
    refine (hbdd hs.1 neg_one_lt_zero ?_).not_hasLinearEnergy hs.2
    rw [abs_neg, abs_one]
    linarith
  have hbelow : BddBelow A := ⟨1 / 64, hlow⟩
  refine ⟨sInf A, lt_of_lt_of_le (by norm_num) (le_csInf hne hlow), fun {a β} ha hβ ↦
    ⟨fun h ↦ ?_, fun h hl ↦ ?_, hbdd ha hβ⟩⟩
  · have hβ0 : 0 < |β| := abs_pos.2 hβ.ne
    rw [← lt_div_iff₀ hβ0] at h
    obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt hne h
    refine hs.2.mono (c := |β|⁻¹) (inv_pos.2 hβ0) hs.1 (by rw [← div_eq_inv_mul]; exact hsa.le)
      hβ.le (le_of_eq ?_)
    rw [abs_of_neg hβ, inv_mul_eq_div, div_neg, div_self hβ.ne]
  · have hβ0 : 0 < |β| := abs_pos.2 hβ.ne
    rw [← div_lt_iff₀ hβ0] at h
    refine h.not_ge (csInf_le hbelow ⟨by positivity, hl.mono (c := |β|) hβ0 ha ?_
      neg_one_lt_zero.le ?_⟩)
    · rw [mul_div_cancel₀ _ hβ0.ne']
    · rw [mul_neg_one, abs_of_neg hβ, neg_neg]

end GroupElement

end LGT

end
