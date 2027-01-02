/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactCorner

/-!
# The densities on the two sides of the corner for a compact gauge group

Let `G` be a compact group, `ν ≤ n` a class density on `G` and `B` an open set around `1`, as in
`LGTLean/Examples/DensityCorner.lean`. The densities of a wave function on the torus `(ℤ/L)^d` are
its electric energy `Σ_e (1 - ν*_e)` for each link (`LGT.CompactGroup.electricDensity`), which for
`ν = 1` is the mean number of links with flux, and the mean numbers of excitations for each
plaquette, vertex or link (`LGT.excitedMean`): of plaquettes with a holonomy outside of `B`, of
charges, and of links with a value outside of `B`. The lowest energy need not be an eigenvalue, so
the statements are about all functions whose energy is at most `E₀(L) + η L^d` with a small `η > 0`.

* `LGT.CompactGroup.eventually_fieldDensity`: **on one side of the corner `h_c` the density of the
  links with a value outside of `B` is at least `1 - ε - δ`, and on the other side at most
  `ε + δ`**, in all these functions on large tori.
* `LGT.CompactGroup.eventually_plaquetteDensity`: the same for the density of the plaquettes and a
  corner in their coupling `b`.
* `LGT.CompactGroup.IsNearlyLowest.one_sub_plaquetteDensity_le`,
  `LGT.CompactGroup.IsNearlyLowest.plaquetteDensity_le`: the density of the links with a value
  outside of `B` bounds that of the plaquettes with a holonomy outside of `B` from both sides, if
  `d a > d (d - 1) / 2 b`.

**What is not proved.** Nothing on limits of states, or on gaps.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {B : Set G} {ν : G → ℝ≥0∞}
  {d L : ℕ} [NeZero L] {n a b J h : ℝ}

variable (μ B) in
/-- The density of the links with a value outside of `B`. -/
def fieldDensity (f : TorusL2 μ d L) : ℝ := excitedMean (nearlyAligned (E := Link L d) μ B) f

variable (μ B) in
/-- The density of the plaquettes with a holonomy outside of `B`. -/
def plaquetteDensity (f : TorusL2 μ d L) : ℝ :=
  excitedMean (nearlyFlat μ (hypercubicTorus L d) (hypercubicSquares L d) B) f

variable (μ ν) in
/-- The electric energy `1 - ν*` for each link. For `ν = 1` it is the density of the links with
flux. -/
def electricDensity (f : TorusL2 μ d L) : ℝ :=
  (∑ e : Link L d, densityForm (act := fun (k : G) (U : Link L d → G) ↦ Pi.mulSingle e k * U) μ ν
    (fun _ ↦ measurePreserving_mul_left _ _) f) / (Fintype.card (Link L d) * ‖f‖ ^ 2)

variable (μ) in
/-- The density of the charges. -/
def chargeDensity (f : TorusL2 μ d L) : ℝ := excitedMean (chargeFree μ (hypercubicTorus L d)) f

omit [SecondCountableTopology G] in
/-- The energy from the densities. -/
theorem form_eq_densities (hd : 2 ≤ d) {f : TorusL2 μ d L} (hf : f ≠ 0) :
    densityTwoFieldForm μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h f =
      (d * a * electricDensity μ ν f + squaresPerVertex d * b * plaquetteDensity μ B f +
        (J * chargeDensity μ f + d * h * fieldDensity μ B f)) * (L : ℝ) ^ d * ‖f‖ ^ 2 := by
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := L) hd
  have hL : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  rw [densityTwoFieldForm, excitedForm_eq_mul (K := nearlyFlat μ _ _ B),
    excitedForm_eq_mul (K := chargeFree μ _), excitedForm_eq_mul (K := nearlyAligned μ B),
    electricDensity, c0, c1, c2]
  unfold plaquetteDensity chargeDensity fieldDensity squaresPerVertex
  field_simp

variable (μ B ν) in
/-- **A function with nearly the lowest energy**, up to `η` for each vertex. -/
def IsNearlyLowest (a b J h η : ℝ) (f : TorusL2 μ d L) : Prop :=
  f ≠ 0 ∧ densityTwoFieldForm μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h f ≤
    (classTorusEnergy μ B ν d a b J h L + η * (L : ℝ) ^ d) * ‖f‖ ^ 2

/-- The energy at other couplings bounds the densities. -/
theorem IsNearlyLowest.energy_sub_le (hν : IsClassDensity μ ν) (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hJ : 0 ≤ J) {b' h' η : ℝ} (hb : 0 ≤ b') (hh : 0 ≤ h')
    {f : TorusL2 μ d L} (hf : IsNearlyLowest μ B ν a b J h η f) :
    classTorusEnergy μ B ν d a b' J h' L / (L : ℝ) ^ d -
        classTorusEnergy μ B ν d a b J h L / (L : ℝ) ^ d - η ≤
      squaresPerVertex d * (b' - b) * plaquetteDensity μ B f +
        d * (h' - h) * fieldDensity μ B f := by
  have hL : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.1; positivity
  have h1 := lowestValue_mul_le (W := ⊤) (densityTwoFieldForm_nonneg (B := B)
    (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) hν ha hb hJ hh) (f := f) trivial
  have h2 := hf.2
  change lowestDensityEnergy μ ν _ _ B a b' J h' * _ ≤ _ at h1
  rw [← classTorusEnergy_eq, form_eq_densities hd hf.1] at h1
  rw [form_eq_densities hd hf.1] at h2
  have h3 : classTorusEnergy μ B ν d a b' J h' L * ‖f‖ ^ 2 ≤ (classTorusEnergy μ B ν d a b J h L +
      (η + (squaresPerVertex d * (b' - b) * plaquetteDensity μ B f +
        d * (h' - h) * fieldDensity μ B f)) * (L : ℝ) ^ d) * ‖f‖ ^ 2 := by linarith
  have h4 := le_of_mul_le_mul_right h3 hn
  rw [← sub_div, sub_le_iff_le_add, div_le_iff₀ hL]
  linarith

/-- The slopes of the energy on the two sides of `c` bound a density, up to an error `η` of the
energies at two points. -/
theorem exists_density_bound {e : ℝ → ℝ} {κ c ε δ x : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → κ * (1 - ε) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ κ * ε * (y - x)) (hx : 0 ≤ x) (hne : x ≠ c)
    (hδ : 0 < δ) : ∃ y η : ℝ, 0 ≤ y ∧ 0 < η ∧ ∀ ρ : ℝ, e y - e x - 3 * η ≤ κ * (y - x) * ρ →
      (x < c → 1 - ε - δ ≤ ρ) ∧ (c < x → ρ ≤ ε + δ) := by
  set y := (x + c) / 2 with hy
  have hyh : 0 < |y - x| := abs_pos.2 fun h3 ↦ hne (by rw [hy] at h3; linarith)
  refine ⟨y, κ * |y - x| * δ / 3, by positivity, by positivity, fun ρ h6 ↦ ?_⟩
  have h7 : 3 * (κ * |y - x| * δ / 3) = κ * |y - x| * δ := by ring
  rw [h7] at h6
  constructor
  · intro hlt
    have h8 : 0 < y - x := by rw [hy]; linarith
    have h9 := h1 x y hx (by linarith) (by rw [hy]; linarith)
    rw [abs_of_pos h8] at h6
    refine le_of_mul_le_mul_left ?_ (mul_pos hκ h8)
    linarith
  · intro hlt
    have h8 : 0 < x - y := by rw [hy]; linarith
    have h9 := h2 y x (by rw [hy]; linarith) (by linarith)
    rw [abs_sub_comm, abs_of_pos h8] at h6
    refine le_of_mul_le_mul_left ?_ (mul_pos hκ h8)
    linarith

omit [NeZero L] in
/-- **The densities on the two sides of the corner.** `e` has slopes at least `d (1 - ε)` before
`c` and at most `d ε` after it. -/
theorem eventually_fieldDensity (hν : IsClassDensity μ ν) (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) {e : ℝ → ℝ}
    (he : ∀ h, 0 ≤ h → IsClassEnergyDensity μ B ν d a b J h (e h)) {c ε : ℝ} (hc : 0 < c)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → d * (1 - ε) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ d * ε * (y - x)) (hh : 0 ≤ h) (hne : h ≠ c) {δ : ℝ}
    (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (f : TorusL2 μ d L),
      IsNearlyLowest μ B ν a b J h η f → (h < c → 1 - ε - δ ≤ fieldDensity μ B f) ∧
        (c < h → fieldDensity μ B f ≤ ε + δ) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨y, η, hy0, hη0, H⟩ := exists_density_bound hd0 hc h1 h2 hh hne hδ
  refine ⟨η, hη0, ?_⟩
  filter_upwards [(he y hy0).tendsto.eventually (lt_mem_nhds (sub_lt_self (e y) hη0)),
    (he h hh).tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (e h) hη0))] with L h3 h4 _ f hf
  have h5 := hf.energy_sub_le hν hd ha hJ hb hy0
  rw [sub_self, mul_zero, zero_mul, zero_add] at h5
  exact H _ (by linarith)

omit [NeZero L] in
/-- **The densities of the plaquettes on the two sides of a corner in the coupling `b`.** -/
theorem eventually_plaquetteDensity (hν : IsClassDensity μ ν) (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) {e : ℝ → ℝ}
    (he : ∀ b, 0 ≤ b → IsClassEnergyDensity μ B ν d a b J h (e b)) {c ε : ℝ} (hc : 0 < c)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) (hb : 0 ≤ b)
    (hne : b ≠ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (f : TorusL2 μ d L),
      IsNearlyLowest μ B ν a b J h η f → (b < c → 1 - ε - δ ≤ plaquetteDensity μ B f) ∧
        (c < b → plaquetteDensity μ B f ≤ ε + δ) := by
  obtain ⟨y, η, hy0, hη0, H⟩ := exists_density_bound (squaresPerVertex_pos hd) hc h1 h2 hb hne hδ
  refine ⟨η, hη0, ?_⟩
  filter_upwards [(he y hy0).tendsto.eventually (lt_mem_nhds (sub_lt_self (e y) hη0)),
    (he b hb).tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (e b) hη0))] with L h3 h4 _ f hf
  have h5 := hf.energy_sub_le hν hd ha hJ hy0 hh
  rw [sub_self, mul_zero, zero_mul, add_zero] at h5
  exact H _ (by linarith)

/-! ### The plaquettes -/

/-- The pairs of densities that are not both small. -/
theorem one_sub_le_densities (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n)
    (hB : IsBall B) (hd : 2 ≤ d) (hL : 2 ≤ L) {f : TorusL2 μ d L}
    (hf : f ≠ 0) : 1 - 2 * √(n * μ.real B) ≤ electricDensity μ ν f + plaquetteDensity μ B f ∧
      1 - 2 * √(n * μ.real B) ≤ electricDensity μ ν f + fieldDensity μ B f ∧
        1 - 2 * √(n * μ.real B) ≤ chargeDensity μ f + fieldDensity μ B f := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hD := squaresPerVertex_pos hd
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have key : ∀ {a b J h : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ J → 0 ≤ h →
      (1 - 2 * √(n * μ.real B)) * leastOfThree d a b J h ≤
        d * a * electricDensity μ ν f + squaresPerVertex d * b * plaquetteDensity μ B f +
          (J * chargeDensity μ f + d * h * fieldDensity μ B f) := fun {a b J h} ha hb hJ hh ↦ by
    have h1 := (classTorusEnergy_mem hν hC hB hd ha hb hJ hh hL).1
    rw [classTorusEnergy_eq, le_div_iff₀ hL0] at h1
    have h2 := lowestValue_mul_le (W := ⊤) (densityTwoFieldForm_nonneg (B := B)
      (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) hν ha hb hJ hh) (f := f) trivial
    rw [form_eq_densities hd hf] at h2
    exact le_of_mul_le_mul_right (h1.trans (le_of_mul_le_mul_right h2 hn)) hL0
  have e1 : (d : ℝ) * (1 / d) = 1 := mul_one_div_cancel hd0.ne'
  have e2 : squaresPerVertex d * (1 / squaresPerVertex d) = 1 := mul_one_div_cancel hD.ne'
  have i1 : (0 : ℝ) ≤ 1 / d := by positivity
  have i2 : 0 ≤ 1 / squaresPerVertex d := by positivity
  have k1 := key i1 i2 le_rfl le_rfl
  have k2 := key i1 le_rfl le_rfl i1
  have k3 := key le_rfl le_rfl zero_le_one i1
  simp only [leastOfThree, mul_zero, zero_mul, add_zero, zero_add, e1, e2, min_self,
    mul_one, one_mul] at k1 k2 k3
  refine ⟨k1, k2.trans' ?_, k3.trans' ?_⟩
  · norm_num
  · norm_num

/-- The energy per vertex of a function with nearly the lowest energy. -/
theorem IsNearlyLowest.densities_le (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n)
    (hB : IsBall B) (hd : 2 ≤ d) (hL : 2 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {η : ℝ} {f : TorusL2 μ d L}
    (hf : IsNearlyLowest μ B ν a b J h η f) :
    d * a * electricDensity μ ν f + squaresPerVertex d * b * plaquetteDensity μ B f +
      (J * chargeDensity μ f + d * h * fieldDensity μ B f) ≤ leastOfThree d a b J h + η := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.1; positivity
  have h1 := (classTorusEnergy_mem hν hC hB hd ha hb hJ hh hL).2
  rw [div_le_iff₀ hL0] at h1
  have h2 := hf.2
  rw [form_eq_densities hd hf.1] at h2
  have h3 := (le_of_mul_le_mul_right h2 hn).trans (add_le_add_left h1 _)
  rw [← add_mul] at h3
  exact le_of_mul_le_mul_right h3 hL0

/-- Nearly all plaquettes have a holonomy outside of `B` if nearly all links have a value there. -/
theorem IsNearlyLowest.one_sub_plaquetteDensity_le (hν : IsClassDensity μ ν)
    (hC : ∀ g, ν g ≤ .ofReal n)
    (hB : IsBall B) (hd : 2 ≤ d) (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {η : ℝ} {f : TorusL2 μ d L}
    (hf : IsNearlyLowest μ B ν a b J h η f) :
    (d * a - squaresPerVertex d * b) * (1 - plaquetteDensity μ B f) ≤
      d * a * (2 * √(n * μ.real B)) + d * h * (1 - fieldDensity μ B f) + η := by
  have h1 := (hf.densities_le hν hC hB hd hL ha hb hJ hh).trans
    (add_le_add_left ((min_le_right _ _).trans (min_le_left _ _)) _)
  have h2 := mul_le_mul_of_nonneg_left (one_sub_le_densities hν hC hB hd hL hf.1).1
    (by positivity : 0 ≤ d * a)
  have h3 : 0 ≤ J * chargeDensity μ f := mul_nonneg hJ (excitedMean_nonneg f)
  linarith

/-- Few plaquettes have a holonomy outside of `B` if few links have a value there. -/
theorem IsNearlyLowest.plaquetteDensity_le (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n)
    (hB : IsBall B) (hd : 2 ≤ d) (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {η : ℝ} {f : TorusL2 μ d L}
    (hf : IsNearlyLowest μ B ν a b J h η f) : squaresPerVertex d * b * plaquetteDensity μ B f ≤
      (d * a + J) * (2 * √(n * μ.real B) + fieldDensity μ B f) + η := by
  have h1 := (hf.densities_le hν hC hB hd hL ha hb hJ hh).trans
    (add_le_add_left ((min_le_right _ _).trans (min_le_right _ _)) _)
  obtain ⟨-, h2, h3⟩ := one_sub_le_densities hν hC hB hd hL hf.1
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ d * a)
  have h5 := mul_le_mul_of_nonneg_left h3 hJ
  have h6 : 0 ≤ d * h * fieldDensity μ B f := mul_nonneg (by positivity) (excitedMean_nonneg f)
  linarith

end LGT.CompactGroup

end
