/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.StaticCharges
import LGTLean.Models.YangMills.StaticPotentialBoxes
import LGTLean.Models.YangMills.TransverseString

/-!
# Uniform quadratic bound on the axial string tension

For the static quark potential of `StaticPotentialBoxes`, replace the
relative `O(g⁻⁴)` deficit at strong coupling by `O(g⁻⁸)`, uniformly in
the box, distance and number of colors. We bound the lower and upper
limits both for the size of the box and for the distance of the charges.
Existence of either limit is not assumed or proved.

The Hamiltonian convention is that of arXiv:1503.02312v2, `eq:KS_Ham`
(line 699). The result concerns fixed lattice spacing and large bare
coupling. The variable `g2` stands for `g²`.
-/

open Matrix MeasureTheory Filter LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g2 : ℝ} {d m : ℕ}

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {D : G →* Matrix n n ℂ}
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {T : ι → lieAlgebra D}
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {c : ℝ}

include hD hU in
/-- The axial estimate on the actual finite boxes. It holds right up to
the boundary at `R = L`. There is no condition on `L` apart from fitting
the two distinct charges. -/
theorem openStaticPotential_axis_quadratic (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hC : ∑ j, (T j).val * (T j).val = (c : ℂ) • 1)
    {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1)
    (hg : 0 < g2) (hs : 1024 * Real.exp 1 * Fintype.card n * ((d - 1 : ℕ) : ℝ) ^ 2 ≤ c * g2 ^ 2)
    (i : Fin d) {R L : ℕ} (hR : R ≠ 0) (hL : R ≤ L) :
    let δ := squarePackingLoss (Fintype.card n) (d - 1) c c g2
    openStaticPotential T μ g2 L 0 (Pi.single i (R : ℤ)) ∈
      Set.Icc (g2 / 2 * (c - δ) * R) (g2 / 2 * c * R) := by
  let x := boxVertex (d := d) L 0
  let y := boxVertex L (Pi.single i (R : ℤ))
  have hxy : x ≠ y := boxVertex_ne (by simp) (fun j ↦ by
    by_cases hj : j = i
    · subst j
      simp only [Pi.single_eq_same, Int.abs_natCast, Int.ofNat_le]
      exact hL
    simp [Pi.single_eq_of_ne hj]) (axis_ne i hR)
  obtain ⟨p, hp, hh⟩ := exists_stringHeight_open 1 x y i
    (fun j hj ↦ by simp [x, y, boxVertex, Pi.single_eq_of_ne hj])
  have hlen : p.length = R := by
    rw [hp]
    simp only [segmentDist, x, y, boxVertex, Pi.zero_apply, Pi.single_eq_same]
    omega
  have h := groundEnergy_quarkPair_quadratic hD hU hT hc hz hζ hzζ μ hC hg hxy
    (p := p) hh
    (fun q ↦ (card_links_hypercubicOpenPlaquette q.val).trans
      (by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length]))
    (fun q ↦ by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])
    card_filter_mem_links_hypercubicOpenSquares_le hs
  rw [openStaticPotential, staticHamiltonian_noMatter _ hT]
  dsimp only at h
  rw [hlen] at h
  exact ⟨le_sub_iff_add_le'.mpr h.1, sub_le_iff_le_add'.mpr h.2⟩

end General

/-- Rank-independent relative loss with incidence at most `2m`. -/
def axisRelativeLoss (m : ℕ) (g2 : ℝ) : ℝ :=
  (256 * Real.exp 1 * m / (3 * g2 ^ 2)) ^ 2 * (16 * m + 5)

/-- Even at the threshold, the error is at most `21/1024`. -/
theorem axisRelativeLoss_mem_Icc (hg : 0 < g2) (hs : 8192 * Real.exp 1 * m ^ 2 ≤ 3 * g2 ^ 2) :
    axisRelativeLoss m g2 ∈ Set.Icc 0 (21 / 1024) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num [axisRelativeLoss]
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h : 256 * Real.exp 1 * m / (3 * g2 ^ 2) ≤ 1 / (32 * m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]
  unfold axisRelativeLoss
  refine ⟨by positivity, (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : (0 : ℝ) ≤ 16 * m + 5)).trans ?_⟩
  field_simp
  nlinarith only [hm']

/-- The fundamental Casimir grows at least as `3N/8`, uniformly for `N ≥ 2`. -/
theorem rank_square_packing_parameters {n : Type*} [Fintype n] [Nontrivial n]
    (hc : 0 < fundamentalCasimir n) (hg : 0 < g2)
    (hs : 8192 * Real.exp 1 * m ^ 2 ≤ 3 * g2 ^ 2) :
    let c := fundamentalCasimir n
    1024 * Real.exp 1 * Fintype.card n * m ^ 2 ≤ c * g2 ^ 2 ∧
      squarePackingLoss (Fintype.card n) m c c g2 ≤ c * axisRelativeLoss m g2 := by
  intro c
  have hN : (2 : ℝ) ≤ Fintype.card n := by
    exact_mod_cast (show 2 ≤ Fintype.card n from Fintype.one_lt_card)
  have hn : (Fintype.card n : ℝ) ≤ 8 / 3 * fundamentalCasimir n := by
    have : (0 : ℝ) < Fintype.card n := by linarith
    unfold fundamentalCasimir
    field_simp
    nlinarith only [hN]
  let N := Fintype.card n
  change (N : ℝ) ≤ 8 / 3 * c at hn
  change 0 < c at hc
  constructor
  · linarith! only [mul_le_mul_of_nonneg_left hs hc.le,
      mul_le_mul_of_nonneg_right hn (show 0 ≤ Real.exp 1 * m ^ 2 by positivity)]
  have h : 32 * Real.exp 1 * N * m / g2 ^ 2 ≤
      c * (256 * Real.exp 1 * m / (3 * g2 ^ 2)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m)]
  unfold squarePackingLoss axisRelativeLoss
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (show 0 ≤ 16 * m / c + 5 / c by positivity)).trans_eq ?_
  field_simp

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
  {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hg : 0 < g2) (hs : 8192 * Real.exp 1 * ((d - 1 : ℕ) : ℝ) ^ 2 ≤ 3 * g2 ^ 2)

include hT hg hs

/-- **Uniform in rank, volume and separation.** For every `SU(N)`, the
axial static potential differs from its electric value by at most the
same relative `O(g⁻⁸)` when `8192 e (d-1)² ≤ 3 g⁴`. -/
theorem openStaticPotential_specialUnitary_quadratic (i : Fin d) {R L : ℕ}
    (hR : R ≠ 0) (hL : R ≤ L) :
    let σ := g2 / 2 * fundamentalCasimir n
    openStaticPotential T μ g2 L 0 (Pi.single i (R : ℤ)) ∈
      Set.Icc (σ * (1 - axisRelativeLoss (d - 1) g2) * R) (σ * R) := by
  have hc := hasLinkGap_specialUnitary hT
  obtain ⟨hs', herr⟩ := rank_square_packing_parameters hc.pos hg hs
  obtain ⟨z, hz, ζ, hζ, _, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  have h := openStaticPotential_axis_quadratic continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT hc hT.sum_mul_self_eq_fundamentalCasimir
    hz hζ hzζ hg hs' i hR hL
  refine ⟨le_trans ?_ h.1, h.2⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (half_pos hg).le
  linarith only [herr]

/-- **Axial string tension at fixed lattice spacing.** The same relative
bound holds for the two choices of a thermodynamic lower or upper limit
and the two choices of a long-distance lower or upper limit. -/
theorem stringTension_specialUnitary_quadratic (i : Fin d) :
    let σ := g2 / 2 * fundamentalCasimir n
    let W := fun R L : ℕ ↦ openStaticPotential T μ g2 L 0 (Pi.single i (R : ℤ))
    let bounds := fun f : ℕ → ℝ ↦
      σ * (1 - axisRelativeLoss (d - 1) g2) ≤ liminf (fun R : ℕ ↦ f R / R) atTop ∧
      liminf (fun R : ℕ ↦ f R / R) atTop ≤ limsup (fun R : ℕ ↦ f R / R) atTop ∧
      limsup (fun R : ℕ ↦ f R / R) atTop ≤ σ
    bounds (fun R ↦ liminf (W R) atTop) ∧ bounds (fun R ↦ limsup (W R) atTop) := by
  intro σ W bounds
  have h (R : ℕ) (hR : R ≠ 0) :
      ∀ᶠ L in atTop, W R L ∈ Set.Icc (σ * (1 - axisRelativeLoss (d - 1) g2) * R) (σ * R) :=
    (eventually_ge_atTop R).mono fun _ hL ↦
      openStaticPotential_specialUnitary_quadratic hT μ hg hs i hR hL
  constructor <;> apply limits_div_mem_Icc <;> intro R hR
  · have h₁ := (h R hR).mono fun _ hi ↦ hi.1
    have h₂ := (h R hR).mono fun _ hi ↦ hi.2
    exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ h₂) h₁,
      liminf_le_of_frequently_le h₂.frequently (isBoundedUnder_of_eventually_ge h₁)⟩
  · have h₁ := (h R hR).mono fun _ hi ↦ hi.1
    have h₂ := (h R hR).mono fun _ hi ↦ hi.2
    exact ⟨le_limsup_of_frequently_le h₁.frequently (isBoundedUnder_of_eventually_le h₂),
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ h₁) h₂⟩

end SpecialUnitary

end LGT.YangMills
