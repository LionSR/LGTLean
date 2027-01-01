/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OpenDistance
import LGTLean.Models.YangMills.StrongCoupling

/-!
# Bounds on the static potential for growing boxes

Let `x ≠ y` be two points of `ℤ^d`, `d ≥ 2`, and `R = |x - y|₁`. Let `E_L(x, y)` be the ground-state
energy of the Kogut–Susskind Hamiltonian on `[-L, L]^d` with a static quark at `x` and a static
antiquark at `y`, and `E_L` the one without charges; both grow like the volume. At strong coupling,
`160 e N (d - 1) ≤ c g⁴`, for a compact gauge group with the link gap `c`, the Casimir number `C` of
the defining representation and a central element represented by a number `ζ ≠ 1`,

`δ R ≤ E_L(x, y) - E_L ≤ (g²/2) C R`,  `δ = (g²/2) c - 16 e N (d - 1)/g² ≥ (4/5) (g²/2) c`,

for every `L` with `x, y ∈ [-L, L]^d` (`LGT.YangMills.openStaticPotential_mem_Icc`; for the bound on
`δ` see `LGT.YangMills.massGap_of_isSquareLattice`). So the lower
and the upper limit of the static potential for `L → ∞` are in `[δ R, (g²/2) C R]`
(`LGT.YangMills.liminf_openStaticPotential_mem_Icc`,
`LGT.YangMills.limsup_openStaticPotential_mem_Icc`): the static potential of the infinite lattice is
linear in the distance up to constants. Along a coordinate axis the lower and the upper limit of the
potential divided by the distance `R`, for `R → ∞`, are in `[δ, (g²/2) C]`
(`LGT.YangMills.stringTension_liminf_mem_Icc`, `LGT.YangMills.stringTension_limsup_mem_Icc`).

**Scope restriction (no convergence):** the lower and the upper limit are not shown to coincide.
This needs a comparison of boxes in the presence of the charges. Nor is it shown that the potential
divided by the distance converges. The energies are infima over states
of finite support, see `docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`. The bounds are ours.
-/

open Filter ManyBody Matrix MeasureTheory Topology

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {d : ℕ}

/-- The vertex of the open lattice of side `2L + 1` at the point `x` of `[-L, L]^d`. A point outside
the box is moved to its boundary. -/
def boxVertex (L : ℕ) (x : Fin d → ℤ) : Fin d → Fin (2 * L + 1) :=
  fun i ↦ ⟨min (x i + L).toNat (2 * L), by omega⟩

theorem segmentSum_boxVertex {L : ℕ} {x y : Fin d → ℤ} (hx : ∀ i, |x i| ≤ L) (hy : ∀ i, |y i| ≤ L) :
    segmentSum (boxVertex L x) (boxVertex L y) = ∑ i, (x i - y i).natAbs :=
  Finset.sum_congr rfl fun i _ ↦ by
    have h1 := abs_le.1 (hx i)
    have h2 := abs_le.1 (hy i)
    simp only [segmentDist, boxVertex]
    omega

theorem boxVertex_ne {L : ℕ} {x y : Fin d → ℤ} (hx : ∀ i, |x i| ≤ L) (hy : ∀ i, |y i| ≤ L)
    (hxy : x ≠ y) : boxVertex L x ≠ boxVertex L y := fun h ↦ hxy (funext fun i ↦ by
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  have h3 := congrArg Fin.val (congrFun h i)
  simp only [boxVertex] at h3
  omega)

theorem axis_ne (i : Fin d) {R : ℕ} (hR : R ≠ 0) :
    (0 : Fin d → ℤ) ≠ Pi.single i (R : ℤ) := fun h ↦ hR (by
  have h1 := congrFun h i
  rw [Pi.single_eq_same] at h1
  exact Int.natCast_eq_zero.1 h1.symm)

theorem sum_natAbs_axis (i : Fin d) (R : ℕ) :
    ∑ j, ((0 : Fin d → ℤ) j - (Pi.single i (R : ℤ) : Fin d → ℤ) j).natAbs = R := by
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj]; simp) (by simp),
    Pi.single_eq_same]
  simp

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [MeasurableSpace G] {ι : Type*} [Fintype ι]

/-- **The static potential in a box**: the energy `E_L(x, y) - E_L` of a static quark at `x` and a
static antiquark at `y` in `[-L, L]^d`, for the Kogut–Susskind Hamiltonian. -/
def openStaticPotential (T : ι → lieAlgebra D) (μ : Measure G) (g2 : ℝ) (L : ℕ) (x y : Fin d → ℤ) :
    ℝ :=
  groundEnergy (hypercubicOpen (2 * L + 1) d) (quarkPair D (boxVertex L x) (boxVertex L y))
      (pairBasis n (boxVertex L x) (boxVertex L y)) μ
      (staticHamiltonian (hypercubicOpen (2 * L + 1) d)
        (quarkPair D (boxVertex L x) (boxVertex L y)) T g2 (hypercubicOpenSquares (2 * L + 1) d)) -
    groundEnergy (hypercubicOpen (2 * L + 1) d) (noMatter _ D) (noMatterBasis _) μ
      (staticHamiltonian (hypercubicOpen (2 * L + 1) d) (noMatter _ D) T g2
        (hypercubicOpenSquares (2 * L + 1) d))

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) [DecidableEq ι] {T : ι → lieAlgebra D}
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  [Nonempty n] (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) {C : ℝ}
  (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
  (hstrong : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) ≤ c * g2 ^ 2)
  {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1)

include hD hU hT hc hC hd hg hstrong hz hζ hzζ

/-- **Linear confinement in a box, with constants independent of the box**:
`δ R ≤ E_L(x, y) - E_L ≤ (g²/2) C R` with `R = |x - y|₁`. -/
theorem openStaticPotential_mem_Icc {L : ℕ} (hL : L ≠ 0) {x y : Fin d → ℤ} (hx : ∀ i, |x i| ≤ L)
    (hy : ∀ i, |y i| ≤ L) (hxy : x ≠ y) :
    openStaticPotential T μ g2 L x y ∈
      Set.Icc (excitedLinkEnergy (Fintype.card n) c g2 (d - 1) * (∑ i, (x i - y i).natAbs : ℕ))
        (g2 / 2 * C * (∑ i, (x i - y i).natAbs : ℕ)) := by
  obtain ⟨p, hp⟩ := exists_length_eq_segmentSum (boxVertex L x) (boxVertex L y)
  have h := groundEnergy_quarkPair_mem_Icc_of_isSquareLattice hD hU
    (hypercubicOpen (2 * L + 1) d) μ hT hc hC
    (isSquareLattice_hypercubicOpen (L := 2 * L + 1) (by omega) hd) hg hstrong hz hζ hzζ p
    (boxVertex_ne hx hy hxy) fun q ↦ hp ▸ segmentSum_le_length q
  rw [hp, segmentSum_boxVertex hx hy] at h
  rw [openStaticPotential, staticHamiltonian_noMatter _ hT]
  exact ⟨le_sub_iff_add_le'.2 h.1, sub_le_iff_le_add'.2 h.2⟩

/-- **Linear confinement in all large boxes.** -/
theorem eventually_openStaticPotential_mem_Icc {x y : Fin d → ℤ} (hxy : x ≠ y) :
    ∀ᶠ L in atTop, openStaticPotential T μ g2 L x y ∈
      Set.Icc (excitedLinkEnergy (Fintype.card n) c g2 (d - 1) * (∑ i, (x i - y i).natAbs : ℕ))
        (g2 / 2 * C * (∑ i, (x i - y i).natAbs : ℕ)) := by
  filter_upwards [eventually_ge_atTop (1 + ∑ i, ((x i).natAbs + (y i).natAbs))] with L hL
  have h : ∀ i, (x i).natAbs + (y i).natAbs ≤ L := fun i ↦
    (Finset.single_le_sum (f := fun i ↦ (x i).natAbs + (y i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (by omega)
  refine openStaticPotential_mem_Icc hD hU μ hT hc hC hd hg hstrong hz hζ hzζ (by omega)
    (fun i ↦ ?_) (fun i ↦ ?_) hxy <;>
  · have := h i
    rw [abs_le]
    omega

/-- **The lower limit of the static potential for `L → ∞`** is linear in the distance, up to
constants. -/
theorem liminf_openStaticPotential_mem_Icc {x y : Fin d → ℤ} (hxy : x ≠ y) :
    liminf (fun L ↦ openStaticPotential T μ g2 L x y) atTop ∈
      Set.Icc (excitedLinkEnergy (Fintype.card n) c g2 (d - 1) * (∑ i, (x i - y i).natAbs : ℕ))
        (g2 / 2 * C * (∑ i, (x i - y i).natAbs : ℕ)) := by
  have h := eventually_openStaticPotential_mem_Icc hD hU μ hT hc hC hd hg hstrong hz hζ hzζ hxy
  have h1 := h.mono fun _ h ↦ h.1
  have h2 := h.mono fun _ h ↦ h.2
  exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ h2) h1,
    liminf_le_of_frequently_le h2.frequently (isBoundedUnder_of_eventually_ge h1)⟩

/-- **The upper limit of the static potential for `L → ∞`** is linear in the distance, up to
constants. -/
theorem limsup_openStaticPotential_mem_Icc {x y : Fin d → ℤ} (hxy : x ≠ y) :
    limsup (fun L ↦ openStaticPotential T μ g2 L x y) atTop ∈
      Set.Icc (excitedLinkEnergy (Fintype.card n) c g2 (d - 1) * (∑ i, (x i - y i).natAbs : ℕ))
        (g2 / 2 * C * (∑ i, (x i - y i).natAbs : ℕ)) := by
  have h := eventually_openStaticPotential_mem_Icc hD hU μ hT hc hC hd hg hstrong hz hζ hzζ hxy
  have h1 := h.mono fun _ h ↦ h.1
  have h2 := h.mono fun _ h ↦ h.2
  exact ⟨le_limsup_of_frequently_le h1.frequently (isBoundedUnder_of_eventually_le h2),
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ h1) h2⟩

/-! ### The string tension -/

omit hD hU hT hc hC hd hg hstrong hz hζ hzζ in
/-- Transfer linear bounds on finite-distance energies to both limiting slopes. -/
theorem limits_div_mem_Icc {f : ℕ → ℝ} {δ σ : ℝ}
    (h : ∀ R : ℕ, R ≠ 0 → f R ∈ Set.Icc (δ * R) (σ * R)) :
    δ ≤ liminf (fun R : ℕ ↦ f R / R) atTop ∧
      liminf (fun R : ℕ ↦ f R / R) atTop ≤ limsup (fun R : ℕ ↦ f R / R) atTop ∧
      limsup (fun R : ℕ ↦ f R / R) atTop ≤ σ := by
  have h1 : ∀ᶠ R : ℕ in atTop, δ ≤ f R / R := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact (le_div_iff₀ (by exact_mod_cast hR)).2 (h R (by omega)).1
  have h2 : ∀ᶠ R : ℕ in atTop, f R / R ≤ σ := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact (div_le_iff₀ (by exact_mod_cast hR)).2 (h R (by omega)).2
  exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ h2) h1,
    liminf_le_limsup (isBoundedUnder_of_eventually_le h2) (isBoundedUnder_of_eventually_ge h1),
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ h1) h2⟩

/-- **The string tension along a coordinate axis**, from the lower limit `V(0, R e_i)` of the static
potential for `L → ∞`: the lower and the upper limit of `V(0, R e_i)/R` for `R → ∞` are in
`[δ, (g²/2) C]`. That they coincide is not shown. -/
theorem stringTension_liminf_mem_Icc (i : Fin d) :
    let V : ℕ → ℝ := fun R ↦
      liminf (fun L ↦ openStaticPotential T μ g2 L 0 (Pi.single i (R : ℤ))) atTop
    excitedLinkEnergy (Fintype.card n) c g2 (d - 1) ≤ liminf (fun R : ℕ ↦ V R / R) atTop ∧
      liminf (fun R : ℕ ↦ V R / R) atTop ≤ limsup (fun R : ℕ ↦ V R / R) atTop ∧
      limsup (fun R : ℕ ↦ V R / R) atTop ≤ g2 / 2 * C :=
  limits_div_mem_Icc fun R hR ↦ by
    have h := liminf_openStaticPotential_mem_Icc hD hU μ hT hc hC hd hg hstrong hz hζ hzζ
      (axis_ne i hR)
    rwa [sum_natAbs_axis] at h

/-- **The string tension along a coordinate axis**, from the upper limit `V(0, R e_i)` of the static
potential for `L → ∞`: the lower and the upper limit of `V(0, R e_i)/R` for `R → ∞` are in
`[δ, (g²/2) C]`. -/
theorem stringTension_limsup_mem_Icc (i : Fin d) :
    let V : ℕ → ℝ := fun R ↦
      limsup (fun L ↦ openStaticPotential T μ g2 L 0 (Pi.single i (R : ℤ))) atTop
    excitedLinkEnergy (Fintype.card n) c g2 (d - 1) ≤ liminf (fun R : ℕ ↦ V R / R) atTop ∧
      liminf (fun R : ℕ ↦ V R / R) atTop ≤ limsup (fun R : ℕ ↦ V R / R) atTop ∧
      limsup (fun R : ℕ ↦ V R / R) atTop ≤ g2 / 2 * C :=
  limits_div_mem_Icc fun R hR ↦ by
    have h := limsup_openStaticPotential_mem_Icc hD hU μ hT hc hC hd hg hstrong hz hζ hzζ
      (axis_ne i hR)
    rwa [sum_natAbs_axis] at h

end YangMills

end LGT

end
