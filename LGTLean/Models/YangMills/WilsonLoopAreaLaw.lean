/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PlaneWinding
import LGTLean.Models.YangMills.InfiniteVolumeTheory
import LGTLean.Models.YangMills.LoopHeights
import LGTLean.Models.YangMills.WilsonLoopCells
import LGTLean.Models.YangMills.UnitaryStrongCoupling
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The area law of the Wilson loops in the vacuum at strong coupling

The vacuum of the untruncated Kogut–Susskind Hamiltonian without matter on `ℤ^d`, for a compact
group of unitary `N × N` matrices `D(g)` with an element `z` such that `D(z) = ζ 1`, `ζ ≠ 1`, for
instance `SU(N)` with `N ≥ 2` and `U(N)`. Under the condition of strong coupling
`160 e N (d - 1) |β| ≤ ρ c a`, `ρ < 1`, the Wilson loop of the rectangle with sides `R` and `S` in a
coordinate plane satisfies

`|⟨W⟩| ≤ 2 N (√2 e^{1/4})^{2 (R + S)} ρ^{R S}`

in the finite open lattices, uniformly in their size, and in infinite volume. For the Hamiltonian
with the coupling `g²` the condition is `ρ = 160 e N (d - 1)/(c g⁴) < 1`; for `SU(N)` it is
`ρ = 320 e N² (d - 1)/((N² - 1) g⁴) < 1` (`LGT.YangMills.wilsonLoop_area_law_specialUnitary`).

For an arbitrary line of links the exponent is the number of cells of the plane around which its
projection winds `w` times with `ζ^w ≠ 1`. For `SU(N)` these are the cells with `N ∤ w`, and for
`U(N)` those with `w ≠ 0`.

## Main statements

* `LGT.YangMills.IsLinkBasis.norm_vacuumState_loopOperator_le_pow_cells`: a finite lattice whose
  plaquettes are plaquettes of `ℤ^d`.
* `LGT.YangMills.IsInfiniteVolumeVacuum.norm_loop_le`: infinite volume.
* `LGT.YangMills.IsInfiniteVolumeVacuum.wilsonLoop_area_law`: the rectangle, for every compact
  group with an element as above.
* `LGT.YangMills.wilsonLoop_area_law_specialUnitary`,
  `LGT.YangMills.wilsonLoop_area_law_unitary`, and for all lines
  `LGT.YangMills.norm_loop_le_specialUnitary`, `LGT.YangMills.norm_loop_le_unitary`.

## Scope

This is strong coupling at a fixed lattice spacing. Nothing is said about weak coupling or about the
continuum limit. Matter in the defining representation is excluded: its hopping terms do not commute
with the translations by `z`. The bound is an upper bound; that the exponent is not larger than the
area times a constant is not proved here.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-! ### The phase of a line and its winding numbers -/

section Phase

variable {d : ℕ}

theorem linePhase_map {E 𝔼 : Type*} (η : E → 𝔼) (θ : 𝔼 → ℂˣ) (l : List (E × Bool)) :
    linePhase (fun e ↦ θ (η e)) l = linePhase θ (l.map (Prod.map η id)) := by
  rw [linePhase, linePhase, List.map_map]
  rfl

/-- The phase of a line for the scalar `ζ` on the links of the ray of the cell `q`. -/
theorem linePhase_cellRay (μ ν : Fin d) (q : ℤ × ℤ) (ζ : ℂˣ) (l : List (IntLink d × Bool)) :
    linePhase (fun e ↦ if OnCellRay μ ν q e then ζ else 1) l = (ζ ^ cellWinding μ ν q l)⁻¹ := by
  induction l with
  | nil => simp [linePhase, cellWinding]
  | cons t l ih =>
    have h1 : cellWinding μ ν q (t :: l) =
        (if OnCellRay μ ν q t.1 then if t.2 then -1 else 1 else 0) + cellWinding μ ν q l := by
      rw [cellWinding, List.map_cons, List.sum_cons, cellWinding]
    rw [linePhase_cons, ih, h1, zpow_add, mul_inv]
    congr 1
    rw [stepPhase]
    split_ifs <;> simp

end Phase

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μH : Measure G} [IsProbabilityMeasure μH]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {z : G} {μ ν : Fin d}

/-! ### Finite lattices -/

section Finite

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d} {a : ℝ} {β : ℂ} {ρ : ℝ}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}

/-- **The area law in a finite lattice**, whose links are links of `ℤ^d` and whose plaquettes are
plaquettes of `ℤ^d`. Let `D(z) = ζ 1` and let `A` be a set of cells of the plane `(μ, ν)` around
which the projection of the line `l` winds `w` times with `ζ^w ≠ 1`. Under the condition of strong
coupling `160 e N (d - 1) |β| ≤ ρ c a`,

`|⟨W(l)⟩| ≤ 2 (2^{|l|/2} N e^{|l|/4}) ρ^{|A|}`. -/
theorem IsLinkBasis.norm_vacuumState_loopOperator_le_pow_cells
    (hb : IsLinkBasis μH hD hU T b ev o c) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hplaq : ∀ p, ∃ y κ₁ κ₂, κ₁ ≠ κ₂ ∧
      (plaq p).2.steps.map (Prod.map η id) = intPlaquetteSteps y κ₁ κ₂)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    {ζ : ℂˣ} (hz : D z = (ζ : ℂ) • 1) (hμν : μ ≠ ν) {A : Finset (ℤ × ℤ)} {l : List (E × Bool)}
    (hA : ∀ q ∈ A, ζ ^ cellWinding μ ν q (l.map (Prod.map η id)) ≠ 1) :
    ‖vacuumState o η Ω (hb.loopOperator (l.map (Prod.map η id)))‖ ≤
      2 * (√2 ^ l.length * Fintype.card n * Real.exp (l.length / 4)) * ρ ^ A.card := by
  classical
  choose y κ₁ κ₂ hne hsteps using hplaq
  let cell : P → Option A := fun p ↦
    if h : (y p μ, y p ν) ∈ A then some ⟨(y p μ, y p ν), h⟩ else none
  have h1 := hb.norm_vacuumState_loopOperator_le (η := η) hT hs.gap_pos hs.pos hs.lt_one
    (hs.isStrongCoupling hlen hcard) hΩ cell
    (γ := fun q e ↦ if OnCellRay μ ν q.val (η e) then z else 1)
    (θ := fun q e ↦ if OnCellRay μ ν q.val (η e) then ζ else 1) (fun q e ↦ ?_) (fun q p hp ↦ ?_)
    (l := l) fun q ↦ ?_
  · rwa [Fintype.card_coe] at h1
  · split_ifs
    · exact hz
    · rw [map_one, Units.val_one, one_smul]
  · rw [linePhase_map η fun e ↦ if OnCellRay μ ν q.val e then ζ else 1, linePhase_cellRay, hsteps]
    by_contra h2
    have h3 : cellWinding μ ν q.val (intPlaquetteSteps (y p) (κ₁ p) (κ₂ p)) ≠ 0 := fun h0 ↦
      h2 (by rw [h0, zpow_zero, inv_one])
    have h4 := (eq_of_cellWinding_intPlaquetteSteps_ne_zero hμν (hne p) h3).2
    exact hp (by simp only [cell, ← h4, q.property, dite_true])
  · rw [linePhase_map η fun e ↦ if OnCellRay μ ν q.val e then ζ else 1, linePhase_cellRay]
    exact fun h ↦ hA q.val q.property (inv_eq_one.1 h)

end Finite

theorem two_le_of_ne (hμν : μ ≠ ν) : 2 ≤ d := by
  have h1 := μ.isLt
  have h2 := ν.isLt
  have h3 : (μ : ℕ) ≠ ν := fun h ↦ hμν (Fin.ext h)
  omega

/-! ### Infinite volume -/

section Infinite

variable {ρ : ℝ}

/-- The Wilson loop of a line of `ℤ^d` in the vacuum of the open lattices on large boxes. -/
theorem IsLinkBasis.eventually_norm_vacuumState_loopOperator_le {a : ℝ} {β : ℂ}
    (hb : IsLinkBasis μH hD hU T b ev o c) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) {ζ : ℂˣ} (hz : D z = (ζ : ℂ) • 1)
    (hμν : μ ≠ ν) {A : Finset (ℤ × ℤ)} {l : List (IntLink d × Bool)}
    (hA : ∀ q ∈ A, ζ ^ cellWinding μ ν q l ≠ 1) :
    ∀ᶠ L : ℕ in atTop, ∀ {E₀ : ℝ}
      {Ω : ℓ²(((Fin d → Fin (2 * L + 1)) → Unit) × (HypercubicOpenLink (2 * L + 1) d → κ), ℂ)},
      IsGroundVector (pureBasis b (Fin d → Fin (2 * L + 1)) (HypercubicOpenLink (2 * L + 1) d))
        (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
          (hypercubicOpenSquares (2 * L + 1) d) fun _ ↦ β) E₀ Ω →
      ‖vacuumState o (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) Ω (hb.loopOperator l)‖ ≤
        2 * (√2 ^ l.length * Fintype.card n * Real.exp (l.length / 4)) * ρ ^ A.card := by
  classical
  obtain ⟨R, hR⟩ := exists_abs_le (l.map Prod.fst).toFinset
  filter_upwards [eventually_ge_atTop (R + 1)] with L hL E₀ Ω hΩ
  -- the line is a line of the finite lattice
  have h1 : ∀ t ∈ l, t ∈ Set.range (Prod.map (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))
      (id : Bool → Bool)) := fun t ht ↦ by
    have h2 := hR t.1 (List.mem_toFinset.2 (List.mem_map_of_mem ht))
    obtain ⟨e, he⟩ := (agreesOnBox_hypercubicOpen (fun _ : Fin d ↦ -(L : ℤ)) (2 * L + 1)).link
      t.1.1 t.1.2 (fun i ↦ by
        have := abs_le.1 (h2 i)
        push_cast
        omega) (by
        have := abs_le.1 (h2 t.1.2)
        push_cast
        omega)
    exact ⟨(e, t.2), Prod.ext he rfl⟩
  obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map (Prod.map
      (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (id : Bool → Bool))) := by
    rw [Set.range_list_map]
    exact h1
  rw [List.length_map]
  exact hb.norm_vacuumState_loopOperator_le_pow_cells hT hs length_hypercubicOpenSquares_le
    card_filter_mem_links_hypercubicOpenSquares_le
    (fun p ↦ ⟨_, _, _, p.property.ne, map_steps_hypercubicOpenSquares _ _ p⟩) hΩ hz hμν hA

variable [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] {hb : IsLinkBasis μH hD hU T b ev o c}
  {g2 ρ' Δ Δ₀ : ℝ} {ω : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ}

/-- **The Wilson loop of a line in the vacuum in infinite volume** at strong coupling: if the
projection of `l` to the plane `(μ, ν)` winds `w` times with `ζ^w ≠ 1` around each cell of the set
`A`, `D(z) = ζ 1`, then `|ω(W(l))| ≤ 2 (2^{|l|/2} N e^{|l|/4}) ρ^{|A|}`. -/
theorem IsInfiniteVolumeVacuum.norm_loop_le (hω : IsInfiniteVolumeVacuum hb g2 ρ' Δ Δ₀ ω)
    (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) d c (g2 / 2) (magneticCoupling g2) ρ)
    {ζ : ℂˣ} (hz : D z = (ζ : ℂ) • 1) (hμν : μ ≠ ν) {A : Finset (ℤ × ℤ)}
    {l : List (IntLink d × Bool)} (hA : ∀ q ∈ A, ζ ^ cellWinding μ ν q l ≠ 1) :
    ‖ω (hb.quasiLocalLoop l)‖ ≤
      2 * (√2 ^ l.length * Fintype.card n * Real.exp (l.length / 4)) * ρ ^ A.card := by
  classical
  choose E₀ Ω hΩ using hω.exists_groundVector
  refine le_of_tendsto (hω.tendsto_vacuumState
    (fun L : ℕ ↦ agreesOnBox_hypercubicOpen _ (2 * L + 1)) (fun _ ↦ length_hypercubicOpenSquares_le)
    (fun _ ↦ card_filter_mem_links_hypercubicOpenSquares_le) (fun L ↦ hΩ _)
    eventually_inBox_symmetric (hb.quasiLocalLoop l)).norm ?_
  filter_upwards [hb.eventually_norm_vacuumState_loopOperator_le hT hs hz hμν hA] with L hL
  exact hL (hΩ _)

omit [CompactSpace G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem exists_units_of_eq_smul_one [Nonempty n] {ζ : ℂ} (hz : D z = ζ • 1) :
    ∃ ζ' : ℂˣ, (ζ' : ℂ) = ζ := by
  refine ⟨Units.mk0 ζ fun h ↦ ?_, rfl⟩
  have h1 : D z * D z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [hz, h, zero_smul, zero_mul] at h1
  exact zero_ne_one h1

/-- **The area law of the Wilson loops in the vacuum at strong coupling**, for `d ≥ 2` and every
compact group of unitary `N × N` matrices with an element `z` such that `D(z) = ζ 1`, `ζ ≠ 1`: for
`160 e N (d - 1) < c g⁴`, where `c` is the gap of the electric energy of a link, the Wilson loop of
the rectangle with sides `R` and `S` in a coordinate plane satisfies

`|ω(W)| ≤ 2 N (√2 e^{1/4})^{2 (R + S)} ρ^{R S}`, `ρ = 160 e N (d - 1)/(c g⁴) < 1`. -/
theorem IsInfiniteVolumeVacuum.wilsonLoop_area_law [Nonempty n]
    (hω : IsInfiniteVolumeVacuum hb g2 ρ' Δ Δ₀ ω)
    (hT : IsColourBasis T) (hc : 0 < c) (hg : 0 < g2)
    (h : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) < c * g2 ^ 2)
    {ζ : ℂ} (hζ : ζ ≠ 1) (hz : D z = ζ • 1) (hμν : μ ≠ ν) (y : Fin d → ℤ) (R S : ℕ) :
    ‖ω (hb.quasiLocalLoop (rectangleSteps y μ ν R S))‖ ≤
      2 * Fintype.card n * (√2 * Real.exp (1 / 4)) ^ (2 * (R + S)) *
        decayRate (Fintype.card n) d c g2 ^ (R * S) := by
  obtain ⟨ζ, rfl⟩ := exists_units_of_eq_smul_one hz
  have h1 := hω.norm_loop_le hT
    (isUniformStrongCoupling_decayRate Fintype.card_pos (two_le_of_ne hμν) hc hg h) hz hμν
    (A := rectangleCells μ ν y R S) (l := rectangleSteps y μ ν R S) fun q hq ↦ by
      rw [cellWinding_rectangleSteps hμν hq, zpow_one]
      exact fun h ↦ hζ (by rw [h, Units.val_one])
  rw [card_rectangleCells, length_rectangleSteps] at h1
  refine h1.trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_one_div]
  ring

end Infinite

/-! ### `SU(N)` and `U(N)` -/

section Unitary

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : Type*} {ev : κ → ℝ} {o : κ} {d : ℕ} {μ ν : Fin d} {g2 ρ Δ Δ₀ : ℝ}
  {ω : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ}

variable (n) in
/-- The central element `ζ 1` of `SU(N)` for a primitive root of unity `ζ` of order `N`. -/
theorem exists_isPrimitiveRoot_specialUnitaryGroup [Nonempty n] :
    ∃ (z : Matrix.specialUnitaryGroup n ℂ) (ζ : ℂˣ), IsPrimitiveRoot ζ (Fintype.card n) ∧
      specialUnitaryHom n z = (ζ : ℂ) • 1 := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have h1 := Complex.isPrimitiveRoot_exp (Fintype.card n) hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (Fintype.card n : ℕ))
  have h2 : ‖ζ‖ = 1 := h1.norm'_eq_one hN
  have h3 : ζ ≠ 0 := h1.ne_zero hN
  refine ⟨⟨ζ • 1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩⟩,
    Units.mk0 ζ h3, IsPrimitiveRoot.coe_units_iff.1 h1, rfl⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h2]
    simp
  · rw [Matrix.det_smul, Matrix.det_one, mul_one, h1.pow_eq_one]

section SpecialUnitary

variable [MeasurableSpace (Matrix.specialUnitaryGroup n ℂ)]
  [BorelSpace (Matrix.specialUnitaryGroup n ℂ)] {μH : Measure (Matrix.specialUnitaryGroup n ℂ)}
  [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [Nontrivial n]
  {T : ι → lieAlgebra (specialUnitaryHom n)} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))}
  {hb : IsLinkBasis μH continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
    (fundamentalCasimir n)}

/-- **The Wilson loops of `SU(N)`** in the vacuum at strong coupling, `N ≥ 2`, `d ≥ 2`,
`320 e N² (d - 1) < (N² - 1) g⁴`: the exponent is the number of the cells of a coordinate plane
around which the projection of the line winds a number of times not divisible by `N`; for `SU(2)`
these are the cells with an odd winding number. -/
theorem norm_loop_le_specialUnitary (hω : IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω)
    (hT : IsColourBasis T) (hg : 0 < g2)
    (h : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) <
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) (hμν : μ ≠ ν) {A : Finset (ℤ × ℤ)}
    {l : List (IntLink d × Bool)} (hA : ∀ q ∈ A, ¬ (Fintype.card n : ℤ) ∣ cellWinding μ ν q l) :
    ‖ω (hb.quasiLocalLoop l)‖ ≤
      2 * (√2 ^ l.length * Fintype.card n * Real.exp (l.length / 4)) *
        decayRate (Fintype.card n) d (fundamentalCasimir n) g2 ^ A.card := by
  obtain ⟨z, ζ, hζ, hz⟩ := exists_isPrimitiveRoot_specialUnitaryGroup n
  refine hω.norm_loop_le hT (isUniformStrongCoupling_decayRate Fintype.card_pos (two_le_of_ne hμν)
    (hasLinkGap_specialUnitary hT).pos hg ?_) hz hμν fun q hq h1 ↦
      hA q hq ((hζ.zpow_eq_one_iff_dvd _).1 h1)
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [fundamentalCasimir, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  linarith

/-- **The area law for `SU(N)`** at strong coupling, `N ≥ 2`, `d ≥ 2`: for
`320 e N² (d - 1) < (N² - 1) g⁴` the Wilson loop of the rectangle with sides `R` and `S` in the
vacuum of the untruncated Kogut–Susskind Hamiltonian on `ℤ^d` satisfies

`|ω(W)| ≤ 2 N (√2 e^{1/4})^{2 (R + S)} (320 e N² (d - 1)/((N² - 1) g⁴))^{R S}`. -/
theorem wilsonLoop_area_law_specialUnitary (hω : IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω)
    (hT : IsColourBasis T) (hg : 0 < g2)
    (h : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) <
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) (hμν : μ ≠ ν) (y : Fin d → ℤ) (R S : ℕ) :
    ‖ω (hb.quasiLocalLoop (rectangleSteps y μ ν R S))‖ ≤
      2 * Fintype.card n * (√2 * Real.exp (1 / 4)) ^ (2 * (R + S)) *
        (320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) /
          (((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2)) ^ (R * S) := by
  obtain ⟨z, ζ, hζ, hz⟩ := exists_isPrimitiveRoot_specialUnitaryGroup n
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h1 := hω.wilsonLoop_area_law hT (hasLinkGap_specialUnitary hT).pos hg (by
      rw [fundamentalCasimir, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith) (ζ := ζ)
    (fun h ↦ hζ.ne_one Fintype.one_lt_card (Units.ext h)) hz hμν y R S
  refine h1.trans_eq ?_
  congr 2
  rw [decayRate, fundamentalCasimir]
  field_simp
  ring

end SpecialUnitary

section UnitaryGroup

variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
  {μH : Measure (Matrix.unitaryGroup n ℂ)} [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
  [μH.IsMulRightInvariant] [Nonempty n] {T : ι → lieAlgebra (unitaryHom n)}
  {b : Module.Basis κ ℂ (Space (unitaryHom n))}
  {hb : IsLinkBasis μH continuous_unitaryHom unitaryHom_mem T b ev o
    ((Fintype.card n : ℝ) / 2)}

/-- The scalar `e^{i}` has infinite order. -/
theorem exp_I_zpow_ne_one {w : ℤ} (hw : w ≠ 0) :
    (Units.mk0 (Complex.exp Complex.I) (Complex.exp_ne_zero _)) ^ w ≠ 1 := fun h ↦ by
  have h1 := congrArg Units.val h
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one, ← Complex.exp_intCast_mul,
    Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : (w : ℝ) = k * 2 * Real.pi := by
    have h3 : (w : ℂ) = k * 2 * Real.pi :=
      mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by ring))
    exact_mod_cast h3
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hw] at h2
  refine irrational_pi ⟨(w : ℚ) / (k * 2), ?_⟩
  have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk0
  push_cast
  rw [h2]
  field_simp

/-- **The Wilson loops of `U(N)`** in the vacuum at strong coupling, `N ≥ 1`, `d ≥ 2`,
`320 e (d - 1) < g⁴`: the exponent is the number of the cells of a coordinate plane around which the
projection of the line has a winding number different from zero. -/
theorem norm_loop_le_unitary (hω : IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω)
    (hT : IsColourBasis T) (hg : 0 < g2)
    (h : 320 * Real.exp 1 * (d - 1 : ℕ) < g2 ^ 2) (hμν : μ ≠ ν) {A : Finset (ℤ × ℤ)}
    {l : List (IntLink d × Bool)} (hA : ∀ q ∈ A, cellWinding μ ν q l ≠ 0) :
    ‖ω (hb.quasiLocalLoop l)‖ ≤
      2 * (√2 ^ l.length * Fintype.card n * Real.exp (l.length / 4)) *
        (320 * Real.exp 1 * (d - 1 : ℕ) / g2 ^ 2) ^ A.card := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h2 : ‖Complex.exp Complex.I‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I 1
  let z : Matrix.unitaryGroup n ℂ := ⟨Complex.exp Complex.I • 1, Matrix.mem_unitaryGroup_iff.2 (by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h2]
    simp)⟩
  have h1 := hω.norm_loop_le hT (z := z)
    (isUniformStrongCoupling_decayRate Fintype.card_pos (two_le_of_ne hμν)
    (hasLinkGap_unitary hT).pos hg (by nlinarith)) rfl hμν fun q hq ↦ exp_I_zpow_ne_one (hA q hq)
  refine h1.trans_eq ?_
  congr 2
  rw [decayRate]
  field_simp
  ring

/-- **The area law for `U(N)`** at strong coupling, `N ≥ 1`, `d ≥ 2`; for `N = 1` this is compact
quantum electrodynamics. For `320 e (d - 1) < g⁴`,

`|ω(W)| ≤ 2 N (√2 e^{1/4})^{2 (R + S)} (320 e (d - 1)/g⁴)^{R S}`. -/
theorem wilsonLoop_area_law_unitary (hω : IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω)
    (hT : IsColourBasis T) (hg : 0 < g2) (h : 320 * Real.exp 1 * (d - 1 : ℕ) < g2 ^ 2)
    (hμν : μ ≠ ν) (y : Fin d → ℤ) (R S : ℕ) :
    ‖ω (hb.quasiLocalLoop (rectangleSteps y μ ν R S))‖ ≤
      2 * Fintype.card n * (√2 * Real.exp (1 / 4)) ^ (2 * (R + S)) *
        (320 * Real.exp 1 * (d - 1 : ℕ) / g2 ^ 2) ^ (R * S) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h1 := hω.wilsonLoop_area_law hT (hasLinkGap_unitary hT).pos hg (by nlinarith)
    (ζ := -1) (z := -1) (by norm_num) unitaryHom_neg_one hμν y R S
  refine h1.trans_eq ?_
  congr 2
  rw [decayRate]
  field_simp
  ring

end UnitaryGroup

end Unitary

end YangMills

end LGT

end
