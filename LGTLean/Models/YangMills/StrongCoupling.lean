/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.YangMills.MassGap

/-!
# Mass gap and confinement at strong coupling on hypercubic lattices, for a compact gauge group

Let `D` be a continuous unitary representation of a compact group `G` by `N × N` matrices, `N ≥ 1`,
with the link gap `c` (`LGT.RepFunctions.HasLinkGap`) and the Casimir number `Σ_a T_a T_a = C`,
which is a multiple of the identity if `D` is irreducible. For the Kogut–Susskind Hamiltonian
without a truncation of the link spaces,

  `H = (g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)`,

on the hypercubic torus of side `L ≥ 4` or the open hypercubic lattice of side `L ≥ 2`, in any
dimension `d ≥ 2`, let

  `c g⁴ ≥ 160 e N (d - 1)`,  `δ = (g²/2) c - 16 e N (d - 1)/g² ≥ (4/5) (g²/2) c`.

Then, with `E₀` the infimum of the spectrum on all states
(`LGT.YangMills.strongCoupling_hypercubicTorus_of_hasLinkGap`,
`LGT.YangMills.strongCoupling_hypercubicOpen_of_hasLinkGap`):

* `E₀` is the infimum of the spectrum on the gauge-invariant states;
* **the mass gap**: the second min–max value on the gauge-invariant states is at least `E₀ + 4 δ`;
* **confinement**: if a central element of `G` is represented by a number `ζ ≠ 1`, the energy of a
  static quark and a static antiquark at a distance `R` lies between `E₀ + δ R` and
  `E₀ + (g²/2) C R`.

The constants do not depend on `L`. The first two statements need only that `D` is not trivial
(`LGT.YangMills.massGap_of_girth_eq_four`). The third one needs the central element: for `SO(3)`
in the vector representation the gauge field screens the charges.

For `SU(N)`, `c = C = (N² - 1)/(2N)` (`LGTLean/Models/YangMills/MassGapSpecialUnitary.lean`), and
for `U(N)`, `c = C = N/2` (`LGTLean/Models/YangMills/UnitaryStrongCoupling.lean`). Every compact
connected group has a link gap `c > 0` (`LGT.RepFunctions.exists_hasLinkGap`), without a value.

The statements are about a finite lattice of fixed spacing at strong coupling, not about the
continuum theory.

**Scope restriction (finite lattice, min–max values):** the source works on the infinite lattice, at
order zero in the magnetic term; the spectrum of the self-adjoint operator defined by `H` is
expressed by min–max values on a dense subspace. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The bounds with the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- An element represented by a number `ζ ≠ 1` is not represented by the identity. -/
theorem ne_one_of_eq_smul [Nonempty n] {z : G} {ζ : ℂ} (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1) :
    D z ≠ 1 := fun h ↦ by
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  exact hζ (by simpa [h] using (congrFun (congrFun hzζ i) i).symm)

section Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E) {P : Type*} [Fintype P]

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι] in
/-- **Two gauge-invariant states**: the vacuum and the Wilson loop of a closed path without a
repeated link are linearly independent, having different electric energies. -/
theorem exists_le_physical_finrank_eq_two [Nonempty n] {C : ℝ}
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (hC0 : C ≠ 0) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (h0 : p.length ≠ 0) :
    ∃ W ≤ (system Λ (noMatter V D)).physical, Module.finrank ℂ W = 2 := by
  set Ω := pureVacuum D V E with hΩ
  set H := (system Λ (noMatter V D)).electric fun _ ↦ ((2 : ℂ) / 2) • casimir T with hH
  have hΩ0 : Ω ≠ 0 := pureVacuum_ne_zero
  set Ψ := (system Λ (noMatter V D)).wilsonLoop p Ω with hΨ
  have hΨ0 : Ψ ≠ 0 := wilsonLoop_vacuum_ne_zero Λ (noMatter V D) p fun _ ↦ one_ne_zero
  have h1 : H Ω = 0 := electric_vacuum Λ _ _ _
  have h2 : H Ψ = ((C * p.length : ℝ) : ℂ) • Ψ := by
    rw [hΨ, hΩ, pureVacuum, hH, electric_wilsonLoop_vacuum Λ (noMatter V D) hC _ p hp]
    simp
  have hc : ((C * p.length : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero hC0 (Nat.cast_ne_zero.2 h0))
  have hli : LinearIndependent ℂ ![Ω, Ψ] := by
    refine (LinearIndependent.pair_iff' hΩ0).2 fun c h ↦ hΨ0 ?_
    have h3 : ((C * p.length : ℝ) : ℂ) • Ψ = 0 := by rw [← h2, ← h, map_smul, h1, smul_zero]
    rw [← one_smul ℂ Ψ, ← inv_mul_cancel₀ hc, mul_smul, h3, smul_zero]
  refine ⟨Submodule.span ℂ (Set.range ![Ω, Ψ]), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact pureVacuum_mem_physical Λ
    · exact wilsonLoop_mem_physical Λ _ p (pureVacuum_mem_physical Λ)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-! ### Arbitrary couplings on a finite lattice -/

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

section Coupling

variable {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {c Δ v : ℝ} {k d : ℕ}

include hD hU

/-- **The vacuum energy at strong coupling is attained on the gauge-invariant states**, for any
normalized generators. -/
theorem minMaxValue_physical_zero_eq_of_hasLinkGap (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        (system Λ (noMatter V D)).physical 0 = vacuumEnergy Λ T μ a plaq β := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  simp only [vacuumEnergy, couplingHamiltonian, hcas]
  exact minMaxValue_physical_zero_eq hD hU hT' hTh (hc.of_casimir_eq hcas) hs

/-- **The mass gap at strong coupling** on a finite lattice that has a closed path without a
repeated link: the second min–max value on the gauge-invariant states is at least `E₀ + δ·girth(Λ)`,
if the representation is not trivial. -/
theorem add_girth_le_minMaxValue_of_hasLinkGap [Nonempty n] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) {C : ℝ} (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1)
    (h1 : ∃ g, D g ≠ 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (h0 : p.length ≠ 0) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * Λ.girth ≤
      minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        (system Λ (noMatter V D)).physical 1 := by
  obtain ⟨W, hW, hW2⟩ := exists_le_physical_finrank_eq_two Λ hC
    (hc.pos.trans_le (hc.le_of_sum_mul_self hC h1)).ne' p hp h0
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  simp only [vacuumEnergy, couplingHamiltonian, hcas]
  exact add_girth_le_minMaxValue hD hU hT' hTh (hc.of_casimir_eq hcas) hs hW hW2

/-- **The energy of static charges at strong coupling**, for matter in arbitrary representations at
the vertices of a finite lattice: if at least `R` links carry flux in every gauge-invariant state,
the ground-state energy is at least `E₀ + δ R`. -/
theorem add_mul_le_groundEnergy_static_of_hasLinkGap (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {R : ℕ}
    (hR : ∀ A : Finset E, IsFluxSupport Λ matter T A → R ≤ A.card)
    (hne : (system Λ matter).physical ≠ ⊥) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤
      groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq) := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  simp only [IsFluxSupport, hcas] at hR
  rw [groundEnergy_eq_minMaxValue bM μ hD hU]
  simp only [vacuumEnergy, couplingHamiltonian, hcas]
  exact add_mul_le_minMaxValue_static hD hU hT' hTh bM (hc.of_casimir_eq hcas) hs hR hne

/-- **Confinement of a quark and an antiquark at strong coupling**: if a central element of the
gauge group is represented by a number `ζ ≠ 1`, every path from `x` to `y ≠ x` has at least `R`
links, and there is one, the energy of a static quark at `x` and a static antiquark at `y` is at
least `E₀ + δ R`. -/
theorem add_dist_le_groundEnergy_quarkPair_of_hasLinkGap [Nonempty n] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1)
    (hzζ : D z = ζ • 1) (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {x y : V}
    (hxy : x ≠ y) (p : Λ.Path x y) {R : ℕ} (hR : ∀ q : Λ.Path x y, R ≤ q.length) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤
      groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
        (couplingHamiltonian Λ (quarkPair D x y) T a β plaq) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have h1 : D z⁻¹ * D z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hzζ, zero_smul, mul_zero] at h1
    exact zero_ne_one h1
  refine add_mul_le_groundEnergy_static_of_hasLinkGap hD hU Λ μ hT hc hs _ _ (fun A hA ↦ ?_)
    fun h ↦ ?_
  · obtain ⟨κ, b, ev, hev, hev0, -⟩ := exists_spectral_basis_of_hasLinkGap hD hU hT hc
    exact hA.le_card_of_center Λ _ hT hev hev0 hz
      (fun v m ↦ quarkPair_charge_of_eq_smul hζ0 hzζ x y v m)
      (by rw [pairColour_left]; exact hζ)
      (fun v hvx hvy ↦ by rw [pairColour_of_ne hvx hvy]; rfl) hR
  · refine pairState_pureVacuum_ne_zero Λ hD hU hxy p ?_
    have h1 := pairState_mem_physical Λ hxy p (pureVacuum_mem_physical (D := D) Λ)
    rwa [h, Submodule.mem_bot] at h1

end Coupling

/-! ### The Kogut–Susskind Hamiltonian -/

section KogutSusskind

variable {c : ℝ}

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- **The condition of strong coupling for plaquettes of four links**, at most `2 m` of them at a
link, for `N × N` matrices and the link gap `c`: `160 e N m ≤ c g⁴`. -/
theorem isStrongCoupling_of_length_le_four (N : ℕ) (hc : 0 < c)
    {plaq : P → Σ x : V, Λ.Path x x} (hlen : ∀ p, (plaq p).2.length ≤ 4) {m : ℕ}
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * m) {g2 : ℝ}
    (hg : 0 < g2) (hstrong : 160 * Real.exp 1 * N * m ≤ c * g2 ^ 2) :
    IsStrongCoupling Λ N (fun _ : E ↦ g2 / 2) plaq (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) c (g2 / 2 * c)
      (N / g2) 4 (2 * m) where
  pos := by positivity
  le_link _ := le_rfl
  nonneg := by positivity
  plaquette_le _ := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hg.le]
    refine le_of_eq ?_
    field_simp
  one_le := by norm_num
  length_le := hlen
  card_le := hcard
  weak := by
    have h4 : √(2 : ℝ) ^ 4 = 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h4]
    push_cast
    rw [show 2 * Real.exp 1 * (4 * ((N : ℝ) / g2)) * (2 * m) * (4 + 1) =
      80 * Real.exp 1 * N * m / g2 by ring, div_le_iff₀ hg]
    linarith

/-- **The energy of an excited link** at strong coupling, `δ = (g²/2) c - 16 e N m/g²`, for `N × N`
matrices with the link gap `c` and plaquettes of four links, at most `2 m` at a link. -/
def excitedLinkEnergy (N : ℕ) (c g2 : ℝ) (m : ℕ) : ℝ :=
  g2 / 2 * c - 16 * Real.exp 1 * N * m / g2

theorem linkGap_eq_excitedLinkEnergy (N : ℕ) (c g2 : ℝ) (m : ℕ) :
    linkGap (g2 / 2 * c) (N / g2) 4 (2 * m) = excitedLinkEnergy N c g2 m := by
  have h4 : √(2 : ℝ) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [linkGap, excitedLinkEnergy, h4]
  push_cast
  ring

variable [Nonempty n] (hT : IsColourBasis T) (hc : HasLinkGap T c) {C : ℝ}
  (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (h4 : Λ.girth = 4)
  {plaq : P → Σ x : V, Λ.Path x x} (hlen : ∀ p, (plaq p).2.length ≤ 4) {m : ℕ}
  (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * m) {g2 : ℝ}
  (hg : 0 < g2) (hstrong : 160 * Real.exp 1 * Fintype.card n * m ≤ c * g2 ^ 2)

include hD hU hc hC h4 hlen hcard hg hstrong

/-- **The mass gap at strong coupling on a lattice of girth four** whose plaquettes have four links,
at most `2 m` of them at a link, for a compact gauge group with the link gap `c` and a nontrivial
unitary representation of dimension `N`. For `160 e N m ≤ c g⁴` and
`δ = (g²/2) c - 16 e N m/g²`, with the untruncated Kogut–Susskind Hamiltonian: `δ ≥ (4/5) (g²/2) c`;
the infimum of the spectrum on all states is the ground-state energy `E₀` of the gauge-invariant
states; and the second min–max value on the gauge-invariant states is at least `E₀ + 4 δ`. The
lattice is finite and its spacing is fixed; no constant depends on its size. -/
theorem massGap_of_girth_eq_four (h1 : ∃ g, D g ≠ 1) :
    let δ := excitedLinkEnergy (Fintype.card n) c g2 m
    let H := hamiltonian Λ hT g2 plaq
    let E₀ := groundEnergy Λ (noMatter V D) (noMatterBasis V) μ H
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      minMaxValue (noMatterBasis V) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValue (noMatterBasis V) μ H (system Λ (noMatter V D)).physical 1 := by
  intro δ H E₀
  have hs := isStrongCoupling_of_length_le_four Λ (Fintype.card n) hc.pos hlen hcard hg hstrong
  have hδ : linkGap (g2 / 2 * c) (Fintype.card n / g2) 4 (2 * m) = δ :=
    linkGap_eq_excitedLinkEnergy _ _ _ _
  have hH : couplingHamiltonian Λ (noMatter V D) T (fun _ ↦ g2 / 2)
      (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq = H := by
    rw [← staticHamiltonian_eq_couplingHamiltonian, staticHamiltonian_noMatter Λ hT]
  have h0 := minMaxValue_physical_zero_eq_of_hasLinkGap hD hU Λ μ hT hc hs
  rw [hH, ← groundEnergy_eq_minMaxValue _ _ hD hU] at h0
  refine ⟨?_, ?_, ?_⟩
  · have h := hs.le_linkGap
    rw [hδ] at h
    refine le_trans (le_of_eq ?_) h
    norm_num
    ring
  · rw [show E₀ = _ from h0, vacuumEnergy, hH]
  · obtain ⟨x, p, hp0, hp, -⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf
      (show 0 < Λ.girth by omega))
    have h := add_girth_le_minMaxValue_of_hasLinkGap hD hU Λ μ hT hc hC h1 hs p hp hp0.ne'
    rwa [hδ, h4, ← h0, hH, Nat.cast_ofNat, mul_comm δ] at h

/-- **Lattice gauge theory at strong coupling on a lattice of girth four**, for a compact gauge
group with the link gap `c`, the Casimir number `C` of the defining representation of dimension `N`,
and a central element that is represented by a number `ζ ≠ 1`. The plaquettes have four links, at
most `2 m` of them at a link. For `160 e N m ≤ c g⁴` and `δ = (g²/2) c - 16 e N m/g²`, with the
untruncated Kogut–Susskind Hamiltonian:

1. `δ ≥ (4/5) (g²/2) c`;
2. the infimum of the spectrum on all states is the ground-state energy `E₀` of the gauge-invariant
   states;
3. the second min–max value on the gauge-invariant states is at least `E₀ + 4 δ`;
4. the energy of a static quark and a static antiquark joined by a shortest path of `R ≥ 1` links
   lies between `E₀ + δ R` and `E₀ + (g²/2) C R`.

The lattice is finite and its spacing is fixed; no constant depends on its size. -/
theorem strongCoupling_of_girth_eq_four_of_hasLinkGap {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ}
    (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1) :
    let δ := excitedLinkEnergy (Fintype.card n) c g2 m
    let H := hamiltonian Λ hT g2 plaq
    let E₀ := groundEnergy Λ (noMatter V D) (noMatterBasis V) μ H
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      minMaxValue (noMatterBasis V) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValue (noMatterBasis V) μ H (system Λ (noMatter V D)).physical 1 ∧
      ∀ (x y : V) (p : Λ.Path x y), x ≠ y → (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair D x y) T g2 plaq) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length) := by
  intro δ H E₀
  obtain ⟨h5, h6, h7⟩ := massGap_of_girth_eq_four hD hU Λ μ hT hc hC h4 hlen hcard hg hstrong
    ⟨z, ne_one_of_eq_smul hζ hzζ⟩
  refine ⟨h5, h6, h7, fun x y p hxy hp ↦ ⟨?_, ?_⟩⟩
  · have hs := isStrongCoupling_of_length_le_four Λ (Fintype.card n) hc.pos hlen hcard hg hstrong
    have h := add_dist_le_groundEnergy_quarkPair_of_hasLinkGap hD hU Λ μ hT hc hz hζ hzζ hs hxy p hp
    have hH : couplingHamiltonian Λ (noMatter V D) T (fun _ ↦ g2 / 2)
        (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq = H := by
      rw [← staticHamiltonian_eq_couplingHamiltonian, staticHamiltonian_noMatter Λ hT]
    rwa [linkGap_eq_excitedLinkEnergy, vacuumEnergy, hH, h6,
      ← staticHamiltonian_eq_couplingHamiltonian] at h
  · exact groundEnergy_quarkPair_le_of_sum_mul_self Λ hD hU μ hT hC hg plaq hxy p
      (p.card_links_eq_length_of_shortest hp)

end KogutSusskind

end Lattice

/-! ### Hypercubic lattices -/

section Hypercubic

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {L d : ℕ} [Nonempty n] (hT : IsColourBasis T) {c : ℝ}
  (hc : HasLinkGap T c) {C : ℝ} (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {z : G}
  (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1) (hd : 2 ≤ d) {g2 : ℝ}
  (hg : 0 < g2) (hstrong : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) ≤ c * g2 ^ 2)

include hD hU hc hC hz hζ hzζ hd hg hstrong

/-- **Lattice gauge theory at strong coupling on the hypercubic torus** of any dimension `d ≥ 2` and
any side `L ≥ 4`, without a truncation of the links, for a compact gauge group with the link gap
`c`, a unitary representation `D` of dimension `N` with the Casimir number `Σ_a T_a T_a = C`, and a
central element represented by a number `ζ ≠ 1`. Let `c g⁴ ≥ 160 e N (d - 1)` and `δ = (g²/2) c - 16
e N (d - 1)/g²`. Then `δ ≥ (4/5) (g²/2) c`; the ground-state energy `E₀` of the gauge-invariant
states is that of all states; **the mass gap** is at least `4 δ`; and the energy of a static quark
and a static antiquark at a distance `R` lies between `E₀ + δ R` and `E₀ + (g²/2) C R`:
**linear confinement**. The constants do not depend on `L`. The lattice spacing is fixed; this is
not a statement about the continuum theory. Source of the Hamiltonian: arXiv:1503.02312v2,
`eq:KS_Ham`. -/
theorem strongCoupling_hypercubicTorus_of_hasLinkGap [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
    let H := hamiltonian Λ hT g2 (hypercubicSquares L d)
    let E₀ := groundEnergy Λ (noMatter _ D) (noMatterBasis _) μ H
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      minMaxValue (noMatterBasis _) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValue (noMatterBasis _) μ H (system Λ (noMatter _ D)).physical 1 ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair D x y) T g2 (hypercubicSquares L d)) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length) := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact strongCoupling_of_girth_eq_four_of_hasLinkGap hD hU _ μ hT hc hC
    (girth_hypercubicTorus hL hd)
    (fun p ↦ by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])
    card_filter_mem_links_hypercubicSquares_le hg hstrong hz hζ hzζ

/-- **Lattice gauge theory at strong coupling on the open hypercubic lattice** `{0, …, L - 1}^d`
with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_hypercubicTorus_of_hasLinkGap`. The lattice spacing is fixed; this is
not a statement about the continuum theory. -/
theorem strongCoupling_hypercubicOpen_of_hasLinkGap (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
    let H := hamiltonian Λ hT g2 (hypercubicOpenSquares L d)
    let E₀ := groundEnergy Λ (noMatter _ D) (noMatterBasis _) μ H
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      minMaxValue (noMatterBasis _) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValue (noMatterBasis _) μ H (system Λ (noMatter _ D)).physical 1 ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair D x y) T g2 (hypercubicOpenSquares L d)) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length) :=
  strongCoupling_of_girth_eq_four_of_hasLinkGap hD hU _ μ hT hc hC (girth_hypercubicOpen hL hd)
    (fun p ↦ by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])
    card_filter_mem_links_hypercubicOpenSquares_le hg hstrong hz hζ hzζ

end Hypercubic

end YangMills

end LGT

end
