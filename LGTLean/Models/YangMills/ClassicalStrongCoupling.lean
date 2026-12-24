/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Realization.CompactSymplecticGap
import LGTLean.Realization.SpecialOrthogonalGap

/-!
# The classical groups at strong coupling

The strong-coupling theorems of the untruncated Kogut–Susskind Hamiltonian give statements in three
forms: as min–max values of the energy on the algebraic states, as statements about the spectrum of
the self-adjoint Hamiltonian on the closure of the gauge-invariant algebraic states, and the same on
the physical Hilbert space, the gauge-invariant vectors of `L²(G^E)`. This file collects the three
forms in two predicates,

* `LGT.YangMills.HasMassGap` — a simple lowest energy `E₀` with a gap `Δ`,
* `LGT.YangMills.HasLinearPotential` — the least energy with a static quark and a static antiquark
  at the distance `R` lies in `[E₀ + δ R, E₀ + σ R]`,

proves them once for a compact group with a link gap, and evaluates the constants for the classical
groups. The generators are normalized by `tr(T_a T_b) = δ_{ab}/2` in the defining representation.
The lattice has girth four and plaquettes of four links, at most `2 m` of them at a link
(`LGT.YangMills.IsSquareLattice`); on the hypercubic lattices of dimension `d ≥ 2`, the torus with
`L ≥ 4` and the open lattice with `L ≥ 2`, this holds with `m = d - 1`. The link gap is attained by
the matrix entries, so that `c` is also the Casimir number of the defining representation.

| group | `c` | condition | `δ` |
|-------|-----|-----------|-----|
| `SO(N)`, `N ≥ 2` | `(N - 1)/4` | `640 e N m ≤ (N - 1) g⁴` | `g² (N - 1)/8 - 16 e N m/g²` |
| `Sp(N)`, `N ≥ 1` | `(2N + 1)/4` | `1280 e N m ≤ (2N + 1) g⁴` | `g² (2N + 1)/8 - 32 e N m/g²` |

**The mass gap** is at least `4 δ` for `SO(N)` with every `N ≥ 2` and for `Sp(N)`
(`LGT.YangMills.hasMassGap_specialOrthogonal`, `LGT.YangMills.strongCoupling_compactSymplectic`).

**Linear confinement of a defining charge**, with `δ R ≤ E(R) - E₀ ≤ (g²/2) c R`, holds for `Sp(N)`
and for `SO(N)` with `N` even, by the central element `-1`
(`LGT.YangMills.hasLinearPotential_specialOrthogonal`). For `N` odd the identity is the only element
of `SO(N)` that is a multiple of the identity matrix
(`LGT.YangMills.eq_one_of_specialOrthogonalHom_eq_smul`): the argument from the centre does not
apply, and no lower bound on the static potential is stated.

The cases of `SU(N)` and `U(N)` in the same form are `LGT.YangMills.strongCoupling_specialUnitary`
and `LGT.YangMills.strongCoupling_unitaryGroup`.

The lattice spacing is fixed; none of this is a statement about the continuum theory.

**Scope restriction (finite lattice):** the source works on the infinite lattice, at order zero in
the magnetic term. See `docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The bounds with the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P]

/-! ### Lattices with plaquettes of four links -/

omit [DecidableEq V] [Fintype V] [Fintype E] in
variable (Λ) in
/-- A lattice of girth four whose plaquettes have at most four links, at most `2 m` of them at a
link. -/
structure IsSquareLattice (plaq : P → Σ x : V, Λ.Path x x) (m : ℕ) : Prop where
  girth_eq : Λ.girth = 4
  length_le : ∀ p, (plaq p).2.length ≤ 4
  card_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * m

theorem isSquareLattice_hypercubicTorus {L d : ℕ} [NeZero L] (hL : 4 ≤ L) (hd : 2 ≤ d) :
    IsSquareLattice (hypercubicTorus L d) (hypercubicSquares L d) (d - 1) where
  girth_eq := have : Fact (1 < L) := ⟨by omega⟩; girth_hypercubicTorus hL hd
  length_le p := by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  card_le := have : Fact (1 < L) := ⟨by omega⟩; card_filter_mem_links_hypercubicSquares_le

theorem isSquareLattice_hypercubicOpen {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d) :
    IsSquareLattice (hypercubicOpen L d) (hypercubicOpenSquares L d) (d - 1) where
  girth_eq := girth_hypercubicOpen hL hd
  length_le p := by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length]
  card_le := card_filter_mem_links_hypercubicOpenSquares_le

/-! ### The mass gap and the static potential in three forms -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} (hD : Continuous D) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hT : IsColourBasis T) (g2 : ℝ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- The infimum `E₀` of the energy over the gauge-invariant states without charges, for the
untruncated Kogut–Susskind Hamiltonian. -/
abbrev vacuumGroundEnergy : ℝ :=
  groundEnergy Λ (noMatter V D) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq)

/-- **The untruncated Kogut–Susskind Hamiltonian without charges has a simple lowest energy `E₀` and
the mass gap `Δ`**, in three forms: the infimum of the energy over all states is the one over the
gauge-invariant states, and the second min–max value on these is at least `E₀ + Δ`; the self-adjoint
Hamiltonian on the closure of the gauge-invariant algebraic states has the simple lowest eigenvalue
`E₀` and the rest of its spectrum in `[E₀ + Δ, ∞)`; and so has the self-adjoint Hamiltonian on the
physical Hilbert space, the gauge-invariant vectors of `L²(G^E)`. -/
structure HasMassGap (Δ : ℝ) : Prop where
  minMaxValue_zero : minMaxValue (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq) ⊤ 0 =
    vacuumGroundEnergy μ hT g2 plaq
  le_minMaxValue_one : vacuumGroundEnergy μ hT g2 plaq + Δ ≤
    minMaxValue (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq) (system Λ (noMatter V D)).physical 1
  spectrum : IsGappedOperator
    (kogutSusskindOperator hD μ hT (noMatter V D) (noMatterBasis V) g2 plaq)
    (vacuumGroundEnergy μ hT g2 plaq) Δ
  physicalL2 : IsGappedOperator
    (kogutSusskindPhysicalL2 hD μ hT (noMatter V D) (noMatterBasis V) g2 plaq)
    (vacuumGroundEnergy μ hT g2 plaq) Δ

/-- **The static potential of the defining charge is linear within the slopes `δ` and `σ`**: for a
static quark at `x` and a static antiquark at `y ≠ x` joined by a shortest path of `R` links, the
infimum `E` of the energy over the gauge-invariant states lies in `[E₀ + δ R, E₀ + σ R]`, and it is
the least point of the spectrum of the self-adjoint Hamiltonian, both on the closure of the
gauge-invariant algebraic states and on the physical Hilbert space. -/
def HasLinearPotential (δ σ : ℝ) : Prop :=
  ∀ (x y : V) (p : Λ.Path x y), x ≠ y → (∀ q : Λ.Path x y, p.length ≤ q.length) →
    let E := groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (staticHamiltonian Λ (quarkPair D x y) T g2 plaq)
    E ∈ Set.Icc (vacuumGroundEnergy μ hT g2 plaq + δ * p.length)
        (vacuumGroundEnergy μ hT g2 plaq + σ * p.length) ∧
      IsGroundEnergy (kogutSusskindOperator hD μ hT (quarkPair D x y) (pairBasis n x y) g2 plaq) E ∧
      IsGroundEnergy (kogutSusskindPhysicalL2 hD μ hT (quarkPair D x y) (pairBasis n x y) g2 plaq) E

variable {g2 plaq} [Nonempty n] (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
  {c : ℝ} (hc : HasLinkGap T c) {C : ℝ} (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1)
  {m : ℕ} (hΛ : IsSquareLattice Λ plaq m) (hg : 0 < g2)
  (hstrong : 160 * Real.exp 1 * Fintype.card n * m ≤ c * g2 ^ 2)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq ι] in
include hC in
/-- A representation with a nonzero Casimir number is not trivial. -/
theorem exists_ne_one_of_sum_mul_self (hC0 : C ≠ 0) : ∃ g, D g ≠ 1 := by
  by_contra! h
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  have h1 : coeff D i i = 1 := Subtype.ext (funext fun g ↦ by simp [h g])
  have h2 := casimir_coeff_of_eq_smul hC i i
  rw [h1, show casimir T (1 : Space D) = 0 by simpa using casimir_algebraMap T (1 : ℂ)] at h2
  rcases smul_eq_zero.1 h2.symm with h2 | h2
  · exact hC0 (by exact_mod_cast h2)
  · exact one_ne_zero (congrArg (fun f : Space D ↦ f.val 1) h2)

include hU hinj hc hC hΛ hg hstrong

/-- **The mass gap at strong coupling** of a compact group with the link gap `c` and a faithful
unitary representation of dimension `N` with a nonzero Casimir number, for `160 e N m ≤ c g⁴`: it is
at least `4 δ` with `δ = (g²/2) c - 16 e N m/g² ≥ (4/5) (g²/2) c`. -/
theorem hasMassGap_of_hasLinkGap (hC0 : C ≠ 0) :
    4 / 5 * (g2 / 2 * c) ≤ excitedLinkEnergy (Fintype.card n) c g2 m ∧
      HasMassGap hD μ hT g2 plaq (4 * excitedLinkEnergy (Fintype.card n) c g2 m) := by
  obtain ⟨h1, h2, h3⟩ := massGap_of_girth_eq_four hD hU Λ μ hT hc hC hΛ.girth_eq hΛ.length_le
    hΛ.card_le hg hstrong (exists_ne_one_of_sum_mul_self hC hC0)
  have h4 := massGap_spectrum_of_girth_eq_four hD hU μ hT hc hΛ.girth_eq hΛ.length_le hΛ.card_le hg
    hstrong
  exact ⟨h1, h2, h3, h4, isGappedOperator_physicalOperatorL2 hU hinj h4⟩

/-- **Linear confinement at strong coupling** of a compact group with the link gap `c` and a
faithful unitary representation of dimension `N` with the Casimir number `C`, if a central element
is represented by a number `ζ ≠ 1`: for `160 e N m ≤ c g⁴` the static potential is linear within the
slopes `(g²/2) c - 16 e N m/g²` and `(g²/2) C`. -/
theorem hasLinearPotential_of_hasLinkGap {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1)
    (hzζ : D z = ζ • 1) :
    HasLinearPotential hD μ hT g2 plaq (excitedLinkEnergy (Fintype.card n) c g2 m)
      (g2 / 2 * C) := by
  intro x y p hxy hp
  have h1 := isGroundEnergy_quarkPair hD hU μ hT hg plaq hxy p
  exact ⟨(strongCoupling_of_girth_eq_four_of_hasLinkGap hD hU Λ μ hT hc hC hΛ.girth_eq hΛ.length_le
    hΛ.card_le hg hstrong hz hζ hzζ).2.2.2 x y p hxy hp, h1,
    isGroundEnergy_physicalOperatorL2 hU hinj h1⟩

end General

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι] {g2 : ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {m : ℕ}

/-! ### The special orthogonal groups -/

section SpecialOrthogonal

/-- For `N` odd the only number that represents an element of `SO(N)` is `1`. -/
theorem eq_one_of_specialOrthogonalHom_eq_smul (hn : Odd (Fintype.card n))
    {z : specialOrthogonalGroup n ℝ} {ζ : ℂ} (h : specialOrthogonalHom n z = ζ • 1) : ζ = 1 := by
  have : Nonempty n := Fintype.card_pos_iff.1 hn.pos
  have h1 : ζ ^ Fintype.card n = 1 := by
    have h2 := congrArg (Complex.ofRealHom) (mem_specialOrthogonal_iff_transpose.1 z.property).2
    rw [RingHom.map_det, map_one] at h2
    change (specialOrthogonalHom n z).det = 1 at h2
    rwa [h, det_smul, det_one, mul_one] at h2
  have h2 : ζ * ζ = 1 := by
    obtain ⟨i⟩ := this
    have h3 := congrFun (congrFun (specialOrthogonalHom_mul_transpose z) i) i
    simpa [h] using h3
  obtain ⟨k, hk⟩ := hn
  rwa [hk, pow_succ, pow_mul, pow_two, h2, one_pow, one_mul] at h1

theorem neg_one_mem_specialOrthogonalGroup (hn : Even (Fintype.card n)) :
    (-1 : Matrix n n ℝ) ∈ specialOrthogonalGroup n ℝ :=
  mem_specialOrthogonal_iff_transpose.2 ⟨by simp, by rw [det_neg, det_one, hn.neg_one_pow, one_mul]⟩

variable [MeasurableSpace (specialOrthogonalGroup n ℝ)] [BorelSpace (specialOrthogonalGroup n ℝ)]
  (μ : Measure (specialOrthogonalGroup n ℝ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] [Nontrivial n] {T : ι → lieAlgebra (specialOrthogonalHom n)}
  (hT : IsColourBasis T) (hΛ : IsSquareLattice Λ plaq m) (hg : 0 < g2)
  (hstrong : 640 * Real.exp 1 * Fintype.card n * m ≤ ((Fintype.card n : ℝ) - 1) * g2 ^ 2)

theorem excitedLinkEnergy_specialOrthogonal (N : ℕ) (g2 : ℝ) (m : ℕ) :
    excitedLinkEnergy N (((N : ℝ) - 1) / 4) g2 m =
      g2 * (N - 1) / 8 - 16 * Real.exp 1 * N * m / g2 := by
  rw [excitedLinkEnergy]
  ring

include hΛ hg hstrong

/-- **The mass gap of `SO(N)` lattice gauge theory at strong coupling**, for every `N ≥ 2`. Let
`640 e N m ≤ (N - 1) g⁴`, with `m = d - 1` on the hypercubic lattices of dimension `d ≥ 2`, and
`δ = g² (N - 1)/8 - 16 e N m/g²`. Then `δ ≥ g² (N - 1)/10`, and the untruncated Kogut–Susskind
Hamiltonian has the mass gap `4 δ`. No constant depends on the size of the lattice. -/
theorem hasMassGap_specialOrthogonal :
    let δ := g2 * ((Fintype.card n : ℝ) - 1) / 8 - 16 * Real.exp 1 * Fintype.card n * m / g2
    g2 * ((Fintype.card n : ℝ) - 1) / 10 ≤ δ ∧
      HasMassGap continuous_specialOrthogonalHom μ hT g2 plaq (4 * δ) := by
  have hN : (1 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.one_lt_card
  have h := hasMassGap_of_hasLinkGap continuous_specialOrthogonalHom μ hT
    specialOrthogonalHom_mem_unitaryGroup specialOrthogonalHom_injective
    (hasLinkGap_specialOrthogonal hT) hT.sum_mul_self_specialOrthogonal hΛ hg (by linarith)
    (by linarith)
  rwa [excitedLinkEnergy_specialOrthogonal, show 4 / 5 * (g2 / 2 * (((Fintype.card n : ℝ) - 1) / 4))
    = g2 * ((Fintype.card n : ℝ) - 1) / 10 by ring] at h

/-- **Linear confinement of the defining charge of `SO(N)` at strong coupling**, for `N ≥ 2` even.
Under the condition `640 e N m ≤ (N - 1) g⁴` the least energy with a static quark and a static
antiquark at the distance `R ≥ 1` lies between `E₀ + δ R` and `E₀ + (g² (N - 1)/8) R`, with
`δ = g² (N - 1)/8 - 16 e N m/g² ≥ g² (N - 1)/10`. -/
theorem hasLinearPotential_specialOrthogonal (hn : Even (Fintype.card n)) :
    HasLinearPotential continuous_specialOrthogonalHom μ hT g2 plaq
      (g2 * ((Fintype.card n : ℝ) - 1) / 8 - 16 * Real.exp 1 * Fintype.card n * m / g2)
      (g2 * ((Fintype.card n : ℝ) - 1) / 8) := by
  have hneg : specialOrthogonalHom n ⟨-1, neg_one_mem_specialOrthogonalGroup hn⟩ =
      (-1 : ℂ) • 1 := by
    change (-1 : Matrix n n ℝ).map Complex.ofReal = _
    ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h := hasLinearPotential_of_hasLinkGap continuous_specialOrthogonalHom μ hT
    specialOrthogonalHom_mem_unitaryGroup specialOrthogonalHom_injective
    (hasLinkGap_specialOrthogonal hT) hT.sum_mul_self_specialOrthogonal hΛ hg (by linarith)
    (Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext
      ((mul_neg_one g.val).trans (neg_one_mul g.val).symm))
    (by norm_num) hneg
  rwa [excitedLinkEnergy_specialOrthogonal, show g2 / 2 * (((Fintype.card n : ℝ) - 1) / 4)
    = g2 * ((Fintype.card n : ℝ) - 1) / 8 by ring] at h

end SpecialOrthogonal

/-! ### The compact symplectic groups -/

section CompactSymplectic

theorem neg_one_mem_compactSymplecticGroup :
    (-1 : unitaryGroup (n ⊕ n) ℂ) ∈ compactSymplecticGroup n :=
  mem_compactSymplecticGroup_iff.2 (by
    change -1 * J n ℂ * (-1)ᵀ = J n ℂ
    simp)

theorem excitedLinkEnergy_compactSymplectic (N : ℕ) (g2 : ℝ) (m : ℕ) :
    excitedLinkEnergy (N + N) ((2 * (N : ℝ) + 1) / 4) g2 m =
      g2 * (2 * N + 1) / 8 - 32 * Real.exp 1 * N * m / g2 := by
  rw [excitedLinkEnergy]
  push_cast
  ring

variable [MeasurableSpace (compactSymplecticGroup n)] [BorelSpace (compactSymplecticGroup n)]
  (μ : Measure (compactSymplecticGroup n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] [Nonempty n] {T : ι → lieAlgebra (compactSymplecticHom n)}
  (hT : IsColourBasis T) (hΛ : IsSquareLattice Λ plaq m) (hg : 0 < g2)
  (hstrong : 1280 * Real.exp 1 * Fintype.card n * m ≤ (2 * (Fintype.card n : ℝ) + 1) * g2 ^ 2)

include hΛ hg hstrong

/-- **`Sp(N)` lattice gauge theory at strong coupling**, `N ≥ 1`. Let `1280 e N m ≤ (2N + 1) g⁴`,
with `m = d - 1` on the hypercubic lattices of dimension `d ≥ 2`, and
`δ = g² (2N + 1)/8 - 32 e N m/g²`. Then `δ ≥ g² (2N + 1)/10`; the untruncated Kogut–Susskind
Hamiltonian has **the mass gap** `4 δ`; and the least energy with a static quark and a static
antiquark at the distance `R ≥ 1` lies between `E₀ + δ R` and `E₀ + (g² (2N + 1)/8) R`: **linear
confinement**. No constant depends on the size of the lattice. -/
theorem strongCoupling_compactSymplectic :
    let δ := g2 * (2 * (Fintype.card n : ℝ) + 1) / 8 - 32 * Real.exp 1 * Fintype.card n * m / g2
    g2 * (2 * (Fintype.card n : ℝ) + 1) / 10 ≤ δ ∧
      HasMassGap continuous_compactSymplecticHom μ hT g2 plaq (4 * δ) ∧
      HasLinearPotential continuous_compactSymplecticHom μ hT g2 plaq δ
        (g2 * (2 * (Fintype.card n : ℝ) + 1) / 8) := by
  have hs : 160 * Real.exp 1 * Fintype.card (n ⊕ n) * m ≤
      (2 * (Fintype.card n : ℝ) + 1) / 4 * g2 ^ 2 := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have hneg : compactSymplecticHom n ⟨-1, neg_one_mem_compactSymplecticGroup⟩ = (-1 : ℂ) • 1 := by
    rw [neg_one_smul]
    rfl
  have h1 := hasMassGap_of_hasLinkGap continuous_compactSymplecticHom μ hT
    compactSymplecticHom_mem_unitaryGroup compactSymplecticHom_injective
    (hasLinkGap_compactSymplectic hT) hT.sum_mul_self_compactSymplectic hΛ hg hs
    (by positivity)
  have h2 := hasLinearPotential_of_hasLinkGap continuous_compactSymplecticHom μ hT
    compactSymplecticHom_mem_unitaryGroup compactSymplecticHom_injective
    (hasLinkGap_compactSymplectic hT) hT.sum_mul_self_compactSymplectic hΛ hg hs
    (Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext
      ((mul_neg_one g.val).trans (neg_one_mul g.val).symm)) (by norm_num) hneg
  rw [Fintype.card_sum, excitedLinkEnergy_compactSymplectic] at h1 h2
  rw [show 4 / 5 * (g2 / 2 * ((2 * (Fintype.card n : ℝ) + 1) / 4)) =
    g2 * (2 * (Fintype.card n : ℝ) + 1) / 10 by ring] at h1
  rw [show g2 / 2 * ((2 * (Fintype.card n : ℝ) + 1) / 4) =
    g2 * (2 * (Fintype.card n : ℝ) + 1) / 8 by ring] at h2
  exact ⟨h1.1, h1.2, h2⟩

end CompactSymplectic

/-! ### The special unitary and the unitary groups -/

/-- **`SU(N)` lattice gauge theory at strong coupling**, `N ≥ 2`, in the three forms, for
`320 e N² m ≤ (N² - 1) g⁴`, with `δ = (g²/2) C_F - 16 e N m/g²` and `C_F = (N² - 1)/(2N)`. -/
theorem strongCoupling_specialUnitary [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nontrivial n]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hΛ : IsSquareLattice Λ plaq m) (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * m ≤
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) :
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ stringGap n g2 m ∧
      HasMassGap continuous_specialUnitaryHom μ hT g2 plaq (4 * stringGap n g2 m) ∧
      HasLinearPotential continuous_specialUnitaryHom μ hT g2 plaq (stringGap n g2 m)
        (g2 / 2 * fundamentalCasimir n) := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  have hs := (strongCoupling_iff_specialUnitary n g2 m).1 hstrong
  have h := hasMassGap_of_hasLinkGap continuous_specialUnitaryHom μ hT
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hΛ hg hs (hasLinkGap_specialUnitary hT).pos.ne'
  exact ⟨h.1, h.2, hasLinearPotential_of_hasLinkGap continuous_specialUnitaryHom μ hT
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hΛ hg hs hz hζ hzζ⟩

/-- **`U(N)` lattice gauge theory at strong coupling**, `N ≥ 1`, in the three forms, for
`320 e m ≤ g⁴`, with `δ = N (g²/4 - 16 e m/g²)`. -/
theorem strongCoupling_unitaryGroup [MeasurableSpace (unitaryGroup n ℂ)]
    [BorelSpace (unitaryGroup n ℂ)] (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nonempty n] {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T) (hΛ : IsSquareLattice Λ plaq m) (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * m ≤ g2 ^ 2) :
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * m / g2)
    g2 * Fintype.card n / 5 ≤ δ ∧
      HasMassGap continuous_unitaryHom μ hT g2 plaq (4 * δ) ∧
      HasLinearPotential continuous_unitaryHom μ hT g2 plaq δ (g2 * Fintype.card n / 4) := by
  have h1 := hasMassGap_of_hasLinkGap continuous_unitaryHom μ hT unitaryHom_mem_unitaryGroup
    unitaryHom_injective (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two hΛ hg
    (strongCoupling_unitary _ hstrong) (by positivity)
  have h2 := hasLinearPotential_of_hasLinkGap continuous_unitaryHom μ hT unitaryHom_mem_unitaryGroup
    unitaryHom_injective (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two hΛ hg
    (strongCoupling_unitary _ hstrong) neg_one_mem_center_unitaryGroup (by norm_num)
    unitaryHom_neg_one
  rw [excitedLinkEnergy_unitary] at h1 h2
  rw [show 4 / 5 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n / 5 by ring] at h1
  rw [show g2 / 2 * ((Fintype.card n : ℝ) / 2) = g2 * Fintype.card n / 4 by ring] at h2
  exact ⟨h1.1, h1.2, h2⟩

end YangMills

end LGT

end
