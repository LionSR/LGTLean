/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StrongCoupling

/-!
# Mass gap and confinement of `SU(N)` lattice gauge theory at strong coupling

For the Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, without a truncation of the link spaces,

  `H = (g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)`,

the gap of the electric energy of a link is `C_F = (N² - 1)/(2N)`, and the results of
`LGTLean/Models/YangMills/StrongCoupling.lean` hold with explicit constants. On the hypercubic torus
of side `L ≥ 4` and on the open hypercubic lattice of side `L ≥ 2`, in any dimension `D ≥ 2`, let

  `g⁴ ≥ 320 e N² (D - 1)/(N² - 1)`,  `δ = (g²/2) C_F - 16 e N (D - 1)/g² ≥ (4/5) (g²/2) C_F`.

Then, with `E₀` the infimum of the spectrum on all states
(`LGT.YangMills.strongCoupling_hypercubicTorus`, `LGT.YangMills.strongCoupling_hypercubicOpen`):

* `E₀` is the infimum of the spectrum on the gauge-invariant states;
* the second min–max value on the gauge-invariant states is at least `E₀ + 4 δ`;
* the energy `E(x, y)` of a static quark at `x` and a static antiquark at `y`, at a distance `R`,
  lies between `E₀ + δ R` and `E₀ + (g²/2) C_F R`.

The constants do not depend on `L`. For arbitrary static charges, on every finite lattice, see
`LGT.YangMills.add_mul_le_groundEnergy_static_specialUnitary`. The statements are about a finite
lattice of fixed spacing at strong coupling, not about the continuum theory.

For `N = 2` the condition is `g⁴ ≥ (1280/3) e (D - 1)`, which is weaker than the condition
`g⁴ ≥ (6250/3) e (D - 1)` of `LGT.SU2Lattice.Untruncated.hypercubic_untruncated_kogutSusskind`. That
theorem is about the representation basis of an `SU(2)` link, with matrix elements bounded in the
norm of the column sums, and is a different statement.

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

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

section Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E) {P : Type*} [Fintype P]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

/-! ### Arbitrary couplings on a finite lattice -/

section Coupling

variable {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}

/-- **The vacuum energy of `SU(N)` at strong coupling is attained on the gauge-invariant
states.** -/
theorem minMaxValue_physical_zero_eq_specialUnitary [Nontrivial n] (hT : IsColourBasis T)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β (fundamentalCasimir n) Δ v k d) :
    minMaxValue (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V (specialUnitaryHom n)) T a β plaq)
        (system Λ (noMatter V (specialUnitaryHom n))).physical 0 =
      vacuumEnergy Λ T μ a plaq β :=
  minMaxValue_physical_zero_eq_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup Λ μ hT (hasLinkGap_specialUnitary hT) hs

/-- **The mass gap of `SU(N)` at strong coupling** on a finite lattice that has a closed path
without a repeated link: the second min–max value on the gauge-invariant states is at least
`E₀ + δ·girth(Λ)`. -/
theorem add_girth_le_minMaxValue_specialUnitary [Nontrivial n] (hT : IsColourBasis T)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β (fundamentalCasimir n) Δ v k d) {x : V}
    (p : Λ.Path x x) (hp : p.links.card = p.length) (h0 : p.length ≠ 0) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * Λ.girth ≤
      minMaxValue (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V (specialUnitaryHom n)) T a β plaq)
        (system Λ (noMatter V (specialUnitaryHom n))).physical 1 := by
  obtain ⟨z, -, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact add_girth_le_minMaxValue_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup Λ μ hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir ⟨z, ne_one_of_eq_smul hζ hzζ⟩ hs p hp h0

/-- **The energy of static charges of `SU(N)` at strong coupling**, for matter in arbitrary
representations at the vertices of a finite lattice: if at least `R` links carry flux in every
gauge-invariant state, the ground-state energy is at least `E₀ + δ R`. -/
theorem add_mul_le_groundEnergy_static_specialUnitary [Nontrivial n] (hT : IsColourBasis T)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β (fundamentalCasimir n) Δ v k d)
    {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter (specialUnitaryHom n) (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {R : ℕ}
    (hR : ∀ A : Finset E, IsFluxSupport Λ matter T A → R ≤ A.card)
    (hne : (system Λ matter).physical ≠ ⊥) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤
      groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq) :=
  add_mul_le_groundEnergy_static_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup Λ μ hT (hasLinkGap_specialUnitary hT) hs
    matter bM hR hne

/-- **Confinement of a quark and an antiquark at strong coupling**: if every path from `x` to
`y ≠ x` has at least `R` links, and there is one, the energy of a static quark at `x` and a static
antiquark at `y` is at least `E₀ + δ R`. -/
theorem add_dist_le_groundEnergy_quarkPair [Nontrivial n] (hT : IsColourBasis T)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β (fundamentalCasimir n) Δ v k d) {x y : V}
    (hxy : x ≠ y) (p : Λ.Path x y) {R : ℕ} (hR : ∀ q : Λ.Path x y, R ≤ q.length) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤
      groundEnergy Λ (quarkPair (specialUnitaryHom n) x y) (pairBasis n x y) μ
        (couplingHamiltonian Λ (quarkPair (specialUnitaryHom n) x y) T a β plaq) := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact add_dist_le_groundEnergy_quarkPair_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup Λ μ hT (hasLinkGap_specialUnitary hT) hz hζ hzζ hs hxy p hR

end Coupling

/-! ### The Kogut–Susskind Hamiltonian -/

section KogutSusskind

omit [DecidableEq n] in
variable (n) in
/-- The condition `160 e N m ≤ C_F g⁴`, multiplied by `2 N`. -/
theorem strongCoupling_iff_specialUnitary [Nonempty n] (g2 : ℝ) (m : ℕ) :
    320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * m ≤ ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2 ↔
      160 * Real.exp 1 * Fintype.card n * m ≤ fundamentalCasimir n * g2 ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [fundamentalCasimir, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  ring_nf

omit [DecidableEq n] [DecidableEq V] [Fintype V] [Fintype E]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)] in
/-- **The condition of strong coupling for plaquettes of four links**, at most `2 m` of them at a
link: `320 e N² m ≤ (N² - 1) g⁴`. -/
theorem isStrongCoupling_kogutSusskind [Nontrivial n] {plaq : P → Σ x : V, Λ.Path x x}
    (hlen : ∀ p, (plaq p).2.length ≤ 4) {m : ℕ}
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * m) {g2 : ℝ}
    (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * m ≤
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) :
    IsStrongCoupling Λ (Fintype.card n) (fun _ : E ↦ g2 / 2) plaq (fun _ ↦ -(1 / (2 * (g2 : ℂ))))
      (fundamentalCasimir n) (g2 / 2 * fundamentalCasimir n) (Fintype.card n / g2) 4 (2 * m) :=
  isStrongCoupling_of_length_le_four Λ _ fundamentalCasimir_pos hlen hcard hg
    ((strongCoupling_iff_specialUnitary n g2 m).1 hstrong)

variable (n) in
/-- **The energy of an excited link** at strong coupling,
`δ = (g²/2) (N² - 1)/(2N) - 16 e N m/g²`, for plaquettes of four links, at most `2 m` at a link. -/
def stringGap (g2 : ℝ) (m : ℕ) : ℝ :=
  excitedLinkEnergy (Fintype.card n) (fundamentalCasimir n) g2 m

/-- **`SU(N)` lattice gauge theory at strong coupling on a lattice of girth four** whose plaquettes
have four links, at most `2 m` of them at a link. For `320 e N² m ≤ (N² - 1) g⁴` and
`δ = (g²/2) C_F - 16 e N m/g²`, with the untruncated Kogut–Susskind Hamiltonian:

1. `δ ≥ (4/5) (g²/2) C_F`;
2. the infimum of the spectrum on all states is the ground-state energy `E₀` of the gauge-invariant
   states;
3. the second min–max value on the gauge-invariant states is at least `E₀ + 4 δ`;
4. the energy of a static quark and a static antiquark joined by a shortest path of `R ≥ 1` links
   lies between `E₀ + δ R` and `E₀ + (g²/2) C_F R`.

The lattice is finite and its spacing is fixed; no constant depends on its size. -/
theorem strongCoupling_of_girth_eq_four [Nontrivial n] (hT : IsColourBasis T)
    (h4 : Λ.girth = 4) {plaq : P → Σ x : V, Λ.Path x x} (hlen : ∀ p, (plaq p).2.length ≤ 4) {m : ℕ}
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * m) {g2 : ℝ}
    (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * m ≤
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) :
    let δ := stringGap n g2 m
    let H := hamiltonian Λ hT g2 plaq
    let E₀ := groundEnergy Λ (noMatter V (specialUnitaryHom n)) (noMatterBasis V) μ H
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      minMaxValue (noMatterBasis V) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤
        minMaxValue (noMatterBasis V) μ H (system Λ (noMatter V (specialUnitaryHom n))).physical 1 ∧
      ∀ (x y : V) (p : Λ.Path x y), x ≠ y → (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair (specialUnitaryHom n) x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair (specialUnitaryHom n) x y) T g2 plaq) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length) := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact strongCoupling_of_girth_eq_four_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup Λ μ hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir h4 hlen hcard hg
    ((strongCoupling_iff_specialUnitary n g2 m).1 hstrong) hz hζ hzζ

end KogutSusskind

end Lattice

/-! ### Hypercubic lattices -/

section Hypercubic

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {L d : ℕ}

/-- **`SU(N)` lattice gauge theory at strong coupling on the hypercubic torus**, `N ≥ 2`, of any
dimension `d ≥ 2` and any side `L ≥ 4`, without a truncation of the links. Let
`g⁴ ≥ 320 e N² (d - 1)/(N² - 1)` and `δ = (g²/2) (N² - 1)/(2N) - 16 e N (d - 1)/g²`. Then
`δ ≥ (4/5) (g²/2) (N² - 1)/(2N)`; the ground-state energy `E₀` of the gauge-invariant states is that
of all states; **the mass gap** is at least `4 δ`; and the energy of a static quark and a static
antiquark at a distance `R` lies between `E₀ + δ R` and `E₀ + (g²/2) R (N² - 1)/(2N)`: **linear
confinement**. The constants do not depend on `L`. The lattice spacing is fixed; this is not a
statement about the continuum theory. Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`. -/
theorem strongCoupling_hypercubicTorus [Nontrivial n] [NeZero L] (hT : IsColourBasis T)
    (hL : 4 ≤ L) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) ≤
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) :
    let Λ := hypercubicTorus L d
    let δ := stringGap n g2 (d - 1)
    let H := hamiltonian Λ hT g2 (hypercubicSquares L d)
    let E₀ := groundEnergy Λ (noMatter _ (specialUnitaryHom n)) (noMatterBasis _) μ H
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      minMaxValue (noMatterBasis _) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤
        minMaxValue (noMatterBasis _) μ H (system Λ (noMatter _ (specialUnitaryHom n))).physical 1 ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair (specialUnitaryHom n) x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair (specialUnitaryHom n) x y) T g2
              (hypercubicSquares L d)) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length) := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact strongCoupling_hypercubicTorus_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hz hζ hzζ hd hg
    ((strongCoupling_iff_specialUnitary n g2 (d - 1)).1 hstrong) hL

/-- **`SU(N)` lattice gauge theory at strong coupling on the open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_hypercubicTorus`. The lattice spacing is fixed; this is not a
statement about the continuum theory. -/
theorem strongCoupling_hypercubicOpen [Nontrivial n] (hT : IsColourBasis T) (hL : 2 ≤ L)
    (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) ≤
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) :
    let Λ := hypercubicOpen L d
    let δ := stringGap n g2 (d - 1)
    let H := hamiltonian Λ hT g2 (hypercubicOpenSquares L d)
    let E₀ := groundEnergy Λ (noMatter _ (specialUnitaryHom n)) (noMatterBasis _) μ H
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      minMaxValue (noMatterBasis _) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤
        minMaxValue (noMatterBasis _) μ H (system Λ (noMatter _ (specialUnitaryHom n))).physical 1 ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair (specialUnitaryHom n) x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair (specialUnitaryHom n) x y) T g2
              (hypercubicOpenSquares L d)) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length) := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact strongCoupling_hypercubicOpen_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hz hζ hzζ hd hg
    ((strongCoupling_iff_specialUnitary n g2 (d - 1)).1 hstrong) hL

end Hypercubic

end YangMills

end LGT

end
