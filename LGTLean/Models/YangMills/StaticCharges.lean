/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StaticPotential
import LGTLean.Models.YangMills.StrongCouplingGap
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The energy of static charges of `SU(N)` at strong coupling

In the strong-coupling limit the Hamiltonian of the `SU(N)` theory is the electric energy
`H_E = (g²/2) Σ_e E_e²`. On the untruncated link space and any finite lattice, with
`C_F = (N² - 1)/(2N)`:

* if a central element of `SU(N)` acts nontrivially on the static charge at `x` and trivially on
  the matter of all vertices other than `x` and `y`, then every energy of a gauge-invariant state
  is at least `(g²/2) C_F dist(x, y)` (`LGT.YangMills.exists_eigenvalue_eq_and_le_static`), and
  `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) C_F dist(x, y) ‖Ψ‖²` (`LGT.YangMills.mul_latticeInner_le_electric_static`);
* **for a static quark at `x` and a static antiquark at `y ≠ x` the least energy is
  `(g²/2) C_F dist(x, y)`**, attained by the flux string along a shortest path
  (`LGT.YangMills.isLeast_electric_quarkPair`): the static potential is linear in the distance.

The lower bound does not refer to the string: the excited links meet every cut between the charges
(`LGT.YangMills.le_card_excitedLinks`), and an excited link has at least the energy `(g²/2) C_F`. It
holds for charges of any nontrivial `N`-ality. Charges of trivial `N`-ality, such as adjoint
charges, are screened by the gauge field.

**Scope restriction (finite lattice, electric Hamiltonian alone):** the source works on the infinite
lattice, and the energy is that of `H_E`, the order zero in the magnetic term. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`. An upper bound at every coupling is in
`LGTLean/Models/YangMills/StringTensionUpper.lean`.

The results are instances of those of `LGTLean/Models/YangMills/StaticPotential.lean` for a compact
group with a link gap.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1127–1157.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] (Λ : Lattice V E) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-! ### The lower bound -/

section Lower

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter (specialUnitaryHom n) (Module.End ℂ (MM v)))

/-- **The energies of static charges of nontrivial `N`-ality grow linearly with their distance.**
Let the central element `z` of `SU(N)` act on the matter of `x` by a number other than one and
trivially on the matter of all vertices other than `x` and `y`, and let every path from `x` to `y`
have at least `R` links. Then every eigenvalue of `H_E` with a gauge-invariant eigenvector is real
and at least `(g²/2) (N² - 1)/(2N) R`. Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem exists_eigenvalue_eq_and_le_static (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {z : specialUnitaryGroup n ℂ} (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))}
    (hΨ : Ψ ∈ (system Λ matter).physical) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ g2 / 2 * fundamentalCasimir n * R ≤ t := by
  obtain ⟨c, hle, hc⟩ := exists_hasLinkGap_specialUnitary hT
  obtain ⟨t, ht, h'⟩ := exists_eigenvalue_eq_and_le_static_of_hasLinkGap Λ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup matter hT hc hg hz hχ hx hv hR
    hΨ hne h
  refine ⟨t, ht, le_trans ?_ h'⟩
  gcongr

/-- **The linear growth as an inequality of quadratic forms**, in the inner product of
`L²(SU(N)^E)` and an orthonormal basis `bM` of the matter:
`⟨Ψ, H_E Ψ⟩ ≥ (g²/2) (N² - 1)/(2N) R ‖Ψ‖²` for every gauge-invariant state of static charges of
nontrivial `N`-ality whose distance is at least `R`. -/
theorem mul_latticeInner_le_electric_static {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {z : specialUnitaryGroup n ℂ} (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))}
    (hΨ : Ψ ∈ (system Λ matter).physical) :
    g2 / 2 * fundamentalCasimir n * R * (latticeInner bM μ Ψ Ψ).re ≤
      (latticeInner bM μ Ψ ((system Λ matter).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ)).re := by
  obtain ⟨c, hle, hc⟩ := exists_hasLinkGap_specialUnitary hT
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_)
    (mul_latticeInner_le_electric_static_of_hasLinkGap Λ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup matter bM μ hT hc hg hz hχ hx hv hR hΨ)
  · gcongr
  · obtain ⟨κ, b, -, hb, -⟩ := exists_eigenbasis_specialUnitary μ hT
    rw [latticeInner_eq_basisInner bM μ _ _ hb, basisInner_self_eq_sum, Complex.ofReal_re]
    positivity

end Lower

/-! ### The centre of `SU(N)` -/

variable (n) in
/-- **The centre of `SU(N)`**, `N ≥ 2`, contains a scalar matrix `ζ` with a number `ζ ≠ 1`. -/
theorem exists_mem_center_specialUnitaryGroup [Nontrivial n] :
    ∃ z ∈ Subgroup.center (specialUnitaryGroup n ℂ), ∃ ζ : ℂ, ζ ≠ 1 ∧ ζ ≠ 0 ∧
      specialUnitaryHom n z = ζ • 1 := by
  have hN : 1 < Fintype.card n := Fintype.one_lt_card
  have hζ := Complex.isPrimitiveRoot_exp (Fintype.card n) (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card n)
  have h1 : ζ * star ζ = 1 := by
    have h := Complex.mul_conj' ζ
    rw [Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)] at h
    simpa using h
  have hz : ζ • (1 : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, h1, one_smul, mul_one]
    · rw [det_smul, det_one, mul_one, hζ.pow_eq_one]
  refine ⟨⟨_, hz⟩, Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext ?_, ζ, hζ.ne_one hN,
    left_ne_zero_of_mul_eq_one h1, rfl⟩
  change (g : Matrix n n ℂ) * (ζ • 1) = (ζ • 1) * g
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-! ### A quark and an antiquark -/

/-- **The flux string between a quark and an antiquark** along a path `p` that follows no link
twice is an eigenstate of `H_E` with the energy `(g²/2) (N² - 1)/(2N) |p|`.
Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem electric_pairState_pureVacuum [Nonempty n] (hT : IsColourBasis T) (g2 : ℝ) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (system Λ (quarkPair (specialUnitaryHom n) x y)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) (pairState Λ p (pureVacuum _ V E)) =
      ((g2 / 2 * fundamentalCasimir n * p.length : ℝ) : ℂ) •
        pairState Λ p (pureVacuum _ V E) :=
  electric_pairState_pureVacuum_of_eq_smul Λ hT.sum_mul_self_eq_fundamentalCasimir g2 p hp

/-- **The static potential of `SU(N)` at strong coupling is linear**: for `N ≥ 2`, `g² ≥ 0`, a
static quark at `x` and a static antiquark at `y ≠ x`, the least eigenvalue of `H_E` on the
gauge-invariant states is `(g²/2) (N² - 1)/(2N)` times the length of a shortest path from `x` to
`y`. Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem isLeast_electric_quarkPair [Nontrivial n] (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (hp : ∀ q : Λ.Path x y, p.length ≤ q.length) :
    IsLeast {t : ℝ | ∃ Ψ ∈ (system Λ (quarkPair (specialUnitaryHom n) x y)).physical, Ψ ≠ 0 ∧
        (system Λ (quarkPair (specialUnitaryHom n) x y)).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 / 2 * fundamentalCasimir n * p.length) := by
  obtain ⟨z, hz, ζ, hζ, hζ0, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact isLeast_electric_quarkPair_of_hasLinkGap Λ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hz hζ hζ0 hzζ hg hxy p hp

end YangMills

end LGT

end
