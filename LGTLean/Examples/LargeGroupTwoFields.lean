/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTwoFieldOrder
import LGTLean.Examples.LargeGroupCrossover
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Models.PureGauge.TwoFieldHamiltonian

/-!
# Three regimes of a finite group of large order in two fields

Let `G` be a finite group with `q` elements, abelian or not, `L ≥ 2`, and on all wave functions of
the configurations of the links of the `L × L` torus

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, `a, b, J, h ≥ 0`

(`LGT.GroupElement.twoFieldHamiltonian`): the gauge theory with a matter field with values in `G`,
in the unitary gauge. Let `m = min (2a + 2h) (min (b + 2h) (2a + J))`.

* `LGT.GroupElement.exists_groundEnergy_two_fields` — **the lowest energy `E₀` satisfies**

  `(1 - 1/√q) m L² ≤ E₀ ≤ m L²`.

  So for `q → ∞` the energy per vertex is the least of three linear functions, uniformly in `L`.
* `LGT.GroupElement.IsLowest.three_regimes` — **a sharp crossover between three regimes**. Let
  `s > 0`. In every state of the lowest energy, uniformly in `L`:
  - for `2a + s ≤ b`, `2h + s ≤ J` nearly all plaquettes have trivial holonomy and nearly all
    vertices no charge, as in the topologically ordered state;
  - for `b + s ≤ 2a`, `b + 2h + 2s ≤ 2a + J`, `s ≤ J` nearly all links have zero flux, as in the
    strongly coupled state;
  - for `J + s ≤ 2h`, `J + 2a + 2s ≤ 2h + b`, `s ≤ b` nearly all links have the value one, as in
    the Higgs state.

  Each time the density of the exceptions is at most `m / (√q s)`, and the two other projections
  hold for at most this part of the volume plus `1/√q`.

So for large `q` the regimes meet near three half lines, `2a = b` with `2h < J`, `2h = J` with
`2a < b`, and `2a - 2h = b - J` with `2a > b`, which start at `(a, h) = (b/2, J/2)`. The last one
separates the strongly coupled regime from the Higgs regime.

This is the case of the square lattice of the statements for finite graphs in
`LGTLean.Models.PureGauge.LargeGroupEnergy`; for every dimension see
`LGTLean.Examples.LargeGroupDimensions`.

*Proof.* Of the projections `Q_p`, `P_e`, `P'_e`, `R_v` only neighbours in this chain do not
commute, and neighbours are nearly orthogonal: `‖A x‖² + ‖B x‖² ≤ (1 + 1/√q) ‖x‖²`
(`LGT.norm_sq_add_norm_sq_le`). So the mean densities `y, x, w, z` of the excitations satisfy
`x + y ≥ 1 - 1/√q`, `x + w ≥ 1 - 1/√q`, `z + w ≥ 1 - 1/√q`, and the least value of the energy
`2a x + b y + J z + 2h w` under these conditions is `(1 - 1/√q) m`. The constant functions and the
indicator functions of the flat configurations and of the configuration one give the upper bound.

**Limits.** These are not phase transitions at a fixed group: the bounds allow continuous changes
in windows of the relative width `1/√q`, and far out on the third line, where `a` and `h` are of the
order `√q b` or `√q J`, they do not separate the two regimes. For `b = J = 0` and `a = h` the links
are independent and the lowest energy is `2 a L² (1 - 1/√q)`, so the constant in the lower bound is
the best one (this remark is not proved here).
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝓗" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)

/-! ### The mean densities -/

variable (L) in
/-- At every vertex of the square torus begin two links. -/
theorem hasUniformLinks_square (hL : 2 ≤ L) : HasUniformLinks (squareTorus L) 2 := by
  have : Fact (1 < L) := ⟨hL⟩
  refine ⟨rect_src_ne_dst, fun v ↦ ?_, two_pos⟩
  have h1 : (univ.filter fun e : (ZMod L × ZMod L) × Bool ↦ (squareTorus L).src e = v) =
      {(v, false), (v, true)} := by
    ext ⟨x, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    cases i <;> simp
  rw [h1, card_pair (by simp)]

/-- The mean density of the links with flux, `Σ_e ⟨1 - P_e⟩ / (2 L²)`. -/
abbrev fluxDensity (f : 𝓗) : ℝ := fluxMean f

/-- The mean density of the plaquettes with nontrivial holonomy, `Σ_p ⟨1 - Q_p⟩ / L²`. -/
abbrev vortexDensity (f : 𝓗) : ℝ := vortexMean (squareTorus L) (squareTorusPlaquettes L) f

/-- The mean density of the charges, `Σ_v ⟨1 - R_v⟩ / L²`. -/
abbrev chargeDensity (f : 𝓗) : ℝ := chargeMean (squareTorus L) f

/-- The mean density of the links with a value other than one, `Σ_e ⟨1 - P'_e⟩ / (2 L²)`. -/
abbrev fieldDensity (f : 𝓗) : ℝ := fieldMean f

theorem sq_L_pos : (0 : ℝ) < L ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2

theorem density_mem {f : 𝓗} (_ : f ≠ 0) :
    (0 ≤ fluxDensity f ∧ fluxDensity f ≤ 1) ∧ (0 ≤ vortexDensity f ∧ vortexDensity f ≤ 1) ∧
      (0 ≤ chargeDensity f ∧ chargeDensity f ≤ 1) ∧ 0 ≤ fieldDensity f ∧ fieldDensity f ≤ 1 :=
  means_mem f

variable (G L) in
/-- **The Hamiltonian in two fields on the `L × L` torus.** -/
abbrev torusTwoFieldHamiltonian (a b J h : ℝ) : 𝓗 →ₗ[ℂ] 𝓗 :=
  twoFieldHamiltonian (squareTorus L) (squareTorusPlaquettes L) a b J h

/-- The energy as a function of the densities. -/
theorem re_inner_eq (a b J h : ℝ) {f : 𝓗} (hf : f ≠ 0) :
    RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ =
      L ^ 2 * (2 * a * fluxDensity f + b * vortexDensity f +
        (J * chargeDensity f + 2 * h * fieldDensity f)) * ‖f‖ ^ 2 := by
  have h1 : ∀ x : ℝ, RCLike.re (x : ℂ) = x := Complex.ofReal_re
  rw [inner_twoFieldHamiltonian, h1, energy_eq_means a b J h hf, card_squareTorus_links _,
    card_plaquettes]
  ring

omit [DecidableEq G] in
theorem fluxDensity_eq {f : 𝓗} (hf : f ≠ 0) :
    fluxDensity f = 1 - (∑ e, ‖linkAverage e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  rw [fluxDensity, fluxMean, fluxForm, sum_sub_div _ hn.ne', card_squareTorus_links _, mul_assoc]

theorem vortexDensity_eq {f : 𝓗} (hf : f ≠ 0) : vortexDensity f =
    1 - (∑ v, ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2) / (L ^ 2 * ‖f‖ ^ 2) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  rw [vortexDensity, vortexMean, vortexForm, sum_sub_div _ hn.ne', card_plaquettes]

omit [DecidableEq G] in
theorem chargeDensity_eq {f : 𝓗} (hf : f ≠ 0) : chargeDensity f =
    1 - (∑ v, ‖vertexAverage (squareTorus L) v f‖ ^ 2) / (L ^ 2 * ‖f‖ ^ 2) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  rw [chargeDensity, chargeMean, chargeForm, sum_sub_div _ hn.ne', card_plaquettes]

theorem fieldDensity_eq {f : 𝓗} (hf : f ≠ 0) :
    fieldDensity f = 1 - (∑ e, ‖unitPart e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  rw [fieldDensity, fieldMean, fieldForm, sum_sub_div _ hn.ne', card_squareTorus_links _, mul_assoc]

/-- Trivial holonomy of a plaquette and zero flux of a link in it are nearly exclusive. -/
theorem flux_add_vortex (hL : 2 ≤ L) {f : 𝓗} (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ fluxDensity f + vortexDensity f :=
  (hasUniformSides_square G hL).le_flux_add_vortex hf

/-- Zero flux of a link and the value one are nearly exclusive. -/
theorem flux_add_field {f : 𝓗} (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ fluxDensity f + fieldDensity f := le_flux_add_field hf

/-- No charge at the source of a link and the value one are nearly exclusive. -/
theorem charge_add_field (hL : 2 ≤ L) {f : 𝓗} (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ chargeDensity f + fieldDensity f :=
  (hasUniformLinks_square L hL).le_charge_add_field hf

/-! ### The lowest energy -/

/-- `f` is a state of the lowest energy `E₀` of the Hamiltonian in two fields on the torus. -/
abbrev IsLowest (a b J h E₀ : ℝ) (f : 𝓗) : Prop :=
  IsLowestTwoField (squareTorus L) (squareTorusPlaquettes L) a b J h E₀ f

/-- The least of the energies per vertex of the three simple states. -/
def threeMin (a b J h : ℝ) : ℝ := min (2 * a + 2 * h) (min (b + 2 * h) (2 * a + J))

section Lowest

variable {a b J h E₀ : ℝ} {f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)}

theorem cards_square (a b J h : ℝ) :
    a * Fintype.card ((ZMod L × ZMod L) × Bool) = L ^ 2 * (2 * a) ∧
      b * Fintype.card (ZMod L × ZMod L) = L ^ 2 * b ∧
        J * Fintype.card (ZMod L × ZMod L) = L ^ 2 * J ∧
          h * Fintype.card ((ZMod L × ZMod L) × Bool) = L ^ 2 * (2 * h) := by
  rw [card_squareTorus_links _, card_plaquettes]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The energy as a function of the densities. -/
theorem IsLowest.energy_eq (hf : IsLowest a b J h E₀ f) :
    E₀ = L ^ 2 * (2 * a * fluxDensity f + b * vortexDensity f +
      (J * chargeDensity f + 2 * h * fieldDensity f)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cards_square (L := L) a b J h
  refine (IsLowestTwoField.energy_eq hf).trans ?_
  rw [h1, h2, h3, h4]
  ring

/-- **The lower bound for all states.** -/
theorem threeMin_le (hL : 2 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hf : f ≠ 0) : (1 - 1 / √(Fintype.card G)) * threeMin a b J h ≤
      2 * a * fluxDensity f + b * vortexDensity f +
        (J * chargeDensity f + 2 * h * fieldDensity f) := by
  obtain ⟨m1, m2, m3, m4⟩ := density_mem hf
  exact le_chain (by positivity) hb hJ (by positivity) m1.1 m2.1 m3.1 m4.1 (flux_add_vortex hL hf)
    (flux_add_field hf) (charge_add_field hL hf)

/-- **The upper bound**, from three simple states. -/
theorem IsLowest.le_threeMin (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hf : IsLowest a b J h E₀ f) : E₀ ≤ L ^ 2 * threeMin a b J h := by
  obtain ⟨h1, h2, h3, h4⟩ := cards_square (L := L) a b J h
  have h5 := IsLowestTwoField.le_min ha hb hJ hh hf
  rw [h1, h2, h3, h4] at h5
  have hL2 := (sq_L_pos (L := L)).le
  rwa [threeMin, mul_min_of_nonneg _ _ hL2, mul_min_of_nonneg _ _ hL2, mul_add, mul_add, mul_add]

end Lowest

/-- **The lowest energy in two fields**: there is a state of the lowest energy, and the energy is
between `(1 - 1/√q) m L²` and `m L²`, `m = min (2a + 2h) (min (b + 2h) (2a + J))`. -/
theorem exists_groundEnergy_two_fields (hL : 2 ≤ L) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) : ∃ (E₀ : ℝ) (f : 𝓗), IsLowest a b J h E₀ f ∧
      (1 - 1 / √(Fintype.card G)) * threeMin a b J h * L ^ 2 ≤ E₀ ∧
        E₀ ≤ threeMin a b J h * L ^ 2 := by
  obtain ⟨E₀, f, h1, -⟩ := exists_lowest_twoField (hasUniformSides_square G hL)
    (hasUniformLinks_square L hL) ha hb hJ hh
  refine ⟨E₀, f, h1, ?_, ?_⟩
  · rw [IsLowest.energy_eq h1, mul_comm]
    exact mul_le_mul_of_nonneg_left (threeMin_le hL ha hb hJ hh h1.ne_zero) sq_L_pos.le
  · rw [mul_comm]
    exact IsLowest.le_threeMin ha hb hJ hh h1

/-- **Three regimes, with sharp crossovers for large `q`.** See the module docstring. The densities
are those of the links with flux, of the plaquettes with nontrivial holonomy, of the charges, and of
the links with a value other than one. -/
theorem IsLowest.three_regimes {a b J h E₀ : ℝ} {f : 𝓗} (hf : IsLowest a b J h E₀ f) (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {s : ℝ} (hs : 0 < s) :
    let c := 1 / √(Fintype.card G : ℝ)
    let ε := c * threeMin a b J h / s
    (2 * a + s ≤ b → 2 * h + s ≤ J → vortexDensity f + chargeDensity f ≤ ε ∧
      1 - c - ε ≤ fluxDensity f ∧ 1 - c - ε ≤ fieldDensity f) ∧
    (b + s ≤ 2 * a → b + 2 * h + 2 * s ≤ 2 * a + J → s ≤ J →
      fluxDensity f + chargeDensity f ≤ ε ∧
        1 - c - ε ≤ vortexDensity f ∧ 1 - c - ε ≤ fieldDensity f) ∧
    (J + s ≤ 2 * h → J + 2 * a + 2 * s ≤ 2 * h + b → s ≤ b →
      vortexDensity f + fieldDensity f ≤ ε ∧
        1 - c - ε ≤ fluxDensity f ∧ 1 - c - ε ≤ chargeDensity f) := by
  obtain ⟨h1, h2, h3, h4⟩ := cards_square (L := L) a b J h
  exact IsLowestTwoField.regimes hf (hasUniformSides_square G hL) (hasUniformLinks_square L hL) ha
    hb hJ hh sq_L_pos hs h1 h2 h3 h4

/-- For an abelian group this is the operator of `LGT.AbelianFields.exists_twoFieldOrder`. -/
theorem ofLp_torusTwoFieldHamiltonian {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b J h : ℝ) (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) :
    (torusTwoFieldHamiltonian G L a b J h f).ofLp =
      AbelianFields.twoFieldOperator G L a b J h f.ofLp := by
  funext g
  simp only [twoFieldHamiltonian, waveHamiltonian, AbelianFields.twoFieldOperator,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, linkAverage_apply, flatPart_apply, vertexAverage_apply,
    unitPart_apply]
  rw [← add_assoc]
  rfl

end GroupElement

end LGT

end
