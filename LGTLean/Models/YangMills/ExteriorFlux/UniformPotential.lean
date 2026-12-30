/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.LayerCharges
import LGTLean.Models.YangMills.ExteriorFlux.MagneticPotential
import LGTLean.Models.YangMills.ExteriorFlux.RelativeBinding
import LGTLean.Models.YangMills.QuadraticStringTension

/-!
# Simultaneous magnetic estimates at every charge and rank

Fix a height with unit steps from one source to the other and a
constant-height link on each nonempty plaquette. The same fractional
error `θ = O(g⁻⁸)` then suffices for **all** exterior charges of **all**
`SU(N)`. This includes axial strings in open and periodic hypercubic
lattices. The length and the volume may grow arbitrarily with `N`.

With fixed incidence, `g⁸ > const · N` suffices for strict binding
against arbitrary decompositions, and when `N/g⁸ → 0` the first
correction to the ratio of the charge-`a` and fundamental potentials
has coefficient `-a(a-1)` at fixed `a`. The error estimate is finite
and explicit. This joint limit with growing bare coupling is distinct
from the fixed 't Hooft coupling limit.

The conventions are those of arXiv:1503.02312v2, `eq:KS_Ham`, and
arXiv:hep-lat/0107007v2, (56)–(59).
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions LGT.QubitEmbedding

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V]
  [DecidableEq E] [Fintype E] {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}

local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "C₁" => fundamentalCasimir (Fin N)

variable [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hT : IsColourBasis T) (hxy : x ≠ y) {p : Λ.Path x y}
  (hheight : HasStringHeight Λ plaq x y p.length 1)
  (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)

include hT hxy hheight hp in
/-- **Transverse lower bound.** The `1` in the height certificate
requires a transverse link on every nonempty plaquette, for every
choice of the exterior charge `a`. -/
theorem exteriorPotential_transverse {w Δ v : ℝ} {k d : ℕ} {β : P → ℂ}
    (ha : a ≠ 0) (hw : 0 < w)
    (hs : IsStrongCoupling Λ N (fun _ ↦ w) plaq β C₁ Δ v k d)
    (hsmall : 4 * k * d * dressingError v k d ≤ w * C₁) :
    let δ := packingError (w * C₁) Δ (dressingError v k d) k d
    let U := w * p.length * fluxCost a
    exteriorPotential Λ T μ (fun _ ↦ w) β plaq x y a ∈
      Set.Icc ((1 - δ / (w * C₁)) * U) U := by
  intro δ U
  constructor
  · obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
    obtain ⟨φ, hφ, hx, hy, hmark⟩ := hheight
    have hne := rayleighBounds_nonempty_exterior μ (T := T) (w := fun _ ↦ w)
      (β := β) (plaq := plaq) a hxy ⟨p⟩
    have h := chargeBelow_le_minMaxValue (two_le_of_residue_ne_zero ha) hT hz
      (exterior_charge a hxy hz) hw hp hφ (hmark.resolve_left (by decide)) hs hsmall hne p.length
    rw [exteriorPotential_eq_minMaxValue_sub μ hT hs ha]
    simp only [chargeBelow_pair _ hx hy, fluxCost_neg, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc w] at h
    exact h
  · have ht := p.card_links_eq_length_of_shortest hheight.le_length
    have h := exteriorPotential_le μ β plaq hT (fun _ ↦ hw.le) hxy p ht a
    rwa [sum_const, nsmul_eq_mul, ht, mul_comm _ w] at h

variable {m : ℕ} {g2 : ℝ}
  (hlen : ∀ i, (plaq i).2.length ≤ 4)
  (hcard : ∀ e, (univ.filter fun i ↦ e ∈ (plaq i).2.links).card ≤ 2 * m)
  (hg : 0 < g2) (hs : 8192 * Real.exp 1 * m ^ 2 ≤ 3 * g2 ^ 2)

local notation "V₀" => exteriorPotential Λ T μ (fun _ ↦ g2 / 2)
  (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq x y

include hT hxy hheight hp hlen hcard hg hs in
/-- **Uniform Casimir estimate.** At fixed incidence the relative cost
of the magnetic term is bounded independently of rank, charge, volume
and separation. The variable `g2` denotes `g²`. -/
theorem exteriorPotential_uniform (ha : a ≠ 0) :
    V₀ a ∈ Set.Icc ((1 - axisRelativeLoss m g2) * (g2 / 2 * p.length * fluxCost a))
      (g2 / 2 * p.length * fluxCost a) := by
  letI : Fact (1 < N) := ⟨two_le_of_residue_ne_zero ha⟩
  have hc := hasLinkGap_specialUnitary hT
  obtain ⟨hs', herr⟩ := rank_square_packing_parameters hc.pos hg hs
  rw [Fintype.card_fin] at hs' herr
  obtain ⟨hstrong, hsmall⟩ := square_packing_parameters le_rfl hg hs'
  have hsc := isStrongCoupling_of_length_le_four Λ N hc.pos hlen hcard hg hstrong
  have h := exteriorPotential_transverse μ hT hxy (p := p) hheight hp ha (half_pos hg) hsc hsmall
  dsimp only at h
  rw [packingError_eq_squarePackingLoss] at h
  refine ⟨le_trans ?_ h.1, h.2⟩
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (mul_nonneg (by positivity)
    (fluxCost_nonneg a))
  rw [div_le_iff₀ (mul_pos (half_pos hg) hc.pos), mul_comm (axisRelativeLoss _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left herr (half_pos hg).le

omit [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] in
private theorem stringScale_pos (hxy : x ≠ y) (p : Λ.Path x y) (hg : 0 < g2) :
    0 < g2 / 2 * p.length := by
  apply mul_pos (half_pos hg)
  apply Nat.cast_pos.mpr
  cases p with
  | nil => exact (hxy rfl).elim
  | forward | backward => simp [Lattice.Path.length]

include hT hxy hheight hp hlen hcard hg hs

/-- **Strict binding at all charges.** A single condition of order
`g⁸ > const · N` suffices, even for two fundamental strings. -/
theorem exteriorPotential_lt_sum_uniform (hN : 3 ≤ N)
    (hθ : ((N : ℝ) - 1) * axisRelativeLoss m g2 < 1)
    {I : Type*} {s : Finset I} {b : I → ZMod N} (ha : a ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) (hs' : 2 ≤ s.card) (he : ∑ i ∈ s, b i = a) :
    V₀ a < ∑ i ∈ s, V₀ (b i) :=
  lt_sum_of_relative_fluxCost (stringScale_pos hxy p hg)
    (fun _ h ↦ exteriorPotential_uniform μ hT hxy (p := p) hheight hp hlen hcard hg hs h)
    hN hθ ha hb hs' he

/-- **A finite-rank estimate on the first correction to the string
ratio.** At fixed charge the error goes to zero whenever `N / g⁸ → 0`
and incidence is bounded. -/
theorem exteriorPotential_ratio (ha : a ≠ 0) :
    let r : ℝ := a.valMinAbs.natAbs
    |((N : ℝ) - 1) * (r - V₀ a / V₀ 1) - r * (r - 1)| ≤
      2 * axisRelativeLoss m g2 * r * (N - 1 : ℝ) := by
  have h := axisRelativeLoss_mem_Icc hg hs
  exact ratio_of_relative_fluxCost (stringScale_pos hxy p hg)
    (fun _ h ↦ exteriorPotential_uniform μ hT hxy (p := p) hheight hp hlen hcard hg hs h)
    (two_le_of_residue_ne_zero ha) ha ⟨h.1, h.2.trans (by norm_num)⟩

end LGT.YangMills

