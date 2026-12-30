/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.SingletonCuts
import LGTLean.Models.YangMills.ExteriorFlux.MagneticTransport
import LGTLean.Models.YangMills.PlaquetteCover

/-!
# Layer charges at nonzero magnetic coupling

Assign integer heights to the vertices with adjacent heights differing
by at most one. At each level charge the exterior Casimir of the total
center flux below that level. At strong coupling the sum survives with
a uniform relative loss of second order, provided each plaquette has a
transverse link. The proof allows arbitrary static sources. In particular
there is no factor counting separate fundamental charges inside a layer.

The Hamiltonian is that of arXiv:1503.02312v2, `eq:KS_Ham`, with general
plaquette couplings. We use arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59)
for the normalization of the exterior Casimir.
-/

open Matrix ManyBody MeasureTheory Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [Fintype V] {R : ℕ}
  {φ : V → ℤ} {Q : V → ZMod N}

/-- Center charge on the side of level `j` with smaller height. -/
def chargeBelow (φ : V → ℤ) (Q : V → ZMod N) (j : ℕ) : ZMod N :=
  ∑ v, (if φ v < (j : ℤ) + 1 then (1 : ℤ) else 0) • Q v

omit [NeZero N] in
theorem chargeBelow_pair [DecidableEq V] {x y : V} (a : ZMod N)
    (hx : φ x = 0) (hy : φ y = R) (j : Fin R) :
    chargeBelow φ (Lattice.pairCharge x y a) j.val = a := by
  have h₁ : φ x < (j.val : ℤ) + 1 := by omega
  have h₂ : ¬φ y < (j.val : ℤ) + 1 := by omega
  simp [chargeBelow, Lattice.pairCharge, smul_sub, sum_sub_distrib, Pi.single_apply,
    smul_ite, h₁, h₂]

variable [DecidableEq E] [Fintype E] {Λ : Lattice V E}

omit [DecidableEq E] in
theorem sum_fluxCost_chargeBelow_le [DecidableEq V]
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {l : E → ZMod N} {ξ : E → ℝ} (hd : Λ.divergence l = Q)
    (hξ : ∀ e, fluxCost (l e) ≤ ξ e) (R : ℕ) :
    ∑ j : Fin R, fluxCost (chargeBelow φ Q j.val) ≤
      ∑ e ∈ univ.filter fun e ↦ ¬φ (Λ.src e) = φ (Λ.dst e), ξ e := by
  classical
  let D := Λ.sliceLinks φ R univ
  have hslice (j : Fin R) : fluxCost (chargeBelow φ Q j.val) ≤ ∑ e ∈ D j, ξ e := by
    have h : (∑ e ∈ D j, Λ.sliceFlux φ R l j e) = chargeBelow φ Q j.val := by
      rw [Lattice.sum_sliceFlux (fun e he ↦ (he (mem_univ e)).elim), hd]
      rfl
    rw [← h]
    refine (fluxCost_sum_le _ _).trans (sum_le_sum fun e he ↦ ?_)
    rcases Lattice.sliceFlux_eq_or_neg l he with he' | he' <;>
      simpa only [he', fluxCost_neg] using hξ e
  have hdis : (↑(univ : Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint D :=
    fun i _ j _ hij ↦ Lattice.sliceLinks_disjoint hφ univ i j hij
  refine (sum_le_sum (fun j _ ↦ hslice j)).trans
    ((sum_biUnion hdis (f := ξ)).symm.le.trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ (fluxCost_nonneg _).trans (hξ e))))
  intro e he
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
  refine mem_filter.mpr ⟨mem_univ _, fun hf ↦ ?_⟩
  have h := (mem_filter.mp hj).2
  rw [hf] at h
  exact iff_not_self h

variable [LinearOrder V] {α : Type*} [Fintype α] [DecidableEq α]
  {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter (specialUnitaryHom (Fin N)) (Module.End ℂ (MM v))}
  {z : specialUnitaryGroup (Fin N) ℂ}

local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "D₀" => specialUnitaryHom (Fin N)
local notation "C₁" => fundamentalCasimir (Fin N)

variable [MeasurableSpace G₀] [BorelSpace G₀] {μ : Measure G₀}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {κM : V → Type} [∀ v, Fintype (κM v)] {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {w Δ v : ℝ} {β : P → ℂ} {k d : ℕ}

open YangMills

/-- **Quadratic relative estimate for any number of sources.** Each
level costs the exterior Casimir of its net charge, with the same
relative deduction for all levels and all assignments of the charges. -/
theorem chargeBelow_le_minMaxValue (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hz : D₀ z = rootN N • 1)
    (hQ : ∀ u (m : MM u), ((matter u).charge z : Module.End ℂ (MM u)) m =
      (fluxPhase (-Q u) : ℂ) • m)
    (hw : 0 < w) (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    (hflat : ∀ i, (plaq i).2.links.Nonempty →
      ∃ e ∈ (plaq i).2.links, φ (Λ.src e) = φ (Λ.dst e))
    (hs : IsStrongCoupling Λ N (fun _ ↦ w) plaq β C₁ Δ v k d)
    (hsmall : 4 * k * d * dressingError v k d ≤ w * C₁)
    {m : ℕ} (hne : (rayleighBounds bM μ
      (couplingHamiltonian Λ matter T (fun _ ↦ w) β plaq) (system Λ matter).physical m).Nonempty)
    (R : ℕ) :
    let δ := packingError (w * C₁) Δ (dressingError v k d) k d
    (1 - δ / (w * C₁)) * (w * ∑ j : Fin R, fluxCost (chargeBelow φ Q j.val)) ≤
      minMaxValue bM μ (couplingHamiltonian Λ matter T (fun _ ↦ w) β plaq)
        (system Λ matter).physical m - vacuumEnergy Λ T μ (fun _ ↦ w) plaq β := by
  intro δ
  letI : Fact (1 < N) := ⟨hN⟩
  have hc := hasLinkGap_specialUnitary hT
  have hg := mul_pos hw hc.pos
  obtain ⟨ξ, hξ, hb⟩ := exists_physicalLinkEnergies_of_cover continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hc hT.sum_mul_self_eq_fundamentalCasimir hc.pos.ne' hp
    (fun e ↦ φ (Λ.src e) = φ (Λ.dst e)) hflat (by simpa only [Fintype.card_fin] using hs)
    hg (fun _ ↦ le_rfl) hsmall hne
  have hδ := (hs.packingError_mem_Icc hg hsmall).2
  have hr : 0 ≤ 1 - δ / (w * C₁) := sub_nonneg.mpr
    ((div_le_one hg).mpr (hδ.trans (half_le_self hg.le)))
  obtain ⟨_, _, _, _, J, hA, hd, rfl⟩ :=
    exists_labels_of_mem_physicalLinkEnergies bM hT hz hQ hξ
  refine le_trans ?_ hb
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_fluxCost_chargeBelow_le hφ hd (fun e ↦ hA.le (J e)) R) hw.le) hr

end LGT.RepFunctions

