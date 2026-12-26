/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.Resonance

/-!
# The emergent symmetry of the Stark gauge protection on four sites

Lang, Hauke, Knolle, Grusdt and Halimeh, arXiv:2203.01338v3, study the ring with `L = 4` sites,
four links and two bosons. The initial state `ψ₀^z` is a domain wall of the bosons, with
the links in the direction `z` (Figures `fig:Z2LGT_InitialStates` and `fig:Z2LGT_comparison`): it is
the uniform superposition of all configurations of the links in the eigenbasis of `τˣ`
(`LGT.Z2Stark.domainWall`). For large `V` the source describes the dynamics by a Hamiltonian that
commutes with every `W_j` (`eq:HQZE`).

This file proves that the `W_j` are not conserved at times of the order `V`, however large `V` is:
from this initial state the leaving probability is at least a constant that does not depend on `V`
(`LGT.Z2Stark.exists_le_leaving_domainWall`). The assumptions on the parameters are `λ ≠ 0`,
`h ≠ 0`, `J ≠ λ (α₁ - α₂) / 2`, `α₃ ≠ 0` and `α₁ + α₂ ≠ -2`, which hold for the parameters of the
source.

**The resonance.** Counting the sites from `1`, let `τ` be the values of `τˣ` on the links `(1,2)`,
…, `(4,1)`. The sector `W = (1, 3, -1, 1)` contains the configurations with bosons at `1, 2` and
`τ = (1, 1, -1, -1)`, and at `2, 4` and `τ = (1, 1, -1, 1)`. The sector `W = (3, -1, 1, 1)`, on the
same level of the protection, contains the configurations with bosons at `1, 4` and
`τ = (1, -1, -1, 1)`, and at `1, 3` and `τ = (1, -1, 1, 1)`. The part of `H₀ + λ H₁` that commutes
with the protection acts on both pairs by the same matrix
```
( 0    t  )
( t   -2h ),    t = J - λ (α₁ - α₂) / 2.
```
So the energies agree exactly for all parameters. The second order connects the two sectors by a
hop on the bond `(1, 2)` and a flip of the link `(2, 3)`.

This does not concern a state in the target sector `G_j = 1`, and it says nothing about the
imbalance of the bosons, by which the source measures the localization.

## Main definitions

* `LGT.Z2Stark.domainWall`.

## Main results

* `LGT.Z2Stark.exists_le_leaving_domainWall`.
-/

open Finset ManyBody Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

/-- **The initial state `ψ₀^z` of the source**: the left half of the sites is occupied, and every
link is in the eigenstate `(|+⟩ + |-⟩) / √2` of `τᶻ`. Source: arXiv:2203.01338v3,
`fig:Z2LGT_InitialStates`. -/
def domainWall (L : ℕ) (b : Config L) : ℂ :=
  if b.2 = (fun j : Fin L ↦ decide (2 * (j : ℕ) < L)) then ((√2 : ℝ) : ℂ)⁻¹ ^ L else 0

namespace FourSites

/-- Bosons at `1, 2`. -/
def confA : Config 4 := (![true, true, false, false], ![true, true, false, false])

/-- Bosons at `2, 4`. -/
def confB : Config 4 := (![true, true, false, true], ![false, true, false, true])

/-- Bosons at `1, 2` and the opposite links. -/
def confA' : Config 4 := (![false, false, true, true], ![true, true, false, false])

/-- Bosons at `2, 4` and the opposite links. -/
def confB' : Config 4 := (![false, false, true, false], ![false, true, false, true])

/-- Bosons at `1, 4`. -/
def confC : Config 4 := (![true, false, false, true], ![true, false, false, true])

/-- Bosons at `1, 3`. -/
def confD : Config 4 := (![true, false, true, true], ![true, false, true, false])

/-- The intermediate configuration with bosons at `2, 4`. -/
def mid₁ : Config 4 := (![true, false, false, true], ![false, true, false, true])

/-- The intermediate configuration with bosons at `1, 4`. -/
def mid₂ : Config 4 := (![true, true, false, true], ![true, false, false, true])

/-- The basis vector of a configuration. -/
def basisVec (b : Config 4) : Config 4 → ℂ := Pi.single b 1

variable (p : Couplings)

/-- The part of the Hamiltonian that commutes with the Stark gauge protection. -/
def block : Matrix (Config 4) (Config 4) ℂ := blockPart (ringBonds 4) starkWeight p

/-- The amplitudes of the hops. -/
def hopMinus : ℝ := p.J - p.lam * (p.α₁ - p.α₂) / 2

/-- The amplitudes of the hops with the opposite links. -/
def hopPlus : ℝ := p.J + p.lam * (p.α₁ - p.α₂) / 2

/-- The action on a configuration with one free bond. -/
private theorem block_basisVec {b b' : Config 4} {l : Fin 4} {s k : ℤ}
    (h1 : (ringBonds 4).filter (IsFree · b) = {l}) (h2 : flipLink l (swapSites l b) = b')
    (h3 : ∑ j, sgn (b.1 j) = k) (h4 : sgn (b.1 l) * sgn (!b.2 l) = s) :
    block p *ᵥ basisVec b = ((-p.h * k : ℝ) : ℂ) • basisVec b +
      ((p.J + p.lam * (p.α₁ - p.α₂) / 2 * s : ℝ) : ℂ) • basisVec b' := by
  rw [block, basisVec, blockPart_mulVec_single (by norm_num)
    (isSplitting_starkWeight (by norm_num)), h1, sum_singleton, h2, linkEnergy, hopAmp, ← h3, ← h4,
    basisVec]
  push_cast
  rfl

theorem block_confA : block p *ᵥ basisVec confA = (hopMinus p : ℂ) • basisVec confB := by
  rw [block_basisVec p (b := confA) (b' := confB) (l := 3) (s := -1) (k := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), hopMinus]
  push_cast
  module

theorem block_confB : block p *ᵥ basisVec confB =
    (hopMinus p : ℂ) • basisVec confA + ((-2 * p.h : ℝ) : ℂ) • basisVec confB := by
  rw [block_basisVec p (b := confB) (b' := confA) (l := 3) (s := -1) (k := 2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), hopMinus]
  push_cast
  module

theorem block_confA' : block p *ᵥ basisVec confA' = (hopPlus p : ℂ) • basisVec confB' := by
  rw [block_basisVec p (b := confA') (b' := confB') (l := 3) (s := 1) (k := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), hopPlus]
  push_cast
  module

theorem block_confB' : block p *ᵥ basisVec confB' =
    (hopPlus p : ℂ) • basisVec confA' + ((2 * p.h : ℝ) : ℂ) • basisVec confB' := by
  rw [block_basisVec p (b := confB') (b' := confA') (l := 3) (s := 1) (k := -2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), hopPlus]
  push_cast
  module

theorem block_confC : block p *ᵥ basisVec confC = (hopMinus p : ℂ) • basisVec confD := by
  rw [block_basisVec p (b := confC) (b' := confD) (l := 2) (s := -1) (k := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), hopMinus]
  push_cast
  module

theorem block_confD : block p *ᵥ basisVec confD =
    (hopMinus p : ℂ) • basisVec confC + ((-2 * p.h : ℝ) : ℂ) • basisVec confD := by
  rw [block_basisVec p (b := confD) (b' := confC) (l := 2) (s := -1) (k := 2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), hopMinus]
  push_cast
  module

/-! ### The levels and the second order -/

/-- The level of the Stark gauge protection as an integer. -/
theorem protection_eq (b : Config 4) : protection starkWeight b =
    ((∑ j : Fin 4, ((j : ℕ) + 1 : ℤ) * (pseudoVal j b - 1) : ℤ) : ℝ) := by
  rw [protection]
  push_cast
  rfl

theorem level_conf : protection starkWeight confA = -2 ∧ protection starkWeight confB = -2 ∧
    protection starkWeight confC = -2 ∧ protection starkWeight confD = -2 ∧
    protection starkWeight mid₁ = 0 ∧ protection starkWeight mid₂ = -4 := by
  have h : ∀ (b : Config 4) (k : ℤ), (∑ j : Fin 4, ((j : ℕ) + 1 : ℤ) * (pseudoVal j b - 1)) = k →
      protection starkWeight b = k := fun b k hk ↦ by rw [protection_eq, hk]
  refine ⟨(h _ (-2) ?_).trans ?_, (h _ (-2) ?_).trans ?_, (h _ (-2) ?_).trans ?_,
    (h _ (-2) ?_).trans ?_, (h _ 0 ?_).trans ?_, (h _ (-4) ?_).trans ?_⟩
  all_goals first | decide +kernel | norm_num

/-- The second order on the ring with four sites. -/
def second : Matrix (Config 4) (Config 4) ℂ := secondOrder (ringBonds 4) starkWeight p

theorem second_eq_zero : second p confC confA = 0 ∧ second p confD confA = 0 ∧
    second p confD confB = 0 := by
  obtain ⟨hA, hB, hC, hD, -, -⟩ := level_conf
  refine ⟨secondOrder_apply_eq_zero (by norm_num) (hC.trans hA.symm) ?_,
    secondOrder_apply_eq_zero (by norm_num) (hD.trans hA.symm) ?_,
    secondOrder_apply_eq_zero (by norm_num) (hD.trans hB.symm) ?_⟩ <;> decide +kernel

/-- **The coupling of the two sectors.** -/
theorem second_confC_confB : second p confC confB =
    ((-(p.lam ^ 2 * p.α₃ * ((p.α₁ + p.α₂) / 2 + 1) / 2) : ℝ) : ℂ) := by
  obtain ⟨hA, hB, hC, hD, h1, h2⟩ := level_conf
  rw [second, secondOrder_apply_pair (k₁ := mid₁) (k₂ := mid₂) (by norm_num) (hC.trans hB.symm)
    (by decide +kernel) (by rw [h1, hB]; norm_num) (by rw [h2, hB]; norm_num) (by decide +kernel),
    h1, h2, hB]
  have a1 := amp_swapSites (B := ringBonds 4) (p := p) (l := 0) (b := confC) (by norm_num)
    (mem_univ _) (by decide)
  have a2 := amp_flipLink (B := ringBonds 4) (p := p) (l := 1) (by norm_num) (mem_univ _) mid₁
  have a3 := amp_flipLink (B := ringBonds 4) (p := p) (l := 1) (by norm_num) (mem_univ _) confC
  have a4 := amp_swapSites (B := ringBonds 4) (p := p) (l := 0) (b := mid₂) (by norm_num)
    (mem_univ _) (by decide)
  rw [show swapSites 0 confC = mid₁ by decide +kernel] at a1
  rw [show flipLink 1 mid₁ = confB by decide +kernel] at a2
  rw [show flipLink 1 confC = mid₂ by decide +kernel] at a3
  rw [show swapSites 0 mid₂ = confB by decide +kernel] at a4
  rw [a1, a2, a3, a4]
  congr 1
  simp [confC, mid₁, mid₂, sgn, occ]
  ring

theorem star_basisVec_dotProduct (M : Matrix (Config 4) (Config 4) ℂ) (x y : Config 4) :
    star (basisVec x) ⬝ᵥ M *ᵥ basisVec y = M x y := by
  have h : star (basisVec x) = basisVec x := by
    funext b
    simp [basisVec, Pi.single_apply, apply_ite]
  rw [h, basisVec, basisVec]
  simp

/-- The part of the initial state in the sector `W = (1, 3, -1, 1)`. -/
theorem sectorPart_domainWall : sectorPart (fun j ↦ pseudoVal j confA) (domainWall 4) =
    (1 / 4 : ℂ) • (basisVec confA + basisVec confA') := by
  have h1 : ∀ b : Config 4, ((fun j ↦ pseudoVal j b) = fun j ↦ pseudoVal j confA) ∧
      (b.2 = fun j : Fin 4 ↦ decide (2 * (j : ℕ) < 4)) ↔ b = confA ∨ b = confA' := by decide +kernel
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ ^ 4 = 1 / 4 := by
    have h3 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [inv_pow, show ((√2 : ℝ) : ℂ) ^ 4 = (((√2 : ℝ) : ℂ) ^ 2) ^ 2 by ring, h3]
    norm_num
  funext b
  have h4 : sectorPart (fun j ↦ pseudoVal j confA) (domainWall 4) b =
      if b = confA ∨ b = confA' then 1 / 4 else 0 := by
    rw [sectorPart, domainWall, h2, ← ite_and]
    exact if_congr (h1 b) rfl rfl
  have h5 : confA ≠ confA' := by decide +kernel
  rw [h4, Pi.smul_apply, Pi.add_apply, basisVec, basisVec, Pi.single_apply, Pi.single_apply]
  by_cases e1 : b = confA
  · simp [e1, h5]
  · simp [e1]

end FourSites

open FourSites

/-- **The local symmetry `W_j` is not conserved at times of the order `V`, for the initial state of
the source on the ring with four sites.** Let `λ ≠ 0`, `h ≠ 0`, `J ≠ λ (α₁ - α₂) / 2`, `α₃ ≠ 0` and
`α₁ + α₂ ≠ -2`. For the faulty theory `H₀ + λ H₁ + V Σ_j j (W_j - 1)` and the domain wall there are
constants `s, a > 0` such that for all large `V` the leaving probability is at least `a` at all
times between `s V / 2` and `s V`, and its mean over `[0, s V]` is at least `a / 2`. -/
theorem exists_le_leaving_domainWall (p : Couplings) (hlam : p.lam ≠ 0) (hh : p.h ≠ 0)
    (hJ : p.J ≠ p.lam * (p.α₁ - p.α₂) / 2) (h3 : p.α₃ ≠ 0) (h12 : p.α₁ + p.α₂ ≠ -2) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      (∀ t ∈ Set.Icc (s * V / 2) (s * V),
        a ≤ leaving (faulty (ringBonds 4) starkWeight p V) (domainWall 4) t) ∧
      a / 2 ≤ meanLeaving (faulty (ringBonds 4) starkWeight p V) (domainWall 4) (s * V) := by
  set t := hopMinus p with ht
  have ht0 : t ≠ 0 := sub_ne_zero.mpr hJ
  -- an eigenvalue of the first pair that is not one of the pair with the opposite links
  obtain ⟨e, he, hD⟩ : ∃ e : ℝ, e ^ 2 + 2 * p.h * e = t ^ 2 ∧
      e ^ 2 - 2 * p.h * e - hopPlus p ^ 2 ≠ 0 := by
    have hr : 0 < p.h ^ 2 + t ^ 2 := by positivity
    have hr2 := Real.sq_sqrt hr.le
    have hr0 := Real.sqrt_pos.mpr hr
    set r := √(p.h ^ 2 + t ^ 2)
    by_cases h1 : (-p.h + r) ^ 2 - 2 * p.h * (-p.h + r) - hopPlus p ^ 2 = 0
    · refine ⟨-p.h - r, by linear_combination hr2, fun h2 ↦ ?_⟩
      have h4 : p.h * r = 0 := by linear_combination (h2 - h1) / 8
      exact (mul_ne_zero hh hr0.ne') h4
    · exact ⟨-p.h + r, by linear_combination hr2, h1⟩
  have he0 : e ≠ 0 := fun h ↦ by
    rw [h] at he
    exact ht0 (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have hS : t ^ 2 + e ^ 2 ≠ 0 := by positivity
  set D := e ^ 2 - 2 * p.h * e - hopPlus p ^ 2
  obtain ⟨hA, hB, hC, hD', -, -⟩ := level_conf
  set S := t ^ 2 + e ^ 2 with hSdef
  set γ : ℝ := t / (4 * S) with hγdef
  have hγ : γ ≠ 0 := div_ne_zero ht0 (mul_ne_zero four_ne_zero hS)
  have hec : (e : ℂ) ^ 2 + 2 * p.h * e = t ^ 2 := by exact_mod_cast he
  refine exists_le_leaving (b₀ := confA) (e := e) (ν := -2)
    (u := (γ * t : ℂ) • basisVec confA + (γ * e : ℂ) • basisVec confB)
    (φ := (t : ℂ) • basisVec confC + (e : ℂ) • basisVec confD)
    (y := ((e ^ 2 / (4 * t * S) : ℝ) : ℂ) • basisVec confB +
      (((2 * p.h - e) / (4 * D) : ℝ) : ℂ) • basisVec confA' -
        ((hopPlus p / (4 * D) : ℝ) : ℂ) • basisVec confB')
    ?_ ?_ ?_ ?_ ?_ ?_
  · have k1 : γ * t + e ^ 2 / (4 * t * S) * t = 1 / 4 := by
      rw [hγdef]
      field_simp
      rw [hSdef]
    have k2 : γ * e = e ^ 2 / (4 * t * S) * (2 * p.h + e) := by
      rw [hγdef]
      field_simp
      linear_combination -he
    have k3 : -((2 * p.h - e) / (4 * D) * e) - hopPlus p / (4 * D) * hopPlus p = 1 / 4 := by
      field_simp
      simp only [D]
      ring
    have k4 : (2 * p.h - e) / (4 * D) * hopPlus p = hopPlus p / (4 * D) * (2 * p.h - e) := by
      ring
    generalize e ^ 2 / (4 * t * S) = y₁ at k1 k2 ⊢
    generalize (2 * p.h - e) / (4 * D) = y₂ at k3 k4 ⊢
    generalize hopPlus p / (4 * D) = y₃ at k3 k4 ⊢
    replace k1 := congrArg Complex.ofReal k1
    replace k2 := congrArg Complex.ofReal k2
    replace k3 := congrArg Complex.ofReal k3
    replace k4 := congrArg Complex.ofReal k4
    push_cast at k1 k2 k3 k4
    rw [sectorPart_domainWall, ← block, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul,
      mulVec_smul, block_confB, block_confA', block_confB', ← ht]
    push_cast
    linear_combination (norm := module) (-k1) • basisVec confA - k2 • basisVec confB -
      k3 • basisVec confA' - k4 • basisVec confB'
  · rw [← block, mulVec_add, mulVec_smul, mulVec_smul, block_confA, block_confB, ← ht]
    push_cast
    linear_combination (norm := module) (-γ * hec) • basisVec confB
  · rw [← block, mulVec_add, mulVec_smul, mulVec_smul, block_confC, block_confD, ← ht]
    push_cast
    linear_combination (norm := module) (-hec) • basisVec confD
  · intro b hb
    have h1 : b = confA ∨ b = confB := by
      by_contra h0
      rw [not_or] at h0
      exact hb (by simp [basisVec, h0.1, h0.2])
    rcases h1 with rfl | rfl
    · exact ⟨hA, fun j ↦ rfl⟩
    · exact ⟨hB, by decide +kernel⟩
  · intro b hb
    have h1 : b = confC ∨ b = confD := by
      by_contra h0
      rw [not_or] at h0
      exact hb (by simp [basisVec, h0.1, h0.2])
    rcases h1 with rfl | rfl
    · exact ⟨hC, by decide +kernel⟩
    · exact ⟨hD', by decide +kernel⟩
  · have hr : ∀ x : ℝ, star (x : ℂ) = x := Complex.conj_ofReal
    obtain ⟨z1, z2, z3⟩ := second_eq_zero p
    rw [← second, star_add, star_smul, star_smul, hr, hr, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      star_basisVec_dotProduct, z1, z2, z3, second_confC_confB, mul_zero, zero_add, add_zero]
    have h4 : (p.α₁ + p.α₂) / 2 + 1 ≠ 0 := fun h ↦ h12 (by linarith)
    norm_cast
    have : p.lam ^ 2 * p.α₃ * ((p.α₁ + p.α₂) / 2 + 1) / 2 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero hγ he0) (mul_ne_zero ht0 (neg_ne_zero.mpr this))

end Z2Stark

end LGT

end
