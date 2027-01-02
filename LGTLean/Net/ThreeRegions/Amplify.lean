/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Defect

/-!
# Exponentially small overlap with a product configuration

Let `D i`, `i ∈ I`, be a finite family of regions in a finite system, `z` a vector with `‖z‖ ≤ 1`
and `a` a configuration. Suppose that for every `i` there are two unitaries and a projection
satisfying the identities `Q z = z`, `U₂ z = U₁ z`, `Q U₁ z = 0`, such that

* `Q` is within `2ε` of an operator on `D i`, and `U₁`, `U₂` are within `2ε` of operators on two
  regions whose intersection misses `D i`;
* `U₁`, `U₂`, `Q` and `Q U₁` nearly commute with the projections for the other regions, in the
  sense of `ManyBody.ThreeRegions.Remote`.

This hypothesis is called `Packing D a z ε`. For `ε ≥ 0` it implies

    |z(a)|² ≤ (2/3 + 12ε) ^ |I|.

The proof is by strong induction on a subfamily `R`: if `Π_R` is the projection onto the
configurations agreeing with `a` on all regions of `R`, then `‖Π_R z‖ ≤ ρ ^ |R|` for every
`ρ ≥ 1/2` with `2/3 + 12ε ≤ ρ²`. The bound is nontrivial for `ε < 1/36`.

## Main definitions

* `ManyBody.ThreeRegions.Packing`: the hypothesis on the family.

## Main results

* `ManyBody.ThreeRegions.Packing.amplify`: the bound on `‖Π_R z‖`.
* `ManyBody.ThreeRegions.Packing.bound`: the bound on the coordinate `z(a)`.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {I : Type*} {D : I → Finset V} {i : I} {R H : Finset I} {ρ : ℝ}

/-- For every index `i` there are two unitaries and a projection `p` with the three identities of
`Paths.Valid` at `z`, compatible with the region `D i` up to error `2ε`, whose four operators in
`Paths.Controls` satisfy `Remote D a i ε`. -/
def Packing (D : I → Finset V) (a : 𝓧) (z : ℋ) (ε : ℝ) : Prop :=
  ∀ i, ∃ p : Paths 𝓧, p.Valid z ∧ Compatible X p (D i) (2 * ε) ∧
    p.Controls (Remote D a i ε)

/-- If `Packing D a z ε`, `‖z‖ ≤ 1`, `0 ≤ ε`, `1/2 ≤ ρ` and `2/3 + 12ε ≤ ρ²`, then
`‖Π_R z‖ ≤ ρ ^ |R|` for every finite set `R` of indices, where `Π_R` projects onto the
configurations agreeing with `a` on `⋃ i ∈ R, D i`. -/
theorem Packing.amplify (h : Packing D a z ε) (hz : ‖z‖ ≤ 1)
    (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ) (hb : 2 / 3 + 12 * ε ≤ ρ ^ 2) (R : Finset I) :
    ‖toEuclideanLin (pin a (R.biUnion D)) z‖ ≤ ρ ^ R.card := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have he : toEuclideanLin (1 : Matrix 𝓧 𝓧 ℂ) z = z :=
        WithLp.ofLp_injective 2 (one_mulVec _)
      rwa [biUnion_empty, pin_empty, he, card_empty, pow_zero]
    obtain ⟨p, hv, hc, hr⟩ := h i
    have hp : Passed D a z ρ (R.erase i) :=
      fun _ hH ↦ ih _ (Finset.ssubset_of_subset_of_ssubset hH (erase_ssubset hi))
    have hh := additional p hv hc hr hε hρ hb (notMem_erase _ _) hp
    rwa [← toEuclideanLin_mul_apply, ← tested_insert, insert_erase hi,
      card_erase_add_one hi] at hh

/-- If `Packing D a z ε` with a finite index set `I`, `‖z‖ ≤ 1` and `0 ≤ ε`, then
`|z(a)|² ≤ (2/3 + 12ε) ^ |I|`. -/
theorem Packing.bound [Fintype I] (h : Packing D a z ε) (hz : ‖z‖ ≤ 1)
    (hε : 0 ≤ ε) :
    ‖z a‖ ^ 2 ≤ (2 / 3 + 12 * ε) ^ Fintype.card I := by
  let b := 2 / 3 + 12 * ε
  have hb : 0 ≤ b := by unfold b; positivity
  have hs : 1 / 2 ≤ Real.sqrt b := by
    apply Real.le_sqrt (by norm_num) hb |>.mpr
    unfold b
    linarith
  have ha := (coordinate a _ z).trans
    (h.amplify hz hε hs (Real.sq_sqrt hb).symm.le univ)
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq ?_
  rw [card_univ, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb]

end ManyBody.ThreeRegions

end
