/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.GroupElementMatter
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The mass term of a gauged Gaussian state is an average over the gauge field

Zohar and Cirac write a gauge-invariant state as `Ψ = Σ_G |G⟩ ⊗ ψ(G)`, with a Gaussian state `ψ(G)`
of the fermions for every configuration `G` of the gauge field, and evaluate observables by sampling
`G` with the weight `p(G) = ‖ψ(G)‖² / Σ ‖ψ‖²`.

**Corrected (false-source, mass term):** the source states that the expectation value of the mass
terms "does not even require Monte-Carlo integration, as it does not involve the gauge field". The
mass operator does not involve the gauge field, but the states `ψ(G)` do, and
`⟨n⟩_Ψ = Σ_G p(G) ⟨n⟩_{ψ(G)}` is an average like any other
(`LGT.Configuration.expectation_onMatter`). This file gives a state of the construction of the
source for which `⟨n⟩_{ψ(G)}` depends on `G` and `⟨n⟩_Ψ` differs from `⟨n⟩_{ψ(G)}` for every `G`.
See `docs/paper-gaps/zc17_mass_term_average.tex`.

The state is that of the source for the group `ℤ₂`, on a ring of two vertices, with one fermion
`ψ†` at each vertex and one virtual fermion at each end of each link, `r†` on the outgoing and `l†`
on the incoming link, all in the sign representation. The fiducial operators are
`A = exp(t ψ†r† + t ψ†l† + u r†l†)`, the bond operators `ω = V Ω V†` with `V = exp(r†(x) l†(x+1))`,
and the configuration `g` multiplies `r†(x)` by `g(x)`. The result is
`ψ(g) = V₀ V₁ ((1 - u² g₀ g₁) + t² (g₁ - g₀) ψ†₀ ψ†₁) |Ω⟩`: pairs of fermions appear only for the
holonomy `g₀ g₁ = -1`.

Source: arXiv:1710.11013 (`MC.tex`), line 607 (the mass terms), lines 107–179 (the construction,
`transver`, `translink`, `psiG`), lines 194–205 (the weight).

## Main definitions

* `LGT.MassTermAverage.matterState` — the state `ψ(g)`, `psiG` of the source.
* `LGT.MassTermAverage.number` — the mass operator `Σ_x ψ†(x) ψ(x)`.
* `LGT.MassTermAverage.state` — the state `Σ_g |g⟩ ⊗ ψ(g)`.

## Main results

* `LGT.MassTermAverage.commute_fiducial`, `LGT.MassTermAverage.commute_bond` — the symmetry
  conditions `transver` and `translink`.
* `LGT.MassTermAverage.matterState_eq` — the closed form of `ψ(g)`.
* `LGT.MassTermAverage.gauge_state` — the state is gauge invariant.
* `LGT.MassTermAverage.expectation_number` — `⟨n⟩_{ψ(g)}` is `0` for the holonomy `1` and `8/5` for
  the holonomy `-1`, at `t = 1`, `u = 0`.
* `LGT.MassTermAverage.expectation_number_state` — `⟨n⟩_Ψ = 4/3`.
* `LGT.MassTermAverage.expectation_number_ne` — **no configuration gives the expectation value of
  the mass term.**
-/

open ManyBody

noncomputable section

namespace LGT

namespace MassTermAverage

open FermionFock

/-- The physical fermion `ψ†` at the vertex `x`. -/
def site (x : Fin 2) : Fin 6 := ![0, 3] x

/-- The virtual fermion `r†` at the vertex `x`, on the link leaving `x`. -/
def out (x : Fin 2) : Fin 6 := ![1, 4] x

/-- The virtual fermion `l†` at the vertex `x`, on the link entering `x`. -/
def into (x : Fin 2) : Fin 6 := ![2, 5] x

/-- The ring of two vertices; the link `x` leads from the vertex `x` to the vertex `x + 1`. -/
def ring : Lattice (Fin 2) (Fin 2) where
  src x := x
  dst x := x + 1

/-- The operators on the physical and virtual fermions. -/
abbrev Op := Module.End ℂ (Fock (Fin 6))

/-- The number `±1` of an element of `ℤ₂`. -/
abbrev sgn (s : ℤˣ) : ℂ := ((s : ℤ) : ℂ)

theorem sgn_one : sgn 1 = 1 := by simp [sgn]

theorem sgn_neg_one : sgn (-1) = -1 := by simp [sgn]

theorem sgn_mul (s s' : ℤˣ) : sgn (s * s') = sgn s * sgn s' := by simp [sgn]

theorem sgn_mul_self (s : ℤˣ) : sgn s * sgn s = 1 := by
  rw [← sgn_mul, Int.units_mul_self, sgn_one]

theorem sgn_inv (s : ℤˣ) : sgn s⁻¹ = sgn s := by rw [Int.units_inv_eq_self]

/-- The fiducial operator `A(x) = exp(t ψ†r† + t ψ†l† + u r†l†)`. Source:
arXiv:1710.11013, line 122. -/
def fiducial (t u : ℂ) (x : Fin 2) : Op :=
  IsNilpotent.exp (t • (cdag (site x) * cdag (out x)) + t • (cdag (site x) * cdag (into x)) +
    u • (cdag (out x) * cdag (into x)))

/-- The operator `V(x) = exp(r†(x) l†(x+1))` of a link. Source: arXiv:1710.11013, line 132. -/
def pair (x : Fin 2) : Op :=
  IsNilpotent.exp (cdag (out x) * cdag (into (x + 1)))

/-- The operator `V†(x) = exp(l(x+1) r(x))`. -/
def pairAdj (x : Fin 2) : Op :=
  IsNilpotent.exp (c (into (x + 1)) * c (out x))

/-- The projection `Ω(x) = r r† l l†` onto the empty state of a link. -/
def empty (x : Fin 2) : Op :=
  c (out x) * cdag (out x) * (c (into (x + 1)) * cdag (into (x + 1)))

/-- The bond operator `ω(x) = V(x) Ω(x) V†(x)`. Source: arXiv:1710.11013, lines 132–134. -/
def bond (x : Fin 2) : Op :=
  pair x * empty x * pairAdj x

/-- The gauging operator of a link: `r†(x) ↦ g r†(x)`. Source: arXiv:1710.11013, lines 162–165. -/
def link (g : Fin 2 → ℤˣ) (x : Fin 2) : Op :=
  secondQ (Matrix.diagonal fun a ↦ if a = out x then sgn (g x) else 1)

/-- **The matter state `ψ(g) = ω₀ ω₁ 𝒰₀ 𝒰₁ A₀ A₁ |Ω⟩`** of the configuration `g`. Source:
arXiv:1710.11013, `psiG`. -/
def matterState (t u : ℂ) (g : Fin 2 → ℤˣ) : Fock (Fin 6) :=
  (bond 0 * bond 1 * (link g 0 * link g 1) * (fiducial t u 0 * fiducial t u 1)) 1

/-- The mass operator `n = Σ_x ψ†(x) ψ(x)`. -/
def number : Op :=
  FermionFock.number (site 0) + FermionFock.number (site 1)

/-- The state `Σ_g |g⟩ ⊗ ψ(g)`. Source: arXiv:1710.11013, `psibig`. -/
def state (t u : ℂ) : (Fin 2 → ℤˣ) →₀ Fock (Fin 6) :=
  Finsupp.equivFunOnFinite.symm (matterState t u)

/-! ### The operators -/

theorem exp_eq_one_add {A : Type*} [Ring A] [Module ℚ A] {a : A} (h : a * a = 0) :
    IsNilpotent.exp a = 1 + a := by
  rw [IsNilpotent.exp_eq_sum (k := 2) (by rw [pow_two, h])]
  simp [Finset.sum_range_succ]

theorem fiducial_eq (t u : ℂ) (x : Fin 2) :
    fiducial t u x = 1 + (t • (cdag (site x) * cdag (out x)) +
      t • (cdag (site x) * cdag (into x)) + u • (cdag (out x) * cdag (into x))) := by
  refine exp_eq_one_add (LinearMap.ext fun y ↦ ?_)
  fin_cases x <;>
    simp [site, out, into, cdag_cdag_of_lt, cdag_cdag_self_apply]

theorem pair_eq (x : Fin 2) : pair x = 1 + cdag (out x) * cdag (into (x + 1)) := by
  refine exp_eq_one_add (LinearMap.ext fun y ↦ ?_)
  fin_cases x <;>
    simp [out, into, cdag_cdag_of_lt, cdag_cdag_self_apply]

theorem pairAdj_eq (x : Fin 2) : pairAdj x = 1 + c (into (x + 1)) * c (out x) := by
  refine exp_eq_one_add (LinearMap.ext fun y ↦ ?_)
  fin_cases x <;>
    simp [out, into, c_c_of_lt, c_c_self_apply]

/-- The virtual gauge transformation by `-1` at the vertex `x`. -/
def vertexSign (x : Fin 2) : Op :=
  secondQ (Matrix.diagonal fun a ↦ if a = site x ∨ a = out x ∨ a = into x then -1 else 1)

/-- The transformation by `-1` of both ends of the link `x`. -/
def bondSign (x : Fin 2) : Op :=
  secondQ (Matrix.diagonal fun a ↦ if a = out x ∨ a = into (x + 1) then -1 else 1)

/-- **The fiducial operator is a singlet.** Source: arXiv:1710.11013, `transver`. -/
theorem commute_fiducial (t u : ℂ) (x : Fin 2) : Commute (vertexSign x) (fiducial t u x) := by
  refine LinearMap.ext fun y ↦ ?_
  rw [fiducial_eq]
  simp [vertexSign, secondQ_diagonal_cdag]

/-- **The bond operator is a singlet.** Source: arXiv:1710.11013, `translink`. -/
theorem commute_bond (x : Fin 2) : Commute (bondSign x) (bond x) := by
  have hc (a : Fin 6) (ha : a = out x ∨ a = into (x + 1)) (y : Fock (Fin 6)) :
      bondSign x (c a y) = -c a (bondSign x y) := by
    have h := secondQ_diagonal_c (fun a ↦ if a = out x ∨ a = into (x + 1) then -1 else 1) a y
    rw [ite_eq_left ha, neg_one_smul] at h
    rw [bondSign, ← h, neg_neg]
  have hd (a : Fin 6) (ha : a = out x ∨ a = into (x + 1)) (y : Fock (Fin 6)) :
      bondSign x (cdag a y) = -cdag a (bondSign x y) := by
    rw [bondSign, secondQ_diagonal_cdag, ite_eq_left ha, neg_one_smul]
  refine LinearMap.ext fun y ↦ ?_
  rw [bond, pair_eq, pairAdj_eq, empty]
  simp [hc, hd]

/-! ### The state -/

/-- The state `V₀ V₁ (α + β ψ†₀ ψ†₁) |Ω⟩`: `α` without physical fermions, `β` with a fermion at both
vertices, and the links in the states `V |Ω⟩`. -/
def filled (α β : ℂ) : Fock (Fin 6) :=
  pair 0 (pair 1 (α • 1 + β • cdag 0 (cdag 3 1)))

/-- **The matter state in closed form**: `ψ(g) = V₀ V₁ ((1 - u² g₀ g₁) + t² (g₁ - g₀) ψ†₀ ψ†₁) |Ω⟩`.
-/
theorem matterState_eq (t u : ℂ) (g : Fin 2 → ℤˣ) :
    matterState t u g =
      filled (1 - u ^ 2 * sgn (g 0) * sgn (g 1)) (t ^ 2 * (sgn (g 1) - sgn (g 0))) := by
  simp only [matterState, filled, bond, pair_eq, pairAdj_eq, fiducial_eq, empty, link,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
    map_smul, secondQ_diagonal_cdag, secondQ_apply_one]
  simp [site, out, into, cdag_cdag_of_lt, cdag_cdag_self_apply, c_cdag_apply, smul_add, smul_smul]
  module

/-- The gauge transformation `k` of the physical fermions. -/
def matterAct (k : Fin 2 → ℤˣ) : Op :=
  secondQ (Matrix.diagonal fun a ↦ if a = site 0 then sgn (k 0) else
    if a = site 1 then sgn (k 1) else 1)

/-- `ψ(k · g) = θ_k ψ(g)`. Source: arXiv:1710.11013, lines 390–398. -/
theorem matterState_gaugeAct (t u : ℂ) (k g : Fin 2 → ℤˣ) :
    matterState t u (GroupElement.gaugeAct (Λ := ring) k g) =
      matterAct k (matterState t u g) := by
  have h0 : sgn (GroupElement.gaugeAct (Λ := ring) k g 0) = sgn (k 0) * sgn (g 0) * sgn (k 1) := by
    simp only [GroupElement.gaugeAct, ring, sgn_mul, sgn_inv, zero_add]
  have h1 : sgn (GroupElement.gaugeAct (Λ := ring) k g 1) = sgn (k 1) * sgn (g 1) * sgn (k 0) := by
    simp only [GroupElement.gaugeAct, ring, sgn_mul, sgn_inv,
      show (1 + 1 : Fin 2) = 0 from rfl]
  have e : 1 - u ^ 2 * sgn (GroupElement.gaugeAct (Λ := ring) k g 0) *
      sgn (GroupElement.gaugeAct (Λ := ring) k g 1) = 1 - u ^ 2 * sgn (g 0) * sgn (g 1) := by
    rw [h0, h1]
    linear_combination (-(u ^ 2 * sgn (g 0) * sgn (g 1)) * sgn (k 1) * sgn (k 1)) * sgn_mul_self
      (k 0) -
      (u ^ 2 * sgn (g 0) * sgn (g 1)) * sgn_mul_self (k 1)
  have e' : t ^ 2 * (sgn (GroupElement.gaugeAct (Λ := ring) k g 1) -
      sgn (GroupElement.gaugeAct (Λ := ring) k g 0)) =
      sgn (k 0) * (sgn (k 1) * (t ^ 2 * (sgn (g 1) - sgn (g 0)))) := by
    rw [h0, h1]
    ring
  rw [matterState_eq, matterState_eq, e, e']
  simp [filled, pair_eq, matterAct, secondQ_diagonal_cdag, site, out, into, smul_smul, mul_assoc,
    mul_left_comm, mul_comm]

/-- **The state `Σ_g |g⟩ ⊗ ψ(g)` is gauge invariant.** -/
theorem gauge_state (t u : ℂ) (k : Fin 2 → ℤˣ) :
    Configuration.gauge (GroupElement.configurationPerm ring k) (matterAct k) (state t u) =
      state t u :=
  (Configuration.gauge_eq_self_iff _ _ _).mpr fun g ↦ matterState_gaugeAct t u k g

/-! ### The mass term -/

theorem number_filled (α β : ℂ) : number (filled α β) = filled 0 (2 * β) := by
  simp [number, FermionFock.number, filled, pair_eq, site, out, into, cdag_cdag_of_lt,
    c_cdag_apply, smul_add]
  module

theorem inner_filled (α β α' β' : ℂ) :
    basisInner (basis (Fin 6)) (filled α β) (filled α' β') =
      4 * (star α * α' + star β * β') := by
  simp [filled, pair_eq, out, into, inner_cdag, c_cdag_apply]
  ring

/-- **The mass term in the state `ψ(g)` depends on the holonomy**: it is `0` for `g₀ g₁ = 1` and
`8/5` for `g₀ g₁ = -1`. -/
theorem expectation_number (g : Fin 2 → ℤˣ) :
    Configuration.expectation (basis (Fin 6)) number (matterState 1 0 g) =
      if g 0 = g 1 then 0 else 8 / 5 := by
  rw [Configuration.expectation, matterState_eq, number_filled, inner_filled, inner_filled]
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
    rw [h0, h1] <;> norm_num [sgn_one, sgn_neg_one]

/-- **The mass term in the state `Σ_g |g⟩ ⊗ ψ(g)` is `4/3`.** -/
theorem expectation_number_state :
    Configuration.expectation (Finsupp.basis fun _ : Fin 2 → ℤˣ ↦ basis (Fin 6))
      (Configuration.onMatter _ number) (state 1 0) = 4 / 3 := by
  rw [Configuration.expectation, Configuration.inner_onMatter, Configuration.inner_eq_sum]
  change (∑ g, basisInner (basis (Fin 6)) (matterState 1 0 g) (number (matterState 1 0 g))) /
    (∑ g, basisInner (basis (Fin 6)) (matterState 1 0 g) (matterState 1 0 g)) = 4 / 3
  simp only [matterState_eq, number_filled, inner_filled]
  rw [← (finTwoArrowEquiv ℤˣ).symm.sum_comp, ← (finTwoArrowEquiv ℤˣ).symm.sum_comp]
  simp only [Fintype.sum_prod_type, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    finTwoArrowEquiv_symm_apply]
  norm_num [sgn_one, sgn_neg_one]

/-- **The mass term needs the average over the gauge field**: its expectation value in
`Σ_g |g⟩ ⊗ ψ(g)` differs from that in `ψ(g)`, for every configuration `g`. Source, refuted:
arXiv:1710.11013, line 607. -/
theorem expectation_number_ne (g : Fin 2 → ℤˣ) :
    Configuration.expectation (Finsupp.basis fun _ : Fin 2 → ℤˣ ↦ basis (Fin 6))
        (Configuration.onMatter _ number) (state 1 0) ≠
      Configuration.expectation (basis (Fin 6)) number (matterState 1 0 g) := by
  rw [expectation_number_state, expectation_number]
  split_ifs <;> norm_num

end MassTermAverage

end LGT

end
