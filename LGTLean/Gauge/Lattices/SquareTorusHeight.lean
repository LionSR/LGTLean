/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import LGTLean.Gauge.Lattices.SquareTorusWindings
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Divergence-free fluxes on the torus are height functions and two windings

On the square lattice `LGT.squareTorus L`, let a flux take values in any additive commutative group
`X`. A height function `n` on the plaquettes, a plaquette being named by its lower left corner, has
the lattice curl `n(v) - n(v - e₂)` on the horizontal link at `v` and `n(v - e₁) - n(v)` on the
vertical one: it is the sum over the plaquettes of `n(p)` times the flow around `p`. The flux
`a` around a row and `b` around a column, `LGT.SquareTorus.loopFlux d a b`, is that of the two loops
that do not contract.

A flux is divergence free exactly when it is the curl of a height function plus the flux of the two
loops, and then the windings `a` and `b` are determined and the heights are determined up to a
common constant (`LGT.SquareTorus.isDivergenceFree_iff`, `LGT.SquareTorus.heightEquiv`). Hence the
solutions of the Gauss law `div l = div T` with the windings of `T` are the fluxes `T + curl n`,
with `n` unique up to a constant (`LGT.SquareTorus.sectorEquiv`).

The fluxes over `ℤ` are those of compact QED, those over `ℤ_N` those of the `ℤ_N` theory.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 149–162 (the plaquette
variables and the two loops around the torus) and the appendix `appformulation`, lines 613–614 and
680–687 (the decomposition of the electric field, with integer eigenvalues of the plaquette
variables). The source asserts the decomposition; the integrality, the uniqueness and general `X`
are not discussed there.

## Main definitions

* `LGT.SquareTorus.curl`, `LGT.SquareTorus.rot` — the curl of a height function, and the flux
  around a plaquette.
* `LGT.SquareTorus.loopFlux`, `LGT.SquareTorus.windings` — the flux of the two loops, and the two
  windings of a flux.
* `LGT.SquareTorus.Heights` — the height functions up to a constant.
* `LGT.SquareTorus.heightEquiv`, `LGT.SquareTorus.sectorEquiv` — the parametrizations.

## Main results

* `LGT.SquareTorus.curl_apply_eq_sum_flow` — the curl is the plaquette flow.
* `LGT.SquareTorus.loopFlux_eq_flow` — the loop flux as the flow of the two loops.
* `LGT.SquareTorus.isDivergenceFree_iff` — **the decomposition**.
* `LGT.SquareTorus.curl_add_loopFlux_inj` — **its uniqueness**.
-/

open Finset

noncomputable section

namespace LGT

namespace SquareTorus

variable {L : ℕ} {X : Type*} [AddCommGroup X]

/-! ### The curl of a height function -/

/-- **The curl of a height function** `n` on the plaquettes: `∇⁻₂ n` on the horizontal links and
`-∇⁻₁ n` on the vertical ones, with the plaquette named by its lower left corner. Source:
arXiv:2006.10038v2, lines 641–645. -/
def curl : (ZMod L × ZMod L → X) →+ ((ZMod L × ZMod L) × Bool → X) where
  toFun n e := match e with
    | (v, false) => n v - n (v.1, v.2 - 1)
    | (v, true) => n (v.1 - 1, v.2) - n v
  map_zero' := by
    funext ⟨v, b⟩
    cases b <;> simp
  map_add' n n' := by
    funext ⟨v, b⟩
    cases b <;> simp only [Pi.add_apply] <;> abel

@[simp]
theorem curl_horizontal (n : ZMod L × ZMod L → X) (v : ZMod L × ZMod L) :
    curl n (v, false) = n v - n (v.1, v.2 - 1) :=
  rfl

@[simp]
theorem curl_vertical (n : ZMod L × ZMod L → X) (v : ZMod L × ZMod L) :
    curl n (v, true) = n (v.1 - 1, v.2) - n v :=
  rfl

/-- **The flux around a plaquette**, `∇⁺₁ F₂ - ∇⁺₂ F₁`. Source: arXiv:2006.10038v2, lines
646–651. -/
def rot (F : (ZMod L × ZMod L) × Bool → X) (v : ZMod L × ZMod L) : X :=
  F ((v.1 + 1, v.2), true) - F (v, true) - (F ((v.1, v.2 + 1), false) - F (v, false))

/-- The flow around the plaquette `v`. -/
theorem flow_squarePlaquette (v : ZMod L × ZMod L) :
    (squarePlaquette v).flow = Pi.single (v, false) 1 + Pi.single ((v.1 + 1, v.2), true) 1 -
      Pi.single ((v.1, v.2 + 1), false) 1 - Pi.single (v, true) 1 := by
  simp only [squarePlaquette, Lattice.Path.flow]
  abel

/-- The flow of a plaquette is the curl of the height function with value one on it. -/
theorem flow_smul_eq_curl_single (v : ZMod L × ZMod L) (a : X) :
    (fun e ↦ (squarePlaquette v).flow e • a) = curl (Pi.single v a) := by
  funext ⟨w, b⟩
  rw [flow_squarePlaquette]
  cases b <;> obtain ⟨x, y⟩ := v <;> obtain ⟨x', y'⟩ := w <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Prod.mk.injEq, curl_horizontal,
      curl_vertical, sub_eq_iff_eq_add, and_true, and_false, reduceCtorEq, ite_false, sub_zero,
      add_zero, zero_add, sub_smul, ite_smul, one_smul, zero_smul]

variable [NeZero L]

/-- **The curl of a height function is its plaquette flow** `Σ_p n(p) flow(p)`. -/
theorem curl_apply_eq_sum_flow (n : ZMod L × ZMod L → X) (e : (ZMod L × ZMod L) × Bool) :
    curl n e = ∑ p, (squarePlaquette p).flow e • n p := by
  conv_lhs => rw [← Finset.univ_sum_single n]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ (congrFun (flow_smul_eq_curl_single p (n p)) e).symm

/-! ### The divergence -/

/-- The divergence of a flux on the torus. Source: arXiv:2006.10038v2, lines 143–146. -/
theorem divergence_apply (l : (ZMod L × ZMod L) × Bool → X) (v : ZMod L × ZMod L) :
    (squareTorus L).divergence l v =
      (l (v, false) - l ((v.1 - 1, v.2), false)) + (l (v, true) - l ((v.1, v.2 - 1), true)) := by
  have h1 : ∀ w : ZMod L × ZMod L, (w.1 + 1, w.2) = v ↔ w = (v.1 - 1, v.2) := fun w ↦ by
    simp [Prod.ext_iff, eq_sub_iff_add_eq]
  have h2 : ∀ w : ZMod L × ZMod L, (w.1, w.2 + 1) = v ↔ w = (v.1, v.2 - 1) := fun w ↦ by
    simp [Prod.ext_iff, eq_sub_iff_add_eq]
  simp only [Lattice.divergence, Fintype.sum_prod_type (α₁ := ZMod L × ZMod L), Fintype.sum_bool,
    sum_add_distrib, h1, h2, sum_ite_eq', mem_univ, ite_true]
  abel

/-- A curl is divergence free. -/
theorem isDivergenceFree_curl (n : ZMod L × ZMod L → X) :
    (squareTorus L).IsDivergenceFree (curl n) := fun v ↦ by
  rw [divergence_apply]
  simp only [curl_horizontal, curl_vertical]
  abel

/-! ### The two loops around the torus -/

omit [NeZero L] in
/-- **The flux of the two loops around the torus**: `a` along the row at height `d.2` and `b` along
the column at `d.1`. Source: arXiv:2006.10038v2, lines 160–162 and 680–686. -/
def loopFlux (d : ZMod L × ZMod L) (a b : X) : (ZMod L × ZMod L) × Bool → X
  | (v, false) => if v.2 = d.2 then a else 0
  | (v, true) => if v.1 = d.1 then b else 0

/-- **The windings of a flux**: its flux through the column of horizontal links at `x₁ = 0` and
through the row of vertical links at `x₂ = 0`. -/
def windings : ((ZMod L × ZMod L) × Bool → X) →+ X × X where
  toFun l := (∑ y, l ((0, y), false), ∑ x, l ((x, 0), true))
  map_zero' := by simp
  map_add' l l' := by simp [sum_add_distrib]

theorem windings_apply (l : (ZMod L × ZMod L) × Bool → X) :
    windings l = (∑ y, l ((0, y), false), ∑ x, l ((x, 0), true)) :=
  rfl

/-- The loop fluxes are divergence free. -/
theorem isDivergenceFree_loopFlux (d : ZMod L × ZMod L) (a b : X) :
    (squareTorus L).IsDivergenceFree (loopFlux d a b) := fun v ↦ by
  simp [divergence_apply, loopFlux]

/-- The windings of the loop fluxes. -/
@[simp]
theorem windings_loopFlux (d : ZMod L × ZMod L) (a b : X) : windings (loopFlux d a b) = (a, b) := by
  simp [windings_apply, loopFlux]

/-- A sum over the residues does not change under a shift. -/
theorem sum_sub_one (f : ZMod L → X) : ∑ x, f (x - 1) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ ↦ rfl

/-- A curl has no windings. -/
@[simp]
theorem windings_curl (n : ZMod L × ZMod L → X) : windings (curl n) = 0 := by
  simp only [windings_apply, curl_horizontal, curl_vertical, sum_sub_distrib,
    sum_sub_one (fun y ↦ n (0, y)), sum_sub_one (fun x ↦ n (x, 0)), sub_self]
  rfl

/-- **The flux of a divergence-free flux through a column does not depend on the column.** -/
theorem sum_horizontal_eq {l : (ZMod L × ZMod L) × Bool → X}
    (hl : (squareTorus L).IsDivergenceFree l) (x : ZMod L) :
    ∑ y, l ((x, y), false) = (windings l).1 := by
  refine Z2.apply_eq_apply_zero_of_add_one (fun x ↦ ∑ y, l ((x, y), false)) (fun x ↦ ?_) x
  have h : ∑ y, (squareTorus L).divergence l (x + 1, y) = 0 := sum_eq_zero fun y _ ↦ hl _
  simp only [divergence_apply, sum_add_distrib, sum_sub_distrib, add_sub_cancel_right,
    sum_sub_one (fun y ↦ l ((x + 1, y), true)), sub_self, add_zero] at h
  exact sub_eq_zero.mp h

/-- **The flux of a divergence-free flux through a row does not depend on the row.** -/
theorem sum_vertical_eq {l : (ZMod L × ZMod L) × Bool → X}
    (hl : (squareTorus L).IsDivergenceFree l) (y : ZMod L) :
    ∑ x, l ((x, y), true) = (windings l).2 := by
  refine Z2.apply_eq_apply_zero_of_add_one (fun y ↦ ∑ x, l ((x, y), true)) (fun y ↦ ?_) y
  have h : ∑ x, (squareTorus L).divergence l (x, y + 1) = 0 := sum_eq_zero fun y _ ↦ hl _
  simp only [divergence_apply, sum_add_distrib, sum_sub_distrib, add_sub_cancel_right,
    sum_sub_one (fun x ↦ l ((x, y + 1), false)), sub_self, zero_add] at h
  exact sub_eq_zero.mp h

/-! ### Integration of a divergence-free flux without windings -/

/-- **A divergence-free flux without windings is a curl.** The height is the flux through a path of
plaquettes from the plaquette at the origin, first along the row at the bottom and then up. -/
theorem exists_eq_curl {l : (ZMod L × ZMod L) × Bool → X}
    (hl : (squareTorus L).IsDivergenceFree l) (hw : windings l = 0) : ∃ n, l = curl n := by
  have hrow : ∀ x, ∑ y, l ((x, y + 1), false) = 0 := fun x ↦
    (Fintype.sum_equiv (Equiv.addRight 1) _ (fun y ↦ l ((x, y), false)) fun _ ↦ rfl).trans
      ((sum_horizontal_eq hl x).trans (congrArg Prod.fst hw))
  have hcol : ∑ x, l ((x + 1, 0), true) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight 1) _ (fun x ↦ l ((x, 0), true)) fun _ ↦ rfl).trans
      ((sum_vertical_eq hl 0).trans (congrArg Prod.snd hw))
  set A : ZMod L → X := Z2.cyclicPrefixSum fun x ↦ l ((x + 1, 0), true)
  set B : ZMod L → ZMod L → X := fun x ↦ Z2.cyclicPrefixSum fun y ↦ l ((x, y + 1), false)
  have hA : ∀ x, A (x + 1) = A x + l ((x + 1, 0), true) := Z2.cyclicPrefixSum_add_one _ hcol
  have hB : ∀ x y, B x (y + 1) = B x y + l ((x, y + 1), false) := fun x ↦
    Z2.cyclicPrefixSum_add_one _ (hrow x)
  have hB0 : ∀ x, B x 0 = 0 := fun x ↦ Z2.cyclicPrefixSum_zero _
  have hvert : ∀ x y, l ((x + 1, y), true) = (B x y - A x) - (B (x + 1) y - A (x + 1)) := by
    intro x y
    rw [← ZMod.natCast_zmod_val y]
    generalize y.val = m
    induction m with
    | zero =>
      rw [Nat.cast_zero, hB0, hB0, hA]
      abel
    | succ m ih =>
      have hd := hl (x + 1, ((m : ℕ) : ZMod L) + 1)
      rw [divergence_apply] at hd
      simp only [add_sub_cancel_right] at hd
      rw [Nat.cast_succ, hB, hB]
      rw [ih] at hd
      rw [← sub_eq_zero, ← hd]
      abel
  refine ⟨fun v ↦ B v.1 v.2 - A v.1, funext fun ⟨⟨x, y⟩, b⟩ ↦ ?_⟩
  cases b
  · have h := hB x (y - 1)
    rw [sub_add_cancel] at h
    simp only [curl_horizontal, h]
    abel
  · have h := hvert (x - 1) y
    rw [sub_add_cancel] at h
    simpa only [curl_vertical] using h

/-- **The divergence-free fluxes on the torus** with values in any additive commutative group are
the curls of the height functions plus the fluxes of the two loops, which carry the windings.
Source: arXiv:2006.10038v2, lines 160–162 and 613–614. -/
theorem isDivergenceFree_iff (d : ZMod L × ZMod L) (l : (ZMod L × ZMod L) × Bool → X) :
    (squareTorus L).IsDivergenceFree l ↔ ∃ n a b, l = curl n + loopFlux d a b := by
  constructor
  · intro hl
    set w := windings l
    have h0 : (squareTorus L).IsDivergenceFree (l - loopFlux d w.1 w.2) := fun v ↦ by
      rw [Lattice.divergence_sub, hl v, isDivergenceFree_loopFlux d w.1 w.2 v, sub_zero]
    obtain ⟨n, hn⟩ := exists_eq_curl h0 (by rw [map_sub, windings_loopFlux, sub_self])
    exact ⟨n, w.1, w.2, sub_eq_iff_eq_add.mp hn⟩
  · rintro ⟨n, a, b, rfl⟩ v
    rw [Lattice.divergence_add, isDivergenceFree_curl n v, isDivergenceFree_loopFlux d a b v,
      add_zero]

/-! ### Uniqueness -/

/-- **A curl vanishes exactly when the height is constant.** -/
theorem curl_eq_zero_iff (n : ZMod L × ZMod L → X) :
    curl n = 0 ↔ ∃ a, n = Function.const _ a := by
  constructor
  · intro h
    have h1 : ∀ x y, n (x, y + 1) = n (x, y) := fun x y ↦ by
      have := congrFun h ((x, y + 1), false)
      simpa [sub_eq_zero] using this
    have h2 : ∀ x y, n (x + 1, y) = n (x, y) := fun x y ↦ by
      have := congrFun h ((x + 1, y), true)
      simp only [curl_vertical, add_sub_cancel_right, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    refine ⟨n (0, 0), funext fun ⟨x, y⟩ ↦ ?_⟩
    rw [Z2.apply_eq_apply_zero_of_add_one (fun y ↦ n (x, y)) (h1 x) y,
      Z2.apply_eq_apply_zero_of_add_one (fun x ↦ n (x, 0)) (fun x ↦ h2 x 0) x, Function.const_apply]
  · rintro ⟨a, rfl⟩
    funext ⟨v, b⟩
    cases b <;> simp

/-- **The windings are unique and the height function is unique up to a constant.** -/
theorem curl_add_loopFlux_inj (d : ZMod L × ZMod L) (n n' : ZMod L × ZMod L → X) (a b a' b' : X) :
    curl n + loopFlux d a b = curl n' + loopFlux d a' b' ↔
      a = a' ∧ b = b' ∧ ∃ m, n - n' = Function.const _ m := by
  rw [← curl_eq_zero_iff, map_sub, sub_eq_zero]
  constructor
  · intro h
    have hw := congrArg windings h
    simp only [map_add, windings_curl, windings_loopFlux, zero_add, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, rfl, add_right_cancel h⟩
  · rintro ⟨rfl, rfl, h⟩
    rw [h]

/-! ### Heights up to a constant -/

variable (L X) in
omit [NeZero L] in
/-- **The height functions up to a constant**: the values of a wave function in the plaquette
variables are indexed by these classes, and not by the height functions themselves
(`docs/paper-gaps/bezc20_plaquette_constraint.tex`). -/
abbrev Heights : Type _ :=
  (ZMod L × ZMod L → X) ⧸ (Pi.constAddMonoidHom (ZMod L × ZMod L) X).range

/-- The class of a height function. -/
abbrev Heights.mk (n : ZMod L × ZMod L → X) : Heights L X :=
  QuotientAddGroup.mk n

theorem mem_range_const_iff (n : ZMod L × ZMod L → X) :
    n ∈ (Pi.constAddMonoidHom (ZMod L × ZMod L) X).range ↔ curl n = 0 := by
  rw [curl_eq_zero_iff, AddMonoidHom.mem_range]
  exact exists_congr fun a ↦ eq_comm

/-- The curl of a class of height functions. -/
def Heights.curl : Heights L X →+ ((ZMod L × ZMod L) × Bool → X) :=
  QuotientAddGroup.lift _ SquareTorus.curl fun n hn ↦ (mem_range_const_iff n).mp hn

@[simp]
theorem Heights.curl_mk (n : ZMod L × ZMod L → X) :
    Heights.curl (Heights.mk n) = SquareTorus.curl n :=
  rfl

theorem Heights.curl_injective : Function.Injective (Heights.curl (L := L) (X := X)) :=
  (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    induction q using QuotientAddGroup.induction_on with
    | H n => exact (QuotientAddGroup.eq_zero_iff n).mpr ((mem_range_const_iff n).mpr hq)

/-- **The divergence-free fluxes on the torus as height functions up to a constant and two
windings**: `(n, a, b) ↦ curl n + (a along a row, b along a column)` is a bijection onto the
divergence-free fluxes, for every additive commutative group `X`. -/
def heightEquiv (d : ZMod L × ZMod L) :
    Heights L X × X × X ≃
      {l : (ZMod L × ZMod L) × Bool → X // (squareTorus L).IsDivergenceFree l} :=
  Equiv.ofBijective
    (fun p ↦ ⟨Heights.curl p.1 + loopFlux d p.2.1 p.2.2, by
      obtain ⟨q, a, b⟩ := p
      induction q using QuotientAddGroup.induction_on with
      | H n => exact (isDivergenceFree_iff d _).mpr ⟨n, a, b, rfl⟩⟩) <| by
    constructor
    · rintro ⟨q, a, b⟩ ⟨q', a', b'⟩ h
      induction q using QuotientAddGroup.induction_on with
      | H n => induction q' using QuotientAddGroup.induction_on with
        | H n' =>
          have h' : SquareTorus.curl n + loopFlux d a b = SquareTorus.curl n' + loopFlux d a' b' :=
            congrArg Subtype.val h
          obtain ⟨rfl, rfl, -⟩ := (curl_add_loopFlux_inj d n n' a b a' b').mp h'
          exact Prod.ext (Heights.curl_injective (add_right_cancel h')) rfl
    · rintro ⟨l, hl⟩
      obtain ⟨n, a, b, rfl⟩ := (isDivergenceFree_iff d l).mp hl
      exact ⟨(Heights.mk n, a, b), rfl⟩

@[simp]
theorem coe_heightEquiv (d : ZMod L × ZMod L) (n : ZMod L × ZMod L → X) (a b : X) :
    (heightEquiv d (Heights.mk n, a, b) : (ZMod L × ZMod L) × Bool → X) =
      curl n + loopFlux d a b :=
  rfl

/-- **The sector of a flux** `T`: the fluxes with the divergence of `T`, that is with its static
charges, and with its windings. -/
def sector (T : (ZMod L × ZMod L) × Bool → X) : Set ((ZMod L × ZMod L) × Bool → X) :=
  {l | (squareTorus L).divergence l = (squareTorus L).divergence T ∧ windings l = windings T}

/-- **The solutions of the Gauss law in a sector** are the fluxes `T + curl n`. -/
theorem mem_sector_iff (T l : (ZMod L × ZMod L) × Bool → X) :
    l ∈ sector T ↔ ∃ q : Heights L X, l = T + Heights.curl q := by
  constructor
  · rintro ⟨hd, hw⟩
    obtain ⟨n, hn⟩ := exists_eq_curl (l := l - T)
      (fun v ↦ by rw [Lattice.divergence_sub, hd, sub_self]) (by rw [map_sub, hw, sub_self])
    exact ⟨Heights.mk n, by rw [Heights.curl_mk, ← hn, add_sub_cancel]⟩
  · rintro ⟨q, rfl⟩
    induction q using QuotientAddGroup.induction_on with
    | H n =>
      refine ⟨funext fun v ↦ ?_, ?_⟩
      · rw [Lattice.divergence_add, Heights.curl_mk, isDivergenceFree_curl n v, add_zero]
      · rw [map_add, Heights.curl_mk, windings_curl, add_zero]

/-- **The height functions up to a constant parametrize a sector**, `q ↦ T + curl q`. -/
def sectorEquiv (T : (ZMod L × ZMod L) × Bool → X) : Heights L X ≃ sector T :=
  Equiv.ofBijective (fun q ↦ ⟨T + Heights.curl q, (mem_sector_iff T _).mpr ⟨q, rfl⟩⟩)
    ⟨fun _ _ h ↦ Heights.curl_injective (add_left_cancel (congrArg Subtype.val h)), fun ⟨l, hl⟩ ↦ by
      obtain ⟨q, rfl⟩ := (mem_sector_iff T l).mp hl
      exact ⟨q, rfl⟩⟩

@[simp]
theorem coe_sectorEquiv (T : (ZMod L × ZMod L) × Bool → X) (q : Heights L X) :
    (sectorEquiv T q : (ZMod L × ZMod L) × Bool → X) = T + Heights.curl q :=
  rfl

/-- **The sectors of given static charges**: the fluxes with the divergence of `S` are those of the
sectors of `S` plus a loop flux, one for every pair of windings. -/
theorem divergence_eq_iff_exists_sector (d : ZMod L × ZMod L)
    (S l : (ZMod L × ZMod L) × Bool → X) :
    (squareTorus L).divergence l = (squareTorus L).divergence S ↔
      ∃! w : X × X, l ∈ sector (S + loopFlux d w.1 w.2) := by
  have hdiv : ∀ w : X × X, (squareTorus L).divergence (S + loopFlux d w.1 w.2) =
      (squareTorus L).divergence S := fun w ↦ funext fun v ↦ by
    rw [Lattice.divergence_add, isDivergenceFree_loopFlux d w.1 w.2 v, add_zero]
  constructor
  · intro h
    refine ⟨windings l - windings S, ⟨h.trans (hdiv _).symm, ?_⟩, fun w hw ↦ ?_⟩
    · rw [map_add, windings_loopFlux]
      exact (add_sub_cancel _ _).symm
    · rw [hw.2, map_add, windings_loopFlux]
      exact (add_sub_cancel_left _ _).symm
  · rintro ⟨w, hw, -⟩
    exact hw.1.trans (hdiv w)

/-! ### The loop fluxes as flows -/

omit [NeZero L] in
/-- The flow of a path through a link as a holonomy. -/
theorem _root_.LGT.Lattice.Path.ofAdd_flow_apply {V E : Type*} [DecidableEq E] {Λ : Lattice V E}
    (e : E) : ∀ {x y : V} (p : Λ.Path x y), Multiplicative.ofAdd (p.flow e) =
      p.holonomy (Pi.mulSingle e (Multiplicative.ofAdd (1 : ℤ)))
  | _, _, .nil _ => rfl
  | _, _, .forward e' p => by
    rw [Lattice.Path.flow, Lattice.Path.holonomy, Pi.add_apply, ofAdd_add, ofAdd_flow_apply e p]
    by_cases h : e' = e
    · subst h
      simp
    · simp [h, Ne.symm h]
  | _, _, .backward e' p => by
    rw [Lattice.Path.flow, Lattice.Path.holonomy, Pi.add_apply, ofAdd_add, ofAdd_flow_apply e p]
    by_cases h : e' = e
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- **The loop flux is the flow of the two loops**: `a` times the flow of the loop along the row at
height `d.2` plus `b` times that of the loop along the column at `d.1`. -/
theorem loopFlux_eq_flow (d : ZMod L × ZMod L) (a b : X) :
    loopFlux d a b = fun e ↦ (Z2.rowLoop d.2).flow e • a + (Z2.columnLoop d.1).flow e • b := by
  have hr : ∀ e, (Z2.rowLoop d.2).flow e = if e.1.2 = d.2 ∧ e.2 = false then 1 else 0 := by
    rintro ⟨⟨x, y⟩, c⟩
    apply Multiplicative.ofAdd.injective
    rw [Lattice.Path.ofAdd_flow_apply, Z2.holonomy_rowLoop]
    cases c <;> by_cases h : y = d.2 <;>
      simp [Pi.mulSingle_apply, h, eq_comm, Prod.ext_iff]
  have hc : ∀ e, (Z2.columnLoop d.1).flow e = if e.1.1 = d.1 ∧ e.2 = true then 1 else 0 := by
    rintro ⟨⟨x, y⟩, c⟩
    apply Multiplicative.ofAdd.injective
    rw [Lattice.Path.ofAdd_flow_apply, Z2.holonomy_columnLoop]
    cases c <;> by_cases h : x = d.1 <;>
      simp [Pi.mulSingle_apply, h, eq_comm, Prod.ext_iff]
  funext ⟨v, c⟩
  rw [hr, hc]
  cases c <;> simp [loopFlux, ite_smul]

end SquareTorus

end LGT

end
