/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonLine
import LGTLean.Net.CAR
import LGTLean.Net.LadderPhase
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Fermionic matter through Jordan–Wigner strings

The matter operators of a gauge system act on their vertex and commute with those of other
vertices. Fermionic matter is obtained from them by Jordan–Wigner strings: with an order on the
vertices and an involution `τ_v` at every vertex that anticommutes with the matter multiplets
(usually the parity of the site), the global fermion operators are
`ψ_y = (∏_{l < y} τ_l) ψ^{loc}_y` and `ψ†_x = (∏_{l < x} τ_l) ψ†^{loc}_x`.

This file proves:

* when the on-site operators satisfy the canonical anticommutation relations and `τ` is a
  string element, the global operators satisfy them at all vertices: operators at different
  vertices anticommute (`jwAnnihilation_jwCreation` and its companions);
* when `τ_v` commutes with the gauge action at `v`, the strings are gauge invariant, the global
  multiplets transform as the local ones, and the fermionic hopping term
  `ψ† W(p) ψ`, a contraction with the Wilson line of a path, is gauge invariant
  (`conj_gauge_fermionHopping`).

Nothing in the gauge system changes: the site algebras still commute, and every hopping term is
a product of commuting site operators.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 394–484 (fermionic hopping, its
global and local symmetry); Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 61–83 and
appendix A, lines 244–252 (the gauge-invariant string `ψ†_n U_n ⋯ U_{n+l-1} ψ_{n+l}` and the
Jordan–Wigner transformation); Zohar and Cirac, arXiv:1805.05347, line 68 (the canonical
anticommutation relations).

## Main definitions

* `LGT.Matter.IsJWString`, `LGT.Matter.IsCAR` — a string element; the on-site canonical
  anticommutation relations.
* `LGT.GaugeSystem.jwString`, `LGT.GaugeSystem.jwAnnihilation`, `LGT.GaugeSystem.jwCreation`.
* `LGT.GaugeSystem.fermionHopping` — `ψ†_x W(p) ψ_y` for a path from `x` to `y`;
  `LGT.GaugeSystem.diracHopping` — `ψ†_x Γ W(p) ψ_y` with a matrix `Γ` on the multiplet index.

## Main results

* `LGT.GaugeSystem.jwAnnihilation_jwCreation`, `LGT.GaugeSystem.jwAnnihilation_anticomm`,
  `LGT.GaugeSystem.jwCreation_anticomm` — the canonical anticommutation relations.
* `LGT.GaugeSystem.conj_gauge_fermionHopping` — fermionic hopping terms are gauge invariant;
  `LGT.GaugeSystem.conj_gauge_diracHopping` — so are those with a matrix `Γ` commuting with the
  representation.
* `LGT.GaugeSystem.isPhased_jwStringOn_matterEmb` — a product of on-site elements multiplies an
  operator of one of its vertices by the phase of that vertex; with
  `LGT.GaugeSystem.jwStringOn_mul_jwStringOn` and `LGT.GaugeSystem.jwStringOn_one`, the products
  of on-site elements multiply vertexwise.
* `LGT.GaugeSystem.jwStringOn_univ_mul_jwCreation`,
  `LGT.GaugeSystem.jwStringOn_univ_mul_jwAnnihilation` — the total parity `∏_v τ_v`
  anticommutes with the global fermions; `LGT.GaugeSystem.commute_linkEmb_jwCreation`,
  `LGT.GaugeSystem.commute_linkEmb_jwAnnihilation` — the link operators commute with them.
-/

open Matrix

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

namespace Matter

variable {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (m : Matter D A)

/-- A Jordan–Wigner string element of a matter site: an involution commuting with the gauge
action and anticommuting with both multiplets, such as the parity of a fermionic site. -/
structure IsJWString (τ : A) : Prop where
  mul_self : τ * τ = 1
  mem_invariants : τ ∈ m.invariants
  anticomm_ψ : ∀ a, τ * m.ψ a = -(m.ψ a * τ)
  anticomm_ψdag : ∀ a, τ * m.ψdag a = -(m.ψdag a * τ)

/-- The canonical anticommutation relations of the multiplets of one site. Source:
arXiv:1805.05347, line 68. -/
structure IsCAR : Prop where
  ψ_ψ : ∀ a b, m.ψ a * m.ψ b + m.ψ b * m.ψ a = 0
  ψdag_ψdag : ∀ a b, m.ψdag a * m.ψdag b + m.ψdag b * m.ψdag a = 0
  ψ_ψdag : ∀ a b, m.ψ a * m.ψdag b + m.ψdag b * m.ψ a = if a = b then 1 else 0

/-- Conversion to the general canonical anticommutation relations `LGT.IsCAR`. -/
theorem IsCAR.toIsCAR {m : Matter D A} (h : m.IsCAR) : LGT.IsCAR m.ψ m.ψdag :=
  ⟨h.ψ_ψ, h.ψdag_ψdag, h.ψ_ψdag⟩

end Matter

namespace GaugeSystem

variable {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

/-- The product of the string elements over a set of vertices. -/
def jwStringOn (s : Finset V) : 𝒜 :=
  s.noncommProd (fun l ↦ S.matterEmb l (τ l)) fun _ _ _ _ h ↦ S.matter_commute h _ _

theorem jwStringOn_empty : S.jwStringOn τ ∅ = 1 :=
  Finset.noncommProd_empty _ _

theorem jwStringOn_singleton (x : V) : S.jwStringOn τ {x} = S.matterEmb x (τ x) := by
  simp [jwStringOn]

theorem jwStringOn_union [DecidableEq V] {s t : Finset V} (h : Disjoint s t) :
    S.jwStringOn τ (s ∪ t) = S.jwStringOn τ s * S.jwStringOn τ t :=
  Finset.noncommProd_union_of_disjoint h _ _

/-- A string commutes with the operators of a vertex outside it. -/
theorem commute_jwStringOn_matterEmb {s : Finset V} {v : V} (hv : v ∉ s) (a : AM v) :
    Commute (S.jwStringOn τ s) (S.matterEmb v a) :=
  (Finset.noncommProd_commute _ _ _ _ fun l hl ↦
    S.matter_commute (by rintro rfl; exact hv hl) _ _).symm

/-- A string commutes with the operators of a vertex that commute with its string element. -/
theorem commute_jwStringOn_matterEmb_of_commute {s : Finset V} {v : V} {a : AM v}
    (ha : Commute (τ v) a) : Commute (S.jwStringOn τ s) (S.matterEmb v a) :=
  (Finset.noncommProd_commute _ _ _ _ fun l _ ↦ by
    by_cases h : l = v
    · subst h
      exact (ha.map (S.matterEmb l)).symm
    · exact S.matter_commute (Ne.symm h) _ _).symm

/-- Strings over disjoint sets commute. -/
theorem commute_jwStringOn {s t : Finset V} (h : Disjoint s t) :
    Commute (S.jwStringOn τ s) (S.jwStringOn τ t) :=
  Finset.noncommProd_commute _ _ _ _ fun _ hl ↦
    S.commute_jwStringOn_matterEmb τ (Finset.disjoint_right.mp h hl) _

theorem jwStringOn_mul_self (hτ : ∀ v, τ v * τ v = 1) (s : Finset V) :
    S.jwStringOn τ s * S.jwStringOn τ s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert a s ha ih =>
    have hs : insert a s = {a} ∪ s := rfl
    rw [hs, S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    have hc := S.commute_jwStringOn_matterEmb τ ha (τ a)
    calc S.matterEmb a (τ a) * S.jwStringOn τ s * (S.matterEmb a (τ a) * S.jwStringOn τ s)
        = S.matterEmb a (τ a) * (S.jwStringOn τ s * S.matterEmb a (τ a)) *
            S.jwStringOn τ s := by noncomm_ring
      _ = S.matterEmb a (τ a * τ a) * (S.jwStringOn τ s * S.jwStringOn τ s) := by
          rw [hc.eq, map_mul]; noncomm_ring
      _ = 1 := by rw [hτ, map_one, ih, one_mul]

/-- **A product of on-site operators multiplies an operator of a vertex by a phase**: if
`u_x a = ζ a u_x`, then `(Π_{v ∈ s} u_v) a = ζ a (Π_{v ∈ s} u_v)` for `x ∈ s`. -/
theorem isPhased_jwStringOn_matterEmb {s : Finset V} {x : V} (hx : x ∈ s) {a : AM x} {ζ : 𝕜}
    (h : IsPhased (τ x) ζ a) : IsPhased (S.jwStringOn τ s) ζ (S.matterEmb x a) := by
  classical
  have hx' : x ∉ s.erase x := Finset.notMem_erase x s
  rw [← Finset.insert_erase hx, Finset.insert_eq,
    S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr hx'), jwStringOn_singleton]
  simpa only [mul_one] using (h.map (S.matterEmb x)).mul_left
    (IsPhased.of_commute (S.commute_jwStringOn_matterEmb τ hx' a))

/-- The product of two products of on-site operators is the product of the products at each
vertex. -/
theorem jwStringOn_mul_jwStringOn (τ' : ∀ v, AM v) (s : Finset V) :
    S.jwStringOn τ s * S.jwStringOn τ' s = S.jwStringOn (fun v ↦ τ v * τ' v) s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert a s ha ih =>
    have hd := Finset.disjoint_singleton_left.mpr ha
    rw [Finset.insert_eq, S.jwStringOn_union τ hd, S.jwStringOn_union τ' hd,
      S.jwStringOn_union _ hd, jwStringOn_singleton, jwStringOn_singleton, jwStringOn_singleton,
      ← ih, map_mul]
    have hc := S.commute_jwStringOn_matterEmb τ ha (τ' a)
    calc S.matterEmb a (τ a) * S.jwStringOn τ s * (S.matterEmb a (τ' a) * S.jwStringOn τ' s)
        = S.matterEmb a (τ a) * (S.jwStringOn τ s * S.matterEmb a (τ' a)) *
            S.jwStringOn τ' s := by noncomm_ring
      _ = S.matterEmb a (τ a) * S.matterEmb a (τ' a) *
            (S.jwStringOn τ s * S.jwStringOn τ' s) := by rw [hc.eq]; noncomm_ring

/-- The product of the units of the vertices is one. -/
theorem jwStringOn_one (s : Finset V) : S.jwStringOn (fun _ ↦ 1) s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact S.jwStringOn_empty _
  | insert a s ha ih =>
    rw [Finset.insert_eq, S.jwStringOn_union _ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton, ih, map_one, one_mul]

section Order

variable [LinearOrder V] [Fintype V]

/-- The Jordan–Wigner string of the vertex `y`: the product of `τ_l` over `l < y`. -/
def jwString (y : V) : 𝒜 :=
  S.jwStringOn τ (Finset.univ.filter (· < y))

/-- The global annihilation multiplet `ψ_y = (∏_{l < y} τ_l) ψ^{loc}_y`. -/
def jwAnnihilation (y : V) : n → 𝒜 :=
  fun a ↦ S.jwString τ y * S.annihilation y a

/-- The global creation multiplet `ψ†_x = (∏_{l < x} τ_l) ψ†^{loc}_x`. -/
def jwCreation (x : V) : n → 𝒜 :=
  fun a ↦ S.jwString τ x * S.creation x a

/-- The fermionic hopping term `ψ†_x W(p) ψ_y` along a path from `x` to `y`. For a single link
it is `ψ†_x U ψ_y`, and for a straight path of the chain the string operator
`ψ†_n U_n ⋯ U_{n+l-1} ψ_{n+l}` (arXiv:1505.04441, line 80). -/
def fermionHopping {x y : V} (p : Λ.Path x y) : 𝒜 :=
  S.jwCreation τ x ⬝ᵥ (S.wilsonLine p *ᵥ S.jwAnnihilation τ y)

/-- The fermionic hopping term `ψ†_x Γ W(p) ψ_y = Σ_{abc} ψ†_{x,a} Γ_{ab} W(p)_{bc} ψ_{y,c}` with
a matrix of scalars `Γ` acting on the multiplet index, such as the Dirac matrices `α_k = σ_k` of
the naive fermions of arXiv:1503.02312v2, lines 1960–1966. For `Γ = 1` it is
`LGT.GaugeSystem.fermionHopping`. -/
def diracHopping (Γ : Matrix n n 𝕜) {x y : V} (p : Λ.Path x y) : 𝒜 :=
  (S.jwCreation τ x ᵥ* liftMatrix 𝒜 Γ) ⬝ᵥ (S.wilsonLine p *ᵥ S.jwAnnihilation τ y)

theorem commute_jwString_matterEmb {x v : V} (h : x ≤ v) (a : AM v) :
    Commute (S.jwString τ x) (S.matterEmb v a) :=
  S.commute_jwStringOn_matterEmb τ (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact h) a

theorem jwString_mul_self (hτ : ∀ v, τ v * τ v = 1) (x : V) :
    S.jwString τ x * S.jwString τ x = 1 :=
  S.jwStringOn_mul_self τ hτ _

/-- For `x < y` the string of `y` is the string of `x`, then `τ_x`, then the string over the
vertices strictly between them. -/
theorem jwString_of_lt {x y : V} (h : x < y) :
    S.jwString τ y = S.jwString τ x * S.matterEmb x (τ x) *
      S.jwStringOn τ (Finset.univ.filter fun l ↦ x < l ∧ l < y) := by
  have hset : Finset.univ.filter (· < y) = Finset.univ.filter (· < x) ∪
      ({x} ∪ Finset.univ.filter fun l ↦ x < l ∧ l < y) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro hl
      rcases lt_trichotomy l x with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, hl⟩)
    · rintro (h1 | rfl | ⟨_, h1⟩)
      · exact h1.trans h
      · exact h
      · exact h1
  rw [jwString, hset, S.jwStringOn_union, S.jwStringOn_union, jwStringOn_singleton, jwString,
    mul_assoc]
  · simp
  · rw [Finset.disjoint_union_right]
    constructor
    · simp
    · rw [Finset.disjoint_filter]
      intro l _ h1 h2
      exact lt_asymm h1 h2.1

/-- **Operators at different vertices anticommute.** If `A` at `x` and `C` at `y ≠ x`
anticommute with the string elements of their vertices, the dressed operators
`(∏_{l<x} τ_l) A` and `(∏_{l<y} τ_l) C` anticommute. -/
theorem jw_anticomm_of_lt (hτ : ∀ v, τ v * τ v = 1) {x y : V} (hxy : x < y)
    (A : AM x) (C : AM y) (hA : τ x * A = -(A * τ x)) :
    S.jwString τ x * S.matterEmb x A * (S.jwString τ y * S.matterEmb y C) +
      S.jwString τ y * S.matterEmb y C * (S.jwString τ x * S.matterEmb x A) = 0 := by
  set mid := S.jwStringOn τ (Finset.univ.filter fun l ↦ x < l ∧ l < y)
  set sx := S.jwString τ x
  set tx := S.matterEmb x (τ x)
  have hsxA : Commute sx (S.matterEmb x A) := S.commute_jwString_matterEmb τ le_rfl A
  have hsxt : Commute sx tx := S.commute_jwString_matterEmb τ le_rfl _
  have hsxC : Commute sx (S.matterEmb y C) := S.commute_jwString_matterEmb τ hxy.le C
  have hsxm : Commute sx mid := S.commute_jwStringOn τ (by
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact lt_asymm h1 h2.1)
  have hAm : Commute (S.matterEmb x A) mid :=
    (S.commute_jwStringOn_matterEmb τ (by simp) A).symm
  have hAC : Commute (S.matterEmb x A) (S.matterEmb y C) := S.matter_commute hxy.ne _ _
  have hss : sx * sx = 1 := S.jwString_mul_self τ hτ x
  have hAt : tx * S.matterEmb x A = -(S.matterEmb x A * tx) := by
    rw [← map_mul, hA, map_neg, map_mul]
  rw [S.jwString_of_lt τ hxy]
  calc sx * S.matterEmb x A * (sx * tx * mid * S.matterEmb y C) +
        sx * tx * mid * S.matterEmb y C * (sx * S.matterEmb x A)
      = (sx * sx) * ((S.matterEmb x A * tx + tx * S.matterEmb x A) * mid *
          S.matterEmb y C) := by
        have e1 : sx * S.matterEmb x A * (sx * tx * mid * S.matterEmb y C) =
            (sx * sx) * (S.matterEmb x A * tx * mid * S.matterEmb y C) := by
          calc sx * S.matterEmb x A * (sx * tx * mid * S.matterEmb y C)
              = sx * (S.matterEmb x A * sx) * (tx * mid * S.matterEmb y C) := by noncomm_ring
            _ = (sx * sx) * (S.matterEmb x A * tx * mid * S.matterEmb y C) := by
                rw [← hsxA.eq]; noncomm_ring
        have e2 : sx * tx * mid * S.matterEmb y C * (sx * S.matterEmb x A) =
            (sx * sx) * (tx * S.matterEmb x A * mid * S.matterEmb y C) := by
          calc sx * tx * mid * S.matterEmb y C * (sx * S.matterEmb x A)
              = sx * tx * mid * (S.matterEmb y C * sx) * S.matterEmb x A := by noncomm_ring
            _ = sx * tx * (mid * sx) * S.matterEmb y C * S.matterEmb x A := by
                rw [← hsxC.eq]; noncomm_ring
            _ = sx * (tx * sx) * mid * S.matterEmb y C * S.matterEmb x A := by
                rw [← hsxm.eq]; noncomm_ring
            _ = (sx * sx) * tx * (mid * (S.matterEmb y C * S.matterEmb x A)) := by
                rw [← hsxt.eq]; noncomm_ring
            _ = (sx * sx) * tx * (mid * (S.matterEmb x A * S.matterEmb y C)) := by
                rw [hAC.eq]
            _ = (sx * sx) * (tx * S.matterEmb x A * mid * S.matterEmb y C) := by
                rw [← mul_assoc mid, ← hAm.eq]; noncomm_ring
        rw [e1, e2]
        noncomm_ring
    _ = 0 := by rw [hAt, add_neg_cancel, zero_mul, zero_mul, mul_zero]

theorem jw_anticomm (hτ : ∀ v, τ v * τ v = 1) {x y : V} (hxy : x ≠ y)
    (A : AM x) (C : AM y) (hA : τ x * A = -(A * τ x)) (hC : τ y * C = -(C * τ y)) :
    S.jwString τ x * S.matterEmb x A * (S.jwString τ y * S.matterEmb y C) +
      S.jwString τ y * S.matterEmb y C * (S.jwString τ x * S.matterEmb x A) = 0 := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact S.jw_anticomm_of_lt τ hτ h A C hA
  · rw [add_comm]
    exact S.jw_anticomm_of_lt τ hτ h C A hC

/-- Operators at the same vertex: the strings cancel. -/
theorem jw_same (hτ : ∀ v, τ v * τ v = 1) (x : V) (A C : AM x) :
    S.jwString τ x * S.matterEmb x A * (S.jwString τ x * S.matterEmb x C) =
      S.matterEmb x (A * C) := by
  have hc : Commute (S.jwString τ x) (S.matterEmb x A) := S.commute_jwString_matterEmb τ le_rfl A
  calc S.jwString τ x * S.matterEmb x A * (S.jwString τ x * S.matterEmb x C)
      = S.jwString τ x * (S.matterEmb x A * S.jwString τ x) * S.matterEmb x C := by noncomm_ring
    _ = (S.jwString τ x * S.jwString τ x) * (S.matterEmb x A * S.matterEmb x C) := by
        rw [← hc.eq]; noncomm_ring
    _ = S.matterEmb x (A * C) := by rw [S.jwString_mul_self τ hτ, one_mul, map_mul]

variable {τ}

/-- **The canonical anticommutation relations** `{ψ_{x a}, ψ†_{y b}} = δ_{xy} δ_{ab}`. -/
theorem jwAnnihilation_jwCreation (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (x y : V) (a b : n) :
    S.jwAnnihilation τ x a * S.jwCreation τ y b + S.jwCreation τ y b * S.jwAnnihilation τ x a =
      if x = y ∧ a = b then 1 else 0 := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  by_cases hxy : x = y
  · subst hxy
    simp only [jwAnnihilation, jwCreation, annihilation, creation, Function.comp_apply,
      S.jw_same τ hτ2, ← map_add, (hc x).ψ_ψdag, true_and]
    split_ifs <;> simp
  · simp only [jwAnnihilation, jwCreation, annihilation, creation, Function.comp_apply,
      hxy, false_and, ite_false]
    exact S.jw_anticomm τ hτ2 hxy _ _ ((hτ x).anticomm_ψ a) ((hτ y).anticomm_ψdag b)

/-- `{ψ_{x a}, ψ_{y b}} = 0`. -/
theorem jwAnnihilation_anticomm (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (x y : V) (a b : n) :
    S.jwAnnihilation τ x a * S.jwAnnihilation τ y b +
      S.jwAnnihilation τ y b * S.jwAnnihilation τ x a = 0 := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  by_cases hxy : x = y
  · subst hxy
    simp only [jwAnnihilation, annihilation, Function.comp_apply, S.jw_same τ hτ2, ← map_add,
      (hc x).ψ_ψ, map_zero]
  · exact S.jw_anticomm τ hτ2 hxy _ _ ((hτ x).anticomm_ψ a) ((hτ y).anticomm_ψ b)

/-- `{ψ†_{x a}, ψ†_{y b}} = 0`. -/
theorem jwCreation_anticomm (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (x y : V) (a b : n) :
    S.jwCreation τ x a * S.jwCreation τ y b + S.jwCreation τ y b * S.jwCreation τ x a = 0 := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  by_cases hxy : x = y
  · subst hxy
    simp only [jwCreation, creation, Function.comp_apply, S.jw_same τ hτ2, ← map_add,
      (hc x).ψdag_ψdag, map_zero]
  · exact S.jw_anticomm τ hτ2 hxy _ _ ((hτ x).anticomm_ψdag a) ((hτ y).anticomm_ψdag b)

/-! ### The total parity

The product `Γ = ∏_v τ_v` of the string elements over all vertices is the total parity of the
matter: it commutes with the link operators and with every operator that commutes with the string
element of its vertex, and anticommutes with the global fermions. -/

omit [LinearOrder V] [Fintype V] in
/-- A link operator commutes with every string. -/
theorem commute_linkEmb_jwStringOn (e : E) (a : AL e) (s : Finset V) :
    Commute (S.linkEmb e a) (S.jwStringOn τ s) :=
  Finset.noncommProd_commute _ _ _ _ fun l _ ↦ S.link_matter_commute e l a (τ l)

omit [LinearOrder V] [Fintype V] in
/-- Any two strings commute. -/
theorem commute_jwStringOn_jwStringOn (s t : Finset V) :
    Commute (S.jwStringOn τ s) (S.jwStringOn τ t) :=
  Finset.noncommProd_commute _ _ _ _ fun l _ ↦ (Finset.noncommProd_commute _ _ _ _ fun l' _ ↦ by
    by_cases h : l = l'
    · subst h; exact Commute.refl _
    · exact S.matter_commute h _ _).symm

omit [LinearOrder V] in
/-- The total parity splits off the string element of a vertex: `Γ = τ_x ∏_{v ≠ x} τ_v`. -/
theorem jwStringOn_univ_eq [DecidableEq V] (x : V) :
    S.jwStringOn τ Finset.univ =
      S.matterEmb x (τ x) * S.jwStringOn τ (Finset.univ.erase x) := by
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ x), Finset.insert_eq]
  rw [S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x _)),
    jwStringOn_singleton]

omit [LinearOrder V] in
/-- **The total parity anticommutes with an odd operator of a vertex**: if `A` at `x`
anticommutes with `τ_x`, then `Γ A = -A Γ`. -/
theorem jwStringOn_univ_mul_matterEmb {x : V} {A : AM x} (hA : τ x * A = -(A * τ x)) :
    S.jwStringOn τ Finset.univ * S.matterEmb x A =
      -(S.matterEmb x A * S.jwStringOn τ Finset.univ) := by
  classical
  have hc := S.commute_jwStringOn_matterEmb τ (Finset.notMem_erase x Finset.univ) A
  rw [S.jwStringOn_univ_eq x, mul_assoc, hc.eq, ← mul_assoc, ← map_mul, hA, map_neg,
    neg_mul, map_mul, mul_assoc]

omit [LinearOrder V] in
/-- The total parity commutes with an even operator of a vertex, one that commutes with
`τ_x`. -/
theorem commute_jwStringOn_univ_matterEmb {x : V} {A : AM x} (hA : Commute (τ x) A) :
    Commute (S.jwStringOn τ Finset.univ) (S.matterEmb x A) := by
  classical
  rw [S.jwStringOn_univ_eq x]
  exact (hA.map (S.matterEmb x)).mul_left
    (S.commute_jwStringOn_matterEmb τ (Finset.notMem_erase x Finset.univ) A)

/-- The total parity anticommutes with a global creation operator. -/
theorem jwStringOn_univ_mul_jwCreation (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (x : V)
    (a : n) :
    S.jwStringOn τ Finset.univ * S.jwCreation τ x a =
      -(S.jwCreation τ x a * S.jwStringOn τ Finset.univ) := by
  have hJ := S.commute_jwStringOn_jwStringOn (τ := τ) Finset.univ (Finset.univ.filter (· < x))
  simp only [jwCreation, creation, Function.comp_apply, jwString]
  rw [← mul_assoc, hJ.eq, mul_assoc, S.jwStringOn_univ_mul_matterEmb ((hτ x).anticomm_ψdag a),
    mul_neg, ← mul_assoc]

/-- The total parity anticommutes with a global annihilation operator. -/
theorem jwStringOn_univ_mul_jwAnnihilation (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (y : V)
    (a : n) :
    S.jwStringOn τ Finset.univ * S.jwAnnihilation τ y a =
      -(S.jwAnnihilation τ y a * S.jwStringOn τ Finset.univ) := by
  have hJ := S.commute_jwStringOn_jwStringOn (τ := τ) Finset.univ (Finset.univ.filter (· < y))
  simp only [jwAnnihilation, annihilation, Function.comp_apply, jwString]
  rw [← mul_assoc, hJ.eq, mul_assoc, S.jwStringOn_univ_mul_matterEmb ((hτ y).anticomm_ψ a),
    mul_neg, ← mul_assoc]

/-- A link operator commutes with the global fermions. -/
theorem commute_linkEmb_jwCreation (e : E) (b : AL e) (x : V) (a : n) :
    Commute (S.linkEmb e b) (S.jwCreation τ x a) :=
  (S.commute_linkEmb_jwStringOn (τ := τ) e b _).mul_right (S.link_matter_commute e x b _)

/-- A link operator commutes with the global fermions. -/
theorem commute_linkEmb_jwAnnihilation (e : E) (b : AL e) (y : V) (a : n) :
    Commute (S.linkEmb e b) (S.jwAnnihilation τ y a) :=
  (S.commute_linkEmb_jwStringOn (τ := τ) e b _).mul_right (S.link_matter_commute e y b _)

section Gauge

variable [Fintype E]

omit [LinearOrder V] in
theorem conj_gauge_jwStringOn (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (g : V → G)
    (s : Finset V) : conjAlgEquiv 𝕜 (S.gauge g) (S.jwStringOn τ s) = S.jwStringOn τ s := by
  exact (Finset.map_noncommProd _ _ _ (conjAlgEquiv 𝕜 (S.gauge g))).trans
    (Finset.noncommProd_congr rfl (fun l _ ↦ S.conj_gauge_matterEmb_of_mem_invariants g l
      (hτ l)) _)

theorem conj_gauge_jwString (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (g : V → G) (y : V) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.jwString τ y) = S.jwString τ y :=
  S.conj_gauge_jwStringOn hτ g _

/-- The global creation multiplet transforms as the local one. -/
theorem conj_gauge_jwCreation (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (g : V → G) (x : V) :
    conjAlgEquiv 𝕜 (S.gauge g) ∘ S.jwCreation τ x =
      S.jwCreation τ x ᵥ* liftMatrix 𝒜 (D (g x)) := by
  funext a
  have h := congrFun (S.conj_gauge_creation g x) a
  simp only [Function.comp_apply] at h
  simp only [jwCreation, Function.comp_apply, map_mul, S.conj_gauge_jwString hτ, h,
    Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- The global annihilation multiplet transforms as the local one. -/
theorem conj_gauge_jwAnnihilation (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (g : V → G)
    (y : V) : conjAlgEquiv 𝕜 (S.gauge g) ∘ S.jwAnnihilation τ y =
      liftMatrix 𝒜 (D (g y)⁻¹) *ᵥ S.jwAnnihilation τ y := by
  funext a
  have h := congrFun (S.conj_gauge_annihilation g y) a
  simp only [Function.comp_apply] at h
  have hc : ∀ b, Commute (S.jwString τ y) (liftMatrix 𝒜 (D (g y)⁻¹) a b) := fun b ↦ by
    simp only [liftMatrix_apply]
    exact Algebra.commutes _ _ |>.symm
  simp only [jwAnnihilation, Function.comp_apply, map_mul, S.conj_gauge_jwString hτ,
    h, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, (hc b).eq]

/-- **Fermionic hopping terms are gauge invariant**, for every path; in particular the string
operator `ψ†_n U_n ⋯ U_{n+l-1} ψ_{n+l}`. Source: arXiv:1505.04441, lines 79–83;
arXiv:1503.02312v2, lines 450–530 and 1141–1145. -/
theorem conj_gauge_fermionHopping (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (g : V → G)
    {x y : V} (p : Λ.Path x y) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.fermionHopping τ p) = S.fermionHopping τ p :=
  S.conj_gauge_contract g p _ _ (S.conj_gauge_jwCreation hτ g x)
    (S.conj_gauge_jwAnnihilation hτ g y)

/-- **Fermionic hopping terms with a matrix `Γ` on the multiplet index are gauge invariant**
when `Γ` commutes with the representation, for every path: the factor `D(g_x)` of `ψ†_x` passes
through `Γ`. For the scalar action of `U(1)` on two species every `Γ` qualifies, in particular the
Dirac matrices `σ_k` of the naive hopping term of arXiv:1503.02312v2, lines 1960–1966. -/
theorem conj_gauge_diracHopping (hτ : ∀ v, τ v ∈ (S.matter v).invariants)
    {Γ : Matrix n n 𝕜} (hΓ : ∀ h, Commute Γ (D h)) (g : V → G) {x y : V} (p : Λ.Path x y) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.diracHopping τ Γ p) = S.diracHopping τ Γ p := by
  refine S.conj_gauge_contract g p _ _ ?_ (S.conj_gauge_jwAnnihilation hτ g y)
  rw [comp_vecMul_liftMatrix, S.conj_gauge_jwCreation hτ g x, vecMul_vecMul, vecMul_vecMul,
    ← map_mul, ← map_mul, (hΓ (g x)).eq]

end Gauge

/-- **A hop between neighbouring vertices is local**: for `x ⋖ y`, the strings of the vertices
before `x` cancel and `ψ†_x ψ_y = (ψ†τ)_x ψ_y`. This is the form in which the hopping terms are
written in spin language (arXiv:1505.04441, appendix `app:spin_formulation`). -/
theorem jwCreation_mul_jwAnnihilation_of_covBy (hτ : ∀ v, τ v * τ v = 1) {x y : V} (h : x ⋖ y)
    (a b : n) :
    S.jwCreation τ x a * S.jwAnnihilation τ y b =
      S.matterEmb x ((S.matter x).ψdag a * τ x) * S.matterEmb y ((S.matter y).ψ b) := by
  have hempty : Finset.univ.filter (fun l ↦ x < l ∧ l < y) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    exact fun hxl hly ↦ (not_le.mpr hxl) (h.le_of_lt hly)
  unfold jwCreation jwAnnihilation creation annihilation
  rw [S.jwString_of_lt τ h.lt, hempty, jwStringOn_empty, mul_one]
  simp only [Function.comp_apply]
  have hc := (S.commute_jwString_matterEmb τ (le_refl x) ((S.matter x).ψdag a)).eq
  calc S.jwString τ x * S.matterEmb x ((S.matter x).ψdag a) *
        (S.jwString τ x * S.matterEmb x (τ x) * S.matterEmb y ((S.matter y).ψ b))
      = S.jwString τ x * (S.matterEmb x ((S.matter x).ψdag a) * S.jwString τ x) *
          (S.matterEmb x (τ x) * S.matterEmb y ((S.matter y).ψ b)) := by noncomm_ring
    _ = S.jwString τ x * S.jwString τ x *
          (S.matterEmb x ((S.matter x).ψdag a) * S.matterEmb x (τ x)) *
          S.matterEmb y ((S.matter y).ψ b) := by rw [← hc]; noncomm_ring
    _ = _ := by rw [S.jwString_mul_self τ hτ, one_mul, ← map_mul]

end Order

end GaugeSystem

end LGT
