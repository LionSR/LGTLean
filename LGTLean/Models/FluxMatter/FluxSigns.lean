/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SignForm
import LGTLean.Models.FluxMatter.GroundState

/-!
# Local signs for `U(1)` gauge theory with fermions

In the basis of occupations and fluxes the Hamiltonian of `U(1)` gauge theory with fermions on a
finite lattice is a diagonal operator plus weighted permutations (`LGT.FluxMatter.hopData`). The
amplitude of a hop from `src e` to `dst e` contains the sign
`Π_{w < dst e} (-1)^{n'_w} Π_{w < src e} (-1)^{n_w}` of the Jordan–Wigner strings, which depends on
occupations far from the link. This module multiplies the basis states by signs `θ(x) = ±1` that
depend on the fluxes, after which on the configurations with given static charges the sign of every
hop depends only on the fluxes of the links that meet `e`, and the plaquette terms get signs that
depend on the links that meet the plaquette (`LGT.FluxMatter.isFluxSign`).

*The argument.* By Gauss' law `n_w = (div x)_w + s_w`, so that the sign of the hop is, up to a
constant, `(-1)` to the power `Σ_{w < u} (div δ)_u (div x)_w`, where `δ` is the change of the flux.
This is the change of the quadratic form `LGT.Lattice.signForm` up to a local term
(`LGT.Lattice.even_signForm_add`). For a plaquette the change of the flux has no divergence.

That fermions can be eliminated from a lattice gauge theory by a unitary transformation that leaves
local interactions, with signs depending on the electric fluxes near a link, is due to Zohar and
Cirac, arXiv:1805.05347. Here the statement is proved for the configurations of the flux basis on an
arbitrary finite lattice, with arbitrary static charges.

## Main definitions

* `LGT.FluxMatter.IsFluxSign` — signs of the basis states that make the signs of the terms local.
* `LGT.FluxMatter.fluxSign`, `LGT.FluxMatter.localSign` — the signs of this module.

## Main results

* `LGT.FluxMatter.isFluxSign` — **the signs of the fermions become local**.
-/

open Finset

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail

variable {V E : Type*} [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  (Λ : Lattice V E) {P : Type*} (plaq : P → Σ x : V, Λ.Path x x)

/-- **Signs of the basis states that make the signs of the Hamiltonian local** on the configurations
with static charges `s`: after multiplication of the basis state with fluxes `x` by `θ(x)`, the term
`k` has the sign `σ_k(x)`, which depends on the fluxes of the links in `N_k`. -/
structure IsFluxSign (s : V → ℤ) (θ : (E → ℤ) → ℂ) (σ : P ⊕ E → (E → ℤ) → ℂ)
    (N : P ⊕ E → Finset E) : Prop where
  norm_phase : ∀ x, ‖θ x‖ = 1
  norm_sign : ∀ k x, ‖σ k x‖ = 1
  plaquette : ∀ p x, θ x = σ (.inl p) x * θ (x + (plaq p).2.flow)
  hop : ∀ e c, staticCharge Λ c = s → c.1 (Λ.src e) = true → c.1 (Λ.dst e) = false →
    θ c.2 * hopSign (Λ.dst e) (Λ.src e) c.1 = σ (.inr e) c.2 * θ (c.2 + Pi.single e (-1))
  isLocal : ∀ k x y, (∀ e ∈ N k, x e = y e) → σ k x = σ k y

/-- **The sign of a configuration of fluxes**: `(-1)^{q(x)}` with the quadratic form
`LGT.Lattice.signForm`. -/
def fluxSign (r : E → ℕ) (x : E → ℤ) : ℂ := (-1) ^ Λ.signForm r x

/-- The change of the fluxes by the term `k`. -/
def fluxChange (k : P ⊕ E) : E → ℤ :=
  Sum.elim (fun p ↦ (plaq p).2.flow) (fun e ↦ Pi.single e (-1)) k

/-- **The local signs** of the terms of the Hamiltonian. -/
def localSign (s : V → ℤ) (r : E → ℕ) (k : P ⊕ E) (x : E → ℤ) : ℂ :=
  (-1) ^ (Λ.signForm r (fluxChange Λ plaq k) + Λ.signShift r (fluxChange Λ plaq k) x +
    Sum.elim (fun _ ↦ 0) (fun e ↦ (∑ w with w < Λ.src e, s w) + (∑ w with w < Λ.dst e, s w) +
      if Λ.src e < Λ.dst e then 1 else 0) k)

/-- The links that have a vertex in common with a link that the term `k` changes. -/
def touching (k : P ⊕ E) : Finset E :=
  univ.filter fun f ↦ ∃ e, fluxChange Λ plaq k e ≠ 0 ∧ Λ.Touch e f

variable {Λ plaq}

/-- Powers of `-1` depend on the parity of the exponent. -/
private theorem neg_one_zpow_congr {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]

private theorem norm_neg_one_zpow (a : ℤ) : ‖(-1 : ℂ) ^ a‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

omit [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
/-- A parity string as a power of `-1`. -/
theorem paritySign_eq_zpow (S : Finset V) (occ : V → Bool) :
    paritySign ℂ S occ = (-1) ^ ∑ w ∈ S, occNum occ w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [paritySign]
  | insert a S ha ih =>
    rw [paritySign, prod_insert ha, sum_insert ha, zpow_add₀ (by norm_num), ← ih, paritySign]
    congr 1
    rw [occNum]
    split_ifs <;> simp

omit [DecidableEq E] in
/-- **The sign of a hop as a power of `-1`.** -/
theorem hopSign_eq_zpow {x y : V} (hxy : x ≠ y) {occ : V → Bool} (hy : occ y = true)
    (hx : occ x = false) : hopSign x y occ = (-1) ^ ((∑ w with w < x, occNum occ w) +
      (∑ w with w < y, occNum occ w) + if y < x then 1 else 0) := by
  have h1 : ∀ w, occNum (hopCfg x y occ) w =
      occNum occ w + (if w = x then 1 else 0) - if w = y then 1 else 0 := fun w ↦ by
    rw [hopCfg, occNum, occNum]
    by_cases h2 : w = x
    · subst h2
      simp [hx, hxy]
    · by_cases h3 : w = y
      · subst h3
        simp [hy, h2]
      · simp [h2, h3]
  have h2 : ∑ w with w < x, occNum (hopCfg x y occ) w =
      (∑ w with w < x, occNum occ w) - if y < x then 1 else 0 := by
    simp only [h1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and,
      lt_self_iff_false, ite_false, add_zero]
  rw [hopSign, paritySign_eq_zpow, paritySign_eq_zpow, h2, ← zpow_add₀ (by norm_num)]
  refine neg_one_zpow_congr ⟨-if y < x then 1 else 0, ?_⟩
  ring

/-- **The signs of the fermions become local**: for every order of the links the signs
`LGT.FluxMatter.fluxSign` of the basis states turn the signs of the Hamiltonian on the
configurations with static charges `s` into `LGT.FluxMatter.localSign`, which depend on the fluxes
of the links that meet the links of the term. For the elimination of fermions from lattice gauge
theories see Zohar and Cirac, arXiv:1805.05347. -/
theorem isFluxSign (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (s : V → ℤ) {r : E → ℕ}
    (hr : Function.Injective r) :
    IsFluxSign Λ plaq s (fluxSign Λ r) (localSign Λ plaq s r) (touching Λ plaq) where
  norm_phase x := norm_neg_one_zpow _
  norm_sign k x := norm_neg_one_zpow _
  plaquette p x := by
    obtain ⟨a, ha⟩ := Lattice.even_signForm_add (Λ := Λ) hr x (plaq p).2.flow
    rw [Lattice.orderForm_eq_zero (plaq p).2.divergence_flow_loop] at ha
    rw [fluxSign, fluxSign, localSign, ← zpow_add₀ (by norm_num)]
    simp only [fluxChange, Sum.elim_inl]
    refine neg_one_zpow_congr ⟨-(a + Λ.signForm r (plaq p).2.flow +
      Λ.signShift r (plaq p).2.flow x), ?_⟩
    linear_combination -ha
  hop e c hc h1 h2 := by
    obtain ⟨a, ha⟩ := Lattice.even_signForm_add (Λ := Λ) hr c.2 (Pi.single e (-1))
    rw [Lattice.orderForm_single] at ha
    have h3 : ∀ y : V, ∑ w with w < y, occNum c.1 w =
        (∑ w with w < y, Λ.divergence c.2 w) + ∑ w with w < y, s w := fun y ↦ by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w _ ↦ staticCharge_eq_iff.1 hc w
    rw [hopSign_eq_zpow (hΛ e).symm h1 h2, fluxSign, fluxSign, localSign,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), h3, h3]
    simp only [fluxChange, Sum.elim_inr]
    refine neg_one_zpow_congr ⟨(∑ w with w < Λ.src e, Λ.divergence c.2 w) -
      (a + Λ.signForm r (Pi.single e (-1)) + Λ.signShift r (Pi.single e (-1)) c.2), ?_⟩
    linear_combination -ha
  isLocal k x y h := by
    rw [localSign, localSign, Lattice.signShift_congr fun f hf ↦
      h f (mem_filter.2 ⟨mem_univ f, hf⟩)]

end FluxMatter

end LGT
