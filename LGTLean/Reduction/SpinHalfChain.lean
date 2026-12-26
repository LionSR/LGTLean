/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Fermions of spin one half on a chain, coupled one after the other

A multiplet of spin `d / 2` of the first vertices of a chain is written as one vector with the help
of two bosons `x`, `y`: a homogeneous polynomial of the degree `d` with coefficients in the states
of the fermions. A vertex with one fermion is added with a higher or a lower spin by

`A_v = x c†_{v↑} + y c†_{v↓}`   and   `B_v = ∂_y c†_{v↑} - ∂_x c†_{v↓}`,

and a vertex with two fermions by `S_v = c†_{v↑} c†_{v↓}`. This file has the relations of these
operators with the hop `T_{uv} = Σ_σ c†_{uσ} c_{vσ}`, in any ring. They have no square roots and no
symbols of the coupling of angular momenta.

The statements mention no gauge theory; the file moves to QICLean.
-/

namespace LGT

namespace SpinHalfChain

variable {𝒜 : Type*} [Ring 𝒜] {V : Type*}

/-- Two bosons `x`, `y` with their derivatives, and fermions `p v = c†_{v↑}`, `q v = c†_{v↓}` with
the annihilation operators `P v`, `Q v`, which commute with the bosons. -/
structure Relations (x y dx dy : 𝒜) (p q P Q : V → 𝒜) : Prop where
  x_y : x * y = y * x
  dx_dy : dx * dy = dy * dx
  dx_x : dx * x = x * dx + 1
  dy_y : dy * y = y * dy + 1
  dx_y : dx * y = y * dx
  dy_x : dy * x = x * dy
  p_sq : ∀ v, p v * p v = 0
  q_sq : ∀ v, q v * q v = 0
  p_p : ∀ u v, p u * p v = -(p v * p u)
  q_q : ∀ u v, q u * q v = -(q v * q u)
  q_p : ∀ u v, q u * p v = -(p v * q u)
  P_p : ∀ v, P v * p v = 1 - p v * P v
  Q_q : ∀ v, Q v * q v = 1 - q v * Q v
  P_p_ne : ∀ u v, u ≠ v → P u * p v = -(p v * P u)
  Q_q_ne : ∀ u v, u ≠ v → Q u * q v = -(q v * Q u)
  P_q : ∀ u v, P u * q v = -(q v * P u)
  Q_p : ∀ u v, Q u * p v = -(p v * Q u)
  boson : ∀ v, ∀ b ∈ ({x, y, dx, dy} : Set 𝒜), ∀ f ∈ ({p v, q v, P v, Q v} : Set 𝒜), f * b = b * f

/-- The vertex `v` with one fermion and a higher spin. -/
def up (x y : 𝒜) (p q : V → 𝒜) (v : V) : 𝒜 := x * p v + y * q v

/-- The vertex `v` with one fermion and a lower spin. -/
def down (dx dy : 𝒜) (p q : V → 𝒜) (v : V) : 𝒜 := dy * p v - dx * q v

/-- The vertex `v` with two fermions. -/
def pair (p q : V → 𝒜) (v : V) : 𝒜 := p v * q v

/-- The hop from `v` to `u`. -/
def hop (p q P Q : V → 𝒜) (u v : V) : 𝒜 := p u * P v + q u * Q v

/-- The degree of the polynomial, twice the spin. -/
def degree (x y dx dy : 𝒜) : 𝒜 := x * dx + y * dy

/-- Two fermions at different vertices without spin. -/
def bond (p q : V → 𝒜) (u v : V) : 𝒜 := p u * q v - q u * p v

namespace Relations

variable {x y dx dy : 𝒜} {p q P Q : V → 𝒜} (h : Relations x y dx dy p q P Q)
include h

theorem p_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) : p v * b = b * p v :=
  h.boson v b hb _ (by simp)

theorem q_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) : q v * b = b * q v :=
  h.boson v b hb _ (by simp)

theorem P_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) : P v * b = b * P v :=
  h.boson v b hb _ (by simp)

theorem Q_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) : Q v * b = b * Q v :=
  h.boson v b hb _ (by simp)

omit h in
/-- The product of two operators that are linear in the bosons and in the fermions. -/
theorem mul_mul_mul {a b f g : 𝒜} (hfb : f * b = b * f) : a * f * (b * g) = a * b * (f * g) := by
  rw [mul_assoc, ← mul_assoc f, hfb, mul_assoc b, ← mul_assoc]

theorem hop_p (u v : V) : hop p q P Q u v * p v = p v * hop p q P Q u v + p u := by
  have h1 : p u * P v * p v = p v * (p u * P v) + p u := by
    rw [mul_assoc, h.P_p, mul_sub, mul_one, ← mul_assoc, h.p_p u v]
    noncomm_ring
  have h2 : q u * Q v * p v = p v * (q u * Q v) := by
    rw [mul_assoc, h.Q_p, mul_neg, ← mul_assoc, h.q_p, ← mul_assoc]
    noncomm_ring
  rw [hop, add_mul, h1, h2, mul_add]
  abel

theorem hop_q (u v : V) : hop p q P Q u v * q v = q v * hop p q P Q u v + q u := by
  have h1 : q u * Q v * q v = q v * (q u * Q v) + q u := by
    rw [mul_assoc, h.Q_q, mul_sub, mul_one, ← mul_assoc, h.q_q u v]
    noncomm_ring
  have h2 : p u * P v * q v = q v * (p u * P v) := by
    rw [mul_assoc, h.P_q, mul_neg, ← mul_assoc, ← mul_assoc, h.q_p]
    noncomm_ring
  rw [hop, add_mul, h1, h2, mul_add]
  abel

theorem hop_p_ne {u v w : V} (hw : v ≠ w) :
    hop p q P Q u v * p w = p w * hop p q P Q u v := by
  have h1 : p u * P v * p w = p w * (p u * P v) := by
    rw [mul_assoc, h.P_p_ne v w hw, mul_neg, ← mul_assoc, h.p_p u w]
    noncomm_ring
  have h2 : q u * Q v * p w = p w * (q u * Q v) := by
    rw [mul_assoc, h.Q_p, mul_neg, ← mul_assoc, h.q_p]
    noncomm_ring
  rw [hop, add_mul, h1, h2, mul_add]

theorem hop_q_ne {u v w : V} (hw : v ≠ w) :
    hop p q P Q u v * q w = q w * hop p q P Q u v := by
  have h1 : q u * Q v * q w = q w * (q u * Q v) := by
    rw [mul_assoc, h.Q_q_ne v w hw, mul_neg, ← mul_assoc, h.q_q u w]
    noncomm_ring
  have h2 : p u * P v * q w = q w * (p u * P v) := by
    rw [mul_assoc, h.P_q, mul_neg, ← mul_assoc, ← mul_assoc, h.q_p]
    noncomm_ring
  rw [hop, add_mul, h1, h2, mul_add]

theorem hop_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (u v : V) :
    hop p q P Q u v * b = b * hop p q P Q u v := by
  rw [hop, add_mul, mul_assoc, h.P_b hb, ← mul_assoc, h.p_b hb, mul_assoc (q u), h.Q_b hb,
    ← mul_assoc (q u), h.q_b hb]
  noncomm_ring

/-! ### The hop past the operators of the vertices -/

theorem hop_up (u v : V) : hop p q P Q u v * up x y p q v =
    up x y p q v * hop p q P Q u v + up x y p q u := by
  rw [up, mul_add, ← mul_assoc, h.hop_b (by simp), mul_assoc, h.hop_p, ← mul_assoc _ y,
    h.hop_b (by simp), mul_assoc y, h.hop_q, up]
  noncomm_ring

theorem hop_down (u v : V) : hop p q P Q u v * down dx dy p q v =
    down dx dy p q v * hop p q P Q u v + down dx dy p q u := by
  rw [down, mul_sub, ← mul_assoc, h.hop_b (by simp), mul_assoc, h.hop_p, ← mul_assoc _ dx,
    h.hop_b (by simp), mul_assoc dx, h.hop_q, down]
  noncomm_ring

theorem hop_pair (u v : V) : hop p q P Q u v * pair p q v =
    pair p q v * hop p q P Q u v + bond p q u v := by
  rw [pair, ← mul_assoc, h.hop_p, add_mul, mul_assoc, h.hop_q, bond, h.q_p u v]
  noncomm_ring

theorem hop_up_ne {u v w : V} (hw : v ≠ w) :
    hop p q P Q u v * up x y p q w = up x y p q w * hop p q P Q u v := by
  rw [up, mul_add, ← mul_assoc, h.hop_b (by simp), mul_assoc, h.hop_p_ne hw, ← mul_assoc _ y,
    h.hop_b (by simp), mul_assoc y, h.hop_q_ne hw]
  noncomm_ring

theorem hop_down_ne {u v w : V} (hw : v ≠ w) :
    hop p q P Q u v * down dx dy p q w = down dx dy p q w * hop p q P Q u v := by
  rw [down, mul_sub, ← mul_assoc, h.hop_b (by simp), mul_assoc, h.hop_p_ne hw, ← mul_assoc _ dx,
    h.hop_b (by simp), mul_assoc dx, h.hop_q_ne hw]
  noncomm_ring

theorem hop_pair_ne {u v w : V} (hw : v ≠ w) :
    hop p q P Q u v * pair p q w = pair p q w * hop p q P Q u v := by
  rw [pair, ← mul_assoc, h.hop_p_ne hw, mul_assoc, h.hop_q_ne hw, mul_assoc]

/-! ### Two vertices -/

/-- **A bond without spin** in terms of the two ways through a higher and through a lower spin. -/
theorem bond_mul_degree (u v : V) : down dx dy p q v * up x y p q u -
    up x y p q v * down dx dy p q u = bond p q u v * (degree x y dx dy + 1) := by
  have e1 : down dx dy p q v * up x y p q u = dy * x * (p v * p u) + dy * y * (p v * q u) -
      dx * x * (q v * p u) - dx * y * (q v * q u) := by
    rw [down, up, sub_mul, mul_add, mul_add, mul_mul_mul (h.p_b (by simp) v),
      mul_mul_mul (h.p_b (by simp) v), mul_mul_mul (h.q_b (by simp) v),
      mul_mul_mul (h.q_b (by simp) v)]
    abel
  have e2 : up x y p q v * down dx dy p q u = x * dy * (p v * p u) - x * dx * (p v * q u) +
      y * dy * (q v * p u) - y * dx * (q v * q u) := by
    rw [down, up, add_mul, mul_sub, mul_sub, mul_mul_mul (h.p_b (by simp) v),
      mul_mul_mul (h.p_b (by simp) v), mul_mul_mul (h.q_b (by simp) v),
      mul_mul_mul (h.q_b (by simp) v)]
    abel
  have hc : ∀ {b f g : 𝒜}, f * b = b * f → g * b = b * g → f * g * b = b * (f * g) :=
    fun {b f g} hf hg ↦ by rw [mul_assoc, hg, ← mul_assoc, hf, mul_assoc]
  have hd : ∀ f ∈ ({p u, q u, p v, q v} : Set 𝒜), f * degree x y dx dy = degree x y dx dy * f := by
    have key : ∀ f : 𝒜, (∀ b ∈ ({x, y, dx, dy} : Set 𝒜), f * b = b * f) →
        f * degree x y dx dy = degree x y dx dy * f := fun f hf ↦ by
      rw [degree, mul_add, ← mul_assoc, hf x (by simp), mul_assoc, hf dx (by simp), ← mul_assoc f,
        hf y (by simp), mul_assoc y, hf dy (by simp)]
      noncomm_ring
    rintro f (rfl | rfl | rfl | rfl)
    exacts [key _ fun b hb ↦ h.p_b hb u, key _ fun b hb ↦ h.q_b hb u,
      key _ fun b hb ↦ h.p_b hb v, key _ fun b hb ↦ h.q_b hb v]
  have e3 : bond p q u v * (degree x y dx dy + 1) =
      (degree x y dx dy + 1) * (p v * q u - q v * p u) := by
    have h1 : bond p q u v = p v * q u - q v * p u := by
      rw [bond, h.q_p u v, h.q_p v u]
      abel
    rw [h1, mul_add, mul_one, sub_mul, hc (hd _ (by simp)) (hd _ (by simp)),
      hc (hd _ (by simp)) (hd _ (by simp))]
    noncomm_ring
  rw [e1, e2, e3, h.dy_x, h.dy_y, h.dx_x, h.dx_y, degree]
  noncomm_ring

omit h in
theorem f_mul_degree {f : 𝒜} (hf : ∀ b ∈ ({x, y, dx, dy} : Set 𝒜), f * b = b * f) :
    f * degree x y dx dy = degree x y dx dy * f := by
  rw [degree, mul_add, ← mul_assoc, hf x (by simp), mul_assoc, hf dx (by simp), ← mul_assoc f,
    hf y (by simp), mul_assoc y, hf dy (by simp)]
  noncomm_ring

theorem pair_mul_degree (v : V) :
    pair p q v * degree x y dx dy = degree x y dx dy * pair p q v := by
  rw [pair, mul_assoc, f_mul_degree fun b hb ↦ h.q_b hb v, ← mul_assoc,
    f_mul_degree fun b hb ↦ h.p_b hb v, mul_assoc]

theorem degree_mul_up (v : V) :
    degree x y dx dy * up x y p q v = up x y p q v * (degree x y dx dy + 1) := by
  have h1 : degree x y dx dy * x = x * (degree x y dx dy + 1) := by
    rw [degree, add_mul, mul_assoc, h.dx_x, mul_assoc, h.dy_x, ← mul_assoc y, ← h.x_y]
    noncomm_ring
  have h2 : degree x y dx dy * y = y * (degree x y dx dy + 1) := by
    rw [degree, add_mul, mul_assoc, h.dx_y, mul_assoc y, h.dy_y, ← mul_assoc x, h.x_y]
    noncomm_ring
  rw [up, mul_add, ← mul_assoc, h1, ← mul_assoc _ y, h2, add_mul, mul_assoc, mul_assoc, mul_assoc x,
    mul_assoc y, mul_add (p v), mul_add (q v), f_mul_degree fun b hb ↦ h.p_b hb v,
    f_mul_degree fun b hb ↦ h.q_b hb v]
  noncomm_ring

theorem degree_mul_down (v : V) :
    degree x y dx dy * down dx dy p q v + down dx dy p q v =
      down dx dy p q v * degree x y dx dy := by
  have h1 : degree x y dx dy * dx + dx = dx * degree x y dx dy := by
    rw [degree, mul_add, ← mul_assoc dx, h.dx_x, ← mul_assoc dx, h.dx_y, add_mul, mul_assoc y dy,
      ← h.dx_dy]
    noncomm_ring
  have h2 : degree x y dx dy * dy + dy = dy * degree x y dx dy := by
    rw [degree, mul_add, ← mul_assoc dy, h.dy_x, ← mul_assoc dy, h.dy_y, add_mul, mul_assoc x dx,
      h.dx_dy]
    noncomm_ring
  have h3 := f_mul_degree fun b hb ↦ h.p_b hb v
  have h4 := f_mul_degree fun b hb ↦ h.q_b hb v
  calc _ = (degree x y dx dy * dy + dy) * p v - (degree x y dx dy * dx + dx) * q v := by
        rw [down]; noncomm_ring
    _ = dy * (degree x y dx dy * p v) - dx * (degree x y dx dy * q v) := by
        rw [h1, h2]; noncomm_ring
    _ = _ := by rw [← h3, ← h4, down]; noncomm_ring

theorem down_mul_up (v : V) :
    down dx dy p q v * up x y p q v = pair p q v * (degree x y dx dy + 2) := by
  rw [mul_add, h.pair_mul_degree, down, up, sub_mul, mul_add, mul_add,
    mul_mul_mul (h.p_b (by simp) v), mul_mul_mul (h.p_b (by simp) v),
    mul_mul_mul (h.q_b (by simp) v), mul_mul_mul (h.q_b (by simp) v), h.p_sq, h.q_sq, h.q_p,
    h.dy_y, h.dx_x, pair, degree]
  noncomm_ring

theorem up_mul_down (v : V) :
    up x y p q v * down dx dy p q v = -(pair p q v * degree x y dx dy) := by
  rw [h.pair_mul_degree, down, up, add_mul, mul_sub, mul_sub,
    mul_mul_mul (h.p_b (by simp) v), mul_mul_mul (h.p_b (by simp) v),
    mul_mul_mul (h.q_b (by simp) v), mul_mul_mul (h.q_b (by simp) v), h.p_sq, h.q_sq, h.q_p,
    pair, degree]
  noncomm_ring

theorem up_mul_up (v : V) : up x y p q v * up x y p q v = 0 := by
  rw [up, add_mul, mul_add, mul_add, mul_mul_mul (h.p_b (by simp) v),
    mul_mul_mul (h.p_b (by simp) v), mul_mul_mul (h.q_b (by simp) v),
    mul_mul_mul (h.q_b (by simp) v), h.p_sq, h.q_sq, h.q_p, h.x_y]
  noncomm_ring

theorem down_mul_down (v : V) : down dx dy p q v * down dx dy p q v = 0 := by
  rw [down, sub_mul, mul_sub, mul_sub, mul_mul_mul (h.p_b (by simp) v),
    mul_mul_mul (h.p_b (by simp) v), mul_mul_mul (h.q_b (by simp) v),
    mul_mul_mul (h.q_b (by simp) v), h.p_sq, h.q_sq, h.q_p, h.dx_dy]
  noncomm_ring

theorem pair_mul_p (u v : V) : pair p q u * p v = p v * pair p q u := by
  rw [pair, mul_assoc, h.q_p, mul_neg, ← mul_assoc, h.p_p u v]
  noncomm_ring

theorem pair_mul_q (u v : V) : pair p q u * q v = q v * pair p q u := by
  rw [pair, mul_assoc, h.q_q u v, mul_neg, ← mul_assoc, ← mul_assoc, h.q_p v u]
  noncomm_ring

theorem pair_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) :
    pair p q v * b = b * pair p q v := by
  rw [pair, mul_assoc, h.q_b hb, ← mul_assoc, h.p_b hb, mul_assoc]

theorem pair_mul_up (u v : V) : pair p q u * up x y p q v = up x y p q v * pair p q u := by
  rw [up, mul_add, ← mul_assoc, h.pair_b (by simp), mul_assoc, h.pair_mul_p, ← mul_assoc _ y,
    h.pair_b (by simp), mul_assoc y, h.pair_mul_q]
  noncomm_ring

theorem pair_mul_down (u v : V) :
    pair p q u * down dx dy p q v = down dx dy p q v * pair p q u := by
  rw [down, mul_sub, ← mul_assoc, h.pair_b (by simp), mul_assoc, h.pair_mul_p, ← mul_assoc _ dx,
    h.pair_b (by simp), mul_assoc dx, h.pair_mul_q]
  noncomm_ring

theorem pair_mul_p_self (v : V) : pair p q v * p v = 0 := by
  rw [h.pair_mul_p, pair, ← mul_assoc, h.p_sq, zero_mul]

theorem pair_mul_q_self (v : V) : pair p q v * q v = 0 := by
  rw [pair, mul_assoc, h.q_sq, mul_zero]

theorem up_mul_pair (v : V) : up x y p q v * pair p q v = 0 := by
  rw [← h.pair_mul_up, up, mul_add, ← mul_assoc, h.pair_b (by simp), mul_assoc, h.pair_mul_p_self,
    ← mul_assoc, h.pair_b (by simp), mul_assoc, h.pair_mul_q_self, mul_zero, mul_zero, add_zero]

theorem down_mul_pair (v : V) : down dx dy p q v * pair p q v = 0 := by
  rw [← h.pair_mul_down, down, mul_sub, ← mul_assoc, h.pair_b (by simp), mul_assoc,
    h.pair_mul_p_self, ← mul_assoc, h.pair_b (by simp), mul_assoc, h.pair_mul_q_self, mul_zero,
    mul_zero, sub_zero]

theorem bond_mul_p (u v : V) : bond p q u v * p u = -(pair p q u * p v) := by
  have h1 : p u * q v * p u = 0 := by
    rw [mul_assoc, h.q_p, mul_neg, ← mul_assoc, h.p_sq, zero_mul, neg_zero]
  have h2 : q u * p v * p u = p u * q u * p v := by
    rw [mul_assoc, h.p_p v u, mul_neg, ← mul_assoc, h.q_p]
    noncomm_ring
  rw [bond, sub_mul, h1, h2, pair, zero_sub]

theorem bond_mul_q (u v : V) : bond p q u v * q u = -(pair p q u * q v) := by
  have h1 : q u * p v * q u = 0 := by
    have h3 : p v * q u = -(q u * p v) := by rw [h.q_p, neg_neg]
    rw [mul_assoc, h3, mul_neg, ← mul_assoc, h.q_sq, zero_mul, neg_zero]
  have h2 : p u * q v * q u = -(p u * q u * q v) := by
    rw [mul_assoc, h.q_q v u, mul_neg, ← mul_assoc]
  rw [bond, sub_mul, h1, h2, pair, sub_zero]

theorem bond_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (u v : V) :
    bond p q u v * b = b * bond p q u v := by
  rw [bond, sub_mul, mul_assoc, h.q_b hb, ← mul_assoc, h.p_b hb, mul_assoc (q u), h.p_b hb,
    ← mul_assoc (q u), h.q_b hb]
  noncomm_ring

/-- **A bond at a vertex with one fermion** leaves the pair there and the fermion at the other
vertex. -/
theorem bond_mul_up (u v : V) : bond p q u v * up x y p q u = -(up x y p q v * pair p q u) := by
  have h1 : bond p q u v * up x y p q u = x * (bond p q u v * p u) + y * (bond p q u v * q u) := by
    rw [up, mul_add, ← mul_assoc, h.bond_b (by simp), ← mul_assoc _ y, h.bond_b (by simp)]
    noncomm_ring
  rw [h1, h.bond_mul_p, h.bond_mul_q, h.pair_mul_p, h.pair_mul_q, up]
  noncomm_ring

theorem bond_mul_down (u v : V) :
    bond p q u v * down dx dy p q u = -(down dx dy p q v * pair p q u) := by
  have h1 : bond p q u v * down dx dy p q u =
      dy * (bond p q u v * p u) - dx * (bond p q u v * q u) := by
    rw [down, mul_sub, ← mul_assoc, h.bond_b (by simp), ← mul_assoc _ dx, h.bond_b (by simp)]
    noncomm_ring
  rw [h1, h.bond_mul_p, h.bond_mul_q, h.pair_mul_p, h.pair_mul_q, down]
  noncomm_ring

theorem bond_mul_pair (u v : V) : bond p q u v * pair p q u = 0 := by
  have h1 : bond p q u v * pair p q u = -(pair p q u * (p v * q u)) := by
    rw [pair, ← mul_assoc, h.bond_mul_p, pair]
    noncomm_ring
  have h3 : p v * q u = -(q u * p v) := by rw [h.q_p, neg_neg]
  rw [h1, h3, mul_neg, ← mul_assoc, h.pair_mul_q_self, zero_mul, neg_zero, neg_zero]

end Relations

/-! ### The charges -/

/-- The charge `S₊ = c†_↑ c_↓` of a vertex. -/
def raise (p Q : V → 𝒜) (v : V) : 𝒜 := p v * Q v

/-- The charge `S₋ = c†_↓ c_↑` of a vertex. -/
def lower (q P : V → 𝒜) (v : V) : 𝒜 := q v * P v

/-- The charge `2 S_z = c†_↑ c_↑ - c†_↓ c_↓` of a vertex. -/
def weight (p q P Q : V → 𝒜) (v : V) : 𝒜 := p v * P v - q v * Q v

/-- The number of fermions of a vertex. -/
def number (p q P Q : V → 𝒜) (v : V) : 𝒜 := p v * P v + q v * Q v

namespace Relations

variable {x y dx dy : 𝒜} {p q P Q : V → 𝒜}

/-- A product of two fermion operators commutes with the bosons. -/
theorem mul_b {f g b : 𝒜} (hf : f * b = b * f) (hg : g * b = b * g) : f * g * b = b * (f * g) := by
  rw [mul_assoc, hg, ← mul_assoc, hf, mul_assoc]

/-- The charges of a vertex commute with the creation operators of another vertex. -/
theorem pair_ne_p {f g : 𝒜} {w : V} (hf : f * p w = -(p w * f)) (hg : g * p w = -(p w * g)) :
    f * g * p w = p w * (f * g) := by
  rw [mul_assoc, hg, mul_neg, ← mul_assoc, hf]
  noncomm_ring

/-- An operator `r` of a vertex that acts on the creation operators of the vertex as on a doublet,
together with an operator `β` of the bosons, commutes with the operators that add the vertex. -/
theorem add_mul_up {r β : 𝒜} {v : V} {a₁ a₂ b₁ b₂ : 𝒜}
    (hrx : r * x = x * r) (hry : r * y = y * r) (hrp : r * p v = p v * r + a₁)
    (hrq : r * q v = q v * r + a₂) (hβp : p v * β = β * p v) (hβq : q v * β = β * q v)
    (hβx : β * x = x * β + b₁) (hβy : β * y = y * β + b₂)
    (hz : x * a₁ + y * a₂ + (b₁ * p v + b₂ * q v) = 0) :
    (r + β) * up x y p q v = up x y p q v * (r + β) := by
  have h1 : r * up x y p q v = up x y p q v * r + (x * a₁ + y * a₂) := by
    rw [up, mul_add, ← mul_assoc, hrx, mul_assoc, hrp, ← mul_assoc r, hry, mul_assoc y, hrq]
    noncomm_ring
  have h2 : β * up x y p q v = up x y p q v * β + (b₁ * p v + b₂ * q v) := by
    rw [up, mul_add, ← mul_assoc, hβx, ← mul_assoc, hβy, add_mul, add_mul, add_mul (x * p v),
      mul_assoc x β, ← hβp, mul_assoc y β, ← hβq]
    noncomm_ring
  rw [add_mul, h1, h2, mul_add, add_add_add_comm, hz, add_zero]

theorem add_mul_down {r β : 𝒜} {v : V} {a₁ a₂ b₁ b₂ : 𝒜}
    (hrx : r * dx = dx * r) (hry : r * dy = dy * r) (hrp : r * p v = p v * r + a₁)
    (hrq : r * q v = q v * r + a₂) (hβp : p v * β = β * p v) (hβq : q v * β = β * q v)
    (hβx : β * dx = dx * β + b₁) (hβy : β * dy = dy * β + b₂)
    (hz : dy * a₁ - dx * a₂ + (b₂ * p v - b₁ * q v) = 0) :
    (r + β) * down dx dy p q v = down dx dy p q v * (r + β) := by
  have h1 : r * down dx dy p q v = down dx dy p q v * r + (dy * a₁ - dx * a₂) := by
    rw [down, mul_sub, ← mul_assoc, hry, mul_assoc, hrp, ← mul_assoc r, hrx, mul_assoc dx, hrq]
    noncomm_ring
  have h2 : β * down dx dy p q v = down dx dy p q v * β + (b₂ * p v - b₁ * q v) := by
    rw [down, mul_sub, ← mul_assoc, hβy, ← mul_assoc, hβx, add_mul, add_mul, sub_mul (dy * p v),
      mul_assoc dy β, ← hβp, mul_assoc dx β, ← hβq]
    noncomm_ring
  rw [add_mul, h1, h2, mul_add, add_add_add_comm, hz, add_zero]

theorem add_mul_pair {r β : 𝒜} {v : V} {a₁ a₂ : 𝒜} (hrp : r * p v = p v * r + a₁)
    (hrq : r * q v = q v * r + a₂) (hβp : p v * β = β * p v) (hβq : q v * β = β * q v)
    (hz : p v * a₂ + a₁ * q v = 0) :
    (r + β) * pair p q v = pair p q v * (r + β) := by
  have h1 : r * pair p q v = pair p q v * r + (p v * a₂ + a₁ * q v) := by
    rw [pair, ← mul_assoc, hrp, add_mul, mul_assoc, hrq]
    noncomm_ring
  have h2 : pair p q v * β = β * pair p q v := by rw [pair, mul_b hβp hβq]
  rw [add_mul, h1, hz, add_zero, ← h2, mul_add]

variable (h : Relations x y dx dy p q P Q)
include h

theorem raise_mul_p (v : V) : raise p Q v * p v = p v * raise p Q v := by
  simp only [raise, mul_assoc, h.Q_p, mul_neg]
  simp only [← mul_assoc, h.p_sq, zero_mul, neg_zero]

theorem raise_mul_q (v : V) : raise p Q v * q v = q v * raise p Q v + p v := by
  rw [raise, mul_assoc, h.Q_q, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, h.q_p]
  noncomm_ring

theorem lower_mul_q (v : V) : lower q P v * q v = q v * lower q P v := by
  simp only [lower, mul_assoc, h.P_q, mul_neg]
  simp only [← mul_assoc, h.q_sq, zero_mul, neg_zero]

theorem lower_mul_p (v : V) : lower q P v * p v = p v * lower q P v + q v := by
  rw [lower, mul_assoc, h.P_p, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, h.q_p]
  noncomm_ring

theorem occ_p_mul_p (v : V) : p v * P v * p v = p v * (p v * P v) + p v := by
  rw [mul_assoc, h.P_p, mul_sub, mul_one, ← mul_assoc, h.p_sq]
  noncomm_ring

theorem occ_q_mul_q (v : V) : q v * Q v * q v = q v * (q v * Q v) + q v := by
  rw [mul_assoc, h.Q_q, mul_sub, mul_one, ← mul_assoc, h.q_sq]
  noncomm_ring

theorem occ_p_mul_q (v : V) : p v * P v * q v = q v * (p v * P v) := by
  rw [mul_assoc, h.P_q, mul_neg, ← mul_assoc, ← mul_assoc, h.q_p]
  noncomm_ring

theorem occ_q_mul_p (v : V) : q v * Q v * p v = p v * (q v * Q v) := by
  rw [mul_assoc, h.Q_p, mul_neg, ← mul_assoc, ← mul_assoc, h.q_p]
  noncomm_ring

theorem weight_mul_p (v : V) : weight p q P Q v * p v = p v * weight p q P Q v + p v := by
  rw [weight, sub_mul, h.occ_p_mul_p, h.occ_q_mul_p, mul_sub]
  abel

theorem weight_mul_q (v : V) : weight p q P Q v * q v = q v * weight p q P Q v - q v := by
  rw [weight, sub_mul, h.occ_q_mul_q, h.occ_p_mul_q, mul_sub]
  abel

theorem number_mul_p (v : V) : number p q P Q v * p v = p v * number p q P Q v + p v := by
  rw [number, add_mul, h.occ_p_mul_p, h.occ_q_mul_p, mul_add]
  abel

theorem number_mul_q (v : V) : number p q P Q v * q v = q v * number p q P Q v + q v := by
  rw [number, add_mul, h.occ_q_mul_q, h.occ_p_mul_q, mul_add]
  abel

/-- The commutator of the first charge with the bosons. -/
theorem raise_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) :
    raise p Q v * b = b * raise p Q v := mul_b (h.p_b hb v) (h.Q_b hb v)

theorem lower_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) :
    lower q P v * b = b * lower q P v := mul_b (h.q_b hb v) (h.P_b hb v)

theorem weight_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) :
    weight p q P Q v * b = b * weight p q P Q v := by
  rw [weight, sub_mul, mul_b (h.p_b hb v) (h.P_b hb v), mul_b (h.q_b hb v) (h.Q_b hb v), mul_sub]

theorem number_b {b : 𝒜} (hb : b ∈ ({x, y, dx, dy} : Set 𝒜)) (v : V) :
    number p q P Q v * b = b * number p q P Q v := by
  rw [number, add_mul, mul_b (h.p_b hb v) (h.P_b hb v), mul_b (h.q_b hb v) (h.Q_b hb v), mul_add]

end Relations

/-! ### The states -/

noncomputable section States

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The state of a vertex: empty, one fermion that raises or lowers the spin, or two fermions. -/
inductive Site
  | empty
  | up
  | down
  | full
  deriving DecidableEq

instance : Fintype Site :=
  ⟨{.empty, .up, .down, .full}, by rintro (_ | _ | _ | _) <;> simp⟩

/-- The number of fermions. -/
def Site.number : Site → ℕ
  | .empty => 0
  | .up => 1
  | .down => 1
  | .full => 2

/-- The change of twice the spin. -/
def Site.step : Site → ℤ
  | .empty => 0
  | .up => 1
  | .down => -1
  | .full => 0

/-- Twice the spin of the vertices to the left of the vertex `n`. -/
def spin (s : ℕ → Site) (n : ℕ) : ℤ := ∑ v ∈ Finset.range n, (s v).step

theorem spin_succ (s : ℕ → Site) (n : ℕ) : spin s (n + 1) = spin s n + (s n).step :=
  Finset.sum_range_succ _ _

theorem spin_congr {s s' : ℕ → Site} {n : ℕ} (h : ∀ v < n, s v = s' v) : spin s n = spin s' n :=
  Finset.sum_congr rfl fun v hv ↦ by rw [h v (Finset.mem_range.1 hv)]

variable (x y dx dy : Module.End ℂ M) (p q : V → Module.End ℂ M) (e : ℕ → V) (Ω : M)

/-- The operator that adds a vertex to a multiplet of twice the spin `d`. The signs make the hops
nonnegative. -/
def add (d : ℤ) (v : V) : Site → Module.End ℂ M
  | .empty => 1
  | .up => up x y p q v
  | .down => ((-1 : ℂ) ^ (d + 1)) • down dx dy p q v
  | .full => ((-1 : ℂ) ^ d) • pair p q v

/-- **The state of a path of spins** on the first `n` vertices `e 0, …, e (n - 1)`. -/
def state (s : ℕ → Site) : ℕ → M
  | 0 => Ω
  | n + 1 => add x y dx dy p q (spin s n) (e n) (s n) (state s n)

/-- The state `Ω` without fermions and without spin. A state of the degree zero is annihilated by
the derivatives. -/
structure IsVacuum (P Q : V → Module.End ℂ M) : Prop where
  P_eq : ∀ v, P v Ω = 0
  Q_eq : ∀ v, Q v Ω = 0
  degree_eq : degree x y dx dy Ω = 0
  deriv_eq : ∀ ψ, degree x y dx dy ψ = 0 → dx ψ = 0 ∧ dy ψ = 0

variable {x y dx dy p q e Ω} {P Q : V → Module.End ℂ M}

theorem state_congr {s s' : ℕ → Site} {n : ℕ} (h : ∀ v < n, s v = s' v) :
    state x y dx dy p q e Ω s n = state x y dx dy p q e Ω s' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, state, ih fun v hv ↦ h v (hv.trans n.lt_succ_self),
      spin_congr fun v hv ↦ h v (hv.trans n.lt_succ_self), h n n.lt_succ_self]

variable (h : Relations x y dx dy p q P Q) (hΩ : IsVacuum x y dx dy Ω P Q)
include h hΩ

/-- **The degree is twice the spin.** -/
theorem degree_state (s : ℕ → Site) (n : ℕ) : degree x y dx dy (state x y dx dy p q e Ω s n) =
    (spin s n : ℂ) • state x y dx dy p q e Ω s n := by
  induction n with
  | zero => simp [state, spin, hΩ.degree_eq]
  | succ n ih =>
    rw [state, spin_succ]
    generalize state x y dx dy p q e Ω s n = ψ at ih ⊢
    cases s n
    · simp [add, Site.step, ih]
    · have h1 := LinearMap.congr_fun (h.degree_mul_up (e n)) ψ
      simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, ih, map_add,
        map_smul] at h1
      simp only [add, Site.step, h1]
      push_cast
      rw [add_smul, one_smul]
    · have h1 := LinearMap.congr_fun (h.degree_mul_down (e n)) ψ
      simp only [mul_apply_eq_comp, LinearMap.add_apply, ih, map_smul] at h1
      simp only [add, Site.step, LinearMap.smul_apply, map_smul, eq_sub_of_add_eq h1]
      push_cast
      module
    · have h1 := LinearMap.congr_fun (h.pair_mul_degree (e n)) ψ
      simp only [mul_apply_eq_comp, ih, map_smul] at h1
      simp only [add, Site.step, LinearMap.smul_apply, map_smul, ← h1, add_zero]
      rw [smul_comm]

/-- The annihilation operators of the vertices that are not yet added. -/
theorem hop_state_eq_zero {N : ℕ} (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n u v : ℕ}
    (hn : n ≤ v) (hv : v < N) :
    hop p q P Q (e u) (e v) (state x y dx dy p q e Ω s n) = 0 := by
  induction n with
  | zero => simp [state, hop, hΩ.P_eq, hΩ.Q_eq]
  | succ n ih =>
    have hne : e v ≠ e n := fun h' ↦ by
      have := he hv (show n < N by omega) h'
      omega
    have h1 : hop p q P Q (e u) (e v) * add x y dx dy p q (spin s n) (e n) (s n) =
        add x y dx dy p q (spin s n) (e n) (s n) * hop p q P Q (e u) (e v) := by
      cases s n
      · simp [add]
      · exact h.hop_up_ne hne
      · simp only [add, mul_smul_comm, smul_mul_assoc, h.hop_down_ne hne]
      · simp only [add, mul_smul_comm, smul_mul_assoc, h.hop_pair_ne hne]
    rw [state, ← mul_apply_eq_comp, h1, mul_apply_eq_comp, ih (by omega), map_zero]

omit hΩ in
theorem down_apply_eq_zero (v : V) {ψ : M} (h1 : dx ψ = 0) (h2 : dy ψ = 0) :
    down dx dy p q v ψ = 0 := by
  rw [down, ← h.p_b (by simp), ← h.q_b (by simp)]
  simp [h1, h2]

/-- A state whose spin becomes negative vanishes. -/
theorem state_eq_zero (s : ℕ → Site) {n k : ℕ} (hk : k ≤ n) (hs : spin s k < 0) :
    state x y dx dy p q e Ω s n = 0 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [spin] at hs
  | succ n ih =>
    rw [state]
    by_cases h1 : ∃ k ≤ n, spin s k < 0
    · obtain ⟨k, hk, hs⟩ := h1
      rw [ih hk hs, map_zero]
    push Not at h1
    obtain rfl : k = n + 1 := by
      by_contra h2
      exact absurd (h1 k (by omega)) (by omega)
    have h2 := h1 n le_rfl
    have h3 := degree_state h hΩ (e := e) s n
    rw [spin_succ] at hs
    cases h4 : s n <;> simp only [h4, Site.step] at hs <;> try omega
    have h5 : spin s n = 0 := by omega
    rw [h5, Int.cast_zero, zero_smul] at h3
    obtain ⟨h6, h7⟩ := hΩ.deriv_eq _ h3
    rw [add, LinearMap.smul_apply, down_apply_eq_zero h _ h6 h7, smul_zero]

omit h hΩ in
theorem Site.sum_eq {A : Type*} [AddCommMonoid A] (f : Site → A) :
    ∑ a, f a = f .empty + (f .up + (f .down + f .full)) := by
  change ∑ a ∈ ({.empty, .up, .down, .full} : Finset Site), f a = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

omit h hΩ in
/-- **The coefficients of the hop** from the second of two neighbouring vertices to the first, with
twice the spin `d` to their left. All of them are nonnegative for `0 ≤ d`. -/
def coef (d : ℤ) : Site → Site → Site → Site → ℝ
  | .empty, .up, .up, .empty => 1
  | .empty, .down, .down, .empty => 1
  | .empty, .full, .up, .down => (d + 1 : ℝ)⁻¹
  | .empty, .full, .down, .up => (d + 1 : ℝ)⁻¹
  | .up, .down, .full, .empty => d + 2
  | .down, .up, .full, .empty => d
  | .up, .full, .full, .up => 1
  | .down, .full, .full, .down => 1
  | _, _, _, _ => 0

omit h hΩ in
theorem coef_nonneg {d : ℤ} (hd : 0 ≤ d) (a b a' b' : Site) : 0 ≤ coef d a b a' b' := by
  have : (0 : ℝ) ≤ d := by exact_mod_cast hd
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    first | exact le_rfl | exact zero_le_one | exact this | exact inv_nonneg.2 (by linarith) |
      exact (by linarith : (0 : ℝ) ≤ d + 2)

omit hΩ in
/-- The hop on two neighbouring vertices. -/
theorem hop_add_add {d : ℤ} (hd : 0 ≤ d) {u v : V} {ψ : M}
    (hψ : degree x y dx dy ψ = (d : ℂ) • ψ) (h0 : hop p q P Q u v ψ = 0) (huv : v ≠ u)
    (a b : Site) :
    hop p q P Q u v (add x y dx dy p q (d + a.step) v b (add x y dx dy p q d u a ψ)) =
      ∑ a', ∑ b', (coef d a b a' b' : ℂ) •
        add x y dx dy p q (d + a'.step) v b' (add x y dx dy p q d u a' ψ) := by
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have gu : hop p q P Q u v (up x y p q u ψ) = 0 := by
    rw [← mul_apply_eq_comp, h.hop_up_ne huv, mul_apply_eq_comp, h0, map_zero]
  have gd : hop p q P Q u v (down dx dy p q u ψ) = 0 := by
    rw [← mul_apply_eq_comp, h.hop_down_ne huv, mul_apply_eq_comp, h0, map_zero]
  have gp : hop p q P Q u v (pair p q u ψ) = 0 := by
    rw [← mul_apply_eq_comp, h.hop_pair_ne huv, mul_apply_eq_comp, h0, map_zero]
  have e1 : ∀ φ, hop p q P Q u v φ = 0 → hop p q P Q u v (up x y p q v φ) = up x y p q u φ :=
    fun φ h1 ↦ by
      have := LinearMap.congr_fun (h.hop_up u v) φ
      simpa [h1] using this
  have e2 : ∀ φ, hop p q P Q u v φ = 0 →
      hop p q P Q u v (down dx dy p q v φ) = down dx dy p q u φ :=
    fun φ h1 ↦ by
      have := LinearMap.congr_fun (h.hop_down u v) φ
      simpa [h1] using this
  have e3 : ∀ φ, hop p q P Q u v φ = 0 → hop p q P Q u v (pair p q v φ) = bond p q u v φ :=
    fun φ h1 ↦ by
      have := LinearMap.congr_fun (h.hop_pair u v) φ
      simpa [h1] using this
  have f1 := LinearMap.congr_fun (h.bond_mul_degree u v) ψ
  have f2 := LinearMap.congr_fun (h.down_mul_up u) ψ
  have f3 := LinearMap.congr_fun (h.up_mul_down u) ψ
  have f4 := LinearMap.congr_fun (h.up_mul_up u) ψ
  have f5 := LinearMap.congr_fun (h.down_mul_down u) ψ
  have f6 := LinearMap.congr_fun (h.up_mul_pair u) ψ
  have f7 := LinearMap.congr_fun (h.down_mul_pair u) ψ
  have f8 := LinearMap.congr_fun (h.bond_mul_up u v) ψ
  have f9 := LinearMap.congr_fun (h.bond_mul_down u v) ψ
  have f10 := LinearMap.congr_fun (h.bond_mul_pair u v) ψ
  have hz : ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by rw [← mul_zpow]; simp
  have hs1 : (-1 : ℂ) ^ (d + 1) = -(-1) ^ d := by rw [zpow_add₀ (by simp)]; simp
  have hs2 : (-1 : ℂ) ^ (d + 1 + 1) = (-1) ^ d := by rw [zpow_add₀ (by simp), hs1]; simp
  have hs3 : (-1 : ℂ) ^ (d + -1) = -(-1) ^ d := by rw [zpow_add₀ (by simp)]; simp
  have hs4 : (-1 : ℂ) ^ (d + -1 + 1) = (-1) ^ d := by rw [neg_add_cancel_right]
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    one_apply_eq_self, LinearMap.zero_apply, hψ, map_add, map_smul, Module.End.ofNat_apply,
    two_smul]
    at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  have f1' : bond p q u v ψ = ((d : ℂ) + 1)⁻¹ • (down dx dy p q v (up x y p q u ψ) -
      up x y p q v (down dx dy p q u ψ)) := by
    rw [f1, eq_inv_smul_iff₀ hd1, add_smul, one_smul]
  simp only [Site.sum_eq]
  cases a <;> cases b <;>
    simp only [coef, add, Site.step, one_apply_eq_self, LinearMap.smul_apply, map_smul, add_zero,
      zero_add, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, hs1, hs2, hs3, hs4,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_ofNat, h0, gu,
      gd, gp, e1,
      e2, e3, f1', f2, f3, f4, f5, f6, f7, f8, f9, f10, smul_zero, add_zero] <;>
    module

omit h hΩ in
/-- The path with new letters at the vertices `n` and `n + 1`. -/
def replace (s : ℕ → Site) (n : ℕ) (a b : Site) (k : ℕ) : Site :=
  if k = n then a else if k = n + 1 then b else s k

/-- **The action of the hop on the states of the paths.** The hop between two neighbouring vertices
changes only the letters of the two vertices, and all coefficients are nonnegative. -/
theorem hop_state {N : ℕ} (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n k : ℕ} (hn : n + 2 ≤ k)
    (hk : k ≤ N) (hs : 0 ≤ spin s n) :
    hop p q P Q (e n) (e (n + 1)) (state x y dx dy p q e Ω s k) =
      ∑ a, ∑ b, (coef (spin s n) (s n) (s (n + 1)) a b : ℂ) •
        state x y dx dy p q e Ω (replace s n a b) k := by
  have hinj : ∀ {i j}, i < N → j < N → i ≠ j → e i ≠ e j := fun hi hj hij h' ↦ hij (he hi hj h')
  have hlow : ∀ a b, ∀ v < n, replace s n a b v = s v := fun a b v hv ↦ by
    rw [replace, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h0 : ∀ a b, replace s n a b n = a := fun a b ↦ by rw [replace, ite_eq_left rfl]
  have h1 : ∀ a b, replace s n a b (n + 1) = b := fun a b ↦ by
    rw [replace, ite_eq_right (by omega), ite_eq_left rfl]
  induction k, hn using Nat.le_induction with
  | base =>
    simp only [state, spin_succ, h0, h1, state_congr (hlow _ _), spin_congr (hlow _ _)]
    exact hop_add_add h hs (degree_state h hΩ s n)
      (hop_state_eq_zero h hΩ he s n.le_succ (by omega)) (hinj (by omega) (by omega) (by omega)) _ _
  | succ k hk' ih =>
    have h2 : ∀ a b, replace s n a b k = s k := fun a b ↦ by
      rw [replace, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h3 : ∀ a b, coef (spin s n) (s n) (s (n + 1)) a b ≠ 0 →
        spin (replace s n a b) k = spin s k := fun a b hab ↦ by
      clear ih
      induction k, hk' using Nat.le_induction with
      | base =>
        simp only [spin_succ, h0, h1, spin_congr (hlow _ _)]
        revert hab
        cases s n <;> cases s (n + 1) <;> cases a <;> cases b <;> simp [coef, Site.step]
      | succ k hk' ih =>
        have h6 : ∀ a b, replace s n a b k = s k := fun a b ↦ by
          rw [replace, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [spin_succ, spin_succ, ih (by omega) h6, h6]
    have h4 : ∀ d a, hop p q P Q (e n) (e (n + 1)) * add x y dx dy p q d (e k) a =
        add x y dx dy p q d (e k) a * hop p q P Q (e n) (e (n + 1)) := fun d a ↦ by
      have hne : e (n + 1) ≠ e k := hinj (by omega) (by omega) (by omega)
      cases a
      · simp [add]
      · exact h.hop_up_ne hne
      · simp only [add, mul_smul_comm, smul_mul_assoc, h.hop_down_ne hne]
      · simp only [add, mul_smul_comm, smul_mul_assoc, h.hop_pair_ne hne]
    rw [state, ← mul_apply_eq_comp, h4, mul_apply_eq_comp, ih (by omega), map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul]
    rcases eq_or_ne (coef (spin s n) (s n) (s (n + 1)) a b) 0 with h5 | h5
    · rw [h5, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [state, h2, h3 a b h5]

end States

end SpinHalfChain

end LGT
