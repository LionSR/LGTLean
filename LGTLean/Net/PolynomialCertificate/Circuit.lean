/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Inputs

/-!
# Two-stage calculations on signed input expressions

Check a low-degree input once before treating it as a single
nonnegative factor in a larger expression. Only additions and
multiplications take place on the large grid.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

/-- A large comparison uses a period suitable for the inputs.
The value of `levels` specifies the replication count as a power of two. -/
structure Plan (n : ℕ) where
  small : Grid n
  large : Grid n
  period : ℕ
  levels : ℕ

variable {n : ℕ}

namespace Plan

def good (p : Plan n) : Bool :=
  p.small.good && p.large.good && decide (p.small.height ≤ p.large.height) &&
    decide (0 < p.period) &&
    decide (p.small.degree * p.large.top < 2 ^ p.levels * p.period) &&
    periodCheck p.large.w p.small.degree p.period

def read (a : Fin n → ℕ) (e : Expr n) : ℕ :=
  let v := e.parts a
  v.1 - v.2

def encode (p : Plan n) (e : Expr n) : ℕ :=
  repack p.large.w p.small.degree p.period p.levels p.large.height
    (read (point (reduced p.large.w p.period) (2 ^ (p.large.height + 1))) e)

def atGrid (p : Plan n) := point p.large.w (2 ^ (p.large.height + 1))

variable {p : Plan n} {e : Expr n}

theorem grids (h : p.good = true) : p.small.good = true ∧ p.large.good = true := by
  simp only [good, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem sound (h : p.good = true) (he : p.small.input e = true) :
    ∃ T : MvPolynomial (Fin n) ℕ, T.totalDegree ≤ e.degree ∧
      eval (fun _ ↦ 1) T = read (fun _ ↦ 1) e ∧ eval p.atGrid T = p.encode e ∧
      ∀ z : Fin n → ℝ, eval₂ (Nat.castRingHom ℝ) z T = e.value z := by
  obtain ⟨T, hT, hb, hv⟩ := Grid.difference (grids h).1 he
  have hr (v : Fin n → ℕ) : eval v T = read v e := by
    rw [read, ← Expr.parts_eq]
    dsimp only
    rw [hv, map_add, Nat.add_sub_cancel]
  refine ⟨T, hT, hr _, ?_, ?_⟩
  · simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Grid.input, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨_, hw⟩, hh⟩, hl⟩, hk⟩, hc⟩ := h
    rw [encode, ← hr, atGrid]
    exact (repack_eval hl hc (fun _ hx ↦
      (Nat.le_of_lt_succ (loc_bound (Grid.bound hw) _ hx)).trans_lt hk)
      (hT.trans he.1.1.1) (hb.trans_le (Nat.pow_le_pow_right (by decide) hh))).symm
  · intro z
    rw [Expr.value_eq, hv, eval₂_add, add_sub_cancel_right]

end Plan

/-- A positive arithmetic circuit whose input polynomials may use
subtraction. -/
inductive Circuit (n : ℕ) where
  | of (e : Expr n)
  | lit (a : ℕ)
  | add (x y : Circuit n)
  | mul (x y : Circuit n)

namespace Circuit

instance : Add (Circuit n) := ⟨.add⟩
instance : Mul (Circuit n) := ⟨.mul⟩

def degree : Circuit n → ℕ
  | .of e => e.degree
  | .lit _ => 0
  | .add a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

def prepare (g : Grid n) : Circuit n → Bool
  | .of e => g.input e
  | .lit _ => true
  | .add a b | .mul a b => a.prepare g && b.prepare g

def run (f : Expr n → ℕ) : Circuit n → ℕ
  | .of e => f e
  | .lit a => a
  | .add a b => a.run f + b.run f
  | .mul a b => a.run f * b.run f

def value (z : Fin n → ℝ) : Circuit n → ℝ
  | .of e => e.value z
  | .lit a => a
  | .add a b => a.value z + b.value z
  | .mul a b => a.value z * b.value z

def size (c : Circuit n) := c.run (Plan.read fun _ ↦ 1)

variable {p : Plan n} {a b : Circuit n}

theorem realizes (h : p.good = true) (hc : a.prepare p.small = true) :
    ∃ T : MvPolynomial (Fin n) ℕ, T.totalDegree ≤ a.degree ∧
      eval (fun _ ↦ 1) T = a.size ∧ eval p.atGrid T = a.run p.encode ∧
      ∀ z : Fin n → ℝ, eval₂ (Nat.castRingHom ℝ) z T = a.value z := by
  induction a with
  | of e => exact Plan.sound h hc
  | lit x =>
    exact ⟨C x, (totalDegree_C _).le, eval_C _, eval_C _, fun z ↦ by simp [value]⟩
  | add a b ha hb =>
    rw [prepare, Bool.and_eq_true] at hc
    obtain ⟨A, hd, he, hf, hA⟩ := ha hc.1
    obtain ⟨B, hd', he', hf', hB⟩ := hb hc.2
    exact ⟨A + B, (totalDegree_add _ _).trans (max_le_max hd hd'),
      by rw [map_add, he, he']; rfl, by rw [map_add, hf, hf']; rfl,
      fun z ↦ by rw [eval₂_add, hA, hB]; rfl⟩
  | mul a b ha hb =>
    rw [prepare, Bool.and_eq_true] at hc
    obtain ⟨A, hd, he, hf, hA⟩ := ha hc.1
    obtain ⟨B, hd', he', hf', hB⟩ := hb hc.2
    exact ⟨A * B, (totalDegree_mul _ _).trans (Nat.add_le_add hd hd'),
      by rw [map_mul, he, he']; rfl, by rw [map_mul, hf, hf']; rfl,
      fun z ↦ by rw [eval₂_mul, hA, hB]; rfl⟩

end Circuit

end ManyBody.PolynomialCertificate

end
