/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card

/-!
# Modulo-two link chains and vertex boundary signs on a lattice

A set of links `ε : E → Bool` on a lattice `Λ` carries the modulo-two boundary sign
`∏_{e ∋ v} (-1)^{ε_e}` at each vertex (`LGT.Z2Chains.vertexSign`). Closed sets of links
(`∀ v, vertexSign Λ ε v = 1`) form a group under pointwise `xor` (`LGT.Z2Chains.addBits`) of
cardinality `LGT.Z2Chains.closedCard`. The links of a path (`LGT.Z2Chains.pathBits`) have boundary
supported on its two endpoints (`LGT.Z2Chains.vertexSign_pathBits`).
-/

noncomputable section

namespace LGT

namespace Z2Chains

/-! ### Signs and modulo-two link addition -/

/-- The sign `(-1)^a`. -/
def bitSign (a : Bool) : ℂ := if a then -1 else 1

theorem bitSign_xor (a a' : Bool) : bitSign (xor a a') = bitSign a * bitSign a' := by
  cases a <;> cases a' <;> simp [bitSign]

theorem bitSign_mul_self (a : Bool) : bitSign a * bitSign a = 1 := by
  cases a <;> simp [bitSign]

section Bits

variable {E : Type*}

/-- The sum of two sets of links modulo two. -/
def addBits (ε δ : E → Bool) : E → Bool := fun e ↦ xor (ε e) (δ e)

theorem addBits_assoc (ε δ δ' : E → Bool) :
    addBits (addBits ε δ') δ = addBits ε (addBits δ δ') :=
  funext fun e ↦ by simp only [addBits]; cases ε e <;> cases δ e <;> cases δ' e <;> rfl

theorem addBits_zero (ε : E → Bool) : addBits ε (fun _ ↦ false) = ε :=
  funext fun _ ↦ Bool.xor_false _

theorem addBits_self (ε : E → Bool) : addBits ε ε = fun _ ↦ false :=
  funext fun _ ↦ Bool.xor_self _

theorem addBits_addBits_cancel (ε δ : E → Bool) : addBits (addBits ε δ) δ = ε := by
  rw [addBits_assoc, addBits_self, addBits_zero]

theorem addBits_comm (ε δ : E → Bool) : addBits ε δ = addBits δ ε :=
  funext fun _ ↦ Bool.xor_comm _ _

theorem addBits_assoc' (ε δ δ' : E → Bool) :
    addBits (addBits ε δ) δ' = addBits ε (addBits δ δ') := by
  rw [addBits_assoc, addBits_comm δ']

theorem addBits_cancel_left (ε δ : E → Bool) : addBits ε (addBits ε δ) = δ := by
  rw [← addBits_assoc', addBits_self, addBits_comm, addBits_zero]

/-- One link as a set of links. -/
def oneBit [DecidableEq E] (e : E) : E → Bool := fun e' ↦ decide (e' = e)

end Bits

/-! ### Path chains and vertex boundary signs -/

section Lattice

variable {V E : Type*}

/-- **The links of a path**, counted modulo two. -/
def pathBits [DecidableEq E] {Λ : Lattice V E} : ∀ {x y : V}, Λ.Path x y → E → Bool
  | _, _, .nil _ => fun _ ↦ false
  | _, _, .forward e p => addBits (oneBit e) (pathBits p)
  | _, _, .backward e p => addBits (oneBit e) (pathBits p)

theorem pathBits_append [DecidableEq E] {Λ : Lattice V E} {x y w : V} (p : Λ.Path x y)
    (p' : Λ.Path y w) : pathBits (p.append p') = addBits (pathBits p) (pathBits p') := by
  induction p with
  | nil v => rw [pathBits, addBits_comm, addBits_zero]; rfl
  | forward e p ih => exact (congrArg _ (ih p')).trans (addBits_assoc' _ _ _).symm
  | backward e p ih => exact (congrArg _ (ih p')).trans (addBits_assoc' _ _ _).symm

theorem pathBits_reverse [DecidableEq E] {Λ : Lattice V E} {x y : V} (p : Λ.Path x y) :
    pathBits p.reverse = pathBits p := by
  have h1 : ∀ e : E, addBits (oneBit e) (fun _ ↦ false) = oneBit e := fun e ↦ addBits_zero _
  induction p with
  | nil v => rfl
  | forward e p ih =>
    rw [Lattice.Path.reverse, pathBits_append, ih, addBits_comm]
    exact congrArg (addBits · _) (h1 e)
  | backward e p ih =>
    rw [Lattice.Path.reverse, pathBits_append, ih, addBits_comm]
    exact congrArg (addBits · _) (h1 e)

variable [Fintype E] [DecidableEq V]

/-- **The boundary of a set of links** modulo two: the sign `∏_{e ∋ v} (-1)^{ε_e}` at the vertex
`v`. A link with both ends at `v` does not contribute. -/
def vertexSign (Λ : Lattice V E) (ε : E → Bool) (v : V) : ℂ :=
  ∏ e, (if Λ.src e = v then bitSign (ε e) else 1) * if Λ.dst e = v then bitSign (ε e) else 1

variable {Λ : Lattice V E}

theorem vertexSign_addBits (ε δ : E → Bool) (v : V) :
    vertexSign Λ (addBits ε δ) v = vertexSign Λ ε v * vertexSign Λ δ v := by
  rw [vertexSign, vertexSign, vertexSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [addBits, bitSign_xor]
  split_ifs <;> ring

theorem vertexSign_mul_self (ε : E → Bool) (v : V) :
    vertexSign Λ ε v * vertexSign Λ ε v = 1 := by
  rw [vertexSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  have h1 := bitSign_mul_self (ε e)
  split_ifs
  · linear_combination (bitSign (ε e) * bitSign (ε e) + 1) * h1
  · linear_combination h1
  · linear_combination h1
  · ring

theorem vertexSign_zero (v : V) : vertexSign Λ (fun _ ↦ false) v = 1 :=
  Finset.prod_eq_one fun e _ ↦ by simp [bitSign]

theorem vertexSign_oneBit [DecidableEq E] (e : E) (v : V) :
    vertexSign Λ (oneBit e) v =
      bitSign (decide (v = Λ.src e)) * bitSign (decide (v = Λ.dst e)) := by
  rw [vertexSign, Finset.prod_eq_single e (fun e' _ he ↦ by simp [oneBit, he, bitSign]) (by simp)]
  simp only [oneBit, decide_true, bitSign, ite_true, decide_eq_true_eq, eq_comm (a := v)]

/-- **The boundary of the links of a path** is the set of its two ends. -/
theorem vertexSign_pathBits [DecidableEq E] {x y : V} (p : Λ.Path x y) (v : V) :
    vertexSign Λ (pathBits p) v = bitSign (xor (decide (v = x)) (decide (v = y))) := by
  induction p with
  | nil w => rw [pathBits, vertexSign_zero, Bool.xor_self]; rfl
  | @forward e w p ih =>
    rw [pathBits, vertexSign_addBits, ih, vertexSign_oneBit, bitSign_xor, bitSign_xor]
    linear_combination bitSign (decide (v = Λ.src e)) * bitSign (decide (v = w)) *
      bitSign_mul_self (decide (v = Λ.dst e))
  | @backward e w p ih =>
    rw [pathBits, vertexSign_addBits, ih, vertexSign_oneBit, bitSign_xor, bitSign_xor]
    linear_combination bitSign (decide (v = Λ.dst e)) * bitSign (decide (v = w)) *
      bitSign_mul_self (decide (v = Λ.src e))

open Classical in
variable (Λ) [DecidableEq E] in
/-- The number of the closed sets of links modulo two. -/
def closedCard : ℕ := (Finset.univ.filter fun ζ : E → Bool ↦ ∀ v, vertexSign Λ ζ v = 1).card

variable (Λ) [DecidableEq E] in
theorem closedCard_pos : 0 < closedCard Λ := by
  classical
  rw [closedCard]
  exact Finset.card_pos.2 ⟨fun _ ↦ false, Finset.mem_filter.2 ⟨Finset.mem_univ _, vertexSign_zero⟩⟩

variable (Λ) [DecidableEq E] in
theorem norm_mul_closedCard :
    (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) * (closedCard Λ * (((√(closedCard Λ))⁻¹ : ℝ) : ℂ)) = 1 := by
  have h1 : (0 : ℝ) < closedCard Λ := by exact_mod_cast closedCard_pos Λ
  have h2 : (√(closedCard Λ))⁻¹ * (closedCard Λ * (√(closedCard Λ))⁻¹) = 1 := by
    have h3 := Real.mul_self_sqrt h1.le
    have h4 := (Real.sqrt_pos.2 h1).ne'
    field_simp
    rw [sq, h3]
  exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) h2

variable (Λ) in
/-- Every closed set of links is a sum of the plaquettes: a function on the sets of links that does
not change if a plaquette is added does not change if a closed set is added. -/
def IsFilledBy [DecidableEq E] {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) : Prop :=
  ∀ φ : (E → Bool) → ℂ, (∀ p ε, φ (addBits ε (pathBits (plaq p).2)) = φ ε) →
    ∀ ε ζ, (∀ v, vertexSign Λ ζ v = 1) → φ (addBits ε ζ) = φ ε

end Lattice

end Z2Chains

end LGT

end
