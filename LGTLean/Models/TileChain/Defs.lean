/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The tile chain of the six-vertex ladder

The four-tile chain of arXiv:2602.10205v1, `RK_models.tex` (Singh, Sodemann, *A web of exact
mappings from RK models to spin chains*), Section `subsec:tilechain_sqQVM`. **The formalization
starts from the tile Hamiltonian** of lines 844-866: a chain of length `ℓ` is covered by the tiles
`A`, `B` of length one and `X`, `Y` of length two, and
```
H = Σ_{I=1}^{ℓ-1} (-t K_I + 2 V P_I),
```
where `K_I` exchanges `AB` and `BA` at the sites `I`, `I + 1` with `X` and with `Y`, and `P_I`
projects onto `AB`, `BA`, `X` and `Y` at these sites. In the source this describes the sector
`n_x = 2` of the quantum six-vertex model, a `U(1)` lattice gauge theory with a Rokhsar-Kivelson
Hamiltonian, on a narrow torus. The dictionary between the two is given there by the figures
`fig:sqQVM_dict` and `fig:TT_QVM` and is not formalized.

**Boundary conditions.** The sum over `I` from `1` to `ℓ - 1` is that of an open chain, and so are
the numbers of tilings of a strip in the appendix `appendix:hilbertspacefragmentation` of the source
(lines 1332-1370). The six-vertex model itself lives on a torus, and the appendix on the ground
state assumes periodic boundary conditions. This file is about the open chain. (Line 844 speaks of
a sequence of length `2 ℓ`; the Hamiltonian and the dimension `(1 + √3)^ℓ` in the source are those
of a chain of length `ℓ`.)

With `S = (X + Y) / √2` and `T = (X - Y) / √2` (lines 868-871) the change of basis `mix` is an
involution (`mix_mix`), in which the kinetic term exchanges `AB` and `BA` with `S` only, with the
amplitude `√2`, and the potential term is diagonal (`kinetic_mixWord`, `potential_mixWord`).
-/

open Finsupp

noncomputable section

namespace LGT.TileChain

/-- The tiles: `A` and `B` of length one, and two tiles of length two. In the basis of the source
`long false` is `X` and `long true` is `Y`. In the second basis `long false` is the symmetric
combination `S` and `long true` the antisymmetric combination `T`. -/
inductive Tile
  | A
  | B
  | long (b : Bool)
  deriving DecidableEq

open Tile

/-- The length of a tile. -/
def Tile.length : Tile → ℕ
  | A => 1
  | B => 1
  | long _ => 2

/-- The length of an arrangement of tiles. -/
def len (w : List Tile) : ℕ := (w.map Tile.length).sum

@[simp] theorem len_nil : len [] = 0 := rfl

@[simp] theorem len_cons (a : Tile) (w : List Tile) : len (a :: w) = a.length + len w := rfl

/-- The space of states, spanned by the arrangements of tiles of all lengths. -/
abbrev State : Type := List Tile →₀ ℂ

/-- Put a tile in front of all arrangements. -/
def cons (a : Tile) : State →ₗ[ℂ] State := lmapDomain ℂ ℂ (a :: ·)

@[simp] theorem cons_single (a : Tile) (w : List Tile) (c : ℂ) :
    cons a (single w c) = single (a :: w) c := by simp [cons]

/-- The sum of the arrangements in a list. -/
def vec (l : List (List Tile)) : State := (l.map fun w ↦ single w 1).sum

@[simp] theorem vec_nil : vec [] = 0 := rfl

@[simp] theorem vec_cons (w : List Tile) (l : List (List Tile)) :
    vec (w :: l) = single w 1 + vec l := rfl

theorem vec_map_cons (a : Tile) (l : List (List Tile)) :
    vec (l.map (a :: ·)) = cons a (vec l) := by
  induction l with
  | nil => simp
  | cons w l ih => simp [ih]

theorem vec_apply (l : List (List Tile)) (w : List Tile) : vec l w = l.count w := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [vec_cons, Finsupp.add_apply, ih, single_apply, List.count_cons]
    by_cases h : v = w
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

/-! ### The Hamiltonian -/

/-- The arrangements that arise at the sites `n`, `n + 1` by one of the exchanges of `AB` and `BA`
with the long tiles whose label is in `L`. -/
def moves (L : List Bool) : ℕ → List Tile → List (List Tile)
  | _, [] => []
  | 0, A :: B :: w => L.map (long · :: w)
  | 0, B :: A :: w => L.map (long · :: w)
  | 0, long b :: w => if b ∈ L then [A :: B :: w, B :: A :: w] else []
  | 0, _ => []
  | n + 1, A :: w => (moves L n w).map (A :: ·)
  | n + 1, B :: w => (moves L n w).map (B :: ·)
  | 1, long _ :: _ => []
  | n + 2, long b :: w => (moves L n w).map (long b :: ·)

/-- The sites `n`, `n + 1` are covered by `AB`, by `BA` or by a long tile. -/
def active : ℕ → List Tile → Bool
  | _, [] => false
  | 0, A :: B :: _ => true
  | 0, B :: A :: _ => true
  | 0, long _ :: _ => true
  | 0, _ => false
  | n + 1, A :: w => active n w
  | n + 1, B :: w => active n w
  | 1, long _ :: _ => false
  | n + 2, long _ :: w => active n w

/-- The operator that exchanges `AB` and `BA` at the sites `n`, `n + 1` with the long tiles whose
label is in `L`. -/
def exchange (L : List Bool) (n : ℕ) : State →ₗ[ℂ] State :=
  linearCombination ℂ fun w ↦ vec (moves L n w)

/-- The kinetic term `K_I`, which exchanges `AB` and `BA` with `X` and with `Y`. -/
def kinetic (n : ℕ) : State →ₗ[ℂ] State := exchange [false, true] n

/-- The potential term `P_I`. -/
def potential (n : ℕ) : State →ₗ[ℂ] State :=
  linearCombination ℂ fun w ↦ if active n w then single w 1 else 0

/-- The Hamiltonian `Σ_I (-t K_I + 2 V P_I)` of the open chain of length `ℓ`. -/
def hamiltonian (ℓ : ℕ) (t V : ℝ) : State →ₗ[ℂ] State :=
  ∑ n ∈ Finset.range (ℓ - 1), ((-t : ℂ) • kinetic n + (2 * V : ℂ) • potential n)

/-! ### The symmetric and antisymmetric combinations -/

/-- The state in which the long tiles are the combinations `S = (X + Y) / √2` and
`T = (X - Y) / √2`. -/
def mixWord : List Tile → State
  | [] => single [] 1
  | A :: w => cons A (mixWord w)
  | B :: w => cons B (mixWord w)
  | long b :: w => ((√2 : ℝ) : ℂ)⁻¹ •
      (cons (long false) (mixWord w) + (if b then -1 else 1 : ℂ) • cons (long true) (mixWord w))

/-- The change of basis. -/
def mix : State →ₗ[ℂ] State := linearCombination ℂ mixWord

@[simp] theorem mix_single (w : List Tile) : mix (single w 1) = mixWord w := by simp [mix]

theorem mix_cons_A (f : State) : mix (cons A f) = cons A (mix f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w c => simp [mix, mixWord]

theorem mix_cons_B (f : State) : mix (cons B f) = cons B (mix f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w c => simp [mix, mixWord]

theorem mix_cons_long (b : Bool) (f : State) : mix (cons (long b) f) = ((√2 : ℝ) : ℂ)⁻¹ •
    (cons (long false) (mix f) + (if b then -1 else 1 : ℂ) • cons (long true) (mix f)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; module
  | single w c =>
    simp only [cons_single, mix, linearCombination_single, mixWord, map_smul]
    module

theorem sqrt_two_mul : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt_two_ne : ((√2 : ℝ) : ℂ) ≠ 0 := by simp

theorem inv_sqrt_two_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, sqrt_two_mul]

/-- The change of basis is an involution. -/
theorem mix_mix (f : State) : mix (mix f) = f := by
  suffices h : ∀ w, mix (mixWord w) = single w 1 by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single w c =>
      have e : single w c = c • (single w 1 : State) := by simp
      rw [e, map_smul, map_smul, mix_single, h]
  intro w
  induction w with
  | nil => simp [mixWord]
  | cons a w ih =>
    rcases a with _ | _ | b
    · rw [mixWord, mix_cons_A, ih, cons_single]
    · rw [mixWord, mix_cons_B, ih, cons_single]
    · rw [mixWord, map_smul, map_add, map_smul, mix_cons_long, mix_cons_long, ih, ← cons_single]
      have h := inv_sqrt_two_mul
      cases b
      · simp only [Bool.false_eq_true, ite_false, ite_true, one_smul]
        rw [← smul_add, smul_smul, h]
        module
      · simp only [Bool.false_eq_true, ite_false, ite_true, one_smul]
        rw [smul_comm (-1 : ℂ), ← smul_add, smul_smul, h]
        module

/-! ### The Hamiltonian in the second basis -/

theorem exchange_single (L : List Bool) (n : ℕ) (w : List Tile) :
    exchange L n (single w 1) = vec (moves L n w) := by simp [exchange]

theorem potential_single (n : ℕ) (w : List Tile) :
    potential n (single w 1) = if active n w then single w 1 else 0 := by simp [potential]

/-- Two linear maps that agree on all arrangements are equal. -/
theorem ext_single {F G : State →ₗ[ℂ] State} (h : ∀ w, F (single w 1) = G (single w 1))
    (f : State) : F f = G f := by
  have : F = G := Finsupp.lhom_ext fun w c ↦ by
    have e : single w c = c • (single w 1 : State) := by simp
    rw [e, map_smul, map_smul, h]
  rw [this]

section Rules

variable (L : List Bool) (n : ℕ) (b : Bool) (f : State)

theorem exchange_succ_A : exchange L (n + 1) (cons A f) = cons A (exchange L n f) := by
  have h := ext_single (F := exchange L (n + 1) ∘ₗ cons A) (G := cons A ∘ₗ exchange L n)
    (fun w ↦ by simp [exchange_single, moves, vec_map_cons]) f
  exact h

theorem exchange_succ_B : exchange L (n + 1) (cons B f) = cons B (exchange L n f) := by
  have h := ext_single (F := exchange L (n + 1) ∘ₗ cons B) (G := cons B ∘ₗ exchange L n)
    (fun w ↦ by simp [exchange_single, moves, vec_map_cons]) f
  exact h

theorem exchange_add_two_long :
    exchange L (n + 2) (cons (long b) f) = cons (long b) (exchange L n f) := by
  have h := ext_single (F := exchange L (n + 2) ∘ₗ cons (long b))
    (G := cons (long b) ∘ₗ exchange L n)
    (fun w ↦ by simp [exchange_single, moves, vec_map_cons]) f
  exact h

theorem exchange_one_long : exchange L 1 (cons (long b) f) = 0 :=
  ext_single (F := exchange L 1 ∘ₗ cons (long b)) (G := 0)
    (fun w ↦ by simp [exchange_single, moves]) f

theorem exchange_zero_long : exchange L 0 (cons (long b) f) =
    if b ∈ L then cons A (cons B f) + cons B (cons A f) else 0 := by
  split_ifs with h
  · exact ext_single (F := exchange L 0 ∘ₗ cons (long b))
      (G := cons A ∘ₗ cons B + cons B ∘ₗ cons A) (fun w ↦ by simp [exchange_single, moves, h]) f
  · exact ext_single (F := exchange L 0 ∘ₗ cons (long b)) (G := 0)
      (fun w ↦ by simp [exchange_single, moves, h]) f

theorem kinetic_zero_AB : kinetic 0 (cons A (cons B f)) =
    cons (long false) f + cons (long true) f := by
  have h := ext_single (F := kinetic 0 ∘ₗ cons A ∘ₗ cons B)
    (G := cons (long false) + cons (long true))
    (fun w ↦ by simp [kinetic, exchange_single, moves]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem kinetic_zero_BA : kinetic 0 (cons B (cons A f)) =
    cons (long false) f + cons (long true) f := by
  have h := ext_single (F := kinetic 0 ∘ₗ cons B ∘ₗ cons A)
    (G := cons (long false) + cons (long true))
    (fun w ↦ by simp [kinetic, exchange_single, moves]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem kinetic_zero_AA : kinetic 0 (cons A (cons A f)) = 0 := by
  have h := ext_single (F := kinetic 0 ∘ₗ cons A ∘ₗ cons A) (G := 0)
    (fun w ↦ by simp [kinetic, exchange_single, moves]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem kinetic_zero_BB : kinetic 0 (cons B (cons B f)) = 0 := by
  have h := ext_single (F := kinetic 0 ∘ₗ cons B ∘ₗ cons B) (G := 0)
    (fun w ↦ by simp [kinetic, exchange_single, moves]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem kinetic_zero_A_long : kinetic 0 (cons A (cons (long b) f)) = 0 := by
  have h := ext_single (F := kinetic 0 ∘ₗ cons A ∘ₗ cons (long b)) (G := 0)
    (fun w ↦ by simp [kinetic, exchange_single, moves]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem kinetic_zero_B_long : kinetic 0 (cons B (cons (long b) f)) = 0 := by
  have h := ext_single (F := kinetic 0 ∘ₗ cons B ∘ₗ cons (long b)) (G := 0)
    (fun w ↦ by simp [kinetic, exchange_single, moves]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_succ_A : potential (n + 1) (cons A f) = cons A (potential n f) := by
  have h := ext_single (F := potential (n + 1) ∘ₗ cons A) (G := cons A ∘ₗ potential n)
    (fun w ↦ by
    simp only [LinearMap.comp_apply, cons_single, potential_single, active]
    split_ifs <;> simp) f
  exact h

theorem potential_succ_B : potential (n + 1) (cons B f) = cons B (potential n f) := by
  have h := ext_single (F := potential (n + 1) ∘ₗ cons B) (G := cons B ∘ₗ potential n)
    (fun w ↦ by
    simp only [LinearMap.comp_apply, cons_single, potential_single, active]
    split_ifs <;> simp) f
  exact h

theorem potential_add_two_long :
    potential (n + 2) (cons (long b) f) = cons (long b) (potential n f) := by
  have h := ext_single (F := potential (n + 2) ∘ₗ cons (long b))
    (G := cons (long b) ∘ₗ potential n) (fun w ↦ by
      simp only [LinearMap.comp_apply, cons_single, potential_single, active]
      split_ifs with h' <;> simp [h']) f
  exact h

theorem potential_one_long : potential 1 (cons (long b) f) = 0 :=
  ext_single (F := potential 1 ∘ₗ cons (long b)) (G := 0)
    (fun w ↦ by simp [potential_single, active]) f

theorem potential_zero_long : potential 0 (cons (long b) f) = cons (long b) f := by
  have h := ext_single (F := potential 0 ∘ₗ cons (long b)) (G := cons (long b))
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_zero_AB : potential 0 (cons A (cons B f)) = cons A (cons B f) := by
  have h := ext_single (F := potential 0 ∘ₗ cons A ∘ₗ cons B) (G := cons A ∘ₗ cons B)
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_zero_BA : potential 0 (cons B (cons A f)) = cons B (cons A f) := by
  have h := ext_single (F := potential 0 ∘ₗ cons B ∘ₗ cons A) (G := cons B ∘ₗ cons A)
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_zero_AA : potential 0 (cons A (cons A f)) = 0 := by
  have h := ext_single (F := potential 0 ∘ₗ cons A ∘ₗ cons A) (G := 0)
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_zero_BB : potential 0 (cons B (cons B f)) = 0 := by
  have h := ext_single (F := potential 0 ∘ₗ cons B ∘ₗ cons B) (G := 0)
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_zero_A_long : potential 0 (cons A (cons (long b) f)) = 0 := by
  have h := ext_single (F := potential 0 ∘ₗ cons A ∘ₗ cons (long b)) (G := 0)
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

theorem potential_zero_B_long : potential 0 (cons B (cons (long b) f)) = 0 := by
  have h := ext_single (F := potential 0 ∘ₗ cons B ∘ₗ cons (long b)) (G := 0)
    (fun w ↦ by simp [potential_single, active]) f
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] using h

end Rules

theorem inv_sqrt_two_mul_two : ((√2 : ℝ) : ℂ)⁻¹ * 2 = ((√2 : ℝ) : ℂ) := by
  rw [← sqrt_two_mul, inv_mul_cancel_left₀ sqrt_two_ne]

/-- **The kinetic term in the second basis**: only the tile `S` takes part, with the amplitude `√2`.
-/
theorem kinetic_mixWord (n : ℕ) (w : List Tile) :
    kinetic n (mixWord w) = ((√2 : ℝ) : ℂ) • mix (vec (moves [false] n w)) := by
  have h2 := inv_sqrt_two_mul_two
  induction n, w using active.induct with
  | case1 n => cases n <;> simp [mixWord, moves, kinetic, exchange_single]
  | case2 w =>
    simp only [mixWord, kinetic_zero_AB, moves, List.map_cons, List.map_nil, vec_cons, vec_nil,
      add_zero, mix_single, smul_smul]
    rw [mul_inv_cancel₀ sqrt_two_ne]
    simp
  | case3 w =>
    simp only [mixWord, kinetic_zero_BA, moves, List.map_cons, List.map_nil, vec_cons, vec_nil,
      add_zero, mix_single, smul_smul]
    rw [mul_inv_cancel₀ sqrt_two_ne]
    simp
  | case4 b w =>
    simp only [mixWord, map_smul, map_add, kinetic, exchange_zero_long, moves]
    cases b
    · simp only [List.mem_cons, Bool.false_eq_true, Bool.true_eq_false, List.not_mem_nil, or_false,
        or_true, ite_true, ite_false, one_smul, vec_cons, vec_nil, add_zero, map_add,
        mix_single, mixWord]
      rw [← two_smul ℂ, smul_smul, h2]
    · simp
      abel
  | case5 w h1 h2 h3 h4 =>
    rcases w with _ | ⟨_ | _ | b, _ | ⟨_ | _ | b', w⟩⟩
    all_goals first
      | exact (h1 rfl).elim
      | exact (h2 _ rfl).elim
      | exact (h3 _ rfl).elim
      | exact (h4 _ _ rfl).elim
      | (simp [mixWord, moves, kinetic_zero_AA, kinetic_zero_BB, kinetic_zero_A_long,
          kinetic_zero_B_long]; done)
      | (simp [mixWord, moves, kinetic, exchange_single]; done)
      | (cases b' <;> simp [mixWord, moves, kinetic_zero_A_long, kinetic_zero_B_long])
  | case6 n w ih =>
    rw [mixWord, kinetic, exchange_succ_A, ← kinetic, ih, map_smul, ← mix_cons_A, moves,
      vec_map_cons]
  | case7 n w ih =>
    rw [mixWord, kinetic, exchange_succ_B, ← kinetic, ih, map_smul, ← mix_cons_B, moves,
      vec_map_cons]
  | case8 b w => cases b <;> simp [mixWord, moves, kinetic, exchange_one_long]
  | case9 n b w ih =>
    rw [mixWord, kinetic, map_smul, map_add, map_smul, exchange_add_two_long,
      exchange_add_two_long, ← kinetic, ih, moves, vec_map_cons, mix_cons_long]
    simp only [map_smul]
    module

/-- The potential term is diagonal in the second basis as well. -/
theorem potential_mixWord (n : ℕ) (w : List Tile) :
    potential n (mixWord w) = if active n w then mixWord w else 0 := by
  induction n, w using active.induct with
  | case1 n => cases n <;> simp [mixWord, active, potential_single]
  | case2 w => simp [mixWord, active, potential_zero_AB]
  | case3 w => simp [mixWord, active, potential_zero_BA]
  | case4 b w => cases b <;> simp [mixWord, active, potential_zero_long]
  | case5 w h1 h2 h3 h4 =>
    rcases w with _ | ⟨_ | _ | b, _ | ⟨_ | _ | b', w⟩⟩
    all_goals first
      | exact (h1 rfl).elim
      | exact (h2 _ rfl).elim
      | exact (h3 _ rfl).elim
      | exact (h4 _ _ rfl).elim
      | (simp [mixWord, active, potential_zero_AA, potential_zero_BB, potential_zero_A_long,
          potential_zero_B_long]; done)
      | (simp [mixWord, active, potential_single]; done)
      | (cases b' <;> simp [mixWord, active, potential_zero_A_long, potential_zero_B_long])
  | case6 n w ih =>
    rw [mixWord, potential_succ_A, ih, active]
    split_ifs <;> simp
  | case7 n w ih =>
    rw [mixWord, potential_succ_B, ih, active]
    split_ifs <;> simp
  | case8 b w => cases b <;> simp [mixWord, active, potential_one_long]
  | case9 n b w ih =>
    rw [mixWord, map_smul, map_add, map_smul, potential_add_two_long, potential_add_two_long, ih,
      active]
    split_ifs <;> simp

end LGT.TileChain
