/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The `t-J_z` chain with open boundary conditions

The model of arXiv:1910.06341v2, `sliom_0220.tex`, lines 185-200 (Rakovszky, Sala, Verresen, Knap,
Pollmann, *Statistical localization: from strong fragmentation to strong edge modes*): fermions with
spin on an open chain with `L` sites, without double occupancy, so that each site is empty or holds
a spin up or down,
```
H = -t Σ_{i, σ} (c_{i,σ} c†_{i+1,σ} + h.c.) + J_z Σ_i Sᶻ_i Sᶻ_{i+1},
```
with `Sᶻ = ±1` for the two spins and `0` for a hole. In the basis of the configurations, with the
fermions ordered from left to right, a hop between neighbouring sites gives no exchange sign, so
that the first term exchanges a hole with a neighbouring spin with the amplitude `t` (the sign comes
from `c c† = -c† c`). This is the definition used here (`hamiltonian`). The results hold for all
real `t`, so that the sign does not matter.

The spin of the `k`-th fermion from the left is conserved (`commute_charge`). The source calls these
operators `q_k` (`eq:qk_def`), with `k = 1, 2, …`; here `k = 0, 1, …`.
-/

open Finset Matrix

namespace LGT.TJz

variable {L : ℕ}

/-- The configurations: each site is empty or holds a spin up (`true`) or down (`false`). -/
abbrev Config (L : ℕ) : Type := Fin L → Option Bool

/-- The spin of a site. -/
def spin : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

/-- The operator `Sᶻ_i`. -/
def spinZ (i : Fin L) : Matrix (Config L) (Config L) ℂ := diagonal fun s ↦ (spin (s i) : ℂ)

/-- The exchange of a hole and a spin on the sites `i` and `j`. -/
def hop (i j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  of fun s s' ↦ if s' = s ∘ Equiv.swap i j ∧ (s i).isSome ≠ (s j).isSome then 1 else 0

/-- The Hamiltonian of the open `t-J_z` chain. -/
def hamiltonian (L : ℕ) (t J : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ i : Fin L, ∑ j : Fin L, if (j : ℕ) = i + 1 then
    (t : ℂ) • hop i j + (J : ℂ) • (spinZ i * spinZ j) else 0

/-- The number of fermions on the first `m` sites. -/
def count (s : Config L) (m : ℕ) : ℕ := #{i : Fin L | (i : ℕ) < m ∧ (s i).isSome}

/-- The site `j` holds the fermion with the index `k`, counted from the left. -/
def Holds (s : Config L) (k : ℕ) (j : Fin L) : Prop := (s j).isSome ∧ count s j = k

instance (s : Config L) (k : ℕ) (j : Fin L) : Decidable (Holds s k j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The spin of the fermion with the index `k`, and `0` if there are at most `k` fermions. -/
def fermionSpin (s : Config L) (k : ℕ) : ℝ := ∑ j, if Holds s k j then spin (s j) else 0

/-- The conserved quantity `q_k` of the source, times a function of the number of fermions. -/
def charge (L k : ℕ) (f : ℕ → ℝ) : Matrix (Config L) (Config L) ℂ :=
  diagonal fun s ↦ ((fermionSpin s k * f (count s L) : ℝ) : ℂ)

theorem isHermitian_spinZ (i : Fin L) : (spinZ i).IsHermitian := by
  rw [spinZ, isHermitian_diagonal_iff]
  intro s
  exact Complex.conj_ofReal _

theorem isHermitian_charge (k : ℕ) (f : ℕ → ℝ) : (charge L k f).IsHermitian := by
  rw [charge, isHermitian_diagonal_iff]
  intro s
  exact Complex.conj_ofReal _

theorem comp_swap_comp_swap (s : Config L) (i j : Fin L) :
    (s ∘ Equiv.swap i j) ∘ Equiv.swap i j = s := by
  ext1 l
  simp

theorem isHermitian_hop (i j : Fin L) : (hop i j).IsHermitian := by
  ext s s'
  simp only [conjTranspose_apply, hop, of_apply]
  have h : (s = s' ∘ Equiv.swap i j ∧ (s' i).isSome ≠ (s' j).isSome) ↔
      (s' = s ∘ Equiv.swap i j ∧ (s i).isSome ≠ (s j).isSome) := by
    constructor <;> rintro ⟨rfl, h⟩ <;>
      exact ⟨(comp_swap_comp_swap _ i j).symm, by simpa using h.symm⟩
  simp only [h]
  split_ifs <;> simp

theorem isHermitian_hamiltonian (t J : ℝ) : (hamiltonian L t J).IsHermitian := by
  unfold hamiltonian Matrix.IsHermitian
  simp only [conjTranspose_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (isHermitian_hop i j).eq,
      conjTranspose_mul, (isHermitian_spinZ i).eq, (isHermitian_spinZ j).eq, spinZ, spinZ,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp [mul_comm]
  · exact conjTranspose_zero

/-- An exchange of a hole with a neighbouring spin keeps the order of the fermions. -/
theorem count_comp_swap {s : Config L} {i j : Fin L} (hij : (j : ℕ) = i + 1)
    (h : (s i).isSome ≠ (s j).isSome) {l : Fin L} (hl : (s l).isSome) :
    count (s ∘ Equiv.swap i j) (Equiv.swap i j l) = count s l := by
  refine card_equiv (Equiv.swap i j) fun m ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  refine and_congr_left fun hm ↦ ?_
  have hne : i ≠ j := by rintro rfl; omega
  rcases eq_or_ne l i with rfl | h1
  · rw [Equiv.swap_apply_left]
    rcases eq_or_ne m l with rfl | h2
    · rw [Equiv.swap_apply_left] at hm ⊢
      rw [hl, hm] at h
      exact absurd rfl h
    · rcases eq_or_ne m j with rfl | h3
      · rw [Equiv.swap_apply_right]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
        have := Fin.val_ne_of_ne h2
        have := Fin.val_ne_of_ne h3
        omega
  · rcases eq_or_ne l j with rfl | h1'
    · rw [Equiv.swap_apply_right]
      rcases eq_or_ne m l with rfl | h2
      · rw [Equiv.swap_apply_right] at hm ⊢
        rw [hl, hm] at h
        exact absurd rfl h
      · rcases eq_or_ne m i with rfl | h3
        · rw [Equiv.swap_apply_left]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h3 h2]
          have := Fin.val_ne_of_ne h2
          have := Fin.val_ne_of_ne h3
          omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h1']
      have := Fin.val_ne_of_ne h1
      have := Fin.val_ne_of_ne h1'
      rcases eq_or_ne m i with rfl | h2
      · rw [Equiv.swap_apply_left]
        omega
      · rcases eq_or_ne m j with rfl | h3
        · rw [Equiv.swap_apply_right]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]

theorem count_comp_swap_total (s : Config L) (i j : Fin L) :
    count (s ∘ Equiv.swap i j) L = count s L := by
  refine card_equiv (Equiv.swap i j) fun m ↦ ?_
  simp

theorem fermionSpin_comp_swap {s : Config L} {i j : Fin L} (hij : (j : ℕ) = i + 1)
    (h : (s i).isSome ≠ (s j).isSome) (k : ℕ) :
    fermionSpin (s ∘ Equiv.swap i j) k = fermionSpin s k := by
  unfold fermionSpin
  refine (Equiv.sum_comp (Equiv.swap i j) _).symm.trans (sum_congr rfl fun l _ ↦ ?_)
  have e : Holds (s ∘ Equiv.swap i j) k (Equiv.swap i j l) ↔ Holds s k l := by
    unfold Holds
    rw [Function.comp_apply, Equiv.swap_apply_self]
    exact and_congr_right fun hl ↦ by rw [count_comp_swap hij h hl]
  simp only [e, Function.comp_apply, Equiv.swap_apply_self]

/-- **The spin of each fermion, counted from the left, is conserved**, and so are its products with
functions of the number of fermions. -/
theorem commute_charge (t J : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    Commute (hamiltonian L t J) (charge L k f) := by
  unfold hamiltonian
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦ ?_
  split_ifs with hij
  · refine (Commute.smul_left ?_ _).add_left (Commute.smul_left ?_ _)
    · rw [commute_iff_eq]
      ext s s'
      rw [charge, mul_diagonal, diagonal_mul, hop, of_apply]
      split_ifs with h
      · obtain ⟨rfl, h⟩ := h
        rw [fermionSpin_comp_swap hij h, count_comp_swap_total, mul_comm]
      · rw [zero_mul, mul_zero]
    · rw [spinZ, spinZ, charge, diagonal_mul_diagonal, commute_iff_eq, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
      simp only [mul_comm]
  · exact Commute.zero_left _

end LGT.TJz
