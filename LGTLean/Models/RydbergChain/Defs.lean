/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic

/-!
# The constrained Hamiltonian of a Rydberg chain and its fragments

The Hamiltonian of arXiv:2505.18143v1, `main.tex` (Datla, Zhao, Ho, Klco, Loh, *Statistical
localization in a Rydberg simulator of `U(1)` lattice gauge theory*), line 629, second term:
```
H = (Ω / 2) Σ_i (P_{i-1} X_i P_{i+1}) (P_{i-2} Q_{i+2} + Q_{i-2} P_{i+2}),
```
where `P` and `Q` project onto the ground state and the excited state of an atom. The source calls
it the "PPXPQ + QPXPP" model and identifies it (lines 651-669) with a constrained `U(1)` quantum
link chain in which the clusters of charges grow and shrink.

**Boundary convention.** As in the source (line 78), the chain has `N` atoms and two fictitious
atoms in the ground state are added at each end, so that there are `N + 4` atoms in total, and
`N + 3` matter sites in the gauge theory. The Hilbert space is that of the configurations without
neighbouring excited atoms (`Config`), which `H` leaves invariant
(`isBlockaded_of_hamiltonian_ne_zero`).

A *fragment* is a connected component of the graph of configurations in which two of them are joined
if `H` has a matrix element between them (`fragmentGraph`, `fragmentGraph_adj_iff`). It is the span
of the configurations that the dynamics can reach from one of them, the set that the source counts.
-/

namespace LGT.RydbergChain

open Matrix

variable {N : ℕ}

/-- The state of the atom `i` of the chain with two atoms in the ground state added at each end:
atom `j` of the chain has the position `j + 2`. Excited atoms are `true`. -/
def padded (s : Fin N → Bool) (i : ℕ) : Bool :=
  if h : 2 ≤ i ∧ i - 2 < N then s ⟨i - 2, h.2⟩ else false

/-- The configuration with the atom `j` flipped. -/
def flip (s : Fin N → Bool) (j : Fin N) : Fin N → Bool := Function.update s j (!s j)

/-- The projector onto the ground state of the atom at the position `i` of the padded chain. -/
def groundProj (N i : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  diagonal fun s ↦ if padded s i then 0 else 1

/-- The projector onto the excited state of the atom at the position `i` of the padded chain. -/
def excitedProj (N i : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  diagonal fun s ↦ if padded s i then 1 else 0

/-- The Pauli matrix `X` of the atom `j`. -/
def pauliX (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  of fun s s' ↦ if s' = flip s j then 1 else 0

/-- The constrained Hamiltonian
`(Ω/2) Σ_i (P_{i-1} X_i P_{i+1}) (P_{i-2} Q_{i+2} + Q_{i-2} P_{i+2})`. -/
noncomputable def hamiltonian (N : ℕ) (Ω : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((Ω : ℂ) / 2) • ∑ j : Fin N,
    groundProj N (j + 1) * pauliX j * groundProj N (j + 3) *
      (groundProj N j * excitedProj N (j + 4) + excitedProj N j * groundProj N (j + 4))

/-- The atom `j` can flip: both neighbours are in the ground state and exactly one of the
next-nearest neighbours is excited. -/
def CanFlip (s : Fin N → Bool) (j : Fin N) : Prop :=
  padded s (j + 1) = false ∧ padded s (j + 3) = false ∧ padded s j ≠ padded s (j + 4)

theorem padded_add_two (s : Fin N → Bool) (j : Fin N) : padded s (j + 2) = s j := by
  simp [padded]

theorem padded_flip_of_ne (s : Fin N → Bool) (j : Fin N) {i : ℕ} (h : i ≠ j + 2) :
    padded (flip s j) i = padded s i := by
  unfold padded flip
  split_ifs with h'
  · rw [Function.update_of_ne]
    simp only [ne_eq, Fin.ext_iff]
    omega
  · rfl

theorem padded_flip_self (s : Fin N → Bool) (j : Fin N) :
    padded (flip s j) (j + 2) = !s j := by simp [padded_add_two, flip]

theorem flip_flip (s : Fin N → Bool) (j : Fin N) : flip (flip s j) j = s := by simp [flip]

theorem flip_injective (s : Fin N → Bool) : Function.Injective (flip s) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [flip, Function.update_of_ne hij] at this

theorem canFlip_flip {s : Fin N → Bool} {j : Fin N} : CanFlip (flip s j) j ↔ CanFlip s j := by
  simp only [CanFlip]
  rw [padded_flip_of_ne _ _ (by omega), padded_flip_of_ne _ _ (by omega),
    padded_flip_of_ne _ _ (by omega), padded_flip_of_ne _ _ (by omega)]

open Classical in
theorem hamiltonian_apply (Ω : ℝ) (s s' : Fin N → Bool) :
    hamiltonian N Ω s s' =
      (Ω : ℂ) / 2 * ∑ j : Fin N, if s' = flip s j ∧ CanFlip s j then 1 else 0 := by
  simp only [hamiltonian, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [groundProj, excitedProj, diagonal_mul_diagonal, diagonal_add, mul_diagonal,
    diagonal_mul, pauliX, of_apply]
  by_cases h : s' = flip s j
  · subst h
    rw [padded_flip_of_ne _ _ (by omega), padded_flip_of_ne _ _ (by omega),
      padded_flip_of_ne _ _ (by omega)]
    simp only [CanFlip]
    cases padded s (j + 1) <;> cases padded s (j + 3) <;> cases padded s j <;>
      cases padded s (j + 4) <;> simp
  · simp [h]

/-- The matrix elements of the Hamiltonian join a configuration to the ones that differ from it by a
possible flip. -/
theorem hamiltonian_apply_ne_zero_iff {Ω : ℝ} (hΩ : Ω ≠ 0) (s s' : Fin N → Bool) :
    hamiltonian N Ω s s' ≠ 0 ↔ ∃ j, CanFlip s j ∧ s' = flip s j := by
  classical
  rw [hamiltonian_apply, Finset.sum_boole]
  simp [hΩ, Finset.filter_eq_empty_iff, and_comm]

/-- No two neighbouring atoms are excited. -/
def IsBlockaded (s : Fin N → Bool) : Prop :=
  ∀ i j : Fin N, (j : ℕ) = i + 1 → ¬(s i = true ∧ s j = true)

theorem isBlockaded_flip {s : Fin N → Bool} {j : Fin N} (hs : IsBlockaded s) (hj : CanFlip s j) :
    IsBlockaded (flip s j) := by
  intro a b hab
  rw [← padded_add_two (flip s j) a, ← padded_add_two (flip s j) b]
  by_cases ha : a = j
  · subst ha
    rw [padded_flip_of_ne (i := b + 2) _ _ (by omega), show (b : ℕ) + 2 = a + 3 by omega, hj.2.1]
    simp
  · by_cases hb : b = j
    · subst hb
      rw [padded_flip_of_ne (i := a + 2) _ _ (by omega), show (a : ℕ) + 2 = b + 1 by omega, hj.1]
      simp
    · rw [padded_flip_of_ne _ _ (by omega), padded_flip_of_ne _ _ (by omega), padded_add_two,
        padded_add_two]
      exact hs a b hab

/-- The Hamiltonian leaves the space without neighbouring excited atoms invariant. -/
theorem isBlockaded_of_hamiltonian_ne_zero {Ω : ℝ} {s s' : Fin N → Bool} (hs : IsBlockaded s)
    (h : hamiltonian N Ω s s' ≠ 0) : IsBlockaded s' := by
  have hΩ : Ω ≠ 0 := by rintro rfl; simp [hamiltonian] at h
  obtain ⟨j, hj, rfl⟩ := (hamiltonian_apply_ne_zero_iff hΩ s s').1 h
  exact isBlockaded_flip hs hj

/-- The configurations of `N` atoms without neighbouring excited atoms. -/
abbrev Config (N : ℕ) : Type := {s : Fin N → Bool // IsBlockaded s}

/-- The graph of configurations, with an edge for each possible flip. -/
def fragmentGraph (N : ℕ) : SimpleGraph (Config N) where
  Adj c c' := ∃ j, CanFlip c.val j ∧ c'.val = flip c.val j
  symm := ⟨fun _ _ ⟨j, hj, h⟩ ↦ ⟨j, by rw [h]; exact canFlip_flip.2 hj, by rw [h, flip_flip]⟩⟩
  loopless := ⟨fun c ⟨j, _, h⟩ ↦ by simpa [flip] using congrFun h j⟩

/-- Two configurations are joined exactly if the Hamiltonian has a matrix element between them. -/
theorem fragmentGraph_adj_iff {Ω : ℝ} (hΩ : Ω ≠ 0) (c c' : Config N) :
    (fragmentGraph N).Adj c c' ↔ hamiltonian N Ω c.val c'.val ≠ 0 :=
  (hamiltonian_apply_ne_zero_iff hΩ _ _).symm

/-- The fragments of the space of configurations. -/
abbrev Fragment (N : ℕ) : Type := (fragmentGraph N).ConnectedComponent

/-- The number of configurations in a fragment, the dimension of the corresponding space. -/
noncomputable def Fragment.dim (F : Fragment N) : ℕ := Nat.card F.supp

end LGT.RydbergChain
