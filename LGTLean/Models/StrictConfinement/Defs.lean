/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Basic

/-!
# The spin chain of strict confinement

The spin chain of arXiv:1912.04300v3, `manuscript_v3.tex` (Yang, Liu, Gorshkov, Iadecola,
*Hilbert-space fragmentation from strict confinement*), lines 97-105 (`eq:model`),
```
H = Σ_i [J P_{i-1,i+2} (σ⁺_i σ⁻_{i+1} + σ⁻_i σ⁺_{i+1}) + Δ₂ σᶻ_i σᶻ_{i+2}],
P_{i-1,i+2} = 1 + σᶻ_{i-1} σᶻ_{i+2},
```
and the effective Hamiltonian of second order (`eq:Heff2`)
```
H_eff = (λ²/h) Σ_i [σᶻ_{i-1} P_{i-1,i+2} (σ⁺_i σ⁻_{i+1} + h.c.) - σᶻ_{i-1} σᶻ_i σᶻ_{i+1}]
```
of a `ℤ₂` gauge theory with spinless fermions in one dimension, for a strong confining field `h`.
The domain walls of the spins are the fermions. The source obtains the second Hamiltonian by a
Schrieffer-Wolff transformation from a spin model that is dual to the gauge theory; neither step is
formalized here, and the statements are about the two spin Hamiltonians.

**Boundary convention.** As in the source, the chain has `L` spins and the two outer ones are fixed
to point down. Here `L = n + 3`, there are `n + 1` free spins, and the sums are over the `n` pairs
of neighbouring free spins, that is over `2 ≤ i ≤ L - 2`.

**Local fix (range of the sum):** the source prints the upper limit `L - 1`, for which the term
would act on a spin `L + 1`. See `docs/paper-gaps/ylgi19_strict_confinement_range.tex`.

The number of domain walls and the magnetization are conserved
(`domainWalls_eq_of_adj`, `magnetization_eq_of_adj`). A *fragment* is a connected component of the
graph in which two configurations are joined if the Hamiltonian has a matrix element between them;
the graph is the same for both Hamiltonians (`moveGraph_adj_iff`, `moveGraph_adj_iff_effective`).
The source calls it an emergent subsector.
-/

namespace LGT.StrictConfinement

open Matrix

variable {n : ℕ}

/-- The configurations of the free spins; spin up is `true`. -/
abbrev Config (n : ℕ) : Type := Fin (n + 1) → Bool

/-- The spin at the position `i` of the chain: the free spin `j` has the position `j + 1`, and all
other positions are down. -/
def spin (s : Config n) (i : ℕ) : Bool :=
  if h : 1 ≤ i ∧ i - 1 < n + 1 then s ⟨i - 1, h.2⟩ else false

/-- The eigenvalue of `σᶻ`. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

/-- The operator `σᶻ` at the position `i` of the chain. -/
def sigmaZ (n i : ℕ) : Matrix (Config n) (Config n) ℂ :=
  diagonal fun s ↦ (sign (spin s i) : ℂ)

/-- The operator `σ⁺` of the free spin `j`. -/
def raise (j : Fin (n + 1)) : Matrix (Config n) (Config n) ℂ :=
  of fun s s' ↦ if s j = true ∧ s' = Function.update s j false then 1 else 0

/-- The operator `σ⁻` of the free spin `j`. -/
def lower (j : Fin (n + 1)) : Matrix (Config n) (Config n) ℂ :=
  of fun s s' ↦ if s j = false ∧ s' = Function.update s j true then 1 else 0

/-- The exchange `σ⁺_i σ⁻_{i+1} + σ⁻_i σ⁺_{i+1}` of the free spins `j` and `j + 1`. -/
def exchange (j : Fin n) : Matrix (Config n) (Config n) ℂ :=
  raise j.castSucc * lower j.succ + lower j.castSucc * raise j.succ

/-- The model Hamiltonian, `eq:model` of the source. -/
noncomputable def hamiltonian (n : ℕ) (J Δ : ℝ) : Matrix (Config n) (Config n) ℂ :=
  ∑ j : Fin n, ((J : ℂ) • ((1 + sigmaZ n j * sigmaZ n (j + 3)) * exchange j) +
    (Δ : ℂ) • (sigmaZ n (j + 1) * sigmaZ n (j + 3)))

/-- The effective Hamiltonian of second order, `eq:Heff2` of the source, with `κ = λ²/h`. -/
noncomputable def effectiveHamiltonian (n : ℕ) (κ : ℝ) : Matrix (Config n) (Config n) ℂ :=
  (κ : ℂ) • ∑ j : Fin n, (sigmaZ n j * (1 + sigmaZ n j * sigmaZ n (j + 3)) * exchange j -
    sigmaZ n j * sigmaZ n (j + 1) * sigmaZ n (j + 2))

/-- The configuration with the free spins `j` and `j + 1` exchanged. -/
def swap (s : Config n) (j : Fin n) : Config n := s ∘ Equiv.swap j.castSucc j.succ

/-- The free spins `j` and `j + 1` are different and the spins next to them are equal. -/
def CanSwap (s : Config n) (j : Fin n) : Prop :=
  s j.castSucc ≠ s j.succ ∧ spin s j = spin s (j + 3)

theorem spin_castSucc (s : Config n) (j : Fin n) : spin s (j + 1) = s j.castSucc := by
  have : (j : ℕ) < n + 1 := by omega
  simp [spin, this, Fin.castSucc, Fin.castAdd, Fin.castLE]

theorem spin_succ (s : Config n) (j : Fin n) : spin s (j + 2) = s j.succ := by
  simp [spin, Fin.succ]

theorem spin_swap_left (s : Config n) (j : Fin n) : spin (swap s j) (j + 1) = spin s (j + 2) := by
  simp [spin_castSucc, spin_succ, swap]

theorem spin_swap_right (s : Config n) (j : Fin n) : spin (swap s j) (j + 2) = spin s (j + 1) := by
  simp [spin_castSucc, spin_succ, swap]

theorem spin_swap_of_ne (s : Config n) (j : Fin n) {i : ℕ} (h1 : i ≠ j + 1) (h2 : i ≠ j + 2) :
    spin (swap s j) i = spin s i := by
  unfold spin swap
  split_ifs with h
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  · rfl

theorem swap_swap (s : Config n) (j : Fin n) : swap (swap s j) j = s := by
  ext i
  simp [swap]

theorem swap_ne {s : Config n} {j : Fin n} (h : s j.castSucc ≠ s j.succ) : swap s j ≠ s := by
  intro e
  exact h (by simpa [swap] using (congrFun e j.castSucc).symm)

theorem canSwap_swap {s : Config n} {j : Fin n} (h : CanSwap s j) : CanSwap (swap s j) j := by
  refine ⟨by simpa [swap] using h.1.symm, ?_⟩
  rw [spin_swap_of_ne _ _ (by omega) (by omega), spin_swap_of_ne _ _ (by omega) (by omega), h.2]

/-- Exchanges of different pairs give different configurations. -/
theorem swap_injOn {s : Config n} {i j : Fin n} (hi : s i.castSucc ≠ s i.succ)
    (hj : s j.castSucc ≠ s j.succ) (h : swap s i = swap s j) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h' hij
    · exact h'
    · exact (this hj hi h.symm h').symm
  exfalso
  have e := congrFun h i.castSucc
  have e2 : swap s j i.castSucc = s i.castSucc := by
    rw [swap, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  rw [e2] at e
  exact hi (by simpa [swap] using e.symm)

theorem exchange_apply (j : Fin n) (s s' : Config n) :
    exchange j s s' = if s j.castSucc ≠ s j.succ ∧ s' = swap s j then 1 else 0 := by
  have hne : j.succ ≠ j.castSucc := Fin.castSucc_lt_succ.ne'
  have e (b : Bool) (hb : s j.castSucc = b) (hb' : s j.succ = !b) :
      Function.update (Function.update s j.castSucc !b) j.succ b = swap s j := by
    ext i
    by_cases h1 : i = j.succ
    · subst h1; simp [swap, hb]
    · by_cases h2 : i = j.castSucc
      · subst h2; simp [swap, hb', hne.symm]
      · simp [swap, h1, h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
  simp only [exchange, Matrix.add_apply, Matrix.mul_apply, raise, lower, of_apply, ite_and,
    ite_mul, one_mul, zero_mul]
  have e1 := e true
  have e2 := e false
  cases h1 : s j.castSucc <;> cases h2 : s j.succ <;>
    simp_all

/-- The graph of configurations, with an edge for each exchange of two different spins between equal
neighbours. -/
def moveGraph (n : ℕ) : SimpleGraph (Config n) where
  Adj s s' := ∃ j, CanSwap s j ∧ s' = swap s j
  symm := ⟨fun _ _ ⟨j, hj, h⟩ ↦ ⟨j, by rw [h]; exact canSwap_swap hj, by rw [h, swap_swap]⟩⟩
  loopless := ⟨fun _ ⟨_, hj, h⟩ ↦ swap_ne hj.1 h.symm⟩

theorem sum_exchange_ne_zero_iff (a : Fin n → Config n → ℂ)
    (ha : ∀ j s, a j s ≠ 0 ↔ spin s j = spin s (j + 3)) (s s' : Config n) :
    ∑ j, a j s * exchange j s s' ≠ 0 ↔ (moveGraph n).Adj s s' := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [exchange_apply] at hj
    split_ifs at hj with h'
    · exact ⟨j, ⟨h'.1, (ha j s).1 (by simpa using hj)⟩, h'.2⟩
    · simp at hj
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.sum_eq_single j]
    · rw [exchange_apply, ite_eq_left ⟨hj.1, rfl⟩, mul_one]
      exact (ha j s).2 hj.2
    · intro i _ hij
      rw [exchange_apply, ite_eq_right, mul_zero]
      rintro ⟨h1, h2⟩
      exact hij (swap_injOn h1 hj.1 h2.symm)
    · simp

/-- Two different configurations are joined exactly if the model Hamiltonian has a matrix element
between them. -/
theorem moveGraph_adj_iff {J : ℝ} (hJ : J ≠ 0) (Δ : ℝ) {s s' : Config n} (h : s ≠ s') :
    (moveGraph n).Adj s s' ↔ hamiltonian n J Δ s s' ≠ 0 := by
  rw [← sum_exchange_ne_zero_iff
    (fun j s ↦ (J : ℂ) * (1 + sign (spin s j) * sign (spin s (j + 3))))]
  · refine not_congr (Eq.congr_left ?_)
    rw [hamiltonian, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sigmaZ, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, Matrix.add_apply,
      Matrix.smul_apply, diagonal_mul, diagonal_apply_ne _ h, smul_eq_mul]
    ring
  · intro j s
    cases spin s j <;> cases spin s (j + 3) <;> simp [sign, hJ]

/-- Two different configurations are joined exactly if the effective Hamiltonian of the gauge theory
has a matrix element between them. -/
theorem moveGraph_adj_iff_effective {κ : ℝ} (hκ : κ ≠ 0) {s s' : Config n} (h : s ≠ s') :
    (moveGraph n).Adj s s' ↔ effectiveHamiltonian n κ s s' ≠ 0 := by
  rw [← sum_exchange_ne_zero_iff
    (fun j s ↦ (κ : ℂ) * (sign (spin s j) * (1 + sign (spin s j) * sign (spin s (j + 3)))))]
  · refine not_congr (Eq.congr_left ?_)
    rw [effectiveHamiltonian, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sigmaZ, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, Matrix.sub_apply,
      diagonal_mul, diagonal_apply_ne _ h]
    ring
  · intro j s
    cases spin s j <;> cases spin s (j + 3) <;> simp [sign, hκ]

/-! ### The words of a configuration and the conserved quantities -/

/-- The spins of the whole chain, from left to right. -/
def word (s : Config n) : List Bool := (List.range (n + 3)).map (spin s)

/-- The bonds of a word: `true` for a domain wall. -/
def bonds : List Bool → List Bool
  | a :: b :: l => (a ^^ b) :: bonds (b :: l)
  | _ => []

/-- The number of domain walls. -/
def domainWalls (s : Config n) : ℕ := (bonds (word s)).count true

/-- The magnetization `Σ_i σᶻ_i` of the whole chain, which the source denotes by `Sᶻ`. -/
def magnetization (s : Config n) : ℤ := ((word s).map sign).sum

/-- A move exchanges two different letters between equal ones. -/
theorem exists_word_eq {s s' : Config n} (h : (moveGraph n).Adj s s') : ∃ u v a b,
    word s = u ++ a :: b :: (!b) :: a :: v ∧ word s' = u ++ a :: (!b) :: b :: a :: v := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show (j : ℕ) + 4 ≤ n + 3 by omega)
  have e (f : ℕ → Bool) : (List.range (n + 3)).map f = (List.range j).map f ++
      f j :: f (j + 1) :: f (j + 2) :: f (j + 3) :: (List.range' (j + 4) r).map f := by
    rw [hr, List.range_eq_range', ← List.range'_append_1, ← List.range'_append_1,
      List.range_eq_range']
    simp [List.range'_succ]
  have h1 : spin s (j + 2) = !spin s (j + 1) := by
    have := hj.1
    rw [← spin_castSucc s j, ← spin_succ s j] at this
    revert this
    cases spin s (j + 1) <;> cases spin s (j + 2) <;> simp
  refine ⟨(List.range j).map (spin s), (List.range' (j + 4) r).map (spin s), spin s j,
    spin s (j + 1), ?_, ?_⟩
  · rw [word, e, h1, hj.2]
  · rw [word, e, spin_swap_left, spin_swap_right, h1, spin_swap_of_ne _ _ (by omega) (by omega),
      spin_swap_of_ne _ _ (by omega) (by omega), ← hj.2]
    congr 1
    · refine List.map_congr_left fun i hi ↦ ?_
      rw [List.mem_range] at hi
      exact spin_swap_of_ne _ _ (by omega) (by omega)
    · congr 4
      refine List.map_congr_left fun i hi ↦ ?_
      rw [List.mem_range'_1] at hi
      exact spin_swap_of_ne _ _ (by omega) (by omega)

/-- The magnetization is conserved. -/
theorem magnetization_eq_of_adj {s s' : Config n} (h : (moveGraph n).Adj s s') :
    magnetization s = magnetization s' := by
  obtain ⟨u, v, a, b, h1, h2⟩ := exists_word_eq h
  rw [magnetization, magnetization, h1, h2]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

/-- The bonds of two words that differ in a part that does not change the bonds to its left. -/
theorem bonds_append (u v : List Bool) (a : Bool) :
    bonds (u ++ a :: v) = bonds (u ++ [a]) ++ bonds (a :: v) := by
  induction u with
  | nil => simp [bonds]
  | cons x u ih => cases u <;> simp_all [bonds]

/-- The number of domain walls is conserved. -/
theorem domainWalls_eq_of_adj {s s' : Config n} (h : (moveGraph n).Adj s s') :
    domainWalls s = domainWalls s' := by
  obtain ⟨u, v, a, b, h1, h2⟩ := exists_word_eq h
  rw [domainWalls, domainWalls, h1, h2, bonds_append, bonds_append u ((!b) :: _),
    List.count_append, List.count_append]
  cases a <;> cases b <;> simp [bonds]

/-- The fragments: the connected components of the graph of configurations. -/
abbrev Fragment (n : ℕ) : Type := (moveGraph n).ConnectedComponent

/-- The number of configurations in a fragment, the dimension of the corresponding space. -/
noncomputable def Fragment.dim (F : Fragment n) : ℕ := Nat.card F.supp

/-- The symmetry sector with given numbers of domain walls and magnetization. -/
def sector (n : ℕ) (q : ℕ × ℤ) : Set (Config n) := {s | (domainWalls s, magnetization s) = q}

/-- The dimension of a symmetry sector. -/
noncomputable def sectorDim (n : ℕ) (q : ℕ × ℤ) : ℕ := Nat.card (sector n q)

/-- Every fragment lies in one symmetry sector. -/
theorem Fragment.exists_subset_sector (F : Fragment n) : ∃ q, F.supp ⊆ sector n q := by
  induction F using SimpleGraph.ConnectedComponent.ind with
  | h s =>
    refine ⟨(domainWalls s, magnetization s), fun t ht ↦ ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at ht
    obtain ⟨w⟩ := ht
    induction w with
    | nil => rfl
    | cons h _ ih =>
      change (_, _) = (_, _) at ih ⊢
      rw [domainWalls_eq_of_adj h, magnetization_eq_of_adj h, ih]

end LGT.StrictConfinement
