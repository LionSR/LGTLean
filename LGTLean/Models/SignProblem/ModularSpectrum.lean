/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Tactic

/-!
# The spectral criterion for intrinsic sign problems

Let a topological phase have topological spins `θ_a` and chiral central charge `c`. In
arXiv:2005.05566 (Conjecture 1) and arXiv:2005.05343 (section on chiral and non-abelian theories)
it is argued that a Hamiltonian of the phase without a sign problem exists only if the eigenvalues
`θ_a exp(-2π i c / 24)` of the modular matrix `T` form a disjoint union of complete sets of roots of
unity. Both papers report a numerical check that this fails for the first one thousand members of
three families. This file proves that it fails for all members:

* `SU(2)_k` Chern–Simons theories, `k ≥ 1` (`not_isUnionOfCompleteSets_su2`),
* bosonic Laughlin phases at filling `1/q`, `q ≥ 2` even
  (`not_isUnionOfCompleteSets_laughlinBoson`),
* fermionic Laughlin phases at filling `1/q`, `q` odd
  (`not_isUnionOfCompleteSets_laughlinFermion`).

The spins and central charges are those of Table I of arXiv:2005.05566. The theorems are about these
numbers. That the criterion implies a sign problem for every local Hamiltonian of the phase is an
argument of the sources that is not formalized; for chiral phases they state it as a conjecture.
For the bosonic families another argument for the sign problem, from the central charge alone, is in
arXiv:2503.21925.

The proof uses two properties of a nonempty union of complete sets: it contains `1`, and it contains
the inverse of each of its elements. For the three families they contradict each other modulo `4`
or modulo `3`.
-/

open Complex Polynomial

namespace LGT.SignProblem

/-- A multiset of complex numbers that is a disjoint union of complete sets of roots of unity, as in
equation (27) of arXiv:2005.05566: `⋃_k R_{n_k}` with `R_n` the set of all `n`-th roots of
unity. -/
def IsUnionOfCompleteSets (s : Multiset ℂ) : Prop :=
  ∃ ns : Multiset ℕ, (∀ n ∈ ns, 0 < n) ∧ s = ns.bind fun n => nthRoots n (1 : ℂ)

theorem IsUnionOfCompleteSets.one_mem {s : Multiset ℂ} (h : IsUnionOfCompleteSets s) (hs : s ≠ 0) :
    (1 : ℂ) ∈ s := by
  obtain ⟨ns, hpos, rfl⟩ := h
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨n, hn, -⟩ := Multiset.mem_bind.mp hz
  exact Multiset.mem_bind.mpr ⟨n, hn, (mem_nthRoots (hpos n hn)).mpr (one_pow n)⟩

theorem IsUnionOfCompleteSets.inv_mem {s : Multiset ℂ} (h : IsUnionOfCompleteSets s) {z : ℂ}
    (hz : z ∈ s) : z⁻¹ ∈ s := by
  obtain ⟨ns, hpos, rfl⟩ := h
  obtain ⟨n, hn, hzn⟩ := Multiset.mem_bind.mp hz
  refine Multiset.mem_bind.mpr ⟨n, hn, (mem_nthRoots (hpos n hn)).mpr ?_⟩
  rw [inv_pow, (mem_nthRoots (hpos n hn)).mp hzn, inv_one]

/-- The eigenvalues `θ_a exp(-2π i c / 24)`, `θ_a = exp(2π i h_a)`, `a = 0, …, N - 1`, of the
modular matrix `T` of a theory with `N` topological spins `h_a` and chiral central charge `c`. -/
noncomputable def modularSpectrum (N : ℕ) (h : ℕ → ℚ) (c : ℚ) : Multiset ℂ :=
  (Multiset.range N).map fun a =>
    exp (2 * Real.pi * I * (h a : ℂ)) * exp (-(2 * Real.pi * I * (c : ℂ) / 24))

private theorem exists_int_of_exp {x : ℚ} (h : exp (2 * Real.pi * I * (x : ℂ)) = 1) :
    ∃ m : ℤ, x = m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨m, ?_⟩
  have : (x : ℂ) = m := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hm]; ring)
  exact_mod_cast this

/-- If the spectrum is a union of complete sets, some `h_a - c / 24` is an integer. -/
theorem exists_spin_eq {N : ℕ} {h : ℕ → ℚ} {c : ℚ} (hN : 0 < N)
    (H : IsUnionOfCompleteSets (modularSpectrum N h c)) : ∃ a : ℕ, ∃ m : ℤ, h a - c / 24 = m := by
  have hne : modularSpectrum N h c ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    simp [modularSpectrum] at this
    omega
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp (H.one_mem hne)
  refine ⟨a, exists_int_of_exp ?_⟩
  rw [← ha, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- If the spectrum is a union of complete sets, every eigenvalue has its inverse in it. -/
theorem exists_spin_add_eq {N : ℕ} {h : ℕ → ℚ} {c : ℚ}
    (H : IsUnionOfCompleteSets (modularSpectrum N h c)) {a : ℕ} (ha : a < N) :
    ∃ b : ℕ, ∃ m : ℤ, h a + h b - c / 12 = m := by
  have hmem := H.inv_mem (Multiset.mem_map_of_mem _ (Multiset.mem_range.mpr ha))
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp hmem
  refine ⟨b, exists_int_of_exp ?_⟩
  have h1 := mul_inv_cancel₀ (mul_ne_zero (Complex.exp_ne_zero (2 * Real.pi * I * (h a : ℂ)))
    (Complex.exp_ne_zero (-(2 * Real.pi * I * (c : ℂ) / 24))))
  rw [← hb, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add] at h1
  rw [← h1]
  congr 1
  push_cast
  ring

/-! ### `SU(2)_k` -/

/-- The spectrum for `SU(2)_k`: `h_a = a (a + 2) / (4 (k + 2))`, `a = 0, …, k`,
`c = 3 k / (k + 2)`. -/
noncomputable def su2Spectrum (k : ℕ) : Multiset ℂ :=
  modularSpectrum (k + 1) (fun a => a * (a + 2) / (4 * (k + 2))) (3 * k / (k + 2))

private theorem sq_emod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left; obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
  · right; obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
    ring_nf; omega

private theorem sq_emod_three (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- For every level `k ≥ 1` the eigenvalues of `T` of the `SU(2)_k` theory are not a union of
complete sets of roots of unity. For `k = 0` the only eigenvalue is `1`. -/
theorem not_isUnionOfCompleteSets_su2 {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsUnionOfCompleteSets (su2Spectrum k) := by
  intro H
  have hN : (k : ℚ) + 2 ≠ 0 := by positivity
  obtain ⟨a, m, h0⟩ := exists_spin_eq (Nat.succ_pos k) H
  obtain ⟨b, l, h1⟩ := exists_spin_add_eq H (a := 0) (by omega)
  obtain ⟨d, j, h2⟩ := exists_spin_add_eq H (a := 1) (by omega)
  have e0 : 2 * ((a : ℤ) + 1) ^ 2 = (k + 2) + 8 * ((k + 2) * m) := by
    field_simp at h0
    have : (2 * ((a : ℚ) + 1) ^ 2) = (k + 2) + 8 * ((k + 2) * m) := by linarith
    exact_mod_cast this
  have e1 : 1 + ((b : ℤ) + 1) ^ 2 = (k + 2) + 4 * ((k + 2) * l) := by
    push_cast at h1
    field_simp at h1
    have : 1 + ((b : ℚ) + 1) ^ 2 = (k + 2) + 4 * ((k + 2) * l) := by linarith
    exact_mod_cast this
  have e2 : 4 + ((d : ℤ) + 1) ^ 2 = (k + 2) + 4 * ((k + 2) * j) := by
    push_cast at h2
    field_simp at h2
    have : 4 + ((d : ℚ) + 1) ^ 2 = (k + 2) + 4 * ((k + 2) * j) := by linarith
    exact_mod_cast this
  have s1 := sq_emod_four ((b : ℤ) + 1)
  have s2 := sq_emod_four ((d : ℤ) + 1)
  generalize ((k : ℤ) + 2) * m = u at *
  generalize ((k : ℤ) + 2) * l = v at *
  generalize ((k : ℤ) + 2) * j = w at *
  omega

/-! ### Laughlin phases -/

/-- The spectrum for the bosonic Laughlin phase at filling `1/q`, `q` even: `h_a = a² / (2 q)`,
`a = 0, …, q - 1`, `c = 1`. -/
noncomputable def laughlinBosonSpectrum (q : ℕ) : Multiset ℂ :=
  modularSpectrum q (fun a => a ^ 2 / (2 * q)) 1

/-- The spectrum for the fermionic Laughlin phase at filling `1/q`, `q` odd:
`h_a = (a + 1/2)² / (2 q)`, `a = 0, …, q - 1`, `c = 1`. -/
noncomputable def laughlinFermionSpectrum (q : ℕ) : Multiset ℂ :=
  modularSpectrum q (fun a => (a + 1 / 2) ^ 2 / (2 * q)) 1

/-- For every even `q ≥ 2` the eigenvalues of `T` of the bosonic Laughlin phase at filling `1/q` are
not a union of complete sets of roots of unity. -/
theorem not_isUnionOfCompleteSets_laughlinBoson {q : ℕ} (hq : Even q) (h0 : 0 < q) :
    ¬ IsUnionOfCompleteSets (laughlinBosonSpectrum q) := by
  intro H
  obtain ⟨r, hr⟩ := hq
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  obtain ⟨a, m, h0⟩ := exists_spin_eq h0 H
  obtain ⟨b, l, h1⟩ := exists_spin_add_eq H (a := 0) (by omega)
  obtain ⟨d, j, h2⟩ := exists_spin_add_eq H (a := 1) (by omega)
  have e0 : 12 * (a : ℤ) ^ 2 = q * (1 + 24 * m) := by
    field_simp at h0
    have : 12 * (a : ℚ) ^ 2 = q * (1 + 24 * m) := by linarith
    exact_mod_cast this
  have e1 : 6 * (b : ℤ) ^ 2 = q * (1 + 12 * l) := by
    push_cast at h1
    field_simp at h1
    have : 6 * (b : ℚ) ^ 2 = q * (1 + 12 * l) := by linarith
    exact_mod_cast this
  have e2 : 6 * (1 + (d : ℤ) ^ 2) = q * (1 + 12 * j) := by
    push_cast at h2
    field_simp at h2
    have : 6 * (1 + (d : ℚ) ^ 2) = q * (1 + 12 * j) := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 6 * s := by
    have h3 : (q : ℤ) + 12 * (q * l) = 6 * (b : ℤ) ^ 2 := by rw [e1]; ring
    generalize (q : ℤ) * l = v at h3
    exact ⟨(q : ℤ) / 6, by omega⟩
  rw [hs] at e0 e1 e2
  have f0 : 2 * (a : ℤ) ^ 2 = s + 24 * (s * m) := by linarith
  have f1 : (b : ℤ) ^ 2 = s + 12 * (s * l) := by linarith
  have f2 : 1 + (d : ℤ) ^ 2 = s + 12 * (s * j) := by linarith
  have s1 := sq_emod_four b
  have s2 := sq_emod_four d
  generalize s * m = u at *
  generalize s * l = v at *
  generalize s * j = w at *
  omega

/-- For every odd `q` the eigenvalues of `T` of the fermionic Laughlin phase at filling `1/q` are
not a union of complete sets of roots of unity. -/
theorem not_isUnionOfCompleteSets_laughlinFermion {q : ℕ} (hq : Odd q) :
    ¬ IsUnionOfCompleteSets (laughlinFermionSpectrum q) := by
  intro H
  have hpos : 0 < q := hq.pos
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  obtain ⟨a, m, h0⟩ := exists_spin_eq hpos H
  have e0 : 3 * (2 * (a : ℤ) + 1) ^ 2 = q * (1 + 24 * m) := by
    field_simp at h0
    have : 3 * (2 * (a : ℚ) + 1) ^ 2 = q * (1 + 24 * m) := by linarith
    exact_mod_cast this
  obtain ⟨r, hr⟩ : ∃ r : ℤ, (q : ℤ) = 3 * r := by
    have h3 : (q : ℤ) + 24 * (q * m) = 3 * (2 * (a : ℤ) + 1) ^ 2 := by rw [e0]; ring
    generalize (q : ℤ) * m = v at h3
    exact ⟨(q : ℤ) / 3, by omega⟩
  obtain ⟨b, l, h1⟩ := exists_spin_add_eq H (a := 0) (by omega)
  obtain ⟨d, j, h2⟩ := exists_spin_add_eq H (a := 1) (by omega)
  have e1 : 3 * (1 + (2 * (b : ℤ) + 1) ^ 2) = 2 * q * (1 + 12 * l) := by
    push_cast at h1
    field_simp at h1
    have : 3 * (1 + (2 * (b : ℚ) + 1) ^ 2) = 2 * q * (1 + 12 * l) := by linarith
    exact_mod_cast this
  have e2 : 3 * (9 + (2 * (d : ℤ) + 1) ^ 2) = 2 * q * (1 + 12 * j) := by
    push_cast at h2
    field_simp at h2
    have : 3 * (9 + (2 * (d : ℚ) + 1) ^ 2) = 2 * q * (1 + 12 * j) := by linarith
    exact_mod_cast this
  rw [hr] at e0 e1 e2
  have f0 : (2 * (a : ℤ) + 1) ^ 2 = r + 24 * (r * m) := by linarith
  have f1 : 1 + (2 * (b : ℤ) + 1) ^ 2 = 2 * r + 24 * (r * l) := by linarith
  have f2 : 9 + (2 * (d : ℤ) + 1) ^ 2 = 2 * r + 24 * (r * j) := by linarith
  have s0 := sq_emod_three (2 * (a : ℤ) + 1)
  have s1 := sq_emod_three (2 * (b : ℤ) + 1)
  have s2 := sq_emod_three (2 * (d : ℤ) + 1)
  generalize r * m = u at *
  generalize r * l = v at *
  generalize r * j = w at *
  generalize (2 * (a : ℤ) + 1) ^ 2 = x at *
  generalize (2 * (b : ℤ) + 1) ^ 2 = y at *
  generalize (2 * (d : ℤ) + 1) ^ 2 = z at *
  omega

end LGT.SignProblem
