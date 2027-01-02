/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.LocalComparison

/-!
# The cost of changing a flux at a plaquette near a given link

The Hamiltonian acts on functions `ψ` of chains `σ : TorusLink L → ℤ/N` on the periodic cubic
lattice `ℤ/L₀ × ℤ/L₁ × ℤ/L₂`. Its energy is a sum of bonds, each of which compares `ψ(σ)` with
`ψ(σ - a ∂p)`, for a plaquette `p` and the chains with `σ ≠ 0` at a link orthogonal to `p` that
meets it. `Cost N n l μ ν r` says that the corresponding bond of an arbitrary link `l` and the
plaquette at `r` in the directions `μ, ν` is at most `18ⁿ` times the energy, up to a fixed factor
and after summation over the translations, and that the plaquette does not contain `l`
(`LGTLean/Examples/WegnerDual/LocalComparison.lean`).

Here `l` is fixed and `r` lies near it: the site of `l` is reached from `r` by one to five steps
forward in each of the first two directions, and by at most two steps in either sense in the
third. Then the cost exponent is at most `28` (`cost_of_offset`), for extents at least `6`. The
proof starts at a plaquette next to `l` and moves the base point by unit steps; a step backward
adds `2` to the exponent, and a step forward `1`.

## Main definitions

* `LGT.WegnerDual.Based`: the bound for the three plaquettes based at a site.
* `LGT.WegnerDual.Apart`: the site differs from that of `l` in the first two coordinates.

## Main results

* `LGT.WegnerDual.cost_of_offset`.
-/

namespace LGT.WegnerDual

open CubicCells (TorusLink TorusVertex)

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

/-- The three plaquettes based at the site `c` have a cost exponent at most `n` with respect to the
link `l`. -/
def Based (N : ℕ) [NeZero N] (n : ℕ) (l : TorusLink L) (c : TorusVertex L) : Prop :=
  ∀ μ ν, μ ≠ ν → Cost N n l μ ν c

/-- The site `c` differs from the site of the link `l` in each of the first two coordinates. -/
def Apart (l : TorusLink L) (c : TorusVertex L) : Prop := l.1 0 ≠ c 0 ∧ l.1 1 ≠ c 1

omit [∀ i, NeZero (L i)] [NeZero N] in
/-- If `c` and the site of `l` differ in the first two coordinates, no plaquette based at `c`
contains `l`. -/
lemma Apart.bd_eq_zero {l : TorusLink L} {c : TorusVertex L} (h : Apart l c) (μ ν : Fin 3)
    (a : ZMod N) :
    bd μ ν c a l = 0 := by
  have h1 (i : Fin 3) : l ≠ (c, i) := fun h' ↦ h.1 (by rw [h'])
  have h2 (i j : Fin 3) : l ≠ (c + u i, j) := fun h' ↦ by
    by_cases hi : (0 : Fin 3) = i
    · exact h.2 (by rw [h']; simp [u_ne (show (1 : Fin 3) ≠ i by rw [← hi]; decide)])
    · exact h.1 (by rw [h']; simp [u_ne hi])
  rw [bd_apply]; simp [h1, h2]

variable (hN : 2 ≤ N) (hL : ∀ i, 2 ≤ L i)
include hN hL

/-- A step of the base point backward in the direction `i` adds `2` to the cost exponent, if the new
base point differs from the site of `l` in the first two coordinates. -/
lemma Based.down {n : ℕ} {l : TorusLink L} {c : TorusVertex L} (h : Based N n l c) (i : Fin 3)
    (hc : Apart l (c - u i)) : Based N (n + 2) l (c - u i) := by
  have hc' : c = c - u i + u i := (sub_add_cancel _ _).symm
  have h1 (ν : Fin 3) (hν : i ≠ ν) : Cost N (n + 1) l i ν (c - u i) := by
    obtain ⟨k, hk, hk'⟩ := exists_third i ν
    exact (h k i hk).hop hN hk hk' hν (hL i) (Or.inl rfl) (Or.inr (Or.inl hc'))
      (hc.bd_eq_zero _ _)
  intro μ ν hμν
  by_cases hμ : i = μ
  · subst hμ; exact (h1 ν hμν).mono (by omega)
  by_cases hν : i = ν
  · subst hν; exact (h1 μ hμ).swap.mono (by omega)
  · exact (h1 μ hμ).hop hN hμ hν hμν (hL μ) (Or.inl rfl) (Or.inl rfl) (hc.bd_eq_zero _ _)

/-- A step of the base point forward in the direction `i` adds `1` to the cost exponent, if the new
base point differs from the site of `l` in the first two coordinates. -/
lemma Based.up {n : ℕ} {l : TorusLink L} {c : TorusVertex L} (h : Based N n l c) (i : Fin 3)
    (hc : Apart l (c + u i)) : Based N (n + 1) l (c + u i) := by
  have h1 (ν : Fin 3) (hν : i ≠ ν) : Cost N (n + 1) l i ν (c + u i) := by
    obtain ⟨k, hk, hk'⟩ := exists_third i ν
    exact (h k i hk).hop hN hk hk' hν (hL i) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
      (hc.bd_eq_zero _ _)
  intro μ ν hμν
  by_cases hμ : i = μ
  · subst hμ; exact h1 ν hμν
  by_cases hν : i = ν
  · subst hν; exact (h1 μ hμ).swap
  · exact (h i μ hμ).hop hN hμ hν hμν (hL μ) (Or.inr (Or.inl rfl)) (Or.inl rfl)
      (hc.bd_eq_zero _ _)

/-- `m` steps backward in the direction `i` add `2 m` to the cost exponent, if every new base point
differs from the site of `l` in the first two coordinates. -/
lemma Based.downs {n : ℕ} {l : TorusLink L} {c : TorusVertex L} (h : Based N n l c)
    (i : Fin 3) (m : ℕ)
    (hc : ∀ k, k < m → Apart l (c - (k + 1) • u i)) : Based N (n + 2 * m) l (c - m • u i) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := (ih fun k hk ↦ hc k (by omega)).down hN hL i
      (by rw [sub_sub, ← succ_nsmul]; exact hc m (by omega))
    rwa [sub_sub, ← succ_nsmul] at this

/-- The plaquettes at the site `l.1 - u 0 - u 1` have a cost exponent at most `2`. -/
lemma based_start (l : TorusLink L) : Based N 2 l (l.1 - u 0 - u 1) := by
  obtain ⟨x, d⟩ := l
  have hL' (i : Fin 3) : Fact (1 < L i) := ⟨hL i⟩
  have ha : Apart (x, d) (x - u 0 - u 1) := by
    constructor
    · simp [u_ne (show (0 : Fin 3) ≠ 1 by decide), eq_sub_iff_add_eq]
    · simp [u_ne (show (1 : Fin 3) ≠ 0 by decide), eq_sub_iff_add_eq]
  have h01 : Cost N 1 (x, d) 0 1 (x - u 0 - u 1) := by
    have hd : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
    rcases hd d with rfl | rfl | rfl
    · have h : Cost N 0 (x, 0) 2 1 (x - u 1) := Cost.of_perp (by decide)
        ⟨(by decide : (0 : Fin 3) ≠ 2), (by decide : (0 : Fin 3) ≠ 1),
          Or.inl (Or.inr (Or.inr (Or.inl (by abel))))⟩
      exact (h.hop hN (by decide) (by decide) (by decide) (hL 1) (Or.inl rfl)
        (Or.inr (Or.inr (Or.inl (by abel)))) (ha.bd_eq_zero _ _)).swap
    · have h : Cost N 0 (x, 1) 2 0 (x - u 0) := Cost.of_perp (by decide)
        ⟨(by decide : (1 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0),
          Or.inl (Or.inr (Or.inr (Or.inl (by abel))))⟩
      exact h.hop hN (by decide) (by decide) (by decide) (hL 0) (Or.inl rfl)
        (Or.inr (Or.inr (Or.inl (by abel)))) (ha.bd_eq_zero _ _)
    · exact (Cost.of_perp (N := N) (l := (x, 2)) (by decide)
        ⟨(by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
          Or.inl (Or.inr (Or.inr (Or.inr (by abel))))⟩).mono (by omega)
  have h12 := h01.hop (l := 2) (r := x - u 0 - u 1) hN (by decide) (by decide) (by decide) (hL 1)
    (Or.inl rfl) (Or.inl rfl) (ha.bd_eq_zero _ _)
  have h02 := h01.swap.hop (l := 2) (r := x - u 0 - u 1) hN (by decide) (by decide) (by decide)
    (hL 0) (Or.inl rfl) (Or.inl rfl) (ha.bd_eq_zero _ _)
  intro μ ν hμν
  have hcases : ∀ μ ν : Fin 3, μ ≠ ν → (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) ∨ (μ = 0 ∧ ν = 2) ∨
      (μ = 2 ∧ ν = 0) ∨ (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) := by decide
  rcases hcases μ ν hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  exacts [h01.mono (by omega), h01.swap.mono (by omega), h02, h02.swap, h12, h12.swap]

omit hL in
/-- **The cost at a bounded distance.** Let all extents be at least `6`, and let the site of the
link `l` be `r + (i + 1, j + 1, k - 2)` with `0 ≤ i, j, k ≤ 4`. Then every plaquette at `r` has a
cost exponent at most `28` with respect to `l`. -/
lemma cost_of_offset (hL6 : ∀ i, 6 ≤ L i) (l : TorusLink L) {r : TorusVertex L} {i j k : ℕ}
    (hi : i < 5)
    (hj : j < 5) (hk : k < 5) (h0 : l.1 0 = r 0 + ((i + 1 : ℕ) : ZMod (L 0)))
    (h1 : l.1 1 = r 1 + ((j + 1 : ℕ) : ZMod (L 1))) (h2 : l.1 2 + 2 = r 2 + (k : ZMod (L 2)))
    {μ ν : Fin 3} (hμν : μ ≠ ν) : Cost N 28 l μ ν r := by
  have hL (i : Fin 3) : 2 ≤ L i := (hL6 i).trans' (by omega)
  have e01 : (0 : Fin 3) ≠ 1 := by decide
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  have e10 : (1 : Fin 3) ≠ 0 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  have e20 : (2 : Fin 3) ≠ 0 := by decide
  have e21 : (2 : Fin 3) ≠ 1 := by decide
  have hne (d : Fin 3) (n : ℕ) (hn : n < 5) (y : ZMod (L d)) : y ≠ y - 1 - n := by
    intro h
    have h' : ((n + 1 : ℕ) : ZMod (L d)) = 0 := by
      push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd (by omega) h') (by have := hL6 d; omega)
  have a1 : Based N (2 + 2 * i) l (l.1 - u 0 - u 1 - i • u 0) :=
    (based_start hN hL l).downs hN hL 0 i fun n hn ↦ ⟨by
      simpa [u_ne e01] using hne 0 (n + 1) (by omega) (l.1 0), by
      simpa [u_ne e10] using hne 1 0 (by omega) (l.1 1)⟩
  have a2 := a1.downs hN hL 1 j fun n hn ↦ ⟨by
      simpa [u_ne e01] using hne 0 i (by omega) (l.1 0), by
      simpa [u_ne e10] using hne 1 (n + 1) (by omega) (l.1 1)⟩
  have hap (c : TorusVertex L) (hc0 : c 0 = l.1 0 - 1 - i) (hc1 : c 1 = l.1 1 - 1
      - j) : Apart l c :=
    ⟨by rw [hc0]; exact hne 0 i hi _, by rw [hc1]; exact hne 1 j hj _⟩
  have a3' := a2.up hN hL 2 (hap _ (by simp [u_ne e01, u_ne e02]) (by simp [u_ne e10, u_ne e12]))
  have a3 := a3'.up hN hL 2 (hap _ (by simp [u_ne e01, u_ne e02]) (by simp [u_ne e10, u_ne e12]))
  have a4 := a3.downs hN hL 2 k fun n _ ↦
    hap _ (by simp [u_ne e01, u_ne e02]) (by simp [u_ne e10, u_ne e12])
  have e : l.1 - u 0 - u 1 - i • u 0 - j • u 1 + u 2 + u 2 - k • u 2 = r := by
    funext d
    have hd : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
    rcases hd d with rfl | rfl | rfl
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, u_same, u_ne e01, u_ne e02, h0]
      simp; ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, u_same, u_ne e10, u_ne e12, h1]
      simp; ring
    · simp [u_ne e20, u_ne e21]
      linear_combination h2
  rw [e] at a4
  exact (a4 μ ν hμν).mono (by omega)

end LGT.WegnerDual
