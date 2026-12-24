/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.MassGap
import LGTLean.Net.HermitianNorm
import LGTLean.Net.LocalSchriefferWolff.LocalTerms

/-!
# The effective Hamiltonian of `SU(2)` lattice gauge theory at strong coupling

Consider the Kogut–Susskind Hamiltonian of `SU(2)` on a finite lattice, with the spins of the links
cut off at `j ≤ N/2`,

  `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`.

With `j_e = k_e/2` the number `4 j_e(j_e + 1) = k_e(k_e + 2)` is an integer
(`LGT.SU2Lattice.Untruncated.realCasimir_eq`), so that `H = (g²/8) C + β Σ_p (Tr U_p + Tr U_p†)`
with a leading term `C = Σ_e k_e(k_e + 2)` of integer spectrum: the local Schrieffer–Wolff
transformation for a single charge with a periodic evolution applies
(`LGTLean/Net/LocalSchriefferWolff/LocalTerms.lean`). Several charges with a nonresonance condition
are needed only if links have electric couplings of incommensurate ratio.

If the plaquettes have between one and `k` links and every link lies in at most `d` plaquettes, put
```
J = 2 d (5/2)^k e^{κ₀ k} |β|,    λ₁ = 60 π e^{-κ'} J / (κ₀ - κ'),    0 ≤ κ' < κ₀.
```
For `n ≥ 1` and `g²/8 ≥ n λ₁` there are a unitary `Y` and local Hermitian potentials `D̂`, `V̂` with
`Y H Y* = H_E + D̂ + V̂`, such that

* `D̂_Z` has matrix elements only between configurations of the same electric energy, and `V̂` is
  of size `2^{-n} · 2 J` per link;
* `D̂` is, up to `(8 λ₁ / g²) J` per link, the sum of the resonant parts of the plaquettes: the
  matrix elements of `β (Tr U_p + Tr U_p†)` between configurations with the same value of
  `Σ_{e ∈ p} k_e(k_e + 2)` (`LGT.SU2Lattice.Untruncated.IsLoopFamily.resonantPart_apply`);
* the dressed electric energy `Ĥ_E = Y* H_E Y` differs from `H_E` by at most `6 J` per link and
  satisfies `‖τ_t(Ĥ_E) - Ĥ_E‖ ≤ 2^{-n} (4 J + 12 J² |t|) |E|` for all times;
* `Y`, `D̂` and `V̂` are gauge invariant.

No constant depends on the lattice or on the cutoff `N`, although the norm of `H_E` grows with both.
On the hypercubic torus `(ℤ_L)^d` the plaquettes have four links and a link lies in at most
`2 (d - 1)` of them, and `J = (625/4) (d - 1) e^{4 κ₀} |β|`.

**The resonant transitions.** If the spins of the configurations `x` and `y` differ by `½` on each
of the four links of a plaquette, with `r` of them raised from `y` to `x`, the energies agree if and
only if `Σ_raised k_e(y) - Σ_lowered k_e(y) = 2 - 2 r`
(`LGT.SU2Lattice.Untruncated.sum_casimirCharge_eq_iff`). In particular there is no resonant
transition for `r = 0` and `r = 4`.

The bound `2 (5/2)^k |β|` on the norm of a plaquette term is that of the column sums, which holds
for both matrices of a Wilson loop used in this library: with the link variables cut off, and for
the compression of the loop with all spins (`LGT.SU2Lattice.Untruncated.IsLoopFamily`).

**Scope restriction (spin cutoff):** the operators act on the states with `j_e ≤ N/2`. The bounds do
not depend on `N`. See `docs/paper-gaps/zcr16_su2_mass_gap_confinement.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`, with `β = -1/(2g²)`. The theorem is that
of `LGTLean/Net/LocalSchriefferWolff/LocalTerms.lean`; its application here is ours.

## Main definitions

* `LGT.SU2Lattice.Untruncated.casimirCharge` — the integer `4 j(j + 1)`.
* `LGT.SU2Lattice.Untruncated.plaquetteTerm` — the term `β (A(p) + A(p⁻¹))`.

## Main results

* `LGT.SU2Lattice.Untruncated.loopHamiltonian_eq` — `H = (g²/8) C + Σ_p β (A(p) + A(p⁻¹))`.
* `LGT.SU2Lattice.Untruncated.IsLoopFamily.exists_isEffectiveHamiltonian`,
  `LGT.SU2Lattice.Untruncated.exists_isEffectiveHamiltonian_hypercubic`.
* `LGT.SU2Lattice.Untruncated.IsLoopFamily.commute_gauge`.
-/

open ManyBody ManyBody.Potential Finset
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-- A path with at least one link has a link. -/
theorem Lattice.Path.links_nonempty {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x y : V}
    {p : Λ.Path x y} (h : p.length ≠ 0) : p.links.Nonempty := by
  cases p with
  | nil => exact absurd rfl h
  | forward e p => exact ⟨e, mem_insert_self _ _⟩
  | backward e p => exact ⟨e, mem_insert_self _ _⟩

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

/-! ### The electric energy is an integer multiple of `g²/8` -/

/-- **The integer** `4 j(j + 1) = k(k + 2)` of a state `|j m n⟩` of a link, with `k = 2 j`. -/
def casimirCharge {E : Type*} {N : ℕ} (_ : E) (a : TruncatedLabel N) : ℤ :=
  (a.1 : ℕ) * ((a.1 : ℕ) + 2)

/-- **The electric energy of a link is an integer multiple of `g²/8`**:
`(g²/2) j(j + 1) = (g²/8) k(k + 2)` for `j = k/2`. -/
theorem realCasimir_eq (g2 : ℝ) (k : ℕ) : realCasimir g2 k = g2 / 8 * ((k * (k + 2) : ℤ) : ℝ) := by
  rw [realCasimir]
  push_cast
  ring

/-- **The resonance condition of a plaquette.** Let the numbers `k_e` be raised by one on a set `R`
of links and lowered by one on the others, `s` links in all. The sum of the `k_e(k_e + 2)` stays the
same if and only if `2 Σ_{e ∈ R} k_e + 3 |R| = 2 Σ_{e ∉ R} k_e + (s - |R|)`. -/
theorem sum_mul_add_two_eq_iff {ι : Type*} [DecidableEq ι] {s R : Finset ι} (hR : R ⊆ s)
    {k k' : ι → ℤ} (h1 : ∀ e ∈ R, k' e = k e + 1) (h2 : ∀ e ∈ s \ R, k' e = k e - 1) :
    ∑ e ∈ s, k' e * (k' e + 2) = ∑ e ∈ s, k e * (k e + 2) ↔
      2 * ∑ e ∈ R, k e + 3 * #R = 2 * ∑ e ∈ s \ R, k e + #(s \ R) := by
  have h3 : ∑ e ∈ R, k' e * (k' e + 2) =
      ∑ e ∈ R, k e * (k e + 2) + (2 * ∑ e ∈ R, k e + 3 * #R) := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    rw [h1 e he]
    push_cast
    ring
  have h4 : ∑ e ∈ s \ R, k' e * (k' e + 2) =
      ∑ e ∈ s \ R, k e * (k e + 2) - (2 * ∑ e ∈ s \ R, k e + #(s \ R)) := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    rw [h2 e he]
    push_cast
    ring
  rw [← sum_sdiff hR, ← sum_sdiff (f := fun e ↦ k e * (k e + 2)) hR, h3, h4]
  constructor <;> intro h <;> linarith

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E P : Type*} {Λ : Lattice V E} {N : ℕ}

/-- **The energies of two configurations that differ by the spin `½` on each of four links** `s`,
raised from `y` to `x` on the set `R` and lowered on the others, are equal if and only if
`Σ_{e ∈ R} k_e(y) - Σ_{e ∈ s ∖ R} k_e(y) = 2 - 2 |R|`. -/
theorem sum_casimirCharge_eq_iff [DecidableEq E] {s R : Finset E} (hR : R ⊆ s) (hs : #s = 4)
    {x y : Config fun _ : E ↦ TruncatedLabel N}
    (h1 : ∀ e ∈ R, ((x e).1 : ℕ) = (y e).1 + 1) (h2 : ∀ e ∈ s \ R, ((x e).1 : ℕ) + 1 = (y e).1) :
    ∑ e ∈ s, casimirCharge e (x e) = ∑ e ∈ s, casimirCharge e (y e) ↔
      ∑ e ∈ R, ((y e).1 : ℤ) - ∑ e ∈ s \ R, ((y e).1 : ℤ) = 2 - 2 * #R := by
  refine (sum_mul_add_two_eq_iff (k' := fun e ↦ ((x e).1 : ℤ)) (k := fun e ↦ ((y e).1 : ℤ)) hR
    (fun e he ↦ by have := h1 e he; omega)
    (fun e he ↦ by have := h2 e he; omega)).trans ?_
  have h3 := card_sdiff_add_card_eq_card hR
  constructor <;> intro h <;> omega

/-! ### The Hamiltonian -/

variable [Fintype E]

/-- The magnetic term `β (A(p) + A(p⁻¹))` of the plaquette `p`. -/
def plaquetteTerm (A : ∀ x, Λ.Path x x → ConfigMatrix E N) (plaq : P → Σ x : V, Λ.Path x x)
    (β : ℝ) (p : P) : ConfigMatrix E N :=
  (β : ℂ) • (A _ (plaq p).2 + A _ (plaq p).2.reverse)

/-- **The electric energy is `(g²/8) Σ_e k_e(k_e + 2)`**, so that
`H = (g²/8) C + Σ_p β (A(p) + A(p⁻¹))`. -/
theorem loopHamiltonian_eq [Fintype P] (A : ∀ x, Λ.Path x x → ConfigMatrix E N)
    (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ) :
    loopHamiltonian A plaq g2 β =
      (g2 / 8) • diagonalCharge (fun e : E ↦ casimirCharge (N := N) e) +
        ∑ p, plaquetteTerm A plaq β p := by
  refine congrArg₂ (· + ·) ?_ rfl
  ext x y
  rw [Matrix.smul_apply, diagonalCharge, intDiagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [Complex.real_smul, ProductVacuum.energy]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [linkEnergy, realCasimir_eq, casimirCharge]
    push_cast
    ring
  · rw [smul_zero]

variable [DecidableEq E] {A : ∀ x, Λ.Path x x → ConfigMatrix E N} (hA : IsLoopFamily D hD Λ N A)
  {plaq : P → Σ x : V, Λ.Path x x} {g2 β κ₀ κ' : ℝ} {k d n : ℕ}

namespace IsLoopFamily

include hA

/-- The magnetic term of a plaquette is Hermitian. -/
theorem isHermitian_plaquetteTerm (p : P) : (plaquetteTerm A plaq β p).IsHermitian := by
  rw [plaquetteTerm, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    ← hA.conjTranspose_eq, Matrix.conjTranspose_conjTranspose, add_comm]
  exact congrArg (· • _) (Complex.conj_ofReal β)

theorem plaquetteTerm_mem (p : P) :
    plaquetteTerm A plaq β p ∈ supportedOperators (fun _ : E ↦ TruncatedLabel N)
      (plaq p).2.links :=
  Subalgebra.smul_mem _ (add_mem (hA.mem _)
    ((plaq p).2.links_reverse ▸ hA.mem (plaq p).2.reverse)) _

/-- **The resonant part of the magnetic term of a plaquette**: its matrix elements between
configurations with the same value of `Σ_{e ∈ p} k_e(k_e + 2)`, the electric energy of the links of
the plaquette in units of `g²/8`. -/
theorem resonantPart_apply (p : P) (x y : Config fun _ : E ↦ TruncatedLabel N) :
    resonantPart (fun x ↦ ∑ e, casimirCharge e (x e)) (plaquetteTerm A plaq β p) x y =
      if ∑ e ∈ (plaq p).2.links, casimirCharge e (x e) =
          ∑ e ∈ (plaq p).2.links, casimirCharge e (y e)
        then (β : ℂ) * (A _ (plaq p).2 x y + A _ (plaq p).2.reverse x y) else 0 :=
  resonantPart_apply_of_mem _ (hA.plaquetteTerm_mem p) x y

/-- The norm of the magnetic term of a plaquette with at most `k` links is at most
`2 |β| (5/2)^k`, for every cutoff. -/
theorem norm_plaquetteTerm_le {p : P} (h0 : (plaq p).2.length ≠ 0) (hk : (plaq p).2.length ≤ k) :
    ‖plaquetteTerm A plaq β p‖ ≤ 2 * |β| * (5 / 2) ^ k :=
  (hA.isHermitian_plaquetteTerm p).l2_opNorm_le_of_sum_norm_le (by positivity) fun y ↦
    hA.sum_norm_term_le β h0 hk y

/-- **The effective Hamiltonian at strong coupling on any finite lattice.** If the plaquettes have
between one and `k` links, every link lies in at most `d` plaquettes, `0 ≤ κ' < κ₀`, `n ≥ 1` and
`g²/8 ≥ n λ₁` with `J = 2 d (5/2)^k e^{κ₀ k} |β|` and `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, there is an
effective Hamiltonian of order `n` for the leading term `(g²/8) Σ_e k_e(k_e + 2)`, the electric
energy, and the magnetic terms of the plaquettes. The constants do not depend on the lattice or on
the cutoff of the spins. -/
theorem exists_isEffectiveHamiltonian [Fintype P] (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0)
    (hk : ∀ p, (plaq p).2.length ≤ k) (hd : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ d) (hκ' : 0 ≤ κ')
    (hκ : κ' < κ₀) (hn : 0 < n)
    (hstrong : n * energyScale (2 * d * (5 / 2) ^ k * Real.exp (κ₀ * k) * |β|) κ₀ κ' ≤ g2 / 8) :
    ∃ Y D' V', IsEffectiveHamiltonian (matrixNet fun _ : E ↦ TruncatedLabel N)
      (diagonalCharge fun e : E ↦ casimirCharge (N := N) e) (fun p ↦ (plaq p).2.links)
      (plaquetteTerm A plaq β) (g2 / 8) κ₀ κ' (2 * d * (5 / 2) ^ k * Real.exp (κ₀ * k) * |β|) n
      Y D' V' := by
  refine exists_isEffectiveHamiltonian_diagonal _ hA.plaquetteTerm_mem
    hA.isHermitian_plaquetteTerm (fun p ↦ Lattice.Path.links_nonempty (h0 p)) (by positivity) hκ'
    hκ hn (by positivity) (fun e ↦ ?_) hstrong
  calc _ ≤ ∑ p with e ∈ (plaq p).2.links,
        Real.exp (κ₀ * k) * (2 * |β| * (5 / 2) ^ k) := by
        refine sum_le_sum fun p _ ↦ mul_le_mul (Real.exp_le_exp.mpr ?_)
          (hA.norm_plaquetteTerm_le (h0 p) (hk p)) (norm_nonneg _) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast (plaq p).2.card_links_le_length.trans (hk p)) (hκ'.trans hκ.le)
    _ ≤ d * (Real.exp (κ₀ * k) * (2 * |β| * (5 / 2) ^ k)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact hd e
    _ = _ := by ring

variable {lam J : ℝ} {Y : ConfigMatrix E N} {D' V' : Finset E → ConfigMatrix E N}

/-- **The effective Hamiltonian is gauge invariant**: the transformation `Y` and all the terms
`D̂_Z` and `V̂_Z` commute with the gauge transformations. -/
theorem commute_gauge [Fintype P]
    (H : IsEffectiveHamiltonian (matrixNet fun _ : E ↦ TruncatedLabel N)
      (diagonalCharge fun e : E ↦ casimirCharge (N := N) e) (fun p ↦ (plaq p).2.links)
      (plaquetteTerm A plaq β) lam κ₀ κ' J n Y D' V') (g : V → G) :
    Commute (Matrix.piKronecker (gaugeMatrix D hD Λ N g)) Y ∧
      ∀ Z, Commute (Matrix.piKronecker (gaugeMatrix D hD Λ N g)) (D' Z) ∧
        Commute (Matrix.piKronecker (gaugeMatrix D hD Λ N g)) (V' Z) := by
  refine H.commute _ (Matrix.ext fun z y ↦ ?_) fun p ↦
    ((hA.commute g _).add_right (hA.commute g _)).smul_right _
  rw [diagonalCharge, intDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  by_cases h : Matrix.piKronecker (gaugeMatrix D hD Λ N g) z y = 0
  · rw [h, mul_zero, mul_zero]
  · rw [Matrix.piKronecker_apply] at h
    congr 2
    refine sum_congr rfl fun e _ ↦ ?_
    exact congrArg (fun K : Fin (N + 1) ↦ ((K : ℕ) : ℤ) * ((K : ℕ) + 2))
      (fst_eq_of_gaugeMatrix_ne_zero D hD Λ
        (prod_ne_zero_iff.mp h e (mem_univ e))).symm

end IsLoopFamily

/-! ### The hypercubic torus -/

/-- **The effective Hamiltonian of `SU(2)` lattice gauge theory at strong coupling on the hypercubic
torus** `(ℤ_L)^d`, `L ≥ 2`, for the Hamiltonian
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` with the link variables cut off at
`j_e ≤ N/2`. For `0 ≤ κ' < κ₀`, `n ≥ 1` and `g²/8 ≥ n λ₁` with
`J = (625/4) (d - 1) e^{4 κ₀} |β|` and `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` there is an effective
Hamiltonian of order `n`. The constants do not depend on `L` or `N`. -/
theorem exists_isEffectiveHamiltonian_hypercubic (hD : ∀ g, (D g).det = 1) (N : ℕ) {L : ℕ}
    [NeZero L] [Fact (1 < L)] (hg : 0 < g2) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hstrong : n * energyScale (625 / 4 * (d - 1 : ℕ) * Real.exp (4 * κ₀) * |β|) κ₀ κ' ≤ g2 / 8) :
    ∃ Y D' V', IsEffectiveHamiltonian
      (matrixNet fun _ : (Fin d → ZMod L) × Fin d ↦ TruncatedLabel N)
      (diagonalCharge fun e ↦ casimirCharge (N := N) e)
      (fun p ↦ (hypercubicSquares L d p).2.links)
      (plaquetteTerm (fun _ p ↦ truncatedLoop D hD (hypercubicTorus L d) N p)
        (hypercubicSquares L d) β) (g2 / 8) κ₀ κ'
      (625 / 4 * (d - 1 : ℕ) * Real.exp (4 * κ₀) * |β|) n Y D' V' := by
  have hlen : ∀ p, (hypercubicSquares L d p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hJ : 2 * ((2 * (d - 1) : ℕ) : ℝ) * (5 / 2) ^ 4 * Real.exp (κ₀ * (4 : ℕ)) * |β| =
      625 / 4 * (d - 1 : ℕ) * Real.exp (4 * κ₀) * |β| := by
    rw [mul_comm κ₀]
    push_cast
    ring
  have h := (isLoopFamily_truncatedLoop D hD (hypercubicTorus L d) N).exists_isEffectiveHamiltonian
    (plaq := hypercubicSquares L d) (β := β) (n := n) hg (fun p ↦ by rw [hlen]; norm_num)
    (fun p ↦ (hlen p).le) card_filter_mem_links_hypercubicSquares_le hκ' hκ hn (by rwa [hJ])
  rwa [hJ] at h

end Untruncated

end SU2Lattice

end LGT

end
