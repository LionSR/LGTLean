/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodLattice
import LGTLean.Reduction.FeshbachFourthConverse

/-!
# The loop method: the plaquette spectrum with multiplicities, to order `ε⁶ / Δ⁵`

`LGT.LoopMethodBound` and `LGT.LoopMethodLattice` identify the fourth-order effective
Hamiltonian of the loop method of Zohar, Cirac and Reznik with the plaquette Hamiltonian and
show that every eigenvalue of `H = H₀ + V` in the window `2 |e| ≤ Δ` is close to an eigenvalue
of it. This file proves the comparison in both directions, with multiplicities, and with the
error `O(ε⁶ / Δ⁵)`, from `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth`.

That theorem needs, besides `P V P = 0` and `P V R V R V P = 0`, the vanishing of the two words
of order five `P V R² V R V P` and `P V R V R V R V R V P`. Both are odd in the hops:

* on one plaquette, the parity `p₀ - p₁ + p₂ - p₃` anticommutes with `V` and commutes with `R`,
  so `p₀ X p₀ = 0` for both words (`LGT.ParityOrders`);
* on several plaquettes, the parity of each ancilla commutes with the reduced resolvent
  (`parity_resolvent`, from the uniqueness of the reduced resolvent and the commutation of the
  parity with `H₀`), and in a word of five hops some ancilla hops an odd number of times
  (`fifthOrder_eq_zero`); the word with `R²` reduces to the third order of `V` by the exact
  action of `R` on few excitations (`thirdOrder_resolvent_eq_zero`).

The effective Hamiltonian on `K` is `c - b T` with `T` the (weighted) plaquette operator and
`b > 0`, so its eigenvalues, sorted decreasingly, are `c - b ν` with `ν` the eigenvalues of `T`
sorted increasingly (`LGT.Feshbach.eigenvalues_eq_sub_mul_eigenvalues_rev`): the `k`-th lowest
eigenvalue of `H` is paired with the `k`-th largest eigenvalue of the plaquette operator.

With `two_mul_abs_eigenvalues_le_iff` (exactly `dim K` eigenvalues of `H` lie in the window),
this is the statement of the source that the low-energy spectrum of the ancilla model is that of
the plaquette Hamiltonian, with the coefficient of each plaquette `-εᵢ⁴ / Δ³` computed in
`LGT.LoopMethodBound` and `LGT.LoopMethodLattice`.

The effective Hamiltonian for the fermions of the source on the whole torus is
`LGT.LoopMethodSeries.loopMethod_torus` (`LGTLean.Examples.LoopMethodFock`); the source states no
error bound. In the bounds of this file the ancillas are those of `LGT.LoopMethodBound.Plaquette`
and `LGT.LoopMethodLattice.Lattice`, one for each plaquette with commuting projections and hops,
rather than the two fermion species of [AngMom] on the special vertices; the condition
`8 Σᵢ |εᵢ| ≤ Δ` and the error `2048 (Σᵢ |εᵢ|)⁶ / Δ⁵` grow with the number of plaquettes and are not
uniform in the size of the lattice. See `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 (the loop method, "fourth
order processes", "the perturbative series … contains only even orders") and the figure
`loopfig` (lines 2403–2412); Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793,
arXiv:1105.0675.

## Main results

* `LGT.LoopMethodBound.Plaquette.fifthOrder_eq_zero`,
  `LGT.LoopMethodBound.Plaquette.thirdOrder_resolvent_eq_zero`,
  `LGT.LoopMethodLattice.Lattice.fifthOrder_eq_zero`,
  `LGT.LoopMethodLattice.Lattice.thirdOrder_resolvent_eq_zero`: the words of order five vanish.
* `LGT.LoopMethodBound.Plaquette.two_mul_abs_eigenvalues_le_iff`,
  `LGT.LoopMethodLattice.Lattice.two_mul_abs_eigenvalues_le_iff`: exactly `dim K` eigenvalues of
  `H` lie in the window `2 |e| ≤ Δ`.
* `LGT.LoopMethodBound.Plaquette.abs_eigenvalues_sub_plaquette_le`: on one plaquette, for
  `8 |ε| ≤ Δ`, the `k`-th lowest eigenvalue of `H` lies within `2048 ε⁶ / Δ⁵` of
  `-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) ν_k`, `ν_k` the `k`-th largest eigenvalue of
  `U_□ + U_□†` on `K`.
* `LGT.LoopMethodLattice.Lattice.abs_eigenvalues_sub_plaquette_le`: on several plaquettes, for
  `8 Σᵢ |εᵢ| ≤ Δ`, the `k`-th lowest eigenvalue of `H` lies within `2048 (Σᵢ |εᵢ|)⁶ / Δ⁵` of
  `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν_k / Δ³`, `ν_k` the `k`-th largest eigenvalue of
  `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`.
-/

namespace LGT

open Feshbach ParityOrders Module.End

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem eq_zero_of_eq_neg' {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A list of odd length contains some element an odd number of times. -/
private theorem exists_odd_count [DecidableEq ι] {l : List ι} (h : Odd l.length) :
    ∃ a, Odd (l.count a) := by
  by_contra hc
  push Not at hc
  have : Even l.length := by
    rw [← List.sum_toFinset_count_eq_length]
    exact Finset.even_sum _ fun a _ ↦ Nat.not_odd_iff_even.mp (hc a)
  exact (Nat.not_even_iff_odd.mpr h) this

namespace LoopMethodBound

namespace Plaquette

variable (L : Plaquette E)

/-- `⟨S^k u, w⟩ = ⟨u, S^{-k} w⟩`. -/
theorem inner_hop_pow (k : ℕ) (u w : E) :
    ⟪(L.hop ^ k) u, w⟫_ℂ = ⟪u, (L.hopInv ^ k) w⟫_ℂ := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ', Module.End.mul_apply, ih, L.inner_hop,
      Module.End.mul_apply]

/-- `U_□ + U_□† = S⁴ + S⁻⁴` is symmetric. -/
theorem isSymmetric_plaquetteOp : (L.hop ^ 4 + L.hopInv ^ 4).IsSymmetric := by
  intro u w
  have h : ⟪(L.hopInv ^ 4) u, w⟫_ℂ = ⟪u, (L.hop ^ 4) w⟫_ℂ := by
    rw [← inner_conj_symm, ← L.inner_hop_pow, inner_conj_symm]
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, L.inner_hop_pow,
    h, add_comm]

/-- The plaquette operator `U_□ + U_□†` on the low-energy space is symmetric. -/
theorem isSymmetric_plaquette [L.lowSpace.HasOrthogonalProjection] : L.plaquette.IsSymmetric :=
  L.isSymmetric_plaquetteOp.restrict_invariant _

/-- The parity `p₀ - p₁ + p₂ - p₃` is symmetric. -/
theorem isSymmetric_parity : L.parity.IsSymmetric :=
  (((L.isSymmetric_proj 0).sub (L.isSymmetric_proj 1)).add (L.isSymmetric_proj 2)).sub
    (L.isSymmetric_proj 3)

variable [L.lowSpace.HasOrthogonalProjection]

/-- The fifth-order word with a squared resolvent vanishes: `P V R² V R V P = 0`, by the
parity. Source: arXiv:1503.02312, lines 2373–2379. -/
theorem thirdOrder_resolvent_eq_zero (Δ ε : ℝ) :
    ∀ u ∈ L.lowSpace, L.lowSpace.starProjection (L.hopping ε (L.resolvent Δ (L.resolvent Δ
      (L.hopping ε (L.resolvent Δ (L.hopping ε u)))))) = 0 := by
  intro u hu
  have hV := L.antiCommute_hopping ε
  have hR := L.commute_resolvent Δ
  have hX : AntiCommute L.parity (L.hopping ε * L.resolvent Δ * L.resolvent Δ * L.hopping ε *
      L.resolvent Δ * L.hopping ε) :=
    AntiCommute.commute_mul (((hV.mul_commute hR).mul_commute hR).mul hV |>.mul_right hR) hV
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.proj_mul_proj_eq_zero hX)
  simp only [Module.End.mul_apply, LinearMap.zero_apply, L.mem_lowSpace.mp hu] at h
  rw [L.starProjection_lowSpace, h]

/-- The fifth order vanishes: `P V R V R V R V R V P = 0`, by the parity. Source:
arXiv:1503.02312, lines 2373–2379 ("the perturbative series … contains only even orders"). -/
theorem fifthOrder_eq_zero (Δ ε : ℝ) :
    ∀ u ∈ L.lowSpace, L.lowSpace.starProjection (L.hopping ε (L.resolvent Δ (L.hopping ε
      (L.resolvent Δ (L.hopping ε (L.resolvent Δ (L.hopping ε (L.resolvent Δ
        (L.hopping ε u))))))))) = 0 := by
  intro u hu
  have hV := L.antiCommute_hopping ε
  have hR := L.commute_resolvent Δ
  have h3 : AntiCommute L.parity (L.hopping ε * L.resolvent Δ * L.hopping ε * L.resolvent Δ *
      L.hopping ε) :=
    AntiCommute.commute_mul ((hV.mul_commute hR).mul hV |>.mul_right hR) hV
  have hX : AntiCommute L.parity (L.hopping ε * L.resolvent Δ * L.hopping ε * L.resolvent Δ *
      L.hopping ε * L.resolvent Δ * L.hopping ε * L.resolvent Δ * L.hopping ε) :=
    AntiCommute.commute_mul ((h3.mul_commute hR).mul hV |>.mul_right hR) hV
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.proj_mul_proj_eq_zero hX)
  simp only [Module.End.mul_apply, LinearMap.zero_apply, L.mem_lowSpace.mp hu] at h
  rw [L.starProjection_lowSpace, h]

variable [FiniteDimensional ℂ E]

/-- **Exactly `dim K` eigenvalues of `H` lie in the window `2 |λ| ≤ Δ`**: the `i`-th eigenvalue
of `H₀ + V` (sorted decreasingly) is in the window if and only if `i ≥ n - dim K`. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem two_mul_abs_eigenvalues_le_iff {Δ ε : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ L.lowSpace = m) (i : Fin n) :
    2 * |((L.isSymmetric_penalty Δ).add (L.isSymmetric_hopping ε)).eigenvalues hn i| ≤ Δ ↔
      n - m ≤ i :=
  Feshbach.two_mul_abs_eigenvalues_le_iff (L.isSymmetric_penalty Δ)
    (fun x hx ↦ L.penalty_apply_of_mem Δ hx) hΔ (L.gap_penalty Δ) (L.isSymmetric_hopping ε)
    (by positivity) (L.norm_hopping_apply_le ε) (by linarith) (fun x hx ↦
      ⟨(L.resolvent_spec hΔ.ne' _).1, by
        rw [(L.resolvent_spec hΔ.ne' _).2, L.firstOrder_eq_zero ε x hx, sub_zero]⟩) hn hm i

/-- **The plaquette at fourth order, both directions, with multiplicities.** If `8 |ε| ≤ Δ`,
sort the eigenvalues of `H₀ + V` decreasingly, `λ₀ ≥ ⋯ ≥ λ_{n-1}`, and those of the plaquette
operator `U_□ + U_□†` on the low-energy space decreasingly, `ν₀ ≥ ⋯ ≥ ν_{m-1}`. Then the
`k`-th lowest eigenvalue `λ_{n-1-k}` of `H₀ + V` lies within `2048 ε⁶ / Δ⁵` of
`-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) ν_k`. Together with `two_mul_abs_eigenvalues_le_iff`, the
eigenvalues of `H₀ + V` in the window `2 |λ| ≤ Δ` are, with multiplicity, those of the effective
plaquette Hamiltonian up to `O(ε⁶ / Δ⁵)`. Source: arXiv:1503.02312, lines 2367–2379 (the
plaquette interactions as fourth-order processes, the odd orders vanishing);
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_plaquette_le {Δ ε : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ L.lowSpace = m) {i : Fin n}
    {k : Fin m} (hik : (i : ℕ) + k + 1 = n) :
    |((L.isSymmetric_penalty Δ).add (L.isSymmetric_hopping ε)).eigenvalues hn i -
        (-(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3 -
          ε ^ 4 / Δ ^ 3 * L.isSymmetric_plaquette.eigenvalues hm k)| ≤
      2048 * ε ^ 6 / Δ ^ 5 := by
  have hR := L.resolvent_spec hΔ.ne'
  have hmn : m ≤ n := hm ▸ hn ▸ L.lowSpace.finrank_le
  have hk := k.isLt
  have h := abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth (L.isSymmetric_penalty Δ)
    (fun x hx ↦ L.penalty_apply_of_mem Δ hx) hΔ (L.gap_penalty Δ) (L.isSymmetric_hopping ε)
    (by positivity) (L.norm_hopping_apply_le ε) (by linarith) hR (L.firstOrder_eq_zero ε)
    (L.thirdOrder_eq_zero Δ ε) (L.thirdOrder_resolvent_eq_zero Δ ε) (L.fifthOrder_eq_zero Δ ε)
    hn hm (i := i) (j := k.rev) (by rw [Fin.val_rev]; omega)
  have hS := eigenvalues_eq_sub_mul_eigenvalues_rev
    (isSymmetric_fourthOrderOn (L.isSymmetric_penalty Δ) (L.isSymmetric_hopping ε) hR
      (L.firstOrder_eq_zero ε)) L.isSymmetric_plaquette
    (c := -(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3) (b := ε ^ 4 / Δ ^ 3) (by positivity)
    (by rw [L.fourthOrderOn_eq]; push_cast; rfl) hm k.rev
  rw [hS, Fin.rev_rev] at h
  refine h.trans_eq ?_
  have h6 : |ε| ^ 6 = ε ^ 6 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [mul_pow, h6]
  ring

end Plaquette

end LoopMethodBound

namespace LoopMethodLattice

open LoopMethodBound

namespace Lattice

variable (M : Lattice ι E)

/-- The parity of the ancilla `a` commutes with the projections of every ancilla. -/
theorem commute_parity_proj (a i : ι) (y : ZMod 4) :
    Commute (M.plaq a).parity ((M.plaq i).proj y) := by
  by_cases h : a = i
  · subst h
    exact (M.plaq a).commute_parity_proj y
  · have c := fun x ↦ M.commute_proj a i h x y
    unfold Plaquette.parity
    exact (((c 0).sub_left (c 1)).add_left (c 2)).sub_left (c 3)

/-- The parity of each ancilla preserves `Kᗮ`. -/
theorem parity_mem_orthogonal (a : ι) {y : E} (hy : y ∈ M.lowSpaceᗮ) :
    (M.plaq a).parity y ∈ M.lowSpaceᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun k hk ↦ ?_
  rw [← (M.plaq a).isSymmetric_parity, M.parity_apply_of_mem hk a]
  exact Submodule.inner_right_of_mem_orthogonal hk hy

/-- The word `R W_{l₁} R W_{l₂} ⋯ R W_{lₙ} u` of hops, each followed by `R`. -/
def wordR (R : E →ₗ[ℂ] E) (l : List ι) (u : E) : E :=
  l.foldr (fun i y ↦ R (M.hops i y)) u

variable [Fintype ι]

/-- The parity of each ancilla commutes with the penalty `H₀`. -/
theorem commute_parity_penalty (a : ι) (Δ : ℝ) : Commute (M.plaq a).parity (M.penalty Δ) :=
  Commute.sum_right _ _ _ fun i _ ↦
    ((Commute.one_right _).sub_right (M.commute_parity_proj a i 0)).smul_right _

section Resolvent

variable [FiniteDimensional ℂ E] {Δ : ℝ} (hΔ : 0 < Δ) {R : E →ₗ[ℂ] E}
  (hR : ∀ x, R x ∈ M.lowSpaceᗮ ∧ M.penalty Δ (R x) = x - M.lowSpace.starProjection x)
include hΔ hR

/-- The reduced resolvent commutes with the parity of each ancilla. -/
theorem parity_resolvent (a : ι) (x : E) :
    (M.plaq a).parity (R x) = R ((M.plaq a).parity x) := by
  refine (resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR
    (M.parity_mem_orthogonal a (hR x).1) ?_).symm
  rw [← Module.End.mul_apply, ← (M.commute_parity_penalty a Δ).eq, Module.End.mul_apply,
    (hR x).2, map_sub, M.parity_apply_of_mem (Submodule.starProjection_apply_mem _ _) a,
    M.starProjection_parity]

/-- `Πₐ (R W)_l u = (-1) ^ c (R W)_l Πₐ u`, with `c` the number of hops of the ancilla `a`
in the word `l`. -/
theorem parity_wordR [DecidableEq ι] (a : ι) (l : List ι) (u : E) :
    (M.plaq a).parity (M.wordR R l u) =
      ((-1 : ℂ) ^ l.count a) • M.wordR R l ((M.plaq a).parity u) := by
  induction l with
  | nil => simp [wordR]
  | cons i l ih =>
    change (M.plaq a).parity (R (M.hops i (M.wordR R l u))) = _ • R (M.hops i (M.wordR R l _))
    rw [M.parity_resolvent hΔ hR, M.parity_hops, ih]
    by_cases h : i = a <;> simp [h, pow_succ, smul_smul]

/-- **The odd orders vanish ancilla by ancilla, with resolvents**: `P W_i (R W)_l u = 0` if
some ancilla hops an odd number of times in `i :: l`. Source: arXiv:1503.02312,
lines 2373–2379. -/
theorem starProjection_hops_wordR_eq_zero [DecidableEq ι] {u : E} (hu : u ∈ M.lowSpace)
    {i a : ι} {l : List ι} (hl : Odd ((i :: l).count a)) :
    M.lowSpace.starProjection (M.hops i (M.wordR R l u)) = 0 := by
  refine eq_zero_of_eq_neg' ?_
  conv_lhs => rw [← M.starProjection_parity a, M.parity_hops, M.parity_wordR hΔ hR,
    M.parity_apply_of_mem hu]
  rw [List.count_cons] at hl
  by_cases h : i = a
  · have he : Even (l.count a) := by simpa [h, Nat.odd_add_one] using hl
    simp [h, he.neg_one_pow]
  · have ho : Odd (l.count a) := by simpa [h] using hl
    simp [h, ho.neg_one_pow]

/-- The fifth-order word with a squared resolvent vanishes: `P V R² V R V P = 0`. -/
theorem thirdOrder_resolvent_eq_zero (ε : ι → ℝ) : ∀ u ∈ M.lowSpace,
    M.lowSpace.starProjection (M.hopping ε (R (R (M.hopping ε (R (M.hopping ε u)))))) = 0 := by
  intro u hu
  rw [M.starProjection_hopping_resolvent hΔ hR, M.starProjection_hopping_resolvent hΔ hR,
    M.resolvent_hopping hΔ hR ε hu]
  simp only [map_smul, M.starProjection_hopping_three hu, smul_zero]

/-- **The fifth order vanishes**: `P V R V R V R V R V P = 0`, since in a word of five hops some
ancilla hops an odd number of times. Source: arXiv:1503.02312, lines 2373–2379. -/
theorem fifthOrder_eq_zero (ε : ι → ℝ) : ∀ u ∈ M.lowSpace,
    M.lowSpace.starProjection (M.hopping ε (R (M.hopping ε (R (M.hopping ε (R (M.hopping ε
      (R (M.hopping ε u))))))))) = 0 := by
  classical
  intro u hu
  have hz : ∀ i₁ i₂ i₃ i₄ i₅ : ι, M.lowSpace.starProjection (M.hops i₅ (R (M.hops i₄
      (R (M.hops i₃ (R (M.hops i₂ (R (M.hops i₁ u))))))))) = 0 := by
    intro i₁ i₂ i₃ i₄ i₅
    obtain ⟨a, ha⟩ := exists_odd_count (l := [i₅, i₄, i₃, i₂, i₁]) ⟨2, rfl⟩
    exact M.starProjection_hops_wordR_eq_zero hΔ hR hu (l := [i₄, i₃, i₂, i₁]) ha
  simp only [hopping_apply, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

end Resolvent

/-- The weighted plaquette operator `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` is symmetric. -/
theorem isSymmetric_plaquette (ε : ι → ℝ) : (M.plaquette ε).IsSymmetric :=
  (LinearMap.isSymmetric_sum _ fun i _ ↦ ((M.plaq i).isSymmetric_plaquetteOp.smul
    (by rw [map_pow, Complex.conj_ofReal]))).restrict_invariant _

variable [FiniteDimensional ℂ E]

/-- **Exactly `dim K` eigenvalues of `H` lie in the window `2 |λ| ≤ Δ`**: the `i`-th eigenvalue
of `H₀ + V` (sorted decreasingly) is in the window if and only if `i ≥ n - dim K`. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem two_mul_abs_eigenvalues_le_iff {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : 8 * ∑ i, |ε i| ≤ Δ) {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) (i : Fin n) :
    2 * |((M.isSymmetric_penalty Δ).add (M.isSymmetric_hopping ε)).eigenvalues hn i| ≤ Δ ↔
      n - m ≤ i := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  have hS : 0 ≤ ∑ i, |ε i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  exact Feshbach.two_mul_abs_eigenvalues_le_iff (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (M.isSymmetric_hopping ε)
    (by positivity) (M.norm_hopping_apply_le ε) (by linarith) (R := R)
    (fun x hx ↦ ⟨(hR _).1, by rw [(hR _).2, M.starProjection_hopping hx, sub_zero]⟩) hn hm i

/-- **The plaquettes at fourth order, both directions, with multiplicities.** If
`8 Σᵢ |εᵢ| ≤ Δ`, sort the eigenvalues of `H₀ + V` decreasingly, `λ₀ ≥ ⋯ ≥ λ_{n-1}`, and those of
`Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space decreasingly, `ν₀ ≥ ⋯ ≥ ν_{m-1}`. Then the
`k`-th lowest eigenvalue `λ_{n-1-k}` of `H₀ + V` lies within `2048 (Σᵢ |εᵢ|)⁶ / Δ⁵` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν_k / Δ³`. With `two_mul_abs_eigenvalues_le_iff`, the
eigenvalues of `H₀ + V` in the window `2 |λ| ≤ Δ` are, with multiplicity, those of the
effective plaquette Hamiltonian up to `O(v⁶ / Δ⁵)`. Source: arXiv:1503.02312,
lines 2367–2379 (the plaquette interactions as fourth-order processes, the odd orders
vanishing); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_plaquette_le {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : 8 * ∑ i, |ε i| ≤ Δ) {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) {i : Fin n} {k : Fin m}
    (hik : (i : ℕ) + k + 1 = n) :
    |((M.isSymmetric_penalty Δ).add (M.isSymmetric_hopping ε)).eigenvalues hn i -
        (-(2 * ∑ j, ε j ^ 2) / Δ + 2 * (∑ j, ε j ^ 4) / Δ ^ 3 -
          (M.isSymmetric_plaquette ε).eigenvalues hm k / Δ ^ 3)| ≤
      2048 * (∑ j, |ε j|) ^ 6 / Δ ^ 5 := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  have hS : 0 ≤ ∑ j, |ε j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hmn : m ≤ n := hm ▸ hn ▸ M.lowSpace.finrank_le
  have hk := k.isLt
  have h1 : ∀ x ∈ M.lowSpace, M.lowSpace.starProjection (M.hopping ε x) = 0 :=
    fun x hx ↦ M.starProjection_hopping hx ε
  have h := abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (M.isSymmetric_hopping ε)
    (by positivity) (M.norm_hopping_apply_le ε) (by linarith) hR h1
    (fun x hx ↦ by
      rw [M.starProjection_hopping_resolvent hΔ hR, M.resolvent_hopping hΔ hR ε hx]
      simp only [map_smul, M.starProjection_hopping_three hx, smul_zero])
    (M.thirdOrder_resolvent_eq_zero hΔ hR ε) (M.fifthOrder_eq_zero hΔ hR ε)
    hn hm (i := i) (j := k.rev) (by rw [Fin.val_rev]; omega)
  have hS' := eigenvalues_eq_sub_mul_eigenvalues_rev
    (isSymmetric_fourthOrderOn (M.isSymmetric_penalty Δ) (M.isSymmetric_hopping ε) hR h1)
    (M.isSymmetric_plaquette ε) (c := -(2 * ∑ j, ε j ^ 2) / Δ + 2 * (∑ j, ε j ^ 4) / Δ ^ 3)
    (b := (Δ ^ 3)⁻¹) (by positivity) (by rw [M.fourthOrderOn_eq hΔ hR]; push_cast; rfl) hm k.rev
  rw [hS', Fin.rev_rev] at h
  rw [div_eq_inv_mul ((M.isSymmetric_plaquette ε).eigenvalues hm k)]
  refine h.trans_eq ?_
  ring

end Lattice

end LoopMethodLattice

end LGT
