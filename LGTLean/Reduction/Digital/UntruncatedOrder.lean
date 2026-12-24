/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeOrder
import LGTLean.Net.ProductFormula.ChargeTerms
import LGTLean.Reduction.Digital.TruncatedSimulation

/-!
# Product formulas of any order for lattice gauge theory without a cutoff

Let `H = ∑_e F_e(l_e) + ∑_v F_v(n_v) + ∑_p (β_p tr W(p) + h.c.) + ∑_h (t_h ψ†_x W(h) ψ_y + h.c.)` be
the Hamiltonian of a lattice gauge theory with fermions on a finite lattice, with *all* values of
the flux. The gauge group is arbitrary, the electric energies are functions of a charge `l_e ∈ ℤ` of
the link, the mass energies of the number `n_v` of fermions at a vertex. Let the terms be grouped
into any number of parts and let `𝒮` be a product formula of any order `p ≥ 1` over the evolutions
of the parts, `∑_{j : k_j = k} |a_j| ≤ γ` for every part. On a state `x` with
`‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for every link and vertex `i`, the error of `N` steps is
(`LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_untruncated_le`)

`‖e^{-iTH} x - 𝒮(T/N)^N x‖ ≤ γ^{p+1}/(p+1) |T|^{p+1}/N^p
2 e p! (2 s (2 χ + 3 (m + 4 p (1 + γ χ |T|) σ)))^p ∑_a c_a ‖x‖`,

where `F'` is the central difference, `σ` bounds half the second differences, a term acts on at most
`s` links and vertices, and the terms at every link and at every vertex have total norm at most `χ`;
`c_a = 2 n |β_p|` for a loop and `n |t_h|` for a hopping term, `n` the dimension of the
representation. The bound is proportional to the size of the lattice through `∑_a c_a` alone, no
cutoff appears, and the electric energies need not be bounded from below.
`LGT.GaugeSystem.IsUnitary.norm_sub_suzuki_pow_untruncated_le` is the case of Suzuki's formulas of
order `2 j + 2`. The evolutions of the parts exist and are unique
(`LGT.GaugeSystem.IsUnitary.existsUnique_isGeneratedBy_part`).

`LGTLean/Reduction/Digital/UntruncatedTrotter.lean` has the formulas of order one and two for the
two parts `D` and `B`, with moments of order at most two and constants linear in the moments of
every link.

*Hypothesis (paths).* Closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as in `LGTLean/Reduction/Digital/TruncatedSimulation.lean`.

*Source.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, for bounded operators. The bounds for the unbounded electric
energy are not in the source.
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat

noncomputable section

namespace LGT

namespace GaugeSystem

namespace IsUnitary

section Parts

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] {P H : Type*} [Fintype P] [Fintype H]

/-- **The parts of the Hamiltonian without a cutoff generate unitary groups**, each exactly one, for
every grouping of the diagonal and the other terms and paths of any form. -/
theorem existsUnique_isGeneratedBy_part (h : S.IsUnitary τ b) (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ) {I : Type*} [Fintype I]
    {D₀ : I → Module.End ℂ M} {ω : I → κ → ℝ} (hD : ∀ i k, D₀ i (b k) = (ω i k : ℂ) • b k)
    {K : Type*} [DecidableEq K] (grpD : I → K) (grp : P ⊕ H → K) (j : K) :
    ∃! U, IsGeneratedBy b U (∑ i with grpD i = j, D₀ i +
      ∑ a with grp a = j, fluxTerms S τ plaq β hop t a) := by
  have h1 := h.isDiagonalAddTerms_two_mul plaq β hop t (D₀ := ∑ i with grpD i = j, D₀ i)
    (ω := fun k ↦ ∑ i with grpD i = j, ω i k) fun k ↦ by
      simp only [LinearMap.sum_apply, hD, Finset.sum_smul, Complex.ofReal_sum]
  refine ManyBody.existsUnique_isGeneratedBy (ω := fun k ↦ ∑ i with grpD i = j, ω i k)
    (fun k ↦ ?_) (IsL2Bounded.sum {a | grp a = j} fun a _ ↦ h1.bounded a) fun x y ↦ ?_
  · simp only [LinearMap.add_apply, LinearMap.sum_apply, hD, Finset.sum_smul, Complex.ofReal_sum]
  · simp only [LinearMap.sum_apply, map_sum, h1.symm]

end Parts

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
  (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {σ : ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ)
  {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ)
  {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s)
  {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
  {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D₀ i +
    ∑ a with grp a = κ, fluxTerms S τ plaq β hop t a))
  {U : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
include h hqE hqV hplaq hhop hne hD hσ hχ0 hχ hs hW hU

/-- **The error of a product formula of any order for lattice gauge theory without a cutoff.** Let
`𝒮` be a product formula of order `p ≥ 1` over any grouping of the electric and mass energies and of
the loop and hopping terms, with `∑_{j : k_j = k} |a_j| ≤ γ` for every group. For a state `x` with
`‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for every link and vertex, where `q_i` is the charge, `F_i'` the
central difference of the energy and `σ ≥ 0` a bound on half the second differences,
`‖e^{-iTH} x - 𝒮(T/N)^N x‖ ≤ γ^{p+1}/(p+1) |T|^{p+1}/N^p
2 e p! (2 s (2 χ + 3 (m + 4 p (1 + γ χ |T|) σ)))^p ∑_a c_a ‖x‖`. -/
theorem norm_sub_formula_pow_untruncated_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (T : ℝ)
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m : ℝ} (hm : 0 ≤ m) (hσ0 : 0 ≤ σ)
    (hx : ∀ i, MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ p) (m ^ p * ‖x‖) x) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * s * (2 * χ + 3 * (m + 4 * p * (1 + γ * χ * |T|) * σ))) ^ p *
          ∑ a, fluxTermBound n β t a) * ‖x‖ := by
  classical
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  refine ((hq.chargeSteps hσ).norm_sub_formula_pow_le_of_le hc.nonneg hc.bounded hc.symm hc.commute
    hc.notMem_energy grpD grp hD hW hU (g := s * χ)
    (fun a ↦ sum_not_disjoint_le plaq hop hc.nonneg hχ hχ0 hs a) hχ0 hχ hγ hl hp hS T hN hm
    (fun _ ↦ le_rfl) hσ0 (fun i _ ↦ hx i) (L := s) fun a ↦ ?_).trans_eq ?_
  · simpa using hs a
  · ring_nf

/-- **The error of Suzuki's formulas for lattice gauge theory without a cutoff**: the bound of
`LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_untruncated_le` for the formula of order `2 j + 2`
over any number of groups in any order, for which `γ = (7/3)^j`. -/
theorem norm_sub_suzuki_pow_untruncated_le {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (T : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    {m : ℝ} (hm : 0 ≤ m) (hσ0 : 0 ≤ σ)
    (hx : ∀ i, MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ (2 * j + 2))
      (m ^ (2 * j + 2) * ‖x‖) x) :
    ‖U T x - (UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x‖ ≤
      ((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) * (|T| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * s * (2 * χ + 3 * (m +
          8 * (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * σ))) ^ (2 * j + 2) *
            ∑ a, fluxTermBound n β t a) * ‖x‖ := by
  classical
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  refine ((hq.chargeSteps hσ).norm_sub_suzuki_pow_le hc.nonneg hc.bounded hc.symm hc.commute
    hc.notMem_energy grpD grp hD hW hU (g := s * χ)
    (fun a ↦ sum_not_disjoint_le plaq hop hc.nonneg hχ hχ0 hs a) hχ0 hχ horder j T hN hm
    (fun _ ↦ le_rfl) hσ0 (fun i _ ↦ hx i) (L := s) fun a ↦ ?_).trans_eq ?_
  · simpa using hs a
  · ring_nf

end IsUnitary

end GaugeSystem

end LGT

end
