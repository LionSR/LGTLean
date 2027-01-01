/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimit
import LGTLean.Models.PureFlux.Leakage
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The time evolution of the `ℤ_N` gauge theory as `N → ∞`

`LGTLean/Models/PureFlux/ZNLimit.lean` compares the `ℤ_N` Hamiltonian `H_N` of Horn, with the scaling
`λ = g² / δ²`, `δ = 2π / N`, with the Kogut–Susskind Hamiltonian `H_KS` of compact QED on a flux
window. This file compares the two evolutions on the whole flux space, without a window. Let `J_N`
restrict a state of the `U(1)` theory to the fluxes in `(-N/2, N/2]` and let every link lie in at
most `ν` plaquettes. For a state `x` of flux at most `k` on every link and every `n` with
`2 (k + n) + 1 < N` (`LGT.ZNLimit.norm_evolution_hamiltonianZN_sub_le`)

`‖J_N e^{-iTH_KS} x - e^{-iT(H_N + λ|E|)} J_N x‖ ≤
  (2 (√|E| (ν|T|/g²)^{n+1}/(n+1)! + |E| (ν|T|/g²)^{n+2}/(n+2)!)
    + |E| g² (2π/N)² (k+n)⁴ |T| / 24) ‖x‖`.

The first part, from the finite range of the fluxes, decreases with `n` faster than any
exponential; the second is the error of the electric energy of `H_N` on the fluxes that occur, and
is absent for a `ℤ_N` theory with the electric energy `(g²/2) l²`
(`LGT.PureFlux.norm_evolution_zmod_sub_le` with `δ = 0`). Consequently
`‖J_N e^{-iTH_KS} x - e^{-iT(H_N + λ|E|)} J_N x‖ → 0` as `N → ∞`, for every state `x` and every time
(`LGT.ZNLimit.tendsto_evolution_hamiltonianZN`): the strong convergence of the dynamics, for which
the source gives no argument. The constant `λ|E|` multiplies the evolution by a phase.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, `progrep.tex`, lines 856–868, for the two
Hamiltonians and the limit; Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942,
`main_quantum.tex`, `thm:truncate_ham`, lines 954–971, for the truncation bound.
-/

open scoped lp Nat
open ManyBody

noncomputable section

namespace LGT

namespace ZNLimit

open AbelianFlux PureFlux Real Filter Topology

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-- The Hamiltonian of compact QED in the form of `LGTLean/Models/PureFlux/Leakage.lean`. -/
theorem hamiltonianKS_eq_hermitianHamiltonian (g : ℝ) :
    hamiltonianKS Λ plaq g =
      hermitianHamiltonian (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ
        plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) fun _ m ↦ g ^ 2 / 2 * (m : ℝ) ^ 2 := by
  rw [hamiltonianKS, hermitianHamiltonian]
  congr 1
  · congr 1; funext _; exact (Complex.conj_ofReal _).symm
  · funext _ m; push_cast; rfl

/-- The `ℤ_N` Hamiltonian plus the constant `λ|E|` in the form of
`LGTLean/Models/PureFlux/Leakage.lean`: the electric energy of a link is `λ (1 - cos(δ l))`. -/
theorem hamiltonianZN_add_eq_hermitianHamiltonian (N : ℕ) (lam β : ℝ) :
    hamiltonianZN Λ plaq N lam β + ((lam * Fintype.card E : ℝ) : ℂ) • 1 =
      hermitianHamiltonian (zmodPairing N (zmodChar N) (zmodChar_pow N)) 1
        (zmodPairing_one N (zmodChar N) (zmodChar_pow N)) Λ plaq
        (fun _ ↦ ((-(β / 2) : ℝ) : ℂ)) fun _ a ↦ lam * (1 - cos (2 * π / N * a.val)) := by
  rw [hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one, hermitianHamiltonian_eq]
  congr 1
  · congr 1; funext l; rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h : (fun e ↦ (plaq p).2.flow e • (1 : ZMod N)) = reduce E N (plaq p).2.flow :=
      funext fun e ↦ by simp
    rw [loopTerm, h, smul_add]
    congr 2
    exact (Complex.conj_ofReal _).symm

variable {g : ℝ} (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {ν : ℕ}
  (hν : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ ν)
  {U : UnitaryFlow ℓ²(E → ℤ, ℂ)} (hU : IsGeneratedBy (fluxBasis ℤ E) U (hamiltonianKS Λ plaq g))

include hflow hν hU

/-- **The evolution of the `ℤ_N` theory approximates that of compact QED**, with an explicit error.
Let `x` have flux at most `k` on every link, let `2 (k + n) + 1 < N`, and let every link lie in at
most `ν` plaquettes. With `λ = g² / δ²`, `δ = 2π/N`, and `J` the restriction to the fluxes in
`(-N/2, N/2]`,
`‖J e^{-iTH_KS} x - e^{-iT(H_N + λ|E|)} J x‖ ≤
  (2 (√|E| (ν|T|/g²)^{n+1}/(n+1)! + |E| (ν|T|/g²)^{n+2}/(n+2)!) + |E| g² δ² (k+n)⁴/24 |T|) ‖x‖`. -/
theorem norm_evolution_hamiltonianZN_sub_le {N : ℕ} {U' : UnitaryFlow ℓ²(E → ZMod N, ℂ)}
    (hU' : IsGeneratedBy (fluxBasis (ZMod N) E) U'
      (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)) {k n : ℕ} (hN : 2 * (k + n) + 1 < N)
    {x : ℓ²(E → ℤ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun l ↦ (l e).natAbs ≤ k) (T : ℝ) :
    ‖pullbackL2 (representative E N) injective_representative (U T x) -
        U' T (pullbackL2 (representative E N) injective_representative x)‖ ≤
      (2 * (√(Fintype.card E) * ((ν * (g ^ 2)⁻¹ * |T|) ^ (n + 1) / (n + 1)!) +
        Fintype.card E * ((ν * (g ^ 2)⁻¹ * |T|) ^ (n + 2) / (n + 2)!)) +
        Fintype.card E * (g ^ 2 * (2 * π / N) ^ 2 * (k + n : ℕ) ^ 4 / 24) * |T|) * ‖x‖ := by
  have hN0 : NeZero N := ⟨by omega⟩
  have hδ : (2 * π / N : ℝ) ≠ 0 := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne
    positivity
  rw [hamiltonianKS_eq_hermitianHamiltonian] at hU
  rw [hamiltonianZN_add_eq_hermitianHamiltonian] at hU'
  have h := PureFlux.norm_evolution_zmod_sub_le Λ plaq _ _ _ _ _ hflow (χ₀ := ν * (g ^ 2)⁻¹)
    (fun e ↦ ?_) (by positivity) hU hU' hN
    (δ := fun _ ↦ g ^ 2 * (2 * π / N) ^ 2 * (k + n : ℕ) ^ 4 / 24) (fun e l hl ↦ ?_) hx T
  · rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  · rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    have : ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) ≤ ν := by
      exact_mod_cast hν e
    calc _ = ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) * (g ^ 2)⁻¹ := by ring
      _ ≤ _ := by gcongr
  · have h1 := cos_val_intCast (N := N) l.valMinAbs
    rw [ZMod.coe_valMinAbs] at h1
    change |g ^ 2 / 2 * (l.valMinAbs : ℝ) ^ 2 - coupling N g * (1 - cos (2 * π / N * l.val))| ≤ _
    rw [h1, coupling]
    refine (abs_electric_link_le g hδ _).trans ?_
    have h2 : |(l.valMinAbs : ℝ)| ≤ (k + n : ℕ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hl
    have h3 : (l.valMinAbs : ℝ) ^ 4 ≤ ((k + n : ℕ) : ℝ) ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4)]; gcongr
    gcongr

/-- **The dynamics of the `ℤ_N` theory converges strongly to that of compact QED** as `N → ∞`: for
every state `x` and every time `T`, `‖J_N e^{-iTH_KS} x - e^{-iT(H_N + λ|E|)} J_N x‖ → 0`. -/
theorem tendsto_evolution_hamiltonianZN {U' : ∀ N : ℕ, UnitaryFlow ℓ²(E → ZMod N, ℂ)}
    (hU' : ∀ N, IsGeneratedBy (fluxBasis (ZMod N) E) (U' N)
      (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)) (x : ℓ²(E → ℤ, ℂ)) (T : ℝ) :
    Tendsto (fun N : ℕ ↦ ‖pullbackL2 (representative E N) injective_representative (U T x) -
      U' N T (pullbackL2 (representative E N) injective_representative x)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a state of bounded flux close to `x`
  have hdense := topologicalClosure_iSup_cutoffSpace fun l : E → ℤ ↦ ∑ e, (l e).natAbs
  have hxc : x ∈ closure ((⨆ n, cutoffSpace fun l : E → ℤ ↦ ∑ e, (l e).natAbs ≤ n :
      Submodule ℂ ℓ²(E → ℤ, ℂ)) : Set ℓ²(E → ℤ, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hxc (ε / 4) (by positivity)
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _
    (monotone_cutoffSpace fun l : E → ℤ ↦ ∑ e, (l e).natAbs).directed_le).1 hy
  have hyk : ∀ e, y ∈ cutoffSpace fun l : E → ℤ ↦ (l e).natAbs ≤ k := fun e l hl ↦
    hk l fun h ↦ hl ((Finset.single_le_sum (f := fun e ↦ (l e).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ e)).trans h)
  -- the leakage part is small for some `n`
  set a : ℝ := ν * (g ^ 2)⁻¹ * |T| with ha
  have hfac := FloorSemiring.tendsto_pow_div_factorial_atTop a
  have hB : Tendsto (fun n : ℕ ↦ 2 * (√(Fintype.card E) * (a ^ (n + 1) / (n + 1)!) +
      Fintype.card E * (a ^ (n + 2) / (n + 2)!)) * ‖y‖) atTop (𝓝 0) := by
    have h1 := (hfac.comp (tendsto_add_atTop_nat 1)).const_mul √(Fintype.card E)
    have h2 := (hfac.comp (tendsto_add_atTop_nat 2)).const_mul (Fintype.card E : ℝ)
    simpa using ((h1.add h2).const_mul 2).mul_const ‖y‖
  obtain ⟨n, hn⟩ := (hB.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  -- the electric error is small for large `N`
  have hD : Tendsto (fun N : ℕ ↦ Fintype.card E *
      (g ^ 2 * (2 * π / N) ^ 2 * (k + n : ℕ) ^ 4 / 24) * |T| * ‖y‖) atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (2 * π)).pow 2
    have := ((((h1.const_mul (g ^ 2)).mul_const (((k + n : ℕ) : ℝ) ^ 4)).div_const 24).const_mul
      (Fintype.card E : ℝ)).mul_const |T| |>.mul_const ‖y‖
    simpa using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hD.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  refine ⟨max N₀ (2 * (k + n) + 2), fun N hN ↦ ?_⟩
  have hNy := norm_evolution_hamiltonianZN_sub_le Λ plaq hflow hν hU (hU' N) (k := k) (n := n)
    (by have := (le_max_right N₀ (2 * (k + n) + 2)).trans hN; omega) hyk T
  have hDN := hN₀ N ((le_max_left _ _).trans hN)
  rw [dist_zero_right, norm_norm]
  set J := pullbackL2 (representative E N) injective_representative with hJ
  have hxy' : ‖x - y‖ < ε / 4 := by rwa [← dist_eq_norm]
  have h1 : ‖J (U T (x - y))‖ ≤ ‖x - y‖ :=
    (norm_pullbackL2_apply_le _ _).trans ((U T).norm_map _).le
  have h2 : ‖U' N T (J (x - y))‖ ≤ ‖x - y‖ :=
    ((U' N T).norm_map _).le.trans (norm_pullbackL2_apply_le _ _)
  have e : J (U T x) - U' N T (J x) =
      (J (U T y) - U' N T (J y)) + (J (U T (x - y)) - U' N T (J (x - y))) := by
    simp only [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  have h3 := norm_sub_le (J (U T (x - y))) (U' N T (J (x - y)))
  rw [add_mul] at hNy
  linarith

end ZNLimit

end LGT

end
