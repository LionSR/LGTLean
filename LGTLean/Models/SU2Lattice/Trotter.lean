/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.TruncatedSimulation
import LGTLean.Reduction.Digital.UntruncatedTrotter

/-!
# Trotter errors of `SU(2)` lattice gauge theory with fermions, without a cutoff

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice of any kind,
with all spins, is `H = D + B` with `D = (g²/2) ∑_e j_e (j_e + 1) + ∑_v m_v n_v`, `g² ≥ 0`, and `B`
the loops and the hopping terms with their adjoints. This file bounds the error of the product
formulas over `D` and `B` on every state in the domain of `D`:
`LGT.SU2Lattice.Untruncated.norm_lieStep_iterate_sub_le` for the first-order formula and
`LGT.SU2Lattice.Untruncated.norm_strangStep_iterate_sub_le` for the symmetric one.

The electric energy is a quadratic function of `2 j_e`, with derivative `(g²/4) (2 j_e + 1)` and
half the second difference `g²/8`. The constants are sums over the links and vertices, with
`χ_e = 2 |t_e| + 4 ∑_{p ∋ e} |β_p|` for a link, the constant that also bounds the leakage of its
spin, and `χ_v = 2 ∑_{e ∋ v} |t_e|` for a vertex.

They are the case of the gauge group `SU(2)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedTrotter.lean`, with the same restriction on the paths.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.
-/

open Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)

omit [DecidableEq E] [LinearOrder V] in
theorem diagEnergy_eq_sum_chargeEnergy (q : (V → SiteLabel) × (E → LinkLabel)) :
    diagEnergy g2 m q = ∑ i, chargeEnergy g2 m i (charge V E i q) := by
  rw [diagEnergy, Fintype.sum_sum_type]
  simp [chargeEnergy, spinEnergy, occupation_eq]

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- **The derivatives of the energies**: `(g²/4) (2 j + 1)` for a link and `m_v` for a vertex. -/
theorem centralDiff_chargeEnergy (i : E ⊕ V) (l : ℤ) : centralDiff (chargeEnergy g2 m i) l =
    Sum.elim (fun _ ↦ g2 / 4 * ((l : ℝ) + 1)) m i := by
  rcases i with e | v <;> simp only [centralDiff, chargeEnergy, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
theorem halfSecondDiff_chargeEnergy (i : E ⊕ V) (l : ℤ) :
    halfSecondDiff (chargeEnergy g2 m i) l = Sum.elim (fun _ ↦ g2 / 8) 0 i := by
  rcases i with e | v <;> simp only [halfSecondDiff, chargeEnergy, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply] <;> push_cast <;> ring

variable {g2} (hg : 0 ≤ g2)

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hg in
theorem abs_halfSecondDiff_chargeEnergy_le (i : E ⊕ V) (l : ℤ) :
    |halfSecondDiff (chargeEnergy g2 m i) l| ≤ Sum.elim (fun _ ↦ g2 / 8) 0 i := by
  rw [halfSecondDiff_chargeEnergy, abs_of_nonneg]
  rcases i with e | v
  exacts [show 0 ≤ g2 / 8 by positivity, le_rfl]

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hg in
theorem bddBelow_chargeEnergy (e : E) :
    BddBelow (Set.range (chargeEnergy g2 m (.inl e : E ⊕ V))) := by
  refine ⟨-(g2 / 8), ?_⟩
  rintro _ ⟨l, rfl⟩
  have := mul_nonneg hg (sq_nonneg ((l : ℝ) + 1))
  simp only [chargeEnergy, Sum.elim_inl]
  linarith

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
theorem abs_fermionNumber_le (k : SiteLabel) : |fermionNumber k| ≤ 2 := by
  rcases k with k | k | k <;> simp [fermionNumber]

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  {U W : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
  (hW : IsGeneratedBy (configBasis V E) W (∑ a, GaugeSystem.fluxTerms
    (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t a))

include hg hplaq hloop hU hW

/-- **The first-order Trotter error of `SU(2)` lattice gauge theory with fermions, without a
cutoff.** Let `D = (g²/2) ∑_e j_e (j_e + 1) + ∑_v m_v n_v`, let `W` be the unitary group of the loop
and hopping terms, `χ_e = 2 |t_e| + 4 ∑_{p ∋ e} |β_p|` and `χ_v = 2 ∑_{e ∋ v} |t_e|`. For every
state `x` in the domain of `D` the error of `N` steps `e^{-iTD/N} W(T/N)` is at most
`(1/2) (∑_e χ_e (‖(g²/4) (2 j_e + 1) x‖ + (g²/8) (1 + 2 χ_e |T|) ‖x‖) + ∑_v χ_v |m_v| ‖x‖) T² / N`.
-/
theorem norm_lieStep_iterate_sub_le (x : (diagonalFlow (diagEnergy g2 m)).generatorGraph) (T : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (diagEnergy g2 m) (T / N) (W (T / N) y))^[N] x.val.1 -
        U T x.val.1‖ ≤
      (∑ e, (2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖) *
          (‖graphMul (configBasis V E) _ (fun q ↦ g2 / 4 * (((q.2 e).1 : ℝ) + 1)) x‖ +
            g2 / 8 * (1 + 2 * (2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖) * |T|) *
              ‖x.val.1‖) +
        ∑ v, (2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) * (|m v| * ‖x.val.1‖)) / 2 *
        (|T| ^ 2 / N) := by
  have hω : diagEnergy g2 m = fun q : (V → SiteLabel) × (E → LinkLabel) ↦
      ∑ i, chargeEnergy g2 m i (charge V E i q) := funext (diagEnergy_eq_sum_chargeEnergy g2 m)
  revert x
  rw [hω]
  intro x
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  refine ((isUnitary D hD Λ).norm_lieStep_iterate_sub_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le m hg)
    (bddBelow_chargeEnergy m hg) (fun v q ↦ abs_fermionNumber_le (q.1 v))
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).le) hU hW x T hN).trans_eq ?_
  unfold ChargeSteps.lieConstant ChargeSteps.moment
  rw [Fintype.sum_sum_type]
  simp only [centralDiff_chargeEnergy, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    add_zero, graphMul_const, norm_smul, Complex.norm_real, Real.norm_eq_abs, Fintype.card_fin,
    Nat.cast_ofNat, Int.cast_natCast]
  congr 4
  funext e
  ring

/-- **The second-order Trotter error of `SU(2)` lattice gauge theory with fermions, without a
cutoff.** In the notation of `LGT.SU2Lattice.Untruncated.norm_lieStep_iterate_sub_le`, let a loop
have at most `n ≥ 3` links and `χ_e, χ_v ≤ χ₀`. For every state `x` in the domain of `D` the error
of `N` steps `e^{-iTD/2N} W(T/N) e^{-iTD/2N}` is at most `K |T|³ / N²`, with `K` the constant of
`ManyBody.ChargeSteps.strangConstant`: a sum over the links and vertices, with the moments of
`(g²/4) (2 j_e + 1)` of order one and two. -/
theorem norm_strangStep_iterate_sub_le {n : ℕ} (hn : 3 ≤ n)
    (hlen : ∀ p, (plaq p).2.links.card ≤ n) {χ₀ : ℝ}
    (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ₀)
    (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
    (x : (diagonalFlow (diagEnergy g2 m)).generatorGraph) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (diagEnergy g2 m) (T / N / 2) (W (T / N)
        (diagonalFlow (diagEnergy g2 m) (T / N / 2) y)))^[N] x.val.1 - U T x.val.1‖ ≤
      ChargeSteps.strangConstant (configBasis V E) _
        (Sum.elim (fun e q ↦ g2 / 4 * (((q.2 e).1 : ℝ) + 1)) fun v _ ↦ m v)
        (Sum.elim (fun _ ↦ g2 / 8) 0)
        (Sum.elim (fun e ↦ 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖)
          fun v ↦ 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) n (n * (g2 / 8)) (n * χ₀) x T *
        (|T| ^ 3 / N ^ 2) := by
  have hω : diagEnergy g2 m = fun q : (V → SiteLabel) × (E → LinkLabel) ↦
      ∑ i, chargeEnergy g2 m i (charge V E i q) := funext (diagEnergy_eq_sum_chargeEnergy g2 m)
  revert x
  rw [hω]
  intro x
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  have hs := GaugeSystem.card_termSites_linkPath_le plaq hn hlen
  have h1 : (Sum.elim (fun e q ↦ g2 / 4 * (((q.2 e).1 : ℝ) + 1)) fun v _ ↦ m v) =
      fun i (q : (V → SiteLabel) × (E → LinkLabel)) ↦
        centralDiff (chargeEnergy g2 m i) (charge V E i q) := by
    funext i q
    rcases i with e | v <;> simp [centralDiff_chargeEnergy]
  rw [h1]
  refine (isUnitary D hD Λ).norm_strangStep_iterate_sub_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le m hg)
    (bddBelow_chargeEnergy m hg) (fun v q ↦ abs_fermionNumber_le (q.1 v))
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).trans_le ?_) hU hW hs
    (fun a ↦ ?_) (by positivity) (by rintro (e | v); exacts [hχE e, hχV v]) hχ0 x T hN
  · rcases i with e | v
    · refine le_of_eq ?_
      simp only [Sum.elim_inl, Fintype.card_fin, Nat.cast_ofNat]
      ring
    · simp
  · refine (Finset.sum_le_card_nsmul _ _ (g2 / 8) fun i _ ↦ ?_).trans ?_
    · rcases i with e | v
      exacts [le_rfl, show 0 ≤ g2 / 8 by positivity]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs a)) (by positivity)

end Untruncated

end SU2Lattice

end LGT

end
