/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Leakage
import LGTLean.Net.Leakage.Comparison
import Mathlib.Data.ZMod.ValMinAbs
import QICLean.Algebra.Combinatorics.ZModIntCast

/-!
# Fluxes modulo `N` in place of integer fluxes: the error of the evolution

The `ℤ_N` gauge theory has the Kogut–Susskind Hamiltonian of the `U(1)` theory with the fluxes
added modulo `N`. Let `|·|` be the distance to zero in `ℤ_N`, so that `|l| ≤ M < N / 2` is a set of
representatives, and let `J` restrict a state of the `U(1)` theory to the fluxes
`-N/2 < l_e ≤ N/2`. The two theories have the same matrix elements between fluxes at most `M` when
`2 M + 1 < N`, and in both the flux of a link is changed at a rate at most
`χ₀ ≥ |t_e| + 2 ∑_{p ∋ e} |β_p|`. For a state `x` of flux at most `k` on every link and
`M = k + n`, the two evolutions therefore satisfy

`‖J e^{-iTH} x - e^{-iTH_N} J x‖
  ≤ (2 (√|E| (χ₀|T|)^{n+1}/(n+1)! + |E| (χ₀|T|)^{n+2}/(n+2)!) + δ|T|) ‖x‖`,

where `δ` bounds the difference of the electric energies on the fluxes at most `M`
(`LGT.FluxMatter.norm_evolution_zmod_sub_le_fermion`,
`LGT.FluxMatter.norm_evolution_zmod_sub_le_hardCore`). If the electric energies agree there, the
error is smaller than any exponential in `N`: `n` can be taken as large as `(N - 1) / 2 - k - 1`
and occurs through `1 / (n + 1)!`.

The truncation bound is that of Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942,
`main_quantum.tex`, `thm:truncate_ham`, lines 954–971. The comparison with fluxes modulo `N` is not
stated there; it is the finite-time form of the limit `N → ∞` of Zohar, Cirac and Reznik,
arXiv:1503.02312v2, `progrep.tex`, lines 856–868.
-/

open scoped TensorProduct lp Nat
open ManyBody

noncomputable section

namespace LGT

/-! ### The representatives of the residues modulo `N` -/

section Residues

variable {N : ℕ}

/-- The distance to zero in `ℤ_N` changes by at most one when the flux is raised by one. -/
theorem natAbs_valMinAbs_add_one_le [NeZero N] (l : ZMod N) :
    (l + 1).valMinAbs.natAbs ≤ l.valMinAbs.natAbs + 1 := by
  have h1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le 1 N))
  have := ZMod.natAbs_valMinAbs_add_le l 1
  omega

/-- The distance to zero in `ℤ_N` changes by at most one when the flux is lowered by one. -/
theorem natAbs_valMinAbs_sub_one_le [NeZero N] (l : ZMod N) :
    (l - 1).valMinAbs.natAbs ≤ l.valMinAbs.natAbs + 1 := by
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, sub_eq_neg_add, ← ZMod.natAbs_valMinAbs_neg l]
  exact natAbs_valMinAbs_add_one_le (-l)

/-- **A shift by at most one, modulo `N` and on the integers**: between fluxes at most `M`,
`2 M + 1 < N`, they agree. -/
theorem add_intCast_eq_iff_valMinAbs {M : ℕ} (hN : 2 * M + 1 < N) {a b : ZMod N} {w : ℤ}
    (hw : |w| ≤ 1) (ha : a.valMinAbs.natAbs ≤ M) (hb : b.valMinAbs.natAbs ≤ M) :
    a + w = b ↔ a.valMinAbs + w = b.valMinAbs := by
  constructor
  · intro h
    by_contra hne
    refine ZMod.intCast_ne_intCast_of_natAbs_sub_lt (n := N) _ _ ?_ hne ?_
    · have := abs_le.1 hw; omega
    · push_cast
      exact h
  · intro h
    have := congrArg (Int.cast : ℤ → ZMod N) h
    rwa [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at this

end Residues

namespace FluxMatter

open AbelianFlux HardCoreBoson PureFlux

variable {G G' : Type*} [Group G] [Group G'] {N : ℕ}
  (χ : Multiplicative ℤ →* G →* ℂˣ) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd 1) = c)
  (χ' : Multiplicative (ZMod N) →* G' →* ℂˣ) {c' : G' →* ℂˣ}
  (hc' : χ' (Multiplicative.ofAdd 1) = c')
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s s' : V → ℤ)

variable (V E N) in
/-- The integer configuration of smallest fluxes with given residues modulo `N`. -/
def representative (q : Config (ZMod N) V E) : Config ℤ V E := (q.1, fun e ↦ (q.2 e).valMinAbs)

omit [DecidableEq V] [DecidableEq E] in
theorem injective_representative : Function.Injective (representative N V E) := fun q j h ↦ by
  rw [representative, representative, Prod.mk.injEq] at h
  exact Prod.ext h.1 (funext fun e ↦ ZMod.injective_valMinAbs (congrFun h.2 e))

omit [DecidableEq V] [DecidableEq E] in
/-- Every configuration of fluxes at most `M < N / 2` is the representative of its residues. -/
theorem mem_range_representative {M : ℕ} (hN : 2 * M + 1 < N) {q : Config ℤ V E}
    (hq : ∀ e, (q.2 e).natAbs ≤ M) : q ∈ Set.range (representative N V E) := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨(q.1, fun e ↦ (q.2 e : ZMod N)), Prod.ext rfl (funext fun e ↦ ?_)⟩
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> · have := hq e; omega

omit [DecidableEq V] [DecidableEq E] in
/-- Between configurations of fluxes at most `M`, a hop or a loop has the same effect in the two
theories. -/
theorem eq_iff_eq_representative {M : ℕ} (hN : 2 * M + 1 < N) {q j : Config (ZMod N) V E}
    {w : E → ℤ} (hw : ∀ e, |w e| ≤ 1) (hq : ∀ e, (q.2 e).valMinAbs.natAbs ≤ M)
    (hj : ∀ e, (j.2 e).valMinAbs.natAbs ≤ M) {o : V → Bool} {l' : E → ZMod N} {l : E → ℤ}
    (hl' : ∀ e, l' e = q.2 e + (w e : ZMod N)) (hl : ∀ e, l e = (q.2 e).valMinAbs + w e) :
    ((o, l') : Config (ZMod N) V E) = j ↔ ((o, l) : Config ℤ V E) = representative N V E j := by
  rw [representative, Prod.ext_iff, Prod.mk.injEq, funext_iff (f := l)]
  refine and_congr_right fun _ ↦ funext_iff.trans (forall_congr' fun e ↦ ?_)
  change l' e = j.2 e ↔ _
  rw [hl', hl, add_intCast_eq_iff_valMinAbs hN (hw e) (hq e) (hj e)]

section Core

variable [Finite V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (t : E → ℂ)
  {A B : E → Module.End ℂ (StateSpace ℂ ℤ V E)}
  {A' B' : E → Module.End ℂ (StateSpace ℂ (ZMod N) V E)}
  {ε ε' : E → (V → Bool) → ℂ}
  (hAB : ∀ e, IsAdjointPair (configBasis ℤ V E) (A e) (B e)
    (fun q ↦ ε e q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
    (fun q ↦ ε' e q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
    (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + 1)))
    (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - 1))))
  (hAB' : ∀ e, IsAdjointPair (configBasis (ZMod N) V E) (A' e) (B' e)
    (fun q ↦ ε e q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
    (fun q ↦ ε' e q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
    (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + 1)))
    (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - 1))))

include hAB hAB'

/-- **The matrix elements of the hopping terms and of the loops agree** between configurations of
fluxes at most `M`, `2 M + 1 < N`. -/
theorem repr_flowTerms_zmod (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {M : ℕ} (hN : 2 * M + 1 < N)
    {q j : Config (ZMod N) V E} (hq : ∀ e, (q.2 e).valMinAbs.natAbs ≤ M)
    (hj : ∀ e, (j.2 e).valMinAbs.natAbs ≤ M) :
    (configBasis (ZMod N) V E).repr
        ((∑ a, flowTerms χ' 1 hc' Λ s' plaq β t A' B' a) (configBasis (ZMod N) V E q)) j =
      (configBasis ℤ V E).repr ((∑ a, flowTerms χ 1 hc Λ s plaq β t A B a)
        (configBasis ℤ V E (representative N V E q))) (representative N V E j) := by
  simp only [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsingle : ∀ (e : E) (w : ℤ), |w| ≤ 1 → ∀ e', |(Pi.single e w : E → ℤ) e'| ≤ 1 :=
    fun e w hw e' ↦ by
      by_cases h : e' = e
      · subst h; simpa using hw
      · simp [h]
  rcases a with e | p
  · simp only [flowTerms, Sum.elim_inl, LinearMap.add_apply, LinearMap.smul_apply, (hAB e).left,
      (hAB e).right, (hAB' e).left, (hAB' e).right, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply]
    congr 3
    · refine repr_basis_eq_repr_basis (eq_iff_eq_representative hN (w := Pi.single e 1)
        (hsingle e 1 (by simp)) hq hj (fun e' ↦ ?_) fun e' ↦ ?_) <;>
      · by_cases h : e' = e
        · subst h; simp [representative]
        · simp [h, representative]
    · refine repr_basis_eq_repr_basis (eq_iff_eq_representative hN (w := Pi.single e (-1))
        (hsingle e (-1) (by simp)) hq hj (fun e' ↦ ?_) fun e' ↦ ?_) <;>
      · by_cases h : e' = e
        · subst h; simp [representative, sub_eq_add_neg]
        · simp [h, representative]
  · simp only [flowTerms, Sum.elim_inr, LinearMap.add_apply, LinearMap.smul_apply,
      (isAdjointPair_wilsonLoop _ _ _ Λ _ (plaq p).2).left,
      (isAdjointPair_wilsonLoop _ _ _ Λ _ (plaq p).2).right, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply]
    congr 3
    · exact repr_basis_eq_repr_basis (eq_iff_eq_representative hN (hflow p) hq hj
        (fun e ↦ by simp) fun e ↦ by simp [representative])
    · exact repr_basis_eq_repr_basis (eq_iff_eq_representative hN (w := -(plaq p).2.flow)
        (fun e ↦ by simpa using hflow p e) hq hj
        (fun e ↦ by simp [sub_eq_add_neg]) fun e ↦ by simp [representative, sub_eq_add_neg])

/-- The comparison for Hamiltonians with given hopping operators. -/
theorem norm_evolution_zmod_sub_le [Fintype V] (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {χ₀ : ℝ}
    (hχ : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
    {H : Module.End ℂ (StateSpace ℂ ℤ V E)} {H' : Module.End ℂ (StateSpace ℂ (ZMod N) V E)}
    {f : E → ℤ → ℝ} {f' : E → ZMod N → ℝ} {m : V → ℝ}
    (h : IsDiagonalAddTerms (configBasis ℤ V E) H (diagEnergy f m)
      (flowTerms χ 1 hc Λ s plaq β t A B) (termBound β t))
    (h' : IsDiagonalAddTerms (configBasis (ZMod N) V E) H' (diagEnergy f' m)
      (flowTerms χ' 1 hc' Λ s' plaq β t A' B') (termBound β t))
    {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {U' : UnitaryFlow ℓ²(Config (ZMod N) V E, ℂ)}
    (hU : IsGeneratedBy (configBasis ℤ V E) U H)
    (hU' : IsGeneratedBy (configBasis (ZMod N) V E) U' H') {k n : ℕ} (hN : 2 * (k + n) + 1 < N)
    {δ : E → ℝ} (hδ : ∀ e, ∀ l : ZMod N, l.valMinAbs.natAbs ≤ k + n →
      |f e l.valMinAbs - f' e l| ≤ δ e)
    {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k) (T : ℝ) :
    ‖pullbackL2 (representative N V E) injective_representative (U T x) -
        U' T (pullbackL2 (representative N V E) injective_representative x)‖ ≤
      (2 * (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
        Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) + (∑ e, δ e) * |T|) * ‖x‖ := by
  classical
  have : NeZero N := ⟨by omega⟩
  refine hU.norm_pullback_sub_le_two h (f := fun e q ↦ (q.2 e).natAbs)
    (fun e ↦ isHeight_flux χ 1 hc Λ s plaq β t hAB natAbs_add_one_le natAbs_sub_one_le hflow e)
    hχ0 (fun e ↦ (sum_termsAt Λ plaq β t e).trans_le (hχ e)) injective_representative
    (fun j hj ↦ mem_range_representative hN hj) hU' h'
    (fun e ↦ isHeight_flux χ' 1 hc' Λ s' plaq β t hAB' (η := fun l ↦ l.valMinAbs.natAbs)
      natAbs_valMinAbs_add_one_le natAbs_valMinAbs_sub_one_le hflow e)
    (fun e ↦ (sum_termsAt Λ plaq β t e).trans_le (hχ e))
    (fun q j hq hj ↦ repr_flowTerms_zmod χ hc χ' hc' Λ s s' plaq β t hAB hAB' hflow hN hq hj)
    (Finset.sum_nonneg fun e _ ↦ (abs_nonneg _).trans (hδ e 0 (by simp))) (fun q hq ↦ ?_) hx T
  rw [diagEnergy, diagEnergy]
  change |∑ e, f e (q.2 e).valMinAbs + (∑ v, if q.1 v then m v else 0) - _| ≤ _
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ hδ e _ (hq e))

end Core

section Hamiltonians

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (f : E → ℤ → ℝ) (f' : E → ZMod N → ℝ) (m : V → ℝ) (t : E → ℂ)
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {χ₀ : ℝ}
  (hχ : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
  {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {U' : UnitaryFlow ℓ²(Config (ZMod N) V E, ℂ)}
  {k n : ℕ} (hN : 2 * (k + n) + 1 < N) {δ : E → ℝ}
  (hδ : ∀ e, ∀ l : ZMod N, l.valMinAbs.natAbs ≤ k + n → |f e l.valMinAbs - f' e l| ≤ δ e)
  {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k)

include hloop hflow hχ hχ0 hN hδ hx

/-- **`ℤ_N` in place of `U(1)`, with staggered fermions.** Let `U` be the unitary group of the
theory with integer fluxes and electric energies `f`, and `U'` that of the theory with fluxes modulo
`N`, electric energies `f'` and the same masses, plaquette and hopping couplings. Let
`|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ₀` for every link, `2 (k + n) + 1 < N`, and `|f_e - f'_e| ≤ δ_e` on
the fluxes at most `k + n`. For a state `x` of flux at most `k` on every link and its restriction
`J x` to the fluxes in `(-N/2, N/2]`
`‖J U(T) x - U'(T) J x‖ ≤
  (2 (√|E| (χ₀|T|)^{n+1}/(n+1)! + |E| (χ₀|T|)^{n+2}/(n+2)!) + |T| ∑_e δ_e) ‖x‖`. -/
theorem norm_evolution_zmod_sub_le_fermion [LinearOrder V]
    (hU : IsGeneratedBy (configBasis ℤ V E) U
      (hermitianFermionicHamiltonian χ 1 hc Λ s plaq β f m t))
    (hU' : IsGeneratedBy (configBasis (ZMod N) V E) U'
      (hermitianFermionicHamiltonian χ' 1 hc' Λ s' plaq β f' m t)) (T : ℝ) :
    ‖pullbackL2 (representative N V E) injective_representative (U T x) -
        U' T (pullbackL2 (representative N V E) injective_representative x)‖ ≤
      (2 * (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
        Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) + (∑ e, δ e) * |T|) * ‖x‖ :=
  norm_evolution_zmod_sub_le χ hc χ' hc' Λ s s' plaq β t
    (fun e ↦ isAdjointPair_hopping_fermion χ 1 hc Λ s e (hloop e))
    (fun e ↦ isAdjointPair_hopping_fermion χ' 1 hc' Λ s' e (hloop e)) hflow hχ hχ0
    (isDiagonalAddTerms_fermionicHamiltonian χ 1 hc Λ s plaq β f m t hloop)
    (isDiagonalAddTerms_fermionicHamiltonian χ' 1 hc' Λ s' plaq β f' m t hloop) hU hU' hN hδ hx T

/-- **`ℤ_N` in place of `U(1)`, with hard-core bosons**, as in
`LGT.FluxMatter.norm_evolution_zmod_sub_le_fermion`. -/
theorem norm_evolution_zmod_sub_le_hardCore
    (hU : IsGeneratedBy (configBasis ℤ V E) U
      (hermitianHamiltonian χ 1 hc Λ s plaq β f m t))
    (hU' : IsGeneratedBy (configBasis (ZMod N) V E) U'
      (hermitianHamiltonian χ' 1 hc' Λ s' plaq β f' m t)) (T : ℝ) :
    ‖pullbackL2 (representative N V E) injective_representative (U T x) -
        U' T (pullbackL2 (representative N V E) injective_representative x)‖ ≤
      (2 * (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
        Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) + (∑ e, δ e) * |T|) * ‖x‖ :=
  norm_evolution_zmod_sub_le χ hc χ' hc' Λ s s' plaq β t (ε := fun _ _ ↦ 1) (ε' := fun _ _ ↦ 1)
    (fun e ↦ isAdjointPair_hopping_hardCore χ 1 hc Λ s e (hloop e))
    (fun e ↦ isAdjointPair_hopping_hardCore χ' 1 hc' Λ s' e (hloop e)) hflow hχ hχ0
    (isDiagonalAddTerms_hamiltonian χ 1 hc Λ s plaq β f m t hloop)
    (isDiagonalAddTerms_hamiltonian χ' 1 hc' Λ s' plaq β f' m t hloop) hU hU' hN hδ hx T

end Hamiltonians

end FluxMatter

end LGT

end
