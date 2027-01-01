/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PairChainStates
import LGTLean.Reduction.PairChain

/-!
# The string breaks at resonance, at an exponentially long time

An open chain with `L` links, a finite gauge group with one colour of staggered fermions, and the
Hamiltonian `LGT.FiniteGroupFermion.chainQuenchHamiltonian`: the electric energy `a` for every link
with flux, the mass `M`, and hopping amplitudes `t_e`. The *bare string* has no quarks and flux on
all links, with the energy `L a`; the *broken string* has one quark at each end and no flux, with
the energy `2 M`.

* `LGT.FiniteGroupFermion.exists_string_breaking`: for every odd `L ≥ 3` and `|t_e| ≤ a / 20` there
  is **a mass `M ≈ L a / 2` at which the bare string goes over into the broken one**, with an
  amplitude of at least `1 - 228 (θ / a)²`, at a time of at most `π L / (θ₀ (θ₀ / (5 M))^{L - 1})`.
  For equal amplitudes `|t_e| = θ` this is `exp ((2 M / a) log (5 M / θ))` up to a factor and
  corrections of `2 M / a` of the order `θ² / a²`.
* `LGT.FiniteGroupFermion.string_survival_ge`: **away from this resonance the bare string stays for
  all times**: if `|2 M - L a| ≥ Δ`, `0 < Δ ≤ a / 4` and `2 M ≥ (L - 1 / 4) a`, then the amplitude
  to find it unchanged is at least `1 - 72 θ² / (a Δ)` at every time, for every length `L`.
* `LGT.FiniteGroupFermion.overlap_sq_le`: for `M ≥ 240 J` **this takes an exponentially long time**:
  the probability of the broken string stays of the order `t₀² / (a M)` up to times of the order
  `e^{M / (400 J)}`.

So for long strings at resonance the time of the breaking is exponential in `M / a`, with a
logarithm of `M / θ` between the two exponents, in addition to the constants. (The logarithm belongs
to both, see `LGT.FiniteGroupFermion.exists_string_oscillation`.) Both statements hold
for the same Hamiltonian and the same initial state, but the second one needs `M ≥ 240 J`, that is
`L` of the order of some thousands.

**Not covered.** Masses with `2 M < (L - 1 / 4) a`, where the string can break in its interior; an
even number of links, for which the broken
state with quarks at the two ends has another total number of fermions; strings that are longer than
`2 M / a`, which can break at many places; more than one colour.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody PeriodicAverage GaugeSystem Digital FermionFock Colour Schwinger PairChain

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n]
  [Unique n] {L : ℕ} (D : G →* Matrix n n ℂ) (χ : Fin (L + 1) → G →* ℂˣ)

/-- **The bare string**: no quarks, that is, the vertices with an even number are empty and the
others are full, and the flux `c⁻¹` on every link, for the character `c` of the fermions. -/
def bareString (L : ℕ) : ChainConf G n L → ℂ := fun q ↦
  if ∀ v, q.2 v = if v.1 % 2 = 1 then univ else ∅ then
    pairNorm G L * ∏ e : Fin L, (D (q.1 e) default default)⁻¹ else 0

variable (G n) in
/-- **The broken string**: a quark at each end of the chain, and no flux on any link. -/
def brokenString (L : ℕ) : ChainConf G n L → ℂ := fun q ↦
  if ∀ v, q.2 v = if v.1 = 0 ∨ v.1 ≠ L ∧ v.1 % 2 = 1 then univ else ∅ then pairNorm G L else 0

theorem pairState_path_zero (z : Fin L → ℂ) : pairState D z (path L 0) = bareString (n := n) D L :=
    by
  funext q
  have h1 : ∀ e : ℕ, charge (path L 0) e = 0 := fun e ↦ by rw [path_zero]; simp [charge]
  have h2 : (q.2 = occupation n (path L 0)) ↔
      ∀ v, q.2 v = if v.1 % 2 = 1 then univ else ∅ := by
    rw [funext_iff]
    refine forall_congr' fun v ↦ ?_
    rw [path_zero, occupation]
    rcases Nat.mod_two_eq_zero_or_one v.1 with h | h <;> simp [h]
  rw [pairState, bareString]
  refine if_congr h2 ?_ rfl
  simp only [h1, zpow_zero, one_mul, zero_sub, _root_.zpow_neg_one, colourChar_apply]

/-- In the broken string the charge to the left of every link is one. -/
theorem charge_path_last (hL : L % 2 = 1) (e : Fin L) : charge (path L L) e = 1 := by
  obtain ⟨i, j, hij, h2, h3⟩ := (reach_path hL le_rfl).number_eq_two (number_path_last hL)
  have h4 : ∀ v : Fin (L + 1), (v.1 = 0 ∨ v.1 = L) ↔ v = i ∨ v = j := fun v ↦ by
    rw [← h2 v]
    simp [path, hL]
  have h5 := (h4 i).2 (Or.inl rfl)
  have h6 := (h4 j).2 (Or.inr rfl)
  have h7 : i.1 < j.1 := hij
  have hi : i.1 = 0 := by omega
  have hj : j.1 = L := by omega
  rw [h3, hi, hj, ite_eq_left ⟨Nat.zero_le _, e.2⟩, pow_zero]

theorem exists_colourChar_ne_one (hD1 : ∃ g, D g ≠ 1) : ∃ g, colourChar D g ≠ 1 := by
  obtain ⟨g, hg⟩ := hD1
  refine ⟨g, fun h ↦ hg ?_⟩
  have h1 : D g default default = 1 := by rw [← colourChar_apply, h, Units.val_one]
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, h1]
  exact (one_apply_eq _).symm

theorem pairState_path_last (hL : L % 2 = 1) (z : Fin L → ℂ) :
    pairState D z (path L L) = (∏ e, z e) • brokenString G n L := by
  funext q
  have h1 := charge_path_last hL
  have h2 : (q.2 = occupation n (path L L)) ↔
      ∀ v, q.2 v = if v.1 = 0 ∨ v.1 ≠ L ∧ v.1 % 2 = 1 then univ else ∅ := by
    rw [funext_iff]
    refine forall_congr' fun v ↦ ?_
    have h3 : (decide (v.1 % 2 = 1) = path L L v) ↔ ¬(v.1 = 0 ∨ v.1 ≠ L ∧ v.1 % 2 = 1) := by
      rw [path, ite_eq_left hL, decide_eq_decide]
      omega
    rw [occupation]
    by_cases h4 : v.1 = 0 ∨ v.1 ≠ L ∧ v.1 % 2 = 1
    · rw [ite_eq_right fun h ↦ h3.1 h h4, ite_eq_left h4]
    · rw [ite_eq_left (h3.2 h4), ite_eq_right h4]
  rw [pairState, Pi.smul_apply, brokenString, smul_eq_mul, mul_ite, mul_zero]
  refine if_congr h2 ?_ rfl
  simp only [h1, zpow_one, sub_self, zpow_zero, mul_one]
  exact mul_comm _ _

/-- **At resonance the bare string breaks.** Let `D` be a nontrivial unitary representation with one
colour of a finite group, `L ≥ 3` odd, and `0 < θ₀ ≤ |t_e| ≤ θ ≤ a / 20`. There are a mass `M` with
`|2 M - L a| ≤ 40 θ² / a` and a time `0 < τ ≤ π L / (θ₀ (θ₀ / (5 M))^{L - 1})` with

`|⟨broken string, e^{-iτH} bare string⟩| ≥ 1 - 228 (θ / a)²`.

The condition on `θ` does not depend on the length. The initial and the final state are the bare
ones. The amplitudes may have any phases. -/
theorem exists_string_breaking (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hD1 : ∃ g, D g ≠ 1)
    (hL : L % 2 = 1) (hL3 : 3 ≤ L) {a θ₀ θ : ℝ} (ha : 0 < a) (hθ₀ : 0 < θ₀) {t : Fin L → ℂ}
    (ht₀ : ∀ e, θ₀ ≤ ‖t e‖) (ht : ∀ e, ‖t e‖ ≤ θ) (hθ : θ ≤ a / 20) :
    ∃ M τ : ℝ, |2 * M - L * a| ≤ 40 * θ ^ 2 / a ∧ 0 < τ ∧
      τ ≤ Real.pi * L / (θ₀ * (θ₀ / (5 * M)) ^ (L - 1)) ∧
      1 - 228 * (θ / a) ^ 2 ≤ ‖star (brokenString G n L) ⬝ᵥ NormedSpace.exp ((τ : ℂ) •
        (-Complex.I • chainQuenchHamiltonian D χ (chainStaggering _) a M t)) *ᵥ bareString D L‖ :=
            by
  have ht0 : ∀ e, t e ≠ 0 := fun e ↦ norm_pos_iff.1 (hθ₀.trans_le (ht₀ e))
  have hc := exists_colourChar_ne_one D hD1
  obtain ⟨M, τ, h1, h2, h3, h4⟩ := exists_breaking (isFluxEnergy_pairFluxEnergy D ha hc) hL hL3 ha
    hθ₀ ht₀ ht hθ
  refine ⟨M, τ, h1, h2, h3, h4.trans (le_of_eq ?_)⟩
  have h5 := amplitude_pairState D χ hD a M ht0 ((τ : ℂ) * -Complex.I) (pathConf hL 0)
    (pathConf hL L)
  rw [pathConf_val hL (Nat.zero_le _), pathConf_val hL le_rfl, pairState_path_zero,
    pairState_path_last D hL, star_smul, smul_dotProduct, mul_smul, mul_smul] at h5
  rw [← h5, norm_smul, norm_star, norm_prod, prod_eq_one fun e _ ↦ ?_, one_mul]
  rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ht0 e))]

/-- **Away from the resonance the bare string stays for all times.** Let `L ≥ 3` be odd,
`0 < |t_e| ≤ θ`, `0 < Δ ≤ a / 4`, and `2 M ≥ L a + Δ` or `L a - a / 4 ≤ 2 M ≤ L a - Δ`. Then

`|⟨bare string, e^{-iτH} bare string⟩| ≥ 1 - 72 θ² / (a Δ)`

for every time `τ`, uniformly in `L`. -/
theorem string_survival_ge (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hD1 : ∃ g, D g ≠ 1)
    (hL : L % 2 = 1) (hL3 : 3 ≤ L) {a M θ Δ : ℝ} (ha : 0 < a) {t : Fin L → ℂ} (ht0 : ∀ e, t e ≠ 0)
    (ht : ∀ e, ‖t e‖ ≤ θ) (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : L * a + Δ ≤ 2 * M ∨ L * a - a / 4 ≤ 2 * M ∧ 2 * M ≤ L * a - Δ) (τ : ℝ) :
    1 - 72 * (θ ^ 2 / (a * Δ)) ≤ ‖star (bareString (n := n) D L) ⬝ᵥ NormedSpace.exp ((τ : ℂ) •
        (-Complex.I • chainQuenchHamiltonian D χ (chainStaggering _) a M t)) *ᵥ bareString D L‖ :=
            by
  have hθ : 0 < θ := (norm_pos_iff.2 (ht0 ⟨0, by omega⟩)).trans_le (ht _)
  have h1 := survival_ge (isFluxEnergy_pairFluxEnergy D ha (exists_colourChar_ne_one D hD1)) hL hL3
    ha hθ (fun e ↦ norm_nonneg (t e)) ht hΔ hΔa hM τ
  have h5 := amplitude_pairState D χ hD a M ht0 ((τ : ℂ) * -Complex.I) (pathConf hL 0)
    (pathConf hL 0)
  rw [pathConf_val hL (Nat.zero_le _), pairState_path_zero, mul_smul, mul_smul] at h5
  rw [h5]
  exact h1

/-- The Hamiltonian of the chain is self-adjoint. -/
theorem isSelfAdjoint_chainQuenchHamiltonian (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (σ : Fin (L + 1) → ℤˣ) (a M : ℝ) (t : Fin L → ℂ) :
    IsSelfAdjoint (chainQuenchHamiltonian D χ σ a M t) := by
  rw [chainQuenchHamiltonian, quenchHamiltonian_eq]
  refine ((IsSelfAdjoint.all M).smul (isSelfAdjoint_sum _ fun v _ ↦ by
    simpa only [(isSelfAdjoint_defectRoot σ v).star_eq] using
      IsSelfAdjoint.star_mul_self (defectRoot (E := Fin L) (G := G) (n := n) σ v))).add ?_
  rw [← Potential.total_gather (quenchModel (Λ := chain L) (D := D) χ
    (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G)) (fun _ ↦ fluxEnergy_mem_invariants D a) (P :=
        Empty)
      (fun q ↦ q.elim) (fun q ↦ q.elim) t).vertexSupport]
  exact Potential.isSelfAdjoint_total (star_gather_linkHopping (ρ := id)
    (isFermionSystem_basisMatter (chain L) hD χ) (isSelfAdjoint_fluxEnergy G χ a)
    (fun v ↦ by rw [map_zero]; exact .zero _)
    ⟨fun q ↦ q.elim, fun q ↦ q.elim, fun _ q ↦ q.elim⟩ fun q ↦ q.elim)

/-- **The breaking takes an exponentially long time**: a lower bound of the time that is needed for
a given weight on the broken string. For `M ≥ 240 J`, `J = 2 e² (a + 2 t₀)`, and every time `τ` the
probability `p(τ)` to find the bare string broken satisfies

`L p(τ) ≤ (L + 1) / a · ((4 π + 192 π²) (4 e² t₀)² / M + 32 J (1 + 3 J |τ|) e^{-M / (400 J)})`. -/
theorem overlap_sq_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hD1 : ∃ g, D g ≠ 1)
    (hL : L % 2 = 1)
    {a M : ℝ} (ha : 0 < a) {t₀ : ℝ≥0} {t : Fin L → ℂ} (ht : ∀ e, ‖t e‖ ≤ t₀) {J : ℝ}
    (hJ : J = 2 * Real.exp 2 * (a + 2 * t₀)) (hM : 240 * J ≤ M) (τ : ℝ) :
    L * ‖star (brokenString G n L) ⬝ᵥ NormedSpace.exp ((τ : ℂ) •
        (-Complex.I • chainQuenchHamiltonian D χ (chainStaggering _) a M t)) *ᵥ bareString D L‖ ^ 2
            ≤
      (L + 1) / a * ((4 * Real.pi + 192 * Real.pi ^ 2) * ((4 * Real.exp 2 * t₀) ^ 2 / M) +
        32 * J * (1 + 3 * J * |τ|) * Real.exp (-(M / (400 * J)))) := by
  have hc := exists_colourChar_ne_one D hD1
  have hS : pairState D (fun _ ↦ 1) (path L 0) = bareString (n := n) D L := pairState_path_zero D _
  have hB : pairState D (fun _ ↦ 1) (path L L) = brokenString G n L := by
    rw [pairState_path_last D hL, prod_const_one, one_smul]
  have h1 : ∀ e : ℕ, charge (path L 0) e = 0 := fun e ↦ by rw [path_zero]; simp [charge]
  have hψ : star (bareString (n := n) D L) ⬝ᵥ bareString D L = 1 := by
    rw [← hS, star_pairState_dotProduct D hD (fun _ ↦ norm_one), ite_eq_left rfl]
  have hβ : star (brokenString G n L) ⬝ᵥ brokenString G n L = 1 := by
    rw [← hB, star_pairState_dotProduct D hD (fun _ ↦ norm_one), ite_eq_left rfl]
  have h0 : ∀ q, (∃ v, fillingDefect (chainStaggering _) v (q.2 v) ≠ 0) →
      bareString (n := n) D L q = 0 := fun q ⟨v, hv⟩ ↦ by
    rw [← hS]
    refine ite_eq_right fun h ↦ hv ?_
    rw [h, fillingDefect_occupation, path_zero]
    rfl
  have hflux : ∀ e, (latticeColourSystem (chain L) D χ).linkEmb e (GroupElement.zeroFlux G) *ᵥ
      bareString D L = 0 := fun e ↦ by
    rw [← hS, noFlux_mulVec_pairState, h1, ite_eq_right]
    obtain ⟨g, hg⟩ := hc
    intro h
    have h2 := h g
    rw [zero_sub, _root_.zpow_neg_one, inv_eq_one] at h2
    exact hg (Units.ext h2)
  have hfluxB : ∀ e, (latticeColourSystem (chain L) D χ).linkEmb e (GroupElement.zeroFlux G) *ᵥ
      brokenString G n L = brokenString G n L := fun e ↦ by
    rw [← hB, noFlux_mulVec_pairState, charge_path_last hL e, ite_eq_left]
    intro g
    rw [sub_self, zpow_zero]
  have hmain := sum_noFlux_chain_le hD χ (chainStaggering _) ha ht (J := J)
    (θ := 4 * Real.exp 2 * t₀) (by rw [hJ, Fintype.card_unique, Nat.cast_one, mul_one])
    (by rw [Fintype.card_unique, Nat.cast_one, mul_one]) hM hψ h0 hflux τ
  rw [Fintype.card_unique, Nat.cast_one, mul_one] at hmain
  refine le_trans ?_ hmain
  set H := chainQuenchHamiltonian D χ (chainStaggering _) a M t with hH
  have hHs : IsSelfAdjoint H := isSelfAdjoint_chainQuenchHamiltonian D χ hD (chainStaggering _) a M
      t
  have hU : NormedSpace.exp ((τ : ℂ) • (-Complex.I • H)) =
      NormedSpace.exp ((-τ) • (Complex.I • H)) := by
    congr 1
    rw [Complex.coe_smul, neg_smul, smul_neg, neg_smul]
  rw [hU]
  set U := NormedSpace.exp ((-τ) • (Complex.I • H)) with hUdef
  have hUs : NormedSpace.exp (τ • (Complex.I • H)) = Uᴴ := by
    rw [hUdef, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_smul,
      show Hᴴ = H from hHs, star_trivial, Complex.star_def, Complex.conj_I, neg_smul, neg_smul,
      smul_neg, neg_neg]
  set φ := U *ᵥ bareString (n := n) D L with hφ
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := (univ : Finset (Fin L)))
    (f := fun _ ↦ ‖star (brokenString G n L) ⬝ᵥ φ‖ ^ 2) fun e _ ↦ ?_)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  set P₀ := (latticeColourSystem (chain L) D χ).linkEmb e (GroupElement.zeroFlux G) with hP₀
  have hp : IsStarProjection P₀ := isStarProjection_noFlux G χ e
  have hps : P₀ᴴ = P₀ := hp.isSelfAdjoint
  -- the mean of the projection is the square of a norm
  have h2 : star (bareString (n := n) D L) ⬝ᵥ flow H τ P₀ *ᵥ bareString D L =
      star (P₀ *ᵥ φ) ⬝ᵥ (P₀ *ᵥ φ) := by
    have h7 : star (P₀ *ᵥ φ) ⬝ᵥ (P₀ *ᵥ φ) = star φ ⬝ᵥ P₀ *ᵥ φ := by
      rw [star_mulVec, hps, ← dotProduct_mulVec, mulVec_mulVec, hp.isIdempotentElem.eq]
    rw [h7, flow, hUs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have h3 : star (brokenString G n L) ⬝ᵥ φ = star (brokenString G n L) ⬝ᵥ (P₀ *ᵥ φ) := by
    have h7 : star (brokenString G n L) ᵥ* P₀ = star (brokenString G n L) := by
      nth_rw 1 [← hps]
      rw [← star_mulVec, hfluxB]
    rw [dotProduct_mulVec _ P₀, h7]
  have h4 : ∀ v : ChainConf G n L → ℂ, (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    change (star (v q) * v q).re = ‖v q‖ ^ 2
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h5 := ManyBody.norm_star_dotProduct_le (brokenString G n L) (P₀ *ᵥ φ)
  have h6 := h4 (brokenString G n L)
  rw [hβ, Complex.one_re] at h6
  have h7 : ‖WithLp.toLp 2 (brokenString G n L)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h6.symm
  rw [h7, one_mul, ← h3] at h5
  rw [h2, h4]
  exact pow_le_pow_left₀ (norm_nonneg _) h5 2

end FiniteGroupFermion

end LGT
