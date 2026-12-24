/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.DigitalLocalObservable
import LGTLean.Reduction.Digital.TruncatedLocalObservable

/-!
# The total error of a digital simulation of a local observable in lattice gauge theory

A digital simulation of a lattice gauge theory cuts off the flux of every link and replaces the
evolution by `N` steps of a product formula. The error of the expectation value of an observable on
a set `X` of links and vertices does not depend on the size of the lattice
(`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le`): for a state of flux at most `k`,
the cutoff `k + m` and any product formula of order `p` over any grouping of the terms it is at most

`4 (√s C_R |T| (χ|T|)^m/(m+1)! + C_X |T| e^{2(1+μ)sχ|T|}/μ^R) ‖O‖ +
  2 γ p! (2 s (χ + δ) γ)^p |T|^{p+1}/N^p e^{8sχγ|T|} C_X ‖O‖`

for `N ≥ 8 s χ γ |T|`. Here the terms at every link and vertex have total norm at most `χ`, a term
acts on at most `s` links and vertices, the electric and mass energies change by at most `δ` between
neighbouring values within the cutoff, `C_R` is the total norm of the terms at distance less than
`R` from `X` and `C_X` that of the terms that meet `X`.

A function of the fluxes and occupations in `X` that is unbounded without the cutoff, such as the
electric energy of a link, satisfies the same bound with its largest value within the cutoff in
place of `‖O‖`, up to an exponentially small term
(`LGT.GaugeSystem.IsUnitary.abs_tsum_sub_tsum_formula_pow_le_of_le`).

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
raise the question of a truncation bound for local observables that respects locality, and one for
unbounded observables. Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `prop:pf-local-obs`, treat
the product formulas for local observables with bounded terms. The two sources do not combine the
errors for a local observable.
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat InnerProductSpace

noncomputable section

namespace LGT

namespace GaugeSystem

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL AL' : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ e, Ring (AL' e)] [∀ e, Algebra ℂ (AL' e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  {S' : GaugeSystem Λ D AL' AM (Module.End ℂ M)} {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {τ : ∀ v, AM v} {b : Module.Basis κ ℂ M}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {f : E → κ → ℕ} (hf : S.IsFluxHeight b f) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1)
  {k m : ℕ} (hc : S'.IsCutoffOf S b f (k + m)) {D₀ : E ⊕ V → Module.End ℂ M}
  {F : E ⊕ V → ℤ → ℝ} (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ) {s : ℕ}
  (hs : ∀ a, (termSites plaq hop a).card ≤ s) {δ : ℝ} (hδ0 : 0 ≤ δ)
  (hδ : ∀ i j j', (∀ e, f e j ≤ k + m) → (∀ e, f e j' ≤ k + m) →
    Sum.elim qE qV i j = Sum.elim qE qV i j' + 1 →
      |F i (Sum.elim qE qV i j) - F i (Sum.elim qE qV i j')| ≤ δ)
  {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
  {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D₀ i +
    ∑ a with grp a = κ, fluxTerms S' τ plaq β hop t a))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {X : Finset (E ⊕ V)} {d : P ⊕ H → ℕ}
  (hd : ∀ a a', ¬Disjoint (termSites plaq hop a) (termSites plaq hop a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (termSites plaq hop a) X → d a = 0)
  {U : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
  {x : ℓ²(κ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) {R : ℕ} {T : ℝ} {N : ℕ}
  (hN : 0 < N) (hN' : 8 * (s * χ) * γ * |T| ≤ N)
include h hf hqE hqV hplaq hhop hne hc hD hχ0 hχ hs hδ0 hδ hW hγ hl hp hS hd hdX hU hx hN hN'

section Bounded

variable {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a, Disjoint (termSites plaq hop a) X → IsAwayFrom b (fluxTerms S τ plaq β hop t)
    (Sum.elim qE qV) (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) f
    (fluxTermsAt plaq hop) O a)
include hO

/-- **The total error of a digital simulation of a local observable in lattice gauge theory,
independent of the size of the lattice.** Let `U` be the unitary group of the Hamiltonian with all
values of the flux. Cut the link variables off at flux `k + m` and apply `N` steps of a product
formula `𝒮` of order `p ≥ 1` over any grouping of the terms, with `∑_{j : κ_j = κ} |a_j| ≤ γ` for
every group. Let the terms at every link and at every vertex have total norm at most `χ`, let every
term act on at most `s` links and vertices, and let the electric and mass energies change by at most
`δ` when a charge changes by one within the cutoff. Let the bounded observable `O` be on the set `X`
of links and vertices, and `d_a` a distance of the terms from `X`. For a state `x` of flux at most
`k` on every link, `μ ≥ 1`, every radius `R` and `N ≥ 8 s χ γ |T|`
`|⟨U(T)x, O U(T)x⟩ - ⟨𝒮(T/N)^N x, O 𝒮(T/N)^N x⟩| ≤ (
  4 (√s ∑_{d_a < R} c_a |T| (χ|T|)^m/(m+1)! + ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|}/μ^R) +
  2 γ p! (2 s (χ + δ) γ)^p |T|^{p+1}/N^p e^{8sχγ|T|} ∑_{a ∩ X ≠ ∅} c_a) ‖O‖ ‖x‖²`,
with `c_a = 2 n |β_p|` for the loops and `n |t_h|` for the hopping terms. -/
theorem norm_inner_sub_inner_formula_pow_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤
      (4 * (√s * (∑ a with d a < R, fluxTermBound n β t a) * (|T| * (χ * |T|) ^ m / (m + 1)!) +
          (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
            (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) +
        2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * (|T| ^ (p + 1) / N ^ p) *
          Real.exp (8 * (s * χ) * γ * |T|) *
          ∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
        ‖O‖ * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hW
  exact hU.norm_inner_sub_inner_formula_pow_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX (d := fun _ ↦ δ) (fun _ ↦ hδ0)
    (fun i a _ j j' hj hj' h1 ↦ (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne
      F).abs_sub_le (p := fun j ↦ ∀ e, f e j ≤ k + m) (fun _ ↦ hδ0) hδ i a hj hj' h1)
    (sum_energyChange_le plaq hop hs hδ0) grpD grp hW hγ hl hp hS hx hN hN'
    (fun a ha ↦ (hO a (not_not.1 ha)).of_eq fun i j k hq ↦ by rw [hq]) hμ

/-- **The cost of a digital simulation of a local observable in lattice gauge theory, independent of
the size of the lattice.** The error of
`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le` is at most `ε ‖O‖ ‖x‖²` if

* `R ≥ 2(1 + e) s χ|T| + log(16 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`;
* `m ≥ e² χ|T|` and `m ≥ log(16 √s ∑_{d_a < R} c_a |T| / ε)`;
* `N ≥ 8 s χ γ |T|` and `N ≥ (2 C |T|^{p+1} / ε)^{1/p}` with
  `C = 2 γ p! (2 s (χ + δ) γ)^p e^{8sχγ|T|} ∑_{a ∩ X ≠ ∅} c_a`. -/
theorem norm_inner_sub_inner_formula_pow_le_of_le {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
        |T| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |T|) ≤ m)
    (hm' : Real.log (16 * √s * (∑ a with d a < R, fluxTermBound n β t a) * |T| / ε) ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * Real.exp (8 * (s * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) * |T| ^ (p + 1) / ε) ^
        (1 / (p : ℝ)) ≤ N) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hW
  exact hU.norm_inner_sub_inner_formula_pow_le_of_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX (d := fun _ ↦ δ) (fun _ ↦ hδ0)
    (fun i a _ j j' hj hj' h1 ↦ (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne
      F).abs_sub_le (p := fun j ↦ ∀ e, f e j ≤ k + m) (fun _ ↦ hδ0) hδ i a hj hj' h1)
    (sum_energyChange_le plaq hop hs hδ0) grpD grp hW hγ hl hp hS hx hN hN'
    (fun a ha ↦ (hO a (not_not.1 ha)).of_eq fun i j k hq ↦ by rw [hq]) hε hR hm hm' hNε

end Bounded

/-- **The total error of a digital simulation of an unbounded local observable in lattice gauge
theory, independent of the size of the lattice.** In the situation of
`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le`, let `w` be a real function of the
fluxes and occupations in `X`, with `|w| ≤ Γ(l)` when the fluxes of the links of `Y ⊆ X` are at most
`l`, for an increasing `Γ ≥ 0`. The expectation values of `w` in the states `U(T) x` and
`𝒮(T/N)^N x` differ by at most
`(4 Γ(k + m) (√s ∑_{d_a < R} c_a |T| (χ|T|)^m/(m+1)! +
  ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|}/μ^R) + |Y| ∑_{l > m} Γ(k + l) ((χ|T|)^l/l!)² +
  2 γ p! (2 s (χ + δ) γ)^p |T|^{p+1}/N^p e^{8sχγ|T|} ∑_{a ∩ X ≠ ∅} c_a Γ(k + m)) ‖x‖²`. -/
theorem abs_tsum_sub_tsum_formula_pow_le {w : κ → ℝ}
    (hwX : ∀ j j', (∀ i ∈ X, Sum.elim qE qV i j = Sum.elim qE qV i j') → w j = w j')
    {Y : Finset E} (hY : ∀ e ∈ Y, .inl e ∈ X) {Γ : ℕ → ℝ} (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ)
    (hw : ∀ j, |w j| ≤ Γ (Y.sup fun e ↦ f e j)) {μ : ℝ} (hμ : 1 ≤ μ)
    (hsum : Summable fun l ↦ Γ (k + (m + 1 + l)) *
      ((χ * |T|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) :
    |∑' j, w j * ‖U T x j‖ ^ 2 -
        ∑' j, w j * ‖(UnitaryFlow.formula W l (T / N) ^ N) x j‖ ^ 2| ≤
      (4 * Γ (k + m) * (√s * (∑ a with d a < R, fluxTermBound n β t a) *
          (|T| * (χ * |T|) ^ m / (m + 1)!) +
        (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
          (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) +
        Y.card * ∑' l, Γ (k + (m + 1 + l)) * ((χ * |T|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 +
        2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * (|T| ^ (p + 1) / N ^ p) *
          Real.exp (8 * (s * χ) * γ * |T|) *
          (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) * Γ (k + m)) *
        ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hW
  exact hU.abs_tsum_sub_tsum_formula_pow_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX (d := fun _ ↦ δ) (fun _ ↦ hδ0)
    (fun i a _ j j' hj hj' h1 ↦ hq.abs_sub_le (p := fun j ↦ ∀ e, f e j ≤ k + m) (fun _ ↦ hδ0) hδ
      i a hj hj' h1)
    (sum_energyChange_le plaq hop hs hδ0) grpD grp hW hγ hl hp hS hx hN hN' hΓ0 hΓ hw
    (fun e he a ha h1 ↦ Finset.disjoint_left.1 h1 ((mem_fluxTermsAt_iff plaq hop).1 ha) (hY e he))
    (fun a ha l j hj ↦ hwX j l fun i hi ↦ hq.charge_eq i a (fun h1 ↦
      Finset.disjoint_left.1 (not_not.1 ha) (Finset.mem_filter.1 h1).2 hi) l j hj) hμ hsum

/-- **The cost of a digital simulation of an unbounded local observable in lattice gauge theory,
independent of the size of the lattice.** In the situation of
`LGT.GaugeSystem.IsUnitary.abs_tsum_sub_tsum_formula_pow_le`, let `Γ` grow by at most the factor
`K'` in one step beyond the cutoff `k + m`. The error is at most
`(ε Γ(k + m) + 2 |Y| e^{-2(m+1)} Γ(k + m + 1)) ‖x‖²` for the radius `R`, the cutoff and the number
of steps of `LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le_of_le`, if also
`(m + 2)² ≥ 2 K' (χ|T|)²`. -/
theorem abs_tsum_sub_tsum_formula_pow_le_of_le {w : κ → ℝ}
    (hwX : ∀ j j', (∀ i ∈ X, Sum.elim qE qV i j = Sum.elim qE qV i j') → w j = w j')
    {Y : Finset E} (hY : ∀ e ∈ Y, .inl e ∈ X) {Γ : ℕ → ℝ} (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ)
    (hw : ∀ j, |w j| ≤ Γ (Y.sup fun e ↦ f e j)) {ε K' : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) *
        |T| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |T|) ≤ m)
    (hm' : Real.log (16 * √s * (∑ a with d a < R, fluxTermBound n β t a) * |T| / ε) ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * Real.exp (8 * (s * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (termSites plaq hop a) X, fluxTermBound n β t a) * |T| ^ (p + 1) / ε) ^
        (1 / (p : ℝ)) ≤ N)
    (hK : ∀ l, k + m < l → Γ (l + 1) ≤ K' * Γ l)
    (hKm : 2 * K' * (χ * |T|) ^ 2 ≤ (m + 2) ^ 2) :
    |∑' j, w j * ‖U T x j‖ ^ 2 -
        ∑' j, w j * ‖(UnitaryFlow.formula W l (T / N) ^ N) x j‖ ^ 2| ≤
      (ε * Γ (k + m) + 2 * Y.card * Real.exp (-(2 * (m + 1))) * Γ (k + (m + 1))) * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hW
  exact hU.abs_tsum_sub_tsum_formula_pow_le_of_le (R := R) (n := s) (g := s * χ)
    (t₀ := {a | ¬Disjoint (termSites plaq hop a) X}) hT hχ0
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (ncard_fluxTermsAt_le plaq hop hs)
    (fun a a' haa ↦ fun h1 ↦ haa h1.symm) (by positivity)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) hd hdX (d := fun _ ↦ δ) (fun _ ↦ hδ0)
    (fun i a _ j j' hj hj' h1 ↦ hq.abs_sub_le (p := fun j ↦ ∀ e, f e j ≤ k + m) (fun _ ↦ hδ0) hδ
      i a hj hj' h1)
    (sum_energyChange_le plaq hop hs hδ0) grpD grp hW hγ hl hp hS hx hN hN' hΓ0 hΓ hw
    (fun e he a ha h1 ↦ Finset.disjoint_left.1 h1 ((mem_fluxTermsAt_iff plaq hop).1 ha) (hY e he))
    (fun a ha l j hj ↦ hwX j l fun i hi ↦ hq.charge_eq i a (fun h1 ↦
      Finset.disjoint_left.1 (not_not.1 ha) (Finset.mem_filter.1 h1).2 hi) l j hj) hε hR hm hm' hNε
    hK hKm

end IsUnitary

end GaugeSystem

end LGT

end
