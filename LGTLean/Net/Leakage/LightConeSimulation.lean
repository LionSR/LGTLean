/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LightConeTruncation
import LGTLean.Net.ProductFormula.LocalChargeOrder

/-!
# The cutoff and the number of steps for a local observable, from the state in the light cone

Let `H = ∑_i D_i + ∑_a T_a` with unbounded functions `D_i` of the configuration and bounded local
terms `T_a`, as for the electric energies of the links and the loop and hopping terms of a lattice
gauge theory. A digital simulation cuts off the heights of the configurations at `k + m` and
replaces the evolution by `N` steps of a product formula of order `p`.

`ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_light_cone` gives explicit `m` and `N`
for which the error of the expectation value of a local observable `O` at time `t` is at most
`ε ‖O‖ ‖x‖²`. The state `x` is restricted only on the terms at distance at most `ℓ` from `O`, where
`ℓ` is a constant times `|t| + log(1/ε)`: there the heights are at most `k` and the derivatives of
the energies have moments of order `p`. No constant depends on the number of terms and energies.

* *The cutoff.* `m ≥ e² χ|t|` and `m ≥ log(16 √n c₀ |S₀| C (1 + ℓ)^d |t| / ε)`. The cutoff `k + m`
  is thus `k` plus a constant times `|t| + log(1/ε)`, and polylogarithmic in `1/ε`.
* *The number of steps.* `N ≥ (4 c₀ |S₀| A |t|^{p+1} / ε)^{1/p}`, with a constant `A` that is a
  polynomial in `|t|` and contains neither the cutoff nor `ε`.

*What is new.* The theorem is the triangle inequality for two errors, of the truncation
(`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncatedTerm_le`) and of the product formula without
the size of the energies (`ManyBody.ChargeSteps.norm_inner_formula_pow_sub_le_volume`), for the
Hamiltonian with truncated terms. In `LGTLean.Net.Leakage.DigitalLocalObservable` every height of
the state is at most `k`, also far from the observable, and the bound for `N` contains the changes
of the energies at the cutoff and the factor `e^{8 g γ |t|}`.

*States known by their moments.* If the moments of order `j` of the heights in the light cone are at
most `M^j`, the state differs from one with heights at most `k` in the light cone by at most
`√B (M / (k + 1))^j`, for `B` heights there (`ManyBody.exists_mem_cutoffSpace_of_moments`), and the
error grows by four times this (`ManyBody.norm_inner_sub_inner_le_of_norm_sub_le`). This gives a
cutoff that is a power of `1/ε`, with exponent `1/j`, and not a logarithm.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`,
`thm:truncate_ham` and `rem:ham_truncation_models`, for the truncation error of the whole state,
with a cutoff polylogarithmic in the error; line 486 raises the question of bounds for local
observables. Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `app.tex`, `prop:pf-local-obs`, for
product formulas and local observables with bounded terms. The total bound is in neither.
-/

open LGT ProductFormula
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω h' : I → κ → ℝ} {σ : I → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ} {rel : τ → τ → Prop}

/-! ### The truncated terms -/

/-- The truncated terms change the energies with the same derivatives and curvatures. -/
theorem ChargeSteps.truncatedTerm (hs : ChargeSteps b T ω h' σ r) (f : ι → κ → ℕ)
    (s : ι → Finset τ) (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] :
    ChargeSteps b (ChargeTerms.truncatedTerm b T f s L) ω h' σ r where
  nonneg := hs.nonneg
  step i a ha := by
    obtain ⟨θ, u, h1, h2, h3, h4⟩ := hs.step i a ha
    exact ⟨θ, u, h1, fun k j hj ↦ h2 k j (ChargeTerms.repr_truncatedTerm_ne_zero L hj),
      fun k j hj ↦ h3 k j (ChargeTerms.repr_truncatedTerm_ne_zero L hj),
      fun k j hj ↦ h4 k j (ChargeTerms.repr_truncatedTerm_ne_zero L hj)⟩
  eq_of_notMem i a ha k j hj :=
    hs.eq_of_notMem i a ha k j (ChargeTerms.repr_truncatedTerm_ne_zero L hj)

/-- Unrelated truncated terms commute, as operators on finite combinations of configurations. -/
theorem ChargeTerms.commute_truncatedTerm' (h : ChargeTerms b D T c ω r f s rel) (L : ℕ)
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] {a a' : τ} (haa : ¬rel a a') :
    Commute (truncatedTerm b T f s L a) (truncatedTerm b T f s L a') := by
  have h1 := h.commute_truncatedTerm L L haa
  have ha := h.isL2Bounded_truncatedTerm L a
  have ha' := h.isL2Bounded_truncatedTerm L a'
  refine LinearMap.ext fun x ↦ toL2_injective b ?_
  have h2 := congrArg (fun A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ A (toL2 b x)) h1.eq
  simpa only [mul_apply_eq_comp, extendL2_toL2 ha, extendL2_toL2 ha'] using h2

/-! ### The number of terms in a ball -/

/-- The total norm of terms of norm at most `c₀` at distance at most `ℓ` from `S₀`, for balls of at
most `C (1 + r)^d` elements. -/
theorem sum_near_le {Γ : SimpleGraph τ} {S₀ R : Finset τ} {C : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ C d) {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : ∀ a, c a ≤ c₀) {ℓ : ℕ}
    (hR : ∀ a ∈ R, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) :
    ∑ a ∈ R, c a ≤ c₀ * (S₀.card * (C * (1 + ℓ) ^ d)) := by
  classical
  have h1 : (R.card : ℝ) ≤ S₀.card * (C * (1 + ℓ) ^ d) := by
    have h2 : R ⊆ S₀.biUnion fun a₀ ↦ R.filter fun a ↦ Γ.edist a₀ a ≤ ℓ := fun a ha ↦ by
      obtain ⟨a₀, h3, h4⟩ := hR a ha
      exact Finset.mem_biUnion.2 ⟨a₀, h3, Finset.mem_filter.2 ⟨ha, h4⟩⟩
    calc (R.card : ℝ) ≤ ∑ a₀ ∈ S₀, ((R.filter fun a ↦ Γ.edist a₀ a ≤ ℓ).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h2).trans Finset.card_biUnion_le
      _ ≤ ∑ _a₀ ∈ S₀, C * (1 + ℓ) ^ d := Finset.sum_le_sum fun a₀ ha₀ ↦
          hball a₀ ha₀ ℓ _ fun a ha ↦ (Finset.mem_filter.1 ha).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ ∑ _a ∈ R, c₀ := Finset.sum_le_sum fun a _ ↦ hc₀ a
    _ = c₀ * R.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc0

/-! ### The total error -/

section Total

variable [Fintype τ] [Fintype I] [Finite ι] [DecidableRel rel]
  {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
  (h : ChargeTerms b D T c ω r f s rel) (hs : ChargeSteps b T ω h' σ r) {k m : ℕ}
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
  {K : Type*} [DecidableEq K] [Fintype K] (grpD : I → K) (grp : τ → K)
  {W : K → UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D i +
    ∑ a with grp a = κ, ChargeTerms.truncatedTerm b T f s (k + m) a))
  {g χ : ℝ} (hg0 : 0 ≤ g) (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ0 : 0 ≤ χ)
  (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hχ' : ∀ i, ∑ a ∈ s i, c a ≤ χ)
  {Γ : SimpleGraph τ} (hrel : ∀ a a', rel a a' → a' = a ∨ Γ.Adj a a') {q : ℕ}
  (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : ∀ a, c a ≤ c₀)
  {L n : ℕ} (hL : ∀ a, {i | a ∈ r i}.ncard ≤ L) (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n)
  {S₀ : Finset τ} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hO : ∀ a ∉ S₀, IsAwayFrom b T ω r f s O a)
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ} (hball : HasBallGrowth Γ S₀ C d)
include hU h hs hW hg0 hg hχ0 hχ hχ' hrel hq hc0 hc₀ hL hn hO hμ hball

/-- **The cutoff and the number of steps for a local observable, from the state in the light cone.**
Let `U` be generated by `H = ∑_i D_i + ∑_a T_a`, with unbounded energies `D_i` that have the
derivatives `h_i` and the curvatures `σ_i ≤ σ₀` along the terms, and `W_κ` by the parts of the
Hamiltonian in which the heights that `T_a` changes are cut off at `k + m`. Let `𝒮` be a product
formula of order `p ≥ 1` with `∑_{j : κ_j = κ} |a_j| ≤ γ` for each of the `K` parts, `γ ≥ 1`.

Let the terms that change one energy or one height have total norm at most `χ`, and the terms
related to one term `g`; let a term have norm at most `c₀`, be related to at most `q` terms and
change at most `L` energies and `n` heights. Let related terms be equal or neighbours in a graph in
which the balls of radius `r` around the terms of `S₀` have at most `C (1 + r)^d` elements, and let
the terms outside `S₀` be away from the bounded observable `O`.

For the terms at distance at most `ℓ` from `S₀`, let the state `x` have heights at most `k` and
moments `‖|h_i|^p x‖ ≤ m₀^p ‖x‖`; nothing is assumed about the other heights and energies. With
`V_μ(u) = C d! (2 + u)^d / (1 - e^{-μ})^{d+1}`, `ρ = 2 e^μ g (1 + K γ) |t|` and
`A = γ^{p+1}/(p+1) 2 e p! (2 (2 g + 3 L (m₀ + 4 p (1 + γ χ |t|) σ₀)))^p (q + 1)^p V_μ(ρ/μ)`,
the expectation values of `O` in `U(t) x` and `𝒮(t/N)^N x` differ by at most `ε ‖O‖ ‖x‖²` if

* `ℓ ≥ (2/μ) (ρ + log(8 (3 + γ) c₀ |S₀| |t| V_{μ/2}(0) / ε))`;
* `m ≥ e² χ|t|` and `m ≥ log(16 √n c₀ |S₀| C (1 + ℓ)^d |t| / ε)`;
* `N ≥ (4 c₀ |S₀| A |t|^{p+1} / ε)^{1/p}`. -/
theorem IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_light_cone {l : List (ℝ × K)} {γ : ℝ}
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ}
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m₀ σ₀ : ℝ} (hm₀ : 0 ≤ m₀) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀) {ℓ : ℕ}
    (hx : ∀ i, (∃ a ∈ s i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) → x ∈ cutoffSpace fun j ↦ f i j ≤ k)
    (hx' : ∀ i, (∃ a ∈ r i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) →
      MulNormLE (fun j ↦ |h' i j| ^ p) (m₀ ^ p * ‖x‖) x)
    {ρ A ε : ℝ} (hρ : ρ = 2 * (Real.exp μ * g) * ((1 + Fintype.card K * γ) * |t|))
    (hA : A = γ ^ (p + 1) / (p + 1) * (2 * Real.exp 1 * p ! *
      (2 * (2 * g + 3 * (L * (m₀ + 4 * p * (1 + γ * χ * |t|) * σ₀)))) ^ p *
        ((q + 1) ^ p * coneVolume C μ d (ρ / μ)))) (hε : 0 < ε)
    (hℓ : 2 / μ * (ρ + Real.log
      (8 * (3 + γ) * c₀ * S₀.card * |t| * coneVolume C (μ / 2) d 0 / ε)) ≤ ℓ)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * c₀ * S₀.card * (C * (1 + ℓ) ^ d) * |t| / ε) ≤ m)
    (hNε : (4 * c₀ * S₀.card * A * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  classical
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hw := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  set T' := ChargeTerms.truncatedTerm b T f s (k + m) with hT'
  have hTb' := fun a ↦ h.isL2Bounded_truncatedTerm (k + m) a
  have hTs' : ∀ a x y, basisInner b (T' a x) y = basisInner b x (T' a y) := fun a ↦
    basisInner_cutoff _ (h.symm a)
  -- the evolution with the truncated terms
  obtain ⟨U', hU', -⟩ := ManyBody.existsUnique_isGeneratedBy
    (H := ∑ i, D i + ∑ a, T' a) (ω := fun k ↦ ∑ i, ω i k) (A := ∑ a, T' a)
    (fun k ↦ by simp only [LinearMap.add_apply, LinearMap.sum_apply, h.diag, Finset.sum_smul,
      Complex.ofReal_sum]) (IsL2Bounded.sum _ fun a _ ↦ hTb' a)
    fun x y ↦ by simp only [LinearMap.sum_apply, map_sum, hTs']
  set R : Finset τ := {a | ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ} with hR
  have hRmem : ∀ {a}, a ∈ R ↔ ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ := by simp [hR]
  -- the two errors
  have h1 := hU.norm_inner_sub_inner_truncatedTerm_le (R := R) (n := n) (J := Real.exp μ * g) h hU'
    hχ0 (fun i _ ↦ hχ' i) (fun a _ ↦ hn a) hw.nonneg (by positivity)
    (fun a ↦ sum_mul_distWeight_le hμ.le (rel := fun a ↦ {a' | rel a a'})
      (fun a a' ha ↦ hrel a a' (by simpa using ha)) h.nonneg hg a)
    (S₀ := S₀) (fun a ha ↦ hw.one_le a ha) (fun a ha ↦ hO a ha) (x := x)
    (fun i ⟨a, ha, hi⟩ ↦ hx i ⟨a, hi, hRmem.1 ha⟩) t
  have h2 := (hs.truncatedTerm f s (k + m)).norm_inner_formula_pow_sub_le_volume h.nonneg hTb' hTs'
    (fun a a' haa ↦ h.commute_truncatedTerm' (k + m) haa) h.notMem_energy grpD grp h.diag hW hU'
    hg hχ0 hχ hrel hq hg0 hc₀ hc0
    (fun a ↦ (le_of_eq (by rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp)).trans (hL a))
    (O := O) (fun a ha ↦ mem_centralizer_influenceSet
      (h.commute_extendL2_truncatedTerm (k + m) (hO a ha).commute (hO a ha).height_eq)
      (hO a ha).charge_eq) hμ hball hγ hl hp hS t hN hm₀ hσ₀ hσ0 ℓ hx'
  rw [← hρ] at h2
  replace h2 := h2.trans_eq (b := _) (c := 2 * c₀ * S₀.card * (A * (|t| ^ (p + 1) / N ^ p) +
    (1 + γ) * |t| * (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) * (‖O‖ * ‖x‖ ^ 2))
    (by rw [hA]; ring)
  -- the terms outside the light cone
  have hC : S₀.Nonempty → 0 ≤ C := fun ⟨a, ha⟩ ↦ by simpa using hball a ha 0 ∅ (by simp)
  have hV : 0 ≤ S₀.card * coneVolume C (μ / 2) d 0 := by
    rcases S₀.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · have := hC h0
      have : 0 < 1 - Real.exp (-(μ / 2)) := by simpa using hμ
      unfold coneVolume; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hA0 : 0 ≤ S₀.card * A := by
    rcases S₀.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · have := hC h0
      have : 0 < 1 - Real.exp (-μ) := by simpa using hμ
      rw [hA]; unfold coneVolume; positivity
  have h3 : 2 * (Real.exp μ * g) * |t| ≤ ρ := by
    rw [hρ]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg t) ?_) (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  have hfar : ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * (Real.exp μ * g) * |t|) *
      distWeight Γ μ S₀ a) ≤
        c₀ * (S₀.card * (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) := by
    calc _ ≤ ∑ a with a ∉ R, c₀ * min 1 (Real.exp ρ * distWeight Γ μ S₀ a) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul (hc₀ a) (min_le_min_left _
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3) (hw.nonneg a)))
            (le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hw.nonneg a))) hc0
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (sum_min_distWeight_far_le hμ hball ρ ℓ
            fun a ha a₀ ha₀ h4 ↦ ?_) hc0
          exact (Finset.mem_filter.1 ha).2 (hRmem.2 ⟨a₀, ha₀, h4⟩)
  have hnear := sum_near_le hball hc0 hc₀ (R := R) fun a ha ↦ hRmem.1 ha
  have hnear0 : 0 ≤ ∑ a ∈ R, c a := Finset.sum_nonneg fun a _ ↦ h.nonneg a
  set Q := c₀ * (S₀.card * (C * (1 + ℓ) ^ d)) with hQ
  have hQ0 : 0 ≤ Q := hnear0.trans hnear
  -- the three conditions
  have e1 : (χ * |t|) ^ m / (m + 1)! ≤ Real.exp (-m) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))).trans
      (pow_div_factorial_le_exp_neg (by positivity) hm)
  have e2 : 16 * √n * Q * |t| * Real.exp (-m) ≤ ε :=
    mul_exp_neg_le (by positivity) hε ((le_of_eq (by rw [hQ]; ring_nf)).trans hm')
  have e3 : 8 * (3 + γ) * c₀ * (S₀.card * coneVolume C (μ / 2) d 0) * |t| *
      Real.exp (-(μ * ℓ / 2 - ρ)) ≤ ε := by
    refine mul_exp_neg_le (by positivity) hε ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ] at hℓ
    refine (le_of_eq (by ring_nf)).trans (le_sub_iff_add_le'.2 ((?_ : _ ≤ _)))
      (b := Real.log (8 * (3 + γ) * c₀ * S₀.card * |t| * coneVolume C (μ / 2) d 0 / ε))
    linarith
  have e4 : 2 * c₀ * (S₀.card * A) * (|t| ^ (p + 1) / N ^ p) ≤ ε / 2 :=
    steps_bound_le hp (by positivity) (by positivity) hε hN
      ((le_of_eq (by ring_nf)).trans hNε)
  rw [neg_sub] at e3
  have hx0 : 0 ≤ ‖O‖ * ‖x‖ ^ 2 := by positivity
  calc _ ≤ ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ +
        ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
          ⟪U' t x, O (U' t x)⟫_ℂ‖ := by
        rw [norm_sub_rev (⟪(UnitaryFlow.formula W l (t / N) ^ N) x, _⟫_ℂ)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ ≤ (4 * (√n * Q * (|t| * Real.exp (-m)) + |t| * (c₀ * (S₀.card *
          (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0)))) +
        2 * c₀ * S₀.card * (A * (|t| ^ (p + 1) / N ^ p) + (1 + γ) * |t| *
          (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0))) * (‖O‖ * ‖x‖ ^ 2) := by
        refine (add_le_add ?_ le_rfl).trans_eq (add_mul _ _ _).symm
        rw [mul_assoc _ ‖O‖]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_
          (mul_le_mul_of_nonneg_left hfar (abs_nonneg t))) (by norm_num)) hx0
        rw [mul_div_assoc]
        gcongr
    _ = (4 * (√n * Q * |t| * Real.exp (-m)) + 2 * c₀ * (S₀.card * A) * (|t| ^ (p + 1) / N ^ p) +
        2 * (3 + γ) * c₀ * (S₀.card * coneVolume C (μ / 2) d 0) * |t| *
          Real.exp (ρ - μ * ℓ / 2)) * (‖O‖ * ‖x‖ ^ 2) := by ring
    _ ≤ ε * (‖O‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hx0
    _ = _ := by ring

end Total

/-! ### States known by their moments -/

/-- **A state with moments is close to a state with a cutoff**: if the moments of order `j` of the
heights `f_i`, `i ∈ B`, are at most `M^j ‖x‖`, there is a state `y` with `‖y‖ ≤ ‖x‖` that has these
heights at most `k`, with `‖x - y‖ ≤ √|B| (M / (k + 1))^j ‖x‖`. -/
theorem exists_mem_cutoffSpace_of_moments (f : ι → κ → ℕ) (B : Finset ι) {j : ℕ} {M : ℝ}
    (hM : 0 ≤ M) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i ∈ B, MulNormLE (fun q ↦ (f i q : ℝ) ^ j) (M ^ j * ‖x‖) x) (k : ℕ) :
    ∃ y : ℓ²(κ, ℂ), (∀ i ∈ B, y ∈ cutoffSpace fun q ↦ f i q ≤ k) ∧ ‖y‖ ≤ ‖x‖ ∧
      ‖x - y‖ ≤ √(B.card) * (M / (k + 1)) ^ j * ‖x‖ := by
  classical
  let P : B → Submodule ℂ ℓ²(κ, ℂ) := fun i ↦ cutoffSpace fun q ↦ f i q ≤ k
  have hmem := Submodule.starProjection_apply_mem (⨅ i, P i) x
  refine ⟨(⨅ i, P i).starProjection x, fun i hi ↦ (Submodule.mem_iInf _).1 hmem ⟨i, hi⟩,
    Submodule.norm_starProjection_apply_le _ x, ?_⟩
  have h1 := norm_sub_starProjection_iInf_sq_le (K := P)
    (fun i j z ↦ starProjection_cutoffSpace_comm _ _ z) x
  have h2 : ∀ i : B, ‖x - (P i).starProjection x‖ ≤ (M / (k + 1)) ^ j * ‖x‖ := fun i ↦ by
    obtain ⟨y, h3, h4⟩ := hx i i.property
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ h4
    have h5 : ‖((k + 1 : ℝ) ^ j : ℂ) • (x - (P i).starProjection x)‖ ≤ ‖y‖ := by
      refine norm_le_norm_of_apply_le fun q ↦ ?_
      have h6 : ((k + 1 : ℝ) ^ j : ℂ) • (x - (P i).starProjection x) q =
          (((k + 1 : ℝ) ^ j : ℂ) • (x - (P i).starProjection x)) q := rfl
      rw [← h6, h3, smul_eq_mul, norm_mul, norm_mul]
      change _ * ‖x q - (P i).starProjection x q‖ ≤ _
      by_cases hq : f i q ≤ k
      · rw [starProjection_cutoffSpace_apply, ite_eq_left hq, sub_self, norm_zero, mul_zero]
        positivity
      · rw [starProjection_cutoffSpace_apply, ite_eq_right hq, sub_zero]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h7 : ((k : ℝ) + 1) ≤ f i q := by exact_mod_cast not_le.1 hq
        rw [Complex.norm_real, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) h7 j
    rwa [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h5
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h1.trans ((Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h2 i) 2).trans
    (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, mul_assoc,
    mul_pow (√_), Real.sq_sqrt (Nat.cast_nonneg _), mul_pow _ ‖x‖]

/-- **The change of the state in the difference of two expectation values**: for operators `P`, `Q`
of norm at most one, replacing the state `x` by `y` with `‖y‖ ≤ ‖x‖` and `‖x - y‖ ≤ η ‖x‖` changes
`⟨Px, O Px⟩ - ⟨Qx, O Qx⟩` by at most `4 η ‖O‖ ‖x‖²`. -/
theorem norm_inner_sub_inner_le_of_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {P Q O : F →L[ℂ] F} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {x y : F} {η B : ℝ}
    (hy : ‖y‖ ≤ ‖x‖) (hxy : ‖x - y‖ ≤ η * ‖x‖)
    (hB : ‖⟪P y, O (P y)⟫_ℂ - ⟪Q y, O (Q y)⟫_ℂ‖ ≤ B * ‖O‖ * ‖y‖ ^ 2) (hB0 : 0 ≤ B) :
    ‖⟪P x, O (P x)⟫_ℂ - ⟪Q x, O (Q x)⟫_ℂ‖ ≤ (B + 4 * η) * ‖O‖ * ‖x‖ ^ 2 := by
  have key : ∀ {P : F →L[ℂ] F}, ‖P‖ ≤ 1 →
      ‖⟪P x, O (P x)⟫_ℂ - ⟪P y, O (P y)⟫_ℂ‖ ≤ 2 * η * ‖O‖ * ‖x‖ ^ 2 := fun {P} hP ↦ by
    have h1 : ∀ z, ‖P z‖ ≤ ‖z‖ := fun z ↦ (P.le_of_opNorm_le hP z).trans_eq (one_mul _)
    have h2 : ‖P x - P y‖ ≤ η * ‖x‖ := by rw [← map_sub]; exact (h1 _).trans hxy
    calc _ ≤ ‖O‖ * (‖P x‖ + ‖P y‖) * ‖P x - P y‖ := norm_inner_apply_sub_le O _ _
      _ ≤ ‖O‖ * (‖x‖ + ‖x‖) * (η * ‖x‖) := by
          gcongr
          exacts [h1 x, (h1 y).trans hy]
      _ = _ := by ring
  have h1 : ⟪P x, O (P x)⟫_ℂ - ⟪Q x, O (Q x)⟫_ℂ = (⟪P x, O (P x)⟫_ℂ - ⟪P y, O (P y)⟫_ℂ) +
      (⟪P y, O (P y)⟫_ℂ - ⟪Q y, O (Q y)⟫_ℂ) - (⟪Q x, O (Q x)⟫_ℂ - ⟪Q y, O (Q y)⟫_ℂ) := by ring
  rw [h1]
  calc _ ≤ 2 * η * ‖O‖ * ‖x‖ ^ 2 + B * ‖O‖ * ‖x‖ ^ 2 + 2 * η * ‖O‖ * ‖x‖ ^ 2 :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (key hP)
          (hB.trans (by gcongr)))) (key hQ))
    _ = _ := by ring

end ManyBody

end
