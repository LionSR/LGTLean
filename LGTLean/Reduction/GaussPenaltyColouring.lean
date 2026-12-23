/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltyLattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The time of the linear protection as a function of the size of the coefficients

The linear protection `λ Σ_v c_v G_v` conserves the Gauss laws for a time that grows exponentially
with the number `R` of vertices of the regions on which the coefficients `c_v` separate the values
of the Gauss laws. The regions that occur are connected in the graph `Γ` of the interactions, so
coefficients from a colouring suffice (`LGT.exists_separates`): if every ball of radius `R - 1` has
at most `N` vertices, there are integer coefficients with `1 ≤ c_v ≤ m^{N - 1}`, where `m` bounds
the differences of the values of one Gauss law. With `J` the strength of the Hamiltonian at a
vertex and `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, for `λ ≥ κ' (R + 1) λ₁ / ln 2`,
```
‖τ_t(G_v) - G_v‖ ≤ 2 ‖G_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 J |t| e^{-κ' (R + 1)}) .
```
The number of vertices of the lattice does not enter. The largest coefficient `c_max = m^{N - 1}`
fixes the time `(10 J)⁻¹ e^{κ' (R + 1)}` up to which the Gauss laws are protected:

* on any graph of degree at most `g`, `N = (g + 1)^{R - 1}`, and the time is at least
  `(10 J)⁻¹ e^{κ'} N^{κ' / ln (g + 1)}`, `N = 1 + ln c_max / ln m`: it grows as a power of
  the logarithm of the largest coefficient
  (`IsGaussFamily.exists_linear_protection_of_degree_le`);
* on a lattice in `d` dimensions `N` grows like `R^d`, and the time grows as the exponential of
  the power `1 / d` of the logarithm of the largest coefficient
  (`LGT.FiniteGroupFermion.exists_linear_protection_hypercubic` for the hypercubic torus).

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 128–148, where the
coefficients are required to separate the values on the whole lattice, which forces them to grow
exponentially with its size (`LGT.two_pow_card_le_of_compliant`); see
`docs/paper-gaps/hlmjh20_compliant_sequences.tex`.

## Main results

* `LGT.IsGaussFamily.exists_linear_protection` — for a bound `N` on the balls of radius `R - 1`.
* `LGT.IsGaussFamily.exists_linear_protection_of_degree_le` — for `N` colours on a graph of
  bounded degree.
-/

open Finset NormedSpace

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

/-- `2^{-n} ≤ 2 e^{-x}` for `n = ⌊x / ln 2⌋`. -/
theorem half_pow_floor_le {x : ℝ} :
    (1 / 2 : ℝ) ^ ⌊x / Real.log 2⌋₊ ≤ 2 * Real.exp (-x) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : x ≤ (⌊x / Real.log 2⌋₊ + 1) * Real.log 2 :=
    (div_le_iff₀ h2).mp (Nat.lt_floor_add_one _).le
  have h3 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have h4 : 2 * Real.exp (-x) = Real.exp (Real.log 2 + -x) := by
    rw [Real.exp_add, Real.exp_log two_pos]
  rw [h3, h4, ← Real.exp_natCast_mul, Real.exp_le_exp]
  linarith

namespace IsGaussFamily

variable {V : Type*} {A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {G : V → A} (hG : IsGaussFamily 𝔄 G) {m : ℤ} (hm1 : 1 ≤ m)
  (hm : ∀ u, ∀ μ ∈ spectrum ℝ (G u), ∀ ν ∈ spectrum ℝ (G u), |μ - ν| < m)
include hG hm1 hm

/-- **Linear protection with coefficients that do not depend on the number of vertices.** Let every
ball of radius `R - 1` of the graph `Γ` have at most `N` vertices, `R ≥ 1`, and let the values of
every `G_u` lie in an interval of length less than `m`. There are integer coefficients
`1 ≤ c_v ≤ m^{N - 1}` with the following property. For every self-adjoint Hamiltonian
`H = Σ_i h_i` whose terms are localized in sets `T_i` connected in `Γ`, with
`Σ_{i : v ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every vertex, for `ln 2 / 2 ≤ κ' < κ₀`, for all
`λ ≥ κ' (R + 1) λ₁ / ln 2` with `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, at every vertex `v` and for all
times `t`,
`‖τ_t(G_v) - G_v‖ ≤ 2 ‖G_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)})`. -/
theorem exists_linear_protection (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {κ₀ κ' lam J : ℝ},
        star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
        (∀ i, IsConnectedIn Γ (T i)) → 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam → ∀ (v : V) (t : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t (G v) - G v‖ ≤
          2 * ‖G v‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨c, hc, hsep⟩ := exists_separates hG.hasIntegerSpectrum hm1 hm Γ hN
  refine ⟨c, hc, fun {ι _ T h κ₀ κ' lam J} hs hh hT hl hκ' hκ hJ0 hJ hlam v t ↦ ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ0 : 0 ≤ κ' := by linarith
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h3 : 1 ≤ κ' * (R + 1) / Real.log 2 := by
    rw [one_le_div h2]
    nlinarith
  have hn : 0 < ⌊κ' * (R + 1) / Real.log 2⌋₊ := Nat.floor_pos.mpr h3
  have hE : 0 ≤ energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    rw [energyScale]
    positivity
  have h4 := hG.linear_protection_of_terms hs hh hl hκ0 hκ hn hJ0 hJ
    ((mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans h3)) hE).trans hlam)
    ((le_div_iff₀ h2).mp (Nat.floor_le (zero_le_one.trans h3))) (P := IsConnectedIn Γ) hT
    (fun _ _ h1 h2 h ↦ h1.union h2 h) (fun Z hZ hv hZR ↦ hsep Z v hZ hv hZR) t (R := R)
  refine h4.trans ?_
  have h5 := half_pow_floor_le (x := κ' * (R + 1))
  have h6 : 5 * |t| * (1 / 2) ^ ⌊κ' * (R + 1) / Real.log 2⌋₊ * J ≤
      10 * |t| * J * Real.exp (-(κ' * (R + 1))) := by
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 5 * |t| * J)
    linarith
  gcongr

/-- **The protection time as a function of the largest coefficient**, on a graph of degree at most
`g ≥ 1`. For every number `N ≥ 1` of colours there are integer coefficients
`1 ≤ c_v ≤ c_max = m^{N - 1}` such that, for the Hamiltonians of `exists_linear_protection` and
all `λ ≥ κ' (2 + ln N / ln (g + 1)) λ₁ / ln 2`,
`‖τ_t(G_v) - G_v‖ ≤ 2 ‖G_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ'} N^{-κ' / ln (g + 1)})`:
the Gauss laws are protected up to the time `(10 J)⁻¹ e^{κ'} N^{κ' / ln (g + 1)}`, a power of
`N = 1 + ln c_max / ln m`. -/
theorem exists_linear_protection_of_degree_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {g N : ℕ}
    (hg0 : 1 ≤ g) (hg : ∀ x, Γ.degree x ≤ g) (hN : 1 ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {κ₀ κ' lam J : ℝ},
        star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
        (∀ i, IsConnectedIn Γ (T i)) → 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) →
        κ' * (2 + Real.log N / Real.log (g + 1)) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        ∀ (v : V) (t : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t (G v) - G v‖ ≤
          2 * ‖G v‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * (Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (g + 1))))) := by
  have hlg : 0 < Real.log (g + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    linarith)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Nat.log (g + 1) N with hL
  have h1 : (g + 1) ^ L ≤ N := Nat.pow_log_le_self _ (by lia)
  have h2 : N < (g + 1) ^ (L + 1) := Nat.lt_pow_succ_log_self (by lia) _
  have h1' : (L : ℝ) ≤ Real.log N / Real.log (g + 1) := by
    rw [le_div_iff₀ hlg, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have h2' : Real.log N / Real.log (g + 1) ≤ L + 1 := by
    rw [div_le_iff₀ hlg]
    have h3 : Real.log N ≤ Real.log ((g + 1 : ℝ) ^ (L + 1)) :=
      Real.log_le_log hN' (by exact_mod_cast h2.le)
    rw [Real.log_pow] at h3
    push_cast at h3
    exact h3
  obtain ⟨c, hc, h3⟩ := hG.exists_linear_protection hm1 hm Γ (R := L + 1) (N := N) (by lia)
    fun x ↦ (card_graphBall_le Γ g hg x _).trans (by simpa using h1)
  refine ⟨c, hc, fun {ι _ T h κ₀ κ' lam J} hs hh hT hl hκ' hκ hJ0 hJ hlam v t ↦ ?_⟩
  have h4 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ0 : 0 ≤ κ' := by linarith
  have hE : 0 ≤ energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    rw [energyScale]
    positivity
  refine (h3 hs hh hT hl hκ' hκ hJ0 hJ (le_trans ?_ hlam) v t).trans ?_
  · have h5 : ((L + 1 : ℕ) + 1 : ℝ) ≤ 2 + Real.log N / Real.log (g + 1) := by
      push_cast
      linarith
    gcongr
  · have h5 : Real.exp (-(κ' * ((L + 1 : ℕ) + 1))) ≤
        Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (g + 1))) := by
      rw [Real.rpow_def_of_pos hN', ← Real.exp_add, Real.exp_le_exp]
      have h6 := mul_le_mul_of_nonneg_left h2' hκ0
      have h7 : Real.log N * -(κ' / Real.log (g + 1)) =
          -(κ' * (Real.log N / Real.log (g + 1))) := by ring
      rw [h7]
      push_cast
      linarith
    gcongr

end IsGaussFamily

end LGT
