/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ChainComparison
import LGTLean.Examples.IsingBoundary.ParityGap
import LGTLean.Examples.Z2Square.PhaseDiagram

/-!
# The energy cost of reversing the sign of one plaquette

Consider the `ℤ₂` gauge theory `H = a Σ_e (1 - X_e) - b Σ_p W_p`, `a ≥ 0`, `b > 0`, on the
gauge-invariant states of the `L × L` torus, with lowest energy `E₀`. Replace `-b W_p` by `+b W_p`
at one plaquette (`LGT.Z2.frustratedHamiltonian`). The increase of the lowest energy is called
`frustrationCost L a b`. It does not depend on the plaquette, and it equals the energy of the
lowest state of the periodic dual Ising model that is odd under the flip of all spins, measured
from the ground state. So the minimum over the four sectors of the 't Hooft loops is attained in
the sector with periodic boundary conditions.

We prove `frustrationCost L a b ≤ 2b` and, for `0 < b ≤ a`, exponential bounds in the area from
both sides:

`2a (b / (5e a))^{L²} ≤ frustrationCost L a b ≤ 2a (b/a)^{L²}`.

Hence `L⁻² log (2a / frustrationCost L a b)` lies between `log (a/b)` and `log (a/b) + log 5 + 1`,
and its quotient by `log (a/b)` tends to one as `a/b → ∞`, uniformly in `L`. The upper bound comes
from comparison with an open chain of `L²` spins. The gap between the lowest two levels for a
given choice of the signs is a different quantity and is not considered.

## Main definitions

* `LGT.Z2.frustrationCost`: the energy cost.

## Main results

* `LGT.Z2.hasOddGap_iff_frustrated`, `LGT.Z2.exists_lowest_reversed`: the relation to the dual
  model and to physical ground states.
* `LGT.Z2.frustrationCost_area`, `LGT.Z2.tendsto_log_frustrationCost`: the bounds in the area.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Z2

open Ising Ising.Boundary FieldResponse

variable {L : ℕ} [NeZero L] {a b E₀ m : ℝ}

local notation "𝕍" => ZMod L × ZMod L
local notation "ℋ" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let all states of the periodic Ising model that are odd under the flip of all spins have
energy at least `m` above the ground state. Then for arbitrary signs `J` on the bonds the
eigenvalues of `-H_J` on odd functions are at most `v - m`, where `v` is any upper bound of the
eigenvalues of `-H_J`. -/
theorem signed_odd_eigenvalue_le (ha : 0 ≤ a) (hb : 0 < b) (h : HasOddGap L a b m)
    (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) {v : ℝ}
    (hv : ∀ i, (isHermitian_twistedMatrix J a b).eigenvalues i ≤ v)
    {f : 𝕌 → ℂ} (hf : f ≠ 0) (ho : ∀ U, f (flipAll U) = -f U)
    {z : ℂ} (he : (twistedMatrix J a b).map ((↑) : ℝ → ℂ) *ᵥ f = z • f) :
    ∃ t : ℝ, z = t ∧ t ≤ v - m := by
  let M := isHermitian_twistedMatrix J a b
  have ht (g) : form (twistedMatrix J a b) g ≤ v * ∑ U, g U ^ 2 := by
    rw [form, M.sum_mul_mulVec, M.sum_sq, mul_sum]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
  exact parity_eigenvalue_le M (π := flipAll) (ε := -1) (fun g hg ↦
    signed_odd_bound hb h (abs_of_nonneg ha).le le_rfl J ht g
      (by simpa only [neg_one_mul] using hg)) hf (by simpa using ho) he

/-- Let `E₀` be the lowest energy of the gauge theory. The odd states of the periodic dual Ising
model have energy at least `m` above the ground state if and only if, with the sign of the
plaquette `p` reversed, every gauge-invariant eigenvalue of the gauge theory is at least `E₀ + m`.
All four sectors of the 't Hooft loops are included. -/
theorem hasOddGap_iff_frustrated (ha : 0 ≤ a) (hb : 0 < b) (hE : IsLowestEnergy L a b E₀)
    (p : 𝕍) : HasOddGap L a b m ↔
      ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
        frustratedHamiltonian L a b p φ = μ • φ → ∃ x : ℝ, μ = x ∧ E₀ + m ≤ x := by
  constructor
  · intro hm φ hφ hn μ he
    obtain ⟨s, f, hf, ho, hw⟩ := exists_frustrated_odd hφ hn he
    have hg := isGreatest_of_isLowestEnergy ha hb hE
    have hv (i : 𝕌) : sectorEigenvalue a b ![s.2, s.1] i ≤ -E₀ - b * L ^ 2 := by
      obtain ⟨j, hj⟩ := exists_sectorEigenvalue_ge ha hb ![s.2, s.1] i
      refine hj.trans (hg.2 ⟨j, ?_⟩)
      exact congrArg (fun J ↦ (isHermitian_twistedMatrix J a b).eigenvalues j)
        torusSign_one.symm
    obtain ⟨t, ht, hle⟩ := signed_odd_eigenvalue_le ha hb hm
      (torusSign ![s.2, s.1]) hv hf ho hw
    refine ⟨-t - b * L ^ 2, ?_, by linarith⟩
    push_cast at ht ⊢
    linear_combination -ht
  · intro h
    by_contra hn
    obtain ⟨φ, hφ, hφ0, x, hx, he⟩ := exists_frustrated_lt ha hb hE hn p
    obtain ⟨y, hy, hle⟩ := h φ hφ hφ0 _ he
    exact hx.not_ge ((Complex.ofReal_injective hy).symm ▸ hle)

private theorem odd_le (hb : 0 < b) (h : HasOddGap L a b m) : m ≤ 2 * b := by
  obtain ⟨i, hi⟩ := Finite.exists_max (𝕄).eigenvalues
  let v := (𝕄).eigenfunction i
  let S (U : 𝕌) := sgn (U 0)
  have he := (twistedMatrix_top _ a hb hi).2
  have hn := sum_eigenfunction_sq a b i
  have hu : ∑ U, (S U * v U) ^ 2 = 1 := by
    refine Eq.trans (sum_congr rfl fun U _ ↦ ?_) hn
    rcases GroupElement.sgn_eq (U 0) with h | h <;> simp [v, S, h]
  have ho : ∀ U, S (flipAll U) * v (flipAll U) = -(S U * v U) := by
    intro U
    have hs : S (flipAll U) = -S U := signR_ofAdd_mul _
    rw [hs, show v (flipAll U) = v U from he U, neg_mul]
  have hh := h _ ⟨⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hi k⟩ (fun U ↦ S U * v U) ho
  have ht := sum_rule_of_le a hb.le ((𝕄).mulVec_eigenfunction i) hn S
    (fun p ↦ if p = 0 then 4 else 0) (by
      intro p U
      by_cases hp : p = 0
      · subst p
        rw [ite_eq_left rfl]
        rcases GroupElement.sgn_eq (U 0) with h | h <;>
          simp [S, flipSpin, signR_ofAdd_mul, h] <;> norm_num
      · simp [S, flipSpin, Function.update_of_ne (Ne.symm hp), hp])
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at ht
  change _ - form _ (fun U ↦ S U * v U) ≤ _ at ht
  rw [hu] at hh ht
  linarith

/-- The energy cost of reversing the sign of one plaquette, defined as the supremum of the lower
bounds `m` for the energy of the odd states of the periodic dual Ising model above its ground
state. By `exists_lowest_reversed` it is the difference of the lowest gauge-invariant energies
with and without the reversed sign. -/
def frustrationCost (L : ℕ) [NeZero L] (a b : ℝ) : ℝ :=
  sSup {m | HasOddGap L a b m}

private theorem exists_min_reversed (ha : 0 ≤ a) (hb : 0 < b)
    (hE : IsLowestEnergy L a b E₀) (p : 𝕍) :
    ∃ x : ℝ, (∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧
        frustratedHamiltonian L a b p φ = (x : ℂ) • φ) ∧ HasOddGap L a b (x - E₀) := by
  let T (x : ℝ) := ∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧
    frustratedHamiltonian L a b p φ = (x : ℂ) • φ
  have hfin : {x | T x}.Finite := by
    refine ((Module.End.finite_hasEigenvalue (frustratedHamiltonian L a b p)).preimage
      Complex.ofReal_injective.injOn).subset ?_
    rintro x ⟨φ, _, hn, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩
  have hno : ¬ HasOddGap L a b (2 * b + 1) := fun h ↦ by linarith [odd_le hb h]
  obtain ⟨φ, hφ, hφ0, x, _, he⟩ := exists_frustrated_lt ha hb hE hno p
  have hx : T x := ⟨φ, hφ, hφ0, he⟩
  obtain ⟨y, hy, hm⟩ := exists_min_image hfin.toFinset id ⟨x, hfin.mem_toFinset.mpr hx⟩
  refine ⟨y, hfin.mem_toFinset.mp hy, ?_⟩
  by_contra hn
  obtain ⟨w, hw, hw0, z, hz, he⟩ := exists_frustrated_lt ha hb hE hn p
  have hzy : y ≤ z := hm z (hfin.mem_toFinset.mpr ⟨w, hw, hw0, he⟩)
  linarith

private theorem cost_eq (ha : 0 ≤ a) (hb : 0 < b) (hE : IsLowestEnergy L a b E₀) (p : 𝕍)
    {φ : ℋ} (hφ : φ ∈ (system (L := L)).physical) (hn : φ ≠ 0) {x : ℝ}
    (he : frustratedHamiltonian L a b p φ = (x : ℂ) • φ)
    (hx : HasOddGap L a b (x - E₀)) :
    frustrationCost L a b = x - E₀ ∧ IsGreatest {m | HasOddGap L a b m} (x - E₀) := by
  have ht : IsGreatest {m | HasOddGap L a b m} (x - E₀) := by
    refine ⟨hx, fun m hm ↦ ?_⟩
    obtain ⟨y, hy, hle⟩ := (hasOddGap_iff_frustrated ha hb hE p).mp hm φ hφ hn _ he
    linarith only [hle, Complex.ofReal_injective hy]
  exact ⟨ht.csSup_eq, ht⟩

/-- For `a ≥ 0` and `b > 0` the supremum in the definition of `frustrationCost` is a maximum. -/
theorem isGreatest_frustrationCost (L : ℕ) [NeZero L] (ha : 0 ≤ a) (hb : 0 < b) :
    IsGreatest {m | HasOddGap L a b m} (frustrationCost L a b) := by
  obtain ⟨E₀, hE⟩ := exists_isLowestEnergy L ha hb
  obtain ⟨x, ⟨φ, hφ, hn, he⟩, hx⟩ := exists_min_reversed ha hb hE 0
  obtain ⟨hc, ht⟩ := cost_eq ha hb hE 0 hφ hn he hx
  rwa [hc]

/-- For `a ≥ 0` and `b > 0` let `E₀` be the lowest gauge-invariant energy. For every plaquette `p`
the lowest gauge-invariant energy with the reversed sign at `p` is `E₀ + frustrationCost L a b`,
and it is attained. -/
theorem exists_lowest_reversed (L : ℕ) [NeZero L] (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ E₀, IsLowestEnergy L a b E₀ ∧ ∀ p : ZMod L × ZMod L,
      let E := E₀ + frustrationCost L a b
      (∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧
        frustratedHamiltonian L a b p φ = (E : ℂ) • φ) ∧
      ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
        frustratedHamiltonian L a b p φ = μ • φ → ∃ x : ℝ, μ = x ∧ E ≤ x := by
  obtain ⟨E₀, hE⟩ := exists_isLowestEnergy L ha hb
  refine ⟨E₀, hE, fun p ↦ ⟨?_, (hasOddGap_iff_frustrated ha hb hE p).mp
    (isGreatest_frustrationCost L ha hb).1⟩⟩
  obtain ⟨x, ⟨φ, hφ, hn, he⟩, hx⟩ := exists_min_reversed ha hb hE p
  have hc := (cost_eq ha hb hE p hφ hn he hx).1
  refine ⟨φ, hφ, hn, ?_⟩
  rwa [hc, add_sub_cancel]

/-- For `a ≥ 0` and `b > 0`, `2 (b + 4a) (b / (e (b + 4a)))^{L²} ≤ frustrationCost L a b ≤ 2b`. -/
theorem frustrationCost_bounds (L : ℕ) [NeZero L] (ha : 0 ≤ a) (hb : 0 < b) :
    2 * (b + 4 * a) * (b / (Real.exp 1 * (b + 4 * a))) ^ (L ^ 2) ≤ frustrationCost L a b ∧
      frustrationCost L a b ≤ 2 * b := by
  have ht := isGreatest_frustrationCost L ha hb
  exact ⟨ht.2 (hasOddGap_exp L ha hb), odd_le hb ht.1⟩

/-- For `a, b > 0`, `frustrationCost L a b` multiplied by `(Σ_{j < L²} (b/a)^{2j})^{1/2}` is at
most `2b (b/a)^{L² - 1}`. -/
theorem frustrationCost_mul_norm_le (L : ℕ) [NeZero L] (ha : 0 < a) (hb : 0 < b) :
    frustrationCost L a b * √(∑ j ∈ range (L ^ 2), ((b / a) ^ 2) ^ j) ≤
      2 * b * (b / a) ^ (L ^ 2 - 1) :=
  oddGap_mul_norm_le ha hb (isGreatest_frustrationCost L ha.le hb).1

/-- **The cost is exponentially small in the area.** For `0 < b ≤ a`,
`2a (b / (5e a))^{L²} ≤ frustrationCost L a b ≤ 2a (b/a)^{L²}`. -/
theorem frustrationCost_area (L : ℕ) [NeZero L] (hb : 0 < b) (hba : b ≤ a) :
    2 * a * (b / (5 * Real.exp 1 * a)) ^ (L ^ 2) ≤ frustrationCost L a b ∧
      frustrationCost L a b ≤ 2 * a * (b / a) ^ (L ^ 2) := by
  have ha := hb.trans_le hba
  have hc := (frustrationCost_bounds L ha.le hb).1
  have hp := pow_pos (NeZero.pos L) 2
  constructor
  · refine le_trans ?_ hc
    have hq : b / (5 * Real.exp 1 * a) ≤ b / (Real.exp 1 * (b + 4 * a)) := by
      apply div_le_div_of_nonneg_left hb.le (by positivity)
      rw [mul_comm 5, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
      (by positivity)
  · have hs : (1 : ℝ) ≤ √(∑ j ∈ range (L ^ 2), ((b / a) ^ 2) ^ j) := by
      rw [Real.one_le_sqrt]
      have ht := single_le_sum (s := range (L ^ 2))
        (f := fun j ↦ ((b / a) ^ 2) ^ j) (fun _ _ ↦ by positivity) (mem_range.mpr hp)
      simpa using ht
    have hu := frustrationCost_mul_norm_le L ha hb
    refine le_trans (le_mul_of_one_le_right (le_trans (by positivity) hc) hs) (hu.trans_eq ?_)
    rw [show (b / a) ^ (L ^ 2) = (b / a) ^ (L ^ 2 - 1) * (b / a) by
      rw [← pow_succ, Nat.sub_add_cancel hp]]
    field_simp

/-- For `0 < b ≤ a` the number `L⁻² log (2a / frustrationCost L a b)` lies between `log (a/b)` and
`log (a/b) + log 5 + 1`, uniformly in `L` and the couplings. -/
theorem log_frustrationCost (L : ℕ) [NeZero L] (hb : 0 < b) (hba : b ≤ a) :
    Real.log (a / b) ≤ Real.log (2 * a / frustrationCost L a b) / (L : ℝ) ^ 2 ∧
      Real.log (2 * a / frustrationCost L a b) / (L : ℝ) ^ 2 ≤
        Real.log (a / b) + Real.log 5 + 1 := by
  have ha := hb.trans_le hba
  have hp := NeZero.pos L
  obtain ⟨hl, hu⟩ := frustrationCost_area L hb hba
  have hc : 0 < frustrationCost L a b := lt_of_lt_of_le (by positivity) hl
  have h₁ : (a / b) ^ (L ^ 2) ≤ 2 * a / frustrationCost L a b := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hc hu)
    rw [div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow, inv_div]
  have h₂ : 2 * a / frustrationCost L a b ≤ (5 * Real.exp 1 * a / b) ^ (L ^ 2) := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl) ?_
    rw [div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow, inv_div]
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at h₃ h₄
  have he : Real.log (5 * Real.exp 1 * a / b) = Real.log (a / b) + Real.log 5 + 1 := by
    rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  rw [he] at h₄
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  push_cast at h₃ h₄
  exact ⟨by linarith only [h₃], by linarith only [h₄]⟩

open Filter Topology

/-- If `a/b → ∞`, then `log (2a / frustrationCost L a b) / (L² log (a/b)) → 1`, for arbitrary side
lengths `L`, which may vary or stay bounded. -/
theorem tendsto_log_frustrationCost {ι : Type*} {l : Filter ι} (L : ι → ℕ)
    [∀ i, NeZero (L i)] {a b : ι → ℝ} (hb : ∀ᶠ i in l, 0 < b i)
    (ht : Tendsto (fun i ↦ a i / b i) l atTop) :
    Tendsto (fun i ↦ Real.log (2 * a i / frustrationCost (L i) (a i) (b i)) /
      ((L i : ℝ) ^ 2 * Real.log (a i / b i))) l (𝓝 1) := by
  have hh : Tendsto (fun i ↦ Real.log (a i / b i)) l atTop :=
    Real.tendsto_log_atTop.comp ht
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add (hh.const_div_atTop (Real.log 5 + 1))
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hb, ht.eventually_gt_atTop 1] with i hi hi'
    have hba := (one_lt_div hi).mp hi'
    rw [← div_div, one_le_div (Real.log_pos hi')]
    exact (log_frustrationCost (L i) hi hba.le).1
  · filter_upwards [hb, ht.eventually_gt_atTop 1] with i hi hi'
    have hba := (one_lt_div hi).mp hi'
    have hp := Real.log_pos hi'
    rw [← div_div, div_le_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [(log_frustrationCost (L i) hi hba.le).2]

end LGT.Z2
