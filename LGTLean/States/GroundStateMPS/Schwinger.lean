/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.BondDimension
import LGTLean.States.GroundStateMPS.SchwingerBox

/-!
# Gauge-invariant matrix product states for the ground state of the untruncated Schwinger model

The lattice Schwinger model with fermions on an open chain of `L + 1` sites and `L` links,

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`,

acts on the square-summable functions of the occupations `n_v ∈ {0, 1}` and the integer fluxes
`x_l ∈ ℤ`, with no truncation (`LGT.Schwinger.hopData`; `LGT.FluxMatter.repr_hamiltonianU1`
identifies it with the Hamiltonian of the library). Let `g ≠ 0` and `|t_l| ≤ κ`, and let `Ω` be a
normalized ground state with a gap `Δ > 0` among the states that satisfy Gauss' law with static
charges `s`. For every `0 < ε ≤ 1` there is a matrix product state `Ψ`, `‖Ψ‖ = 1`, `‖Ψ - Ω‖ ≤ ε`,
that satisfies Gauss' law exactly (`LGT.GroundStateMPS.exists_isOpenMPS_schwinger`). Its fluxes are
bounded by `|x_l| < 2Λ₀` with the explicit cutoff

`Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|) + 2 √ω / |g|⌉`, `ℓ = log(24 (L + 1) (1 + 4 L κ / Δ) / ε)`,

where `ω = E₀ - Σ_v min(m_v, 0) + 2 L κ`, and its bond dimension is, with `q = 2 (4Λ₀ - 1)`,

`(4Λ₀ - 1) ⌊exp(C(q) (2 + 2κ/Δ) + 64 √((2 + 2κ/Δ) B(q)) log(8 (L + 1) c / ε))⌋`

with the constants `C(q) = O(log³ q)`, `B(q) = 1 + 2 log²(e q²)` and `c = √(2 e^{e/2})` of the area
law.

**The hypotheses** are `g ≠ 0`, `|t_l| ≤ κ` with `κ > 0`, and those on `Ω`: `H Ω = E₀ Ω`, `‖Ω‖ = 1`,
Gauss' law, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the finitely supported `y` orthogonal to `Ω` that
satisfy Gauss' law with the same static charges. States with other static charges may have any
energy. If all `t_l` are nonzero and `0 ≤ Σ_v s_v ≤ L + 1`, such an `Ω` exists with some gap `Δ > 0`
(`LGT.Schwinger.exists_isGappedGroundStateOn_gaussSector`), so that no hypothesis on `Ω` remains
(`LGT.GroundStateMPS.exists_groundState_isOpenMPS_schwinger`). How the gap depends on the length and
the couplings is not known here, and the bond dimension depends on the gap.

**The growth of the bond dimension** for fixed `g`, `κ` and `Δ`, with `x = 24 (L + 1) / ε`:

* at most `exp(C log³ x)` if `ω = O(L)`, which holds if the masses are bounded and some
  configuration with bounded fluxes satisfies Gauss' law
  (`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_le_exp_log_pow`);
* at most `x^{C log log x}` if `E₀` is the least energy for all static charges; then `ω` can be
  replaced by `0` (`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_isLowerBound`,
  `LGT.GroundStateMPS.exists_schwingerBondDim_le`). The double logarithm is the price of a local
  dimension that grows with the cutoff.

On the open chain the occupations and the static charges determine the fluxes, so that finitely many
configurations satisfy Gauss' law (`LGT.Schwinger.finite_gaussSector`), all with
`|x_l| ≤ L + 1 + Σ_v |s_v|`. The cutoff above grows more slowly with the length, as its logarithm if
`ω` is replaced by `0`, and the approximation does not use this finiteness.

**The proof.**

1. The fluxes of `Ω` have exponential tails (`LGT.GroundStateMPS.norm_cut_compl_fluxBox_le`). The
   bound compares `Ω` with states in which the flux of one link is shifted, and which have other
   static charges. This is the origin of `ω`, the difference of `E₀` and of a lower bound of the
   energy for all static charges.
2. Hence the Hamiltonian truncated to the fluxes `|x_l| < 2Λ₀` and to Gauss' law has a unique ground
   state with gap `Δ/2`, close to `Ω` (`LGT.FluxTail.exists_isGapped_boxMatrix`).
3. The truncated Hamiltonian is a chain of `L + 1` sites whose digits are an occupation and the flux
   of the link to the right: the electric energy and the masses are on-site terms, and the hopping
   terms, of norm `|t_l|`, act on two neighbouring sites (`LGT.GroundStateMPS.boxMatrix_hopData`).
   Gauss' law is an equality of two labels on every link
   (`LGT.GroundStateMPS.linkLaw_iff_mem_gaussSector`).
4. The constraint of Gauss' law is replaced by on-site terms, the flux potentials, and by an energy
   `Δ/2` for every violated link. The result is a chain without constraints with the same ground
   state and a gap `Δ/2` (`LGT.FluxPotential.exists_isGapped_of_constraints`).
5. The area law gives a matrix product state near its ground state. The on-site terms, the electric
   energy of order `g² Λ₀²` and the flux potentials, do not enter the bond dimension
   (`LGT.GroundStateMPS.exists_isOpenMPS_of_onsite_add_bond`).
6. The projection to Gauss' law is a matrix product operator with the flux of a link as its message,
   and multiplies the bond dimension by the number `4Λ₀ - 1` of fluxes
   (`LGT.GroundStateMPS.isOpenMPS_constraints`).

The theorem is the library's own statement. Matrix product states for the ground state of the
Schwinger model, with the fluxes eliminated: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765.
Matrix product states represent ground states faithfully: Verstraete and Cirac, cond-mat/0505140.

## Main definitions

* `LGT.GroundStateMPS.energyExcess`, `LGT.GroundStateMPS.fluxCutoff`,
  `LGT.GroundStateMPS.schwingerBondDim` — the energy difference `ω`, the cutoff and the bond
  dimension.

## Main results

* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger` — **gauge-invariant matrix product states for the
  ground state of the untruncated Schwinger model with given static charges**.
* `LGT.GroundStateMPS.exists_groundState_isOpenMPS_schwinger` — the same without hypotheses on the
  ground state, whose existence and gap are proved.
* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_isLowerBound` — the same with a smaller cutoff
  if the ground state energy is the least energy for all static charges.
* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_isGappedGroundState` — the same for a gap on the
  whole space, where Gauss' law is a consequence.
* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_cutoff` — the same for every cutoff that
  satisfies an explicit condition.
* `LGT.GroundStateMPS.exists_schwingerBondDim_le`,
  `LGT.GroundStateMPS.exists_schwingerBondDim_le_exp_log_pow` — the growth of the bond dimension.
* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_le_exp_log_pow` — **a gauge-invariant matrix
  product approximation of quasi-polynomial bond dimension**.
-/

open ManyBody
open scoped lp ComplexConjugate

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail TNLean.MPS.AreaLaw FluxMatter
open Schwinger (gaussSector hopData_perm_mem_gaussSector)

variable {L Λ₀ : ℕ}

/-! ### The energy and the fluxes of the ground state -/

section Main

variable {g : ℝ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ} {κ : ℝ}
  {Ω : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)} {E₀ Δ : ℝ} {s : Fin (L + 1) → ℤ}

/-- The norm of the hopping terms. -/
theorem norm_hoppingPart_hopData_le (hκ : ∀ l, ‖t l‖ ≤ κ) :
    ‖hoppingPart (Schwinger.hopData g m t)‖ ≤ 2 * (L * κ) := by
  refine (norm_hoppingPart_le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  refine (Finset.sum_le_card_nsmul Finset.univ _ κ fun l _ ↦ ?_).trans_eq (by simp)
  change |‖t l‖| ≤ κ
  rw [abs_norm]
  exact hκ l

/-- **A lower bound of the energy of the Schwinger model**, for all static charges:
`Σ_v min(m_v, 0) - 2 L κ`. -/
theorem isLowerBound_hopData (hκ : ∀ l, ‖t l‖ ≤ κ) :
    (Schwinger.hopData g m t).IsLowerBound (∑ v, min (m v) 0 - 2 * (L * κ)) := by
  refine HopData.isLowerBound_of_le_diag _ (fun c ↦ ?_) (norm_hoppingPart_hopData_le hκ)
  change _ ≤ g ^ 2 / 2 * ∑ l, (c.2 l : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0)
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun v _ ↦ ?_)
  split_ifs <;> simp

/-- The difference `ω = E₀ - Σ_v min(m_v, 0) + 2 L κ` of an energy `E₀` and the lower bound
`LGT.GroundStateMPS.isLowerBound_hopData` of the energy for all static charges. -/
def energyExcess (m : Fin (L + 1) → ℝ) (κ E₀ : ℝ) : ℝ :=
  E₀ - ∑ v, min (m v) 0 + 2 * (L * κ)

/-- **The energy difference is at most proportional to the length** if some configuration with
bounded fluxes satisfies Gauss' law: if `|x_l| ≤ R` for this configuration and `|m_v| ≤ M`, then
`ω ≤ (g² R² / 2 + 2 M + 4 κ) (L + 1)`. -/
theorem energyExcess_le (hκ0 : 0 ≤ κ) (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 ≤ Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ) {M R : ℝ}
    (hM : ∀ v, |m v| ≤ M) {c : (Fin (L + 1) → Bool) × (Fin L → ℤ)} (hc : c ∈ gaussSector s)
    (hR : ∀ l, |(c.2 l : ℝ)| ≤ R) :
    energyExcess m κ E₀ ≤ (g ^ 2 * R ^ 2 / 2 + 2 * M + 4 * κ) * (L + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 := hΩ.le_diag_add hΔ hopData_perm_mem_gaussSector (isLowerBound_hopData hκ)
    (norm_hoppingPart_hopData_le hκ) hc
  have h2 : ∑ l, (c.2 l : ℝ) ^ 2 ≤ L * R ^ 2 := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ (R ^ 2) fun l _ ↦ ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hR l) 2
  have h3 : ∑ v, m v * (if c.1 v then 1 else 0) - ∑ v, min (m v) 0 ≤ (L + 1) * (2 * M) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (2 * M) fun v _ ↦ ?_).trans_eq (by simp)
    have h4 := abs_le.1 (hM v)
    rcases min_cases (m v) 0 with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] <;> split_ifs <;> linarith
  have h1' : E₀ ≤ g ^ 2 / 2 * ∑ l, (c.2 l : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0) +
      2 * (L * κ) := h1
  have h6 : g ^ 2 / 2 * ∑ l, (c.2 l : ℝ) ^ 2 ≤ g ^ 2 / 2 * (L * R ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h7 : 0 ≤ g ^ 2 * R ^ 2 / 2 := by positivity
  rw [energyExcess]
  nlinarith

/-- **The weight of the ground state outside the box** of fluxes `|x_l| < 2Λ₀` is at most
`8 L exp(-4 Λ₀ arsinh(|g| Λ₀ / (8 √κ)))`, if the energy is at least `E₀ - ω` for all static charges
and `ω ≤ g² Λ₀² / 4`. -/
theorem norm_cut_compl_fluxBox_le (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ)
    (hnorm : ‖Ω‖ = 1) (heigen : ∀ c, (Schwinger.hopData g m t).act Ω c = E₀ * Ω c) {ω : ℝ}
    (hE : (Schwinger.hopData g m t).IsLowerBound (E₀ - ω)) (hΛ₀ : 0 < Λ₀)
    (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4) :
    ‖cut (Set.range (fluxBox L Λ₀))ᶜ Ω‖ ≤
      √(8 * L) * Real.exp (-(2 * Λ₀ * Real.arsinh (|g| * Λ₀ / (8 * √κ)))) := by
  have h := norm_cut_compl_box_sq_le_of_eigen hg hnorm heigen hE (fun p ↦ p.elim) (n := 0)
    (fun l ↦ by simp) hκ (by simpa using hκ0) hΛ₀ hω
  have hs : √(2 * ((0 : ℕ) : ℝ) + 4 * κ * g ^ 2) = 2 * √κ * |g| := by
    rw [Nat.cast_zero, mul_zero, zero_add, show 4 * κ * g ^ 2 = (2 * √κ * |g|) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hκ0.le, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  have hr : g ^ 2 * Λ₀ / (4 * (2 * √κ * |g|)) = |g| * Λ₀ / (8 * √κ) := by
    have h1 : |g| ≠ 0 := abs_ne_zero.2 hg
    have h2 : √κ ≠ 0 := (Real.sqrt_pos.2 hκ0).ne'
    rw [← sq_abs g]
    field_simp
    ring
  rw [hs, hr, ← range_fluxBox, Fintype.card_fin] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-! ### The theorem for a given cutoff -/

/-- **The bond dimension** for the cutoff `Λ₀` of the fluxes, `q = 2 (4Λ₀ - 1)`:
`(4Λ₀ - 1) ⌊exp(C(q) (2 + 2κ/Δ) + 64 √((2 + 2κ/Δ) B(q)) log(8 (L + 1) c / ε))⌋`. -/
def schwingerBondDim (L Λ₀ : ℕ) (κ Δ ε : ℝ) : ℕ :=
  (4 * Λ₀ - 1) * areaLawBondDim (L + 1) (2 * (4 * Λ₀ - 1)) (2 * κ / Δ + 1) (ε / 4)

/-- **The ground state of the untruncated Schwinger model in a sector of static charges is
approximated by a gauge-invariant matrix product state**, for every cutoff that satisfies an
explicit condition. Let

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`, `|t_l| ≤ κ`,

act on all square-summable functions of the occupations of the `L + 1` sites of an open chain and of
the integer fluxes of its `L` links. Let `Ω` be a normalized ground state, with energy `E₀` and gap
`Δ > 0`, among the functions that satisfy Gauss' law with static charges `s`, and let the energy be
at least `E₀ - ω` for all static charges. Let `0 < ε ≤ 1`, and let `Λ₀` be so large that

`ω ≤ g² Λ₀² / 4` and `8 √(8 L) (1 + 4 L κ / Δ) exp(-2 Λ₀ arsinh(|g| Λ₀ / (8 √κ))) ≤ ε`.

Then there is a function `Ψ` of the occupations and fluxes with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε`, that
vanishes on the configurations that violate Gauss' law and on those with `|x_l| ≥ 2Λ₀` for some
link, and is a matrix product state of `L + 1` sites with local dimension `q = 2 (4Λ₀ - 1)` and bond
dimension `LGT.GroundStateMPS.schwingerBondDim L Λ₀ κ Δ ε`. The masses and the electric energy do
not enter the bond dimension. The library's own statement; for the model see arXiv:1305.3765. -/
theorem exists_isOpenMPS_schwinger_of_cutoff (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ)
    (hΔ : 0 < Δ) (hΩ : (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ)
    {ω : ℝ} (hE : (Schwinger.hopData g m t).IsLowerBound (E₀ - ω)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hΛ₀ : 0 < Λ₀) (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4)
    (hsmall : 8 * √(8 * L) * (1 + 4 * L * κ / Δ) *
      Real.exp (-(2 * Λ₀ * Real.arsinh (|g| * Λ₀ / (8 * √κ)))) ≤ ε) :
    ∃ Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧
      (∀ c ∉ gaussSector s, Ψ c = 0) ∧ (∀ c l, 2 * (Λ₀ : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * Λ₀ - 1)) (schwingerBondDim L Λ₀ κ Δ ε)
        (fun c ↦ Ψ (chainConfig L Λ₀ c)) := by
  set 𝓗 := Schwinger.hopData g m t with h𝓗
  -- the Hamiltonian with an energy for the violation of Gauss' law has a gap on the whole space
  have hΩ' := hΩ.penalize hopData_perm_mem_gaussSector hE (W := ω + Δ) (by linarith)
  have hτ : ‖hoppingPart (𝓗.penalize (gaussSector s) (ω + Δ))‖ ≤ 2 * (L * κ) := by
    rw [HopData.hoppingPart_penalize]
    exact norm_hoppingPart_hopData_le hκ
  have hη := norm_cut_compl_fluxBox_le hg hκ0 hκ hΩ.norm_eq_one hΩ.eigen hE hΛ₀ hω
  have hηε : 8 * (√(8 * L) * Real.exp (-(2 * Λ₀ * Real.arsinh (|g| * Λ₀ / (8 * √κ))))) *
      (1 + 2 * (2 * (L * κ)) / Δ) ≤ ε := le_of_eq_of_le (by ring) hsmall
  have hlaw := linkLaw_iff_mem_gaussSector (L := L) hΛ₀ s
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_isOpenMPS_of_linkTerm (siteBasis Λ₀)
    (e := fluxBox L Λ₀) (isSelfAdjoint_hoppingPart _) hτ hΔ hΩ'.isGappedGroundState hη hε hε1 hηε
    (by omega) (fluxValue_injective Λ₀) (inc := incomingFlux Λ₀ s) (y₀ := 0) (b₀ := zeroFlux hΛ₀)
    (fun i hi ↦ hΩ.eq_zero _ fun h ↦ hi ((hlaw i).2 h))
    (f := fun v n ↦ m v * if n then 1 else 0)
    (h := fun _ y ↦ g ^ 2 / 2 * (fluxValue Λ₀ y : ℝ) ^ 2) (K := fun l ↦ hopMatrix Λ₀ (t l))
    (fun l ↦ isHermitian_hopMatrix Λ₀ (t l)) hκ0 (fun l ↦ (norm_hopMatrix_le Λ₀ (t l)).trans (hκ l))
    (fun l p p' h ↦ hopMatrix_ne_zero s l.castSucc h) fun i i' hi _ ↦ by
      rw [← boxMatrix_hopData, HopData.hoppingPart_penalize, boxMatrix, boxMatrix, Matrix.add_apply,
        Matrix.add_apply]
      refine congrArg (· + _) ?_
      rw [Matrix.diagonal_apply, Matrix.diagonal_apply, 𝓗.penalize_diag_of_mem _ ((hlaw i).1 hi)]
  refine ⟨Ψ, h1, h2, fun c hc ↦ ?_, fun c l hc ↦ h3 c fun h ↦ ?_, ?_⟩
  · by_cases h : c ∈ Set.range (fluxBox L Λ₀)
    · obtain ⟨i, rfl⟩ := h
      exact h4 i fun hi ↦ hc ((hlaw i).1 hi)
    · exact h3 c h
  · rw [range_fluxBox] at h
    exact absurd (h l) (not_lt.2 hc)
  · rw [Fintype.card_fin] at h5
    exact h5

/-! ### An explicit cutoff -/

/-- `arsinh x ≥ min(x, 1) / 2` for `x ≥ 0`. -/
theorem min_one_div_two_le_arsinh {x : ℝ} (hx : 0 ≤ x) : min x 1 / 2 ≤ Real.arsinh x := by
  set y := min x 1 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    have := min_le_right x 1
    linarith
  have h1 : Real.exp y ≤ 1 + 2 * y := by
    refine (Real.exp_bound_div_one_sub_of_interval hy0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 1 - y ≤ Real.exp (-y) := by
    have := Real.add_one_le_exp (-y)
    linarith
  rw [← Real.arsinh_sinh y]
  refine Real.arsinh_le_arsinh.2 ?_
  have h3 : 2 * y ≤ x := by
    rw [hy]
    linarith [min_le_left x 1]
  rw [Real.sinh_eq]
  linarith

/-- The logarithm `log(24 (L + 1) (1 + 4 L κ / Δ) / ε)` of the inverse accuracy. -/
def cutoffLog (L : ℕ) (κ Δ ε : ℝ) : ℝ :=
  Real.log (24 * (L + 1) * (1 + 4 * L * κ / Δ) / ε)

/-- **The cutoff of the fluxes**: `Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|) + 2 √ω / |g|⌉` with
`ℓ = log(24 (L + 1) (1 + 4 L κ / Δ) / ε)`, where `ω` is the difference of the ground state energy of
the sector and of a lower bound of the energy for all static charges. The fluxes kept are
`|x_l| < 2Λ₀`. -/
def fluxCutoff (L : ℕ) (g κ Δ ω ε : ℝ) : ℕ :=
  ⌈cutoffLog L κ Δ ε + √(8 * √κ * cutoffLog L κ Δ ε / |g|) + 2 * √ω / |g|⌉₊

theorem log_le_cutoffLog (L : ℕ) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε) :
    Real.log (24 * (L + 1) / ε) ≤ cutoffLog L κ Δ ε := by
  refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hε.le)
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem three_le_log (L : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    3 ≤ Real.log (24 * (L + 1) / ε) := by
  have h1 : (24 : ℝ) ≤ 24 * (L + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  refine (Real.le_log_iff_exp_le (by positivity)).2 (le_trans ?_ h1)
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h2]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans ?_
  norm_num

theorem fluxCutoff_pos (L : ℕ) (g : ℝ) (hκ0 : 0 < κ) (hΔ : 0 < Δ) (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : 0 < fluxCutoff L g κ Δ ω ε := by
  have h1 := (three_le_log L hε hε1).trans (log_le_cutoffLog L hκ0 hΔ hε)
  refine Nat.ceil_pos.2 (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by linarith)
    (Real.sqrt_nonneg _)) (by positivity))

/-- The cutoff satisfies the condition on the energy difference. -/
theorem le_fluxCutoff_sq (L : ℕ) (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) (ω : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ω ≤ g ^ 2 * (fluxCutoff L g κ Δ ω ε : ℝ) ^ 2 / 4 := by
  have hℓ := (three_le_log L hε hε1).trans (log_le_cutoffLog L hκ0 hΔ hε)
  have hg0 : 0 < |g| := abs_pos.2 hg
  have h1 : 2 * √ω / |g| ≤ fluxCutoff L g κ Δ ω ε :=
    le_trans (le_add_of_nonneg_left (add_nonneg (by linarith) (Real.sqrt_nonneg _)))
      (Nat.le_ceil _)
  rw [div_le_iff₀ hg0] at h1
  have h2 : √ω ≤ |g| * (fluxCutoff L g κ Δ ω ε : ℝ) / 2 := by linarith
  refine (Real.sqrt_le_iff.1 h2).2.trans_eq ?_
  rw [div_pow, mul_pow, sq_abs]
  norm_num

/-- **The cutoff satisfies the smallness condition** of
`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_cutoff`. -/
theorem fluxCutoff_spec (L : ℕ) (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) (ω : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : 8 * √(8 * L) * (1 + 4 * L * κ / Δ) *
      Real.exp (-(2 * (fluxCutoff L g κ Δ ω ε : ℝ) *
        Real.arsinh (|g| * (fluxCutoff L g κ Δ ω ε : ℝ) / (8 * √κ)))) ≤ ε := by
  have hℓ3 := (three_le_log L hε hε1).trans (log_le_cutoffLog L hκ0 hΔ hε)
  have hΛ : cutoffLog L κ Δ ε + √(8 * √κ * cutoffLog L κ Δ ε / |g|) ≤ fluxCutoff L g κ Δ ω ε :=
    le_trans (le_add_of_nonneg_right (by positivity)) (Nat.le_ceil _)
  have hℓ : Real.exp (cutoffLog L κ Δ ε) = 24 * (L + 1) * (1 + 4 * L * κ / Δ) / ε :=
    Real.exp_log (by positivity)
  set Λ : ℝ := ((fluxCutoff L g κ Δ ω ε : ℕ) : ℝ) with hΛdef
  set ℓ := cutoffLog L κ Δ ε with hℓdef
  have hg0 : 0 < |g| := abs_pos.2 hg
  have hκs : 0 < √κ := Real.sqrt_pos.2 hκ0
  have hΛ1 : ℓ ≤ Λ := le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hΛ
  have hΛ0 : 0 < Λ := by linarith
  -- the exponent is at least `ℓ`
  have hexp : ℓ ≤ 2 * Λ * Real.arsinh (|g| * Λ / (8 * √κ)) := by
    have h1 := min_one_div_two_le_arsinh (x := |g| * Λ / (8 * √κ)) (by positivity)
    have h2 : ℓ ≤ Λ * min (|g| * Λ / (8 * √κ)) 1 := by
      rcases le_total (|g| * Λ / (8 * √κ)) 1 with h | h
      · rw [min_eq_left h]
        have h3 : 8 * √κ * ℓ / |g| ≤ Λ ^ 2 := by
          rw [← Real.sqrt_le_left hΛ0.le]
          linarith
        rw [div_le_iff₀ hg0] at h3
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      · rw [min_eq_right h, mul_one]
        exact hΛ1
    nlinarith
  have hs : √(8 * L) ≤ 3 * (L + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  calc _ ≤ 8 * (3 * (L + 1)) * (1 + 4 * L * κ / Δ) * Real.exp (-ℓ) := by
        gcongr
    _ = ε := by
        rw [Real.exp_neg, hℓ]
        have : 0 < 1 + 4 * L * κ / Δ := by positivity
        field_simp
        ring

/-! ### The theorem -/

/-- **The ground state of the untruncated Schwinger model with given static charges is approximated
by a gauge-invariant matrix product state.** Let

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`, `g ≠ 0`, `|t_l| ≤ κ`,

act on all square-summable functions of the occupations of the `L + 1` sites of an open chain and of
the integer fluxes of its `L` links. Let `Ω` be a normalized ground state, with energy `E₀` and gap
`Δ > 0`, among the functions that satisfy Gauss' law `n_v = x_v - x_{v-1} + s_v`: `H Ω = E₀ Ω`,
`‖Ω‖ = 1`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the finitely supported `y ⟂ Ω` that satisfy Gauss' law
(`LGT.FluxTail.HopData.IsGappedGroundStateOn`). For every `0 < ε ≤ 1` there is a function `Ψ` with
`‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε` such that, with

`Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|) + 2 √ω / |g|⌉`, `ℓ = log(24 (L + 1) (1 + 4 L κ / Δ) / ε)`,
`ω = E₀ - Σ_v min(m_v, 0) + 2 L κ`

(`LGT.GroundStateMPS.fluxCutoff`, `LGT.GroundStateMPS.energyExcess`),

* `Ψ` vanishes on the configurations that violate Gauss' law with static charges `s`;
* `Ψ` vanishes on the configurations with `|x_l| ≥ 2Λ₀` for some link;
* `Ψ` is a matrix product state of `L + 1` sites with local dimension `q = 2 (4Λ₀ - 1)` and bond
  dimension `(4Λ₀ - 1) ⌊exp(C(q) (2 + 2κ/Δ) + 64 √((2 + 2κ/Δ) B(q)) log(8 (L + 1) c / ε))⌋`
  (`LGT.GroundStateMPS.schwingerBondDim`), where the digit of the site `v` is the occupation of `v`
  and the flux of the link to its right. The configurations of the chain give all the configurations
  with `|x_l| < 2Λ₀` (`LGT.GroundStateMPS.range_chainConfig`); the flux digit of the last site,
  which has no link to its right, is not used.

No cutoff and no penalty enters the hypotheses, and nothing is assumed of the states with other
static charges. The library's own statement; for the model see arXiv:1305.3765. -/
theorem exists_isOpenMPS_schwinger (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 < Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧
      (∀ c ∉ gaussSector s, Ψ c = 0) ∧
      (∀ c l, 2 * (fluxCutoff L g κ Δ (energyExcess m κ E₀) ε : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * fluxCutoff L g κ Δ (energyExcess m κ E₀) ε - 1))
        (schwingerBondDim L (fluxCutoff L g κ Δ (energyExcess m κ E₀) ε) κ Δ ε)
        (fun c ↦ Ψ (chainConfig L (fluxCutoff L g κ Δ (energyExcess m κ E₀) ε) c)) := by
  have hE : (Schwinger.hopData g m t).IsLowerBound (E₀ - energyExcess m κ E₀) := by
    rw [show E₀ - energyExcess m κ E₀ = ∑ v, min (m v) 0 - 2 * (L * κ) by rw [energyExcess]; ring]
    exact isLowerBound_hopData hκ
  exact exists_isOpenMPS_schwinger_of_cutoff hg hκ0 hκ hΔ hΩ hE hε hε1
    (fluxCutoff_pos L g hκ0 hΔ _ hε hε1) (le_fluxCutoff_sq L hg hκ0 hΔ _ hε hε1)
    (fluxCutoff_spec L hg hκ0 hΔ _ hε hε1)

/-- **The same without hypotheses on the ground state.** Let `g ≠ 0` and `0 < |t_l| ≤ κ`, and let
the static charges satisfy `0 ≤ Σ_v s_v ≤ L + 1`, which is the condition that some configuration
satisfies Gauss' law. The untruncated Hamiltonian has a normalized ground state `Ω` among the
functions that satisfy Gauss' law, with a gap `Δ > 0`, and for every `0 < ε ≤ 1` there is a matrix
product state within `ε` of `Ω` as in `LGT.GroundStateMPS.exists_isOpenMPS_schwinger`. -/
theorem exists_groundState_isOpenMPS_schwinger (hg : g ≠ 0) (hκ0 : 0 < κ)
    (hκ : ∀ l, ‖t l‖ ≤ κ) (ht : ∀ l, t l ≠ 0) (m : Fin (L + 1) → ℝ) (hs : 0 ≤ ∑ v, s v)
    (hs' : ∑ v, s v ≤ L + 1) :
    ∃ (Ω : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)) (E₀ Δ : ℝ), 0 < Δ ∧
      (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ),
        ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ c ∉ gaussSector s, Ψ c = 0) ∧
        (∀ c l, 2 * (fluxCutoff L g κ Δ (energyExcess m κ E₀) ε : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
        IsOpenMPS (L + 1) (2 * (4 * fluxCutoff L g κ Δ (energyExcess m κ E₀) ε - 1))
          (schwingerBondDim L (fluxCutoff L g κ Δ (energyExcess m κ E₀) ε) κ Δ ε)
          (fun c ↦ Ψ (chainConfig L (fluxCutoff L g κ Δ (energyExcess m κ E₀) ε) c)) := by
  obtain ⟨Ω, E₀, Δ, hΔ, hΩ, -⟩ := Schwinger.exists_isGappedGroundStateOn_gaussSector g m ht
    (Schwinger.gaussSector_nonempty_iff.2 ⟨hs, hs'⟩)
  exact ⟨Ω, E₀, Δ, hΔ, hΩ, fun ε hε hε1 ↦ exists_isOpenMPS_schwinger hg hκ0 hκ hΔ hΩ hε hε1⟩

/-- **The ground state of the untruncated Schwinger model.** If the ground state energy `E₀` of the
sector is the least energy for all static charges, the term with `ω` in the cutoff of
`LGT.GroundStateMPS.exists_isOpenMPS_schwinger` is absent, `Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|)⌉`. Other
static charges may have the same energy. -/
theorem exists_isOpenMPS_schwinger_of_isLowerBound (hg : g ≠ 0) (hκ0 : 0 < κ)
    (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 < Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ)
    (hE : (Schwinger.hopData g m t).IsLowerBound E₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧
      (∀ c ∉ gaussSector s, Ψ c = 0) ∧
      (∀ c l, 2 * (fluxCutoff L g κ Δ 0 ε : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * fluxCutoff L g κ Δ 0 ε - 1))
        (schwingerBondDim L (fluxCutoff L g κ Δ 0 ε) κ Δ ε)
        (fun c ↦ Ψ (chainConfig L (fluxCutoff L g κ Δ 0 ε) c)) :=
  exists_isOpenMPS_schwinger_of_cutoff hg hκ0 hκ hΔ hΩ (by rwa [sub_zero]) hε hε1
    (fluxCutoff_pos L g hκ0 hΔ _ hε hε1) (le_fluxCutoff_sq L hg hκ0 hΔ _ hε hε1)
    (fluxCutoff_spec L hg hκ0 hΔ _ hε hε1)

/-- **The same for a gap on the whole space.** Let `Ω` be a normalized ground state with a gap
`Δ > 0` among all square-summable functions, with no condition of gauge invariance. Then `Ω`
satisfies Gauss' law for one choice of static charges `s`, and is approximated by a matrix product
state with these static charges as in
`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_isLowerBound`. -/
theorem exists_isOpenMPS_schwinger_of_isGappedGroundState (hg : g ≠ 0) (hκ0 : 0 < κ)
    (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 < Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundState Ω E₀ Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ (s : Fin (L + 1) → ℤ) (Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)),
      ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ c ∉ gaussSector s, Ω c = 0) ∧ (∀ c ∉ gaussSector s, Ψ c = 0) ∧
      (∀ c l, 2 * (fluxCutoff L g κ Δ 0 ε : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * fluxCutoff L g κ Δ 0 ε - 1))
        (schwingerBondDim L (fluxCutoff L g κ Δ 0 ε) κ Δ ε)
        (fun c ↦ Ψ (chainConfig L (fluxCutoff L g κ Δ 0 ε) c)) := by
  obtain ⟨s, hs⟩ := exists_staticCharge_of_isGappedGroundState (Schwinger.chain L)
    (fun p : Empty ↦ p.elim) g m t hΔ hΩ
  have hs' : ∀ c ∉ gaussSector s, Ω c = 0 := fun c hc ↦
    hs c fun h ↦ hc (staticCharge_eq_iff.1 h)
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_isOpenMPS_schwinger_of_isLowerBound hg hκ0 hκ hΔ (hΩ.on hs')
    (hΩ.isLowerBound hΔ.le) hε hε1
  exact ⟨s, Ψ, h1, h2, hs', h3⟩

/-! ### The growth of the bond dimension -/

/-- The cutoff grows at most with the logarithm of `24 (L + 1) / ε` and with `√ω`. -/
private theorem fluxCutoff_le (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) :
    ∃ C, 1 ≤ C ∧ ∀ (L : ℕ) (ω ε : ℝ), 0 < ε → ε ≤ 1 →
      (fluxCutoff L g κ Δ ω ε : ℝ) ≤ C * Real.log (24 * (L + 1) / ε) + 2 * √ω / |g| := by
  have hg0 : 0 < |g| := abs_pos.2 hg
  set a := √κ / |g| with ha
  have ha0 : 0 ≤ a := by positivity
  set b := 1 + 4 * κ / Δ with hb
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  set C₁ := 2 + Real.log b with hC₁
  have hC₁2 : 2 ≤ C₁ := le_add_of_nonneg_right (Real.log_nonneg hb1)
  refine ⟨C₁ + 8 * a * C₁ + 1, by nlinarith [mul_nonneg ha0 (by linarith : 0 ≤ C₁)],
    fun L ω ε hε hε1 ↦ ?_⟩
  set x := 24 * ((L : ℝ) + 1) / ε with hx
  set ℓ := Real.log x with hℓ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx0 : 0 < x := by positivity
  have hxL : (L : ℝ) + 1 ≤ x := by
    rw [hx, le_div_iff₀ hε]
    nlinarith
  have hℓ3 : 3 ≤ ℓ := three_le_log L hε hε1
  have h1 : cutoffLog L κ Δ ε ≤ C₁ * ℓ := by
    have h2 : 24 * ((L : ℝ) + 1) * (1 + 4 * L * κ / Δ) / ε ≤ x * (b * x) := by
      have h3 : 1 + 4 * L * κ / Δ ≤ b * x := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hxL (by linarith))
        have : 0 ≤ 4 * κ / Δ := by positivity
        rw [hb, show 4 * L * κ / Δ = L * (4 * κ / Δ) by ring]
        nlinarith
      calc _ = x * (1 + 4 * L * κ / Δ) := by rw [hx]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hx0.le
    have h4 : cutoffLog L κ Δ ε ≤ Real.log (x * (b * x)) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_mul hx0.ne' (by positivity), Real.log_mul (by positivity) hx0.ne'] at h4
    have h5 := mul_nonneg (Real.log_nonneg hb1) (by linarith : 0 ≤ ℓ - 1)
    rw [hC₁]
    linarith
  have h1' : 3 ≤ cutoffLog L κ Δ ε := hℓ3.trans (log_le_cutoffLog L hκ0 hΔ hε)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have h2 : √(8 * √κ * cutoffLog L κ Δ ε / |g|) ≤ 8 * a * (C₁ * ℓ) + 1 := by
    rw [show 8 * √κ * cutoffLog L κ Δ ε / |g| = 8 * a * cutoffLog L κ Δ ε by rw [ha]; ring]
    have h3 : 0 ≤ 8 * a * cutoffLog L κ Δ ε := by positivity
    have h4 : 8 * a * cutoffLog L κ Δ ε ≤ 8 * a * (C₁ * ℓ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- **The growth of the bond dimension for the least energy.** For fixed `g ≠ 0`, `κ > 0` and
`Δ > 0` there is a constant `C` such that for every length `L` and every accuracy `0 < ε ≤ 1` the
bond dimension of `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_isLowerBound` is at most
`x^{C log log x}`, `x = 24 (L + 1) / ε`: almost polynomial in the length and the inverse
accuracy. -/
theorem exists_schwingerBondDim_le (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (schwingerBondDim L (fluxCutoff L g κ Δ 0 ε) κ Δ ε : ℝ) ≤ Real.exp
        (C * Real.log (24 * (L + 1) / ε) * Real.log (Real.log (24 * (L + 1) / ε))) := by
  obtain ⟨C₂, hC₂1, hC₂⟩ := fluxCutoff_le hg hκ0 hΔ
  obtain ⟨C, hC0, hC⟩ := exists_areaLawBondDim_le (θ := 2 * κ / Δ + 1) (by positivity)
    (K := 8 * C₂) (by linarith)
  refine ⟨4 * C₂ + C, by linarith, fun L ε hε hε1 ↦ ?_⟩
  have hℓ3 := three_le_log L hε hε1
  have hΛ := hC₂ L 0 ε hε hε1
  rw [Real.sqrt_zero, mul_zero, zero_div, add_zero] at hΛ
  have hΛ0 := fluxCutoff_pos L g hκ0 hΔ 0 hε hε1
  rw [schwingerBondDim]
  set Λ₀ := fluxCutoff L g κ Δ 0 ε
  set ℓ := Real.log (24 * ((L : ℝ) + 1) / ε)
  have hF : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ 4 * C₂ * ℓ := by
    have h2 : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ ((4 * Λ₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have hD := hC (L + 1) (2 * (4 * Λ₀ - 1)) (24 * (L + 1) / ε) (ε / 4) (by omega) (by omega)
    (by positivity) hℓ3 (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith) (by
      push_cast
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hε.le)
    (by linarith)
  have hlam : 1 ≤ Real.log ℓ :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_d9.le.trans (by linarith))
  have hFe : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ Real.exp (4 * C₂ * ℓ * Real.log ℓ) := by
    refine hF.trans ((le_mul_of_one_le_right (by positivity) hlam).trans ?_)
    linarith [Real.add_one_le_exp (4 * C₂ * ℓ * Real.log ℓ)]
  rw [Nat.cast_mul]
  refine (mul_le_mul hFe hD (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  change 4 * C₂ * ℓ * Real.log ℓ + C * ℓ * Real.log ℓ = _
  ring

/-- **The growth of the bond dimension.** For fixed `g ≠ 0`, `κ > 0`, `Δ > 0` and `w` there is a
constant `C` such that for every length `L`, every accuracy `0 < ε ≤ 1` and every energy difference
`ω ≤ w (L + 1)` the bond dimension is at most `exp(C log³ x)`, `x = 24 (L + 1) / ε`. -/
theorem exists_schwingerBondDim_le_exp_log_pow (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {w : ℝ}
    (hw : 0 ≤ w) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (ω ε : ℝ), ω ≤ w * (L + 1) → 0 < ε → ε ≤ 1 →
      (schwingerBondDim L (fluxCutoff L g κ Δ ω ε) κ Δ ε : ℝ) ≤
        Real.exp (C * Real.log (24 * (L + 1) / ε) ^ 3) := by
  have hg0 : 0 < |g| := abs_pos.2 hg
  obtain ⟨C₂, hC₂1, hC₂⟩ := fluxCutoff_le hg hκ0 hΔ
  -- the cutoff is at most `b x`
  set b := C₂ + 2 * (1 + w) / |g| with hb
  have hb1 : 1 ≤ b := hC₂1.trans (le_add_of_nonneg_right (by positivity))
  have hlb : 0 ≤ Real.log (8 * b) := Real.log_nonneg (by linarith)
  obtain ⟨C, hC0, hC⟩ := exists_areaLawBondDim_le_exp_log_pow (θ := 2 * κ / Δ + 1) (by positivity)
    (K := Real.log (8 * b) + 1) (by positivity)
  refine ⟨Real.log (8 * b) + 1 + C, by positivity, fun L ω ε hω hε hε1 ↦ ?_⟩
  have hℓ3 := three_le_log L hε hε1
  have hΛ := hC₂ L ω ε hε hε1
  have hΛ0 := fluxCutoff_pos L g hκ0 hΔ ω hε hε1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [schwingerBondDim]
  set Λ₀ := fluxCutoff L g κ Δ ω ε
  have hxL : (L : ℝ) + 1 ≤ 24 * ((L : ℝ) + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hx0 : 0 < 24 * ((L : ℝ) + 1) / ε := by positivity
  have hlogx := Real.log_le_sub_one_of_pos hx0
  set x := 24 * ((L : ℝ) + 1) / ε with hx
  set ℓ := Real.log x with hℓ
  have hsqrt : √ω ≤ (1 + w) * x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hω.trans ?_⟩
    have h1 : 1 ≤ x := by linarith
    have h2 : w * (L + 1) ≤ w * x := mul_le_mul_of_nonneg_left hxL hw
    nlinarith [mul_nonneg hw (by linarith : 0 ≤ x), mul_nonneg (mul_nonneg hw hw) (sq_nonneg x),
      mul_nonneg hw (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 1))]
  have hΛx : (Λ₀ : ℝ) ≤ b * x := by
    have h1 : 2 * √ω / |g| ≤ 2 * (1 + w) / |g| * x := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hg0.le
    have h2 : C₂ * ℓ ≤ C₂ * x := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hb, add_mul]
    linarith
  have hq : ((2 * (4 * Λ₀ - 1) : ℕ) : ℝ) ≤ 8 * b * x := by
    have h2 : ((2 * (4 * Λ₀ - 1) : ℕ) : ℝ) ≤ ((8 * Λ₀ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (4 * Λ₀ - 1) ≤ 8 * Λ₀)
    rw [Nat.cast_mul 8, Nat.cast_ofNat] at h2
    linarith
  have hq0 : (0 : ℝ) < ((2 * (4 * Λ₀ - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * (4 * Λ₀ - 1))
  have hlq : Real.log ((2 * (4 * Λ₀ - 1) : ℕ) : ℝ) ≤ (Real.log (8 * b) + 1) * ℓ := by
    refine (Real.log_le_log hq0 hq).trans ?_
    rw [Real.log_mul (by positivity) hx0.ne']
    nlinarith [mul_nonneg hlb (by linarith : 0 ≤ ℓ - 1)]
  have hD := hC (L + 1) (2 * (4 * Λ₀ - 1)) x (ε / 4) (by omega) (by omega) (by positivity) hℓ3 hlq
    (by
      push_cast
      rw [hx, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le) (by linarith)
  have hF : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ Real.exp ((Real.log (8 * b) + 1) * ℓ ^ 3) := by
    have h1 : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ ((2 * (4 * Λ₀ - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 4 * Λ₀ - 1 ≤ 2 * (4 * Λ₀ - 1))
    refine h1.trans (((Real.log_le_iff_le_exp hq0).1 hlq).trans (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) (by positivity)
  rw [Nat.cast_mul]
  refine (mul_le_mul hF hD (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- **The ground state of the untruncated Schwinger model has a gauge-invariant matrix product
approximation of quasi-polynomial bond dimension.** For fixed `g ≠ 0`, `κ > 0`, `Δ > 0`, `M` and `R`
there is a constant `C` with the following property. Let `|t_l| ≤ κ` and `|m_v| ≤ M`, let some
configuration with fluxes `|x_l| ≤ R` satisfy Gauss' law with static charges `s`, and let `Ω` be a
normalized ground state with gap `Δ` among the functions that satisfy Gauss' law with static charges
`s`. For every `0 < ε ≤ 1` there is a matrix product state `Ψ`, `‖Ψ‖ = 1`, `‖Ψ - Ω‖ ≤ ε`, that
satisfies Gauss' law, vanishes for `|x_l| ≥ 2Λ₀`, and has bond dimension at most `exp(C log³ x)`,
`x = 24 (L + 1) / ε`. The library's own statement. -/
theorem exists_isOpenMPS_schwinger_le_exp_log_pow (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ)
    (M R : ℝ) : ∃ C, 0 < C ∧ ∀ (L : ℕ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ) (s : Fin (L + 1) → ℤ)
      (Ω : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)) (E₀ ε : ℝ), (∀ v, |m v| ≤ M) →
      (∀ l, ‖t l‖ ≤ κ) → (∃ c ∈ gaussSector s, ∀ l, |(c.2 l : ℝ)| ≤ R) →
      (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ → 0 < ε → ε ≤ 1 →
      ∃ (Λ₀ D : ℕ) (Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)),
        (D : ℝ) ≤ Real.exp (C * Real.log (24 * (L + 1) / ε) ^ 3) ∧ ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧
        (∀ c ∉ gaussSector s, Ψ c = 0) ∧ (∀ c l, 2 * (Λ₀ : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
        IsOpenMPS (L + 1) (2 * (4 * Λ₀ - 1)) D (fun c ↦ Ψ (chainConfig L Λ₀ c)) := by
  obtain ⟨C, hC0, hC⟩ := exists_schwingerBondDim_le_exp_log_pow hg hκ0 hΔ
    (w := g ^ 2 * R ^ 2 / 2 + 2 * |M| + 4 * κ) (by positivity)
  refine ⟨C, hC0, fun L m t s Ω E₀ ε hM hκ ⟨c, hc, hR⟩ hΩ hε hε1 ↦ ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isOpenMPS_schwinger hg hκ0 hκ hΔ hΩ hε hε1
  exact ⟨_, _, Ψ, hC L _ ε (energyExcess_le hκ0.le hκ hΔ.le hΩ
    (fun v ↦ (hM v).trans (le_abs_self M)) hc hR) hε hε1, hΨ⟩

end Main

end GroundStateMPS

end LGT
