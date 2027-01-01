/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteResolution
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Analysis.FixedPoint.CompactConvexFixedPoint

/-!
# The gap of independent sites with values in a finite group and a small diagonal term

On the functions on `G^E`, for a finite group `G` and a finite set `E` of sites, consider the
Hamiltonian `H = Σ_e T_e - V`, where `T_e` is a bi-invariant Hermitian operator at the site `e` that
vanishes on the constants and is at least `γ > 0` on the functions of mean zero
(`ManyBody.IsGappedKernel`), and `V` is a function of the configuration. At `V = 0` the sites are
independent and the ground state is the constant function. This file proves that the ground state
stays unique and the gap stays open when `V` is small in the norm of its dependence on one site,
`‖V‖_a ≤ B` for every `a` (`ManyBody.SiteResolution.siteNorm`). The bound does not involve the
number of sites.

The Hamiltonian may be restricted to the functions invariant under a set `K` of two-sided
translations, such as gauge transformations. Let `Λ > 0` be a lower bound for the energies of
`Σ_e T_e` on the components of the invariant functions, except for the constants, and let
`2 Σ_{h ≠ 1} |c(h)| ≤ ρ γ`, with `c` the kernel of `T`. For `0 ≤ t` with `ρ t ≤ 1` and
`B (2 + t) ≤ Λ t (1 - ρ t)` the gap of `H` on the invariant functions is at least `Λ (1 - ρ t)`
(`ManyBody.hasGroundStateGap_productHamiltonian`). In particular it is at least `Λ - 4 ρ B` if
`2 (1 + 4 ρ) B ≤ Λ` (`ManyBody.exists_gap_parameter`).

For `G = {±1}` and `T = κ (1 - X)`, with `X` the flip, `ρ = 1` and the norm is the sum of the moduli
of the Fourier coefficients: these are spins in a transverse field.

## The proof

The proof is that of Kirkwood and Thomas, *Expansions and phase transitions for the ground state
of quantum Ising lattice systems*, Comm. Math. Phys. 88 (1983) 569, in the form of Datta and
Kennedy, *Expansions for one quasiparticle states in spin 1/2 systems*, J. Stat. Phys. 108 (2002)
373, arXiv:cond-mat/0104199, both for spins `1/2`. In place of the Fourier coefficients on `{±1}^E`
it uses the Fourier algebra norm, `ManyBody.fourierNorm`, and the components `F_J` of a function by
the energies `J(e)` at the sites. Write the ground state as `e^φ` and let `δ_{e,h} φ` be the change
of `φ` under the translation by `h` at the site `e`. Since `Σ_h c(h) = 0`, the function `e^φ` is an
eigenfunction exactly when, for `J ≠ 0` and with `λ(J)` the sum of the energies `J(e)`,
`λ(J) φ_J = (V - Σ_{e,h} c(h) (e^{δ_{e,h} φ} - 1 - δ_{e,h} φ))_J`.
The right side maps the set `Σ_{J(a) ≠ 0} λ(J) ‖φ_J‖ ≤ N` into itself for `e^{2N/Λ} = 1 + t`: the
factor `λ(J)` on the left pays for the sum over the sites, by
`Σ_{e,h} |c(h)| ‖δ_{e,h} φ_J‖ ≤ ρ λ(J) ‖φ_J‖`. Brouwer's theorem gives a solution; its uniqueness is
not needed. If now `H f = μ f`, the function `k = f e^{-φ}` satisfies
`(μ - E₀) k = Σ_{e,h} c(h) e^{δ_{e,h} φ} δ_{e,h} k`, and `‖e^{δ_{e,h} φ} - 1‖ ≤ t` makes the
difference from `Σ_{e,h} c(h) δ_{e,h} k`, whose components are `λ(J) k_J`, a relatively bounded
perturbation with relative bound `ρ t`. The coefficients `c(h)` may have any sign or phase.

The general theorem on relatively bounded perturbations of gapped classical systems is that of
D. A. Yarotsky, *Ground states in relatively bounded quantum perturbations of classical lattice
systems*, arXiv:math-ph/0412040. The theorem here is not a formalization of it: the unperturbed
system is the one of independent sites and the perturbation is diagonal in the basis of the
configurations, which allows the short proof above and explicit constants.

The file mentions no gauge theory and belongs in QICLean, with
`LGTLean/Net/GroupFourierNorm.lean` and `LGTLean/Net/SiteResolution.lean`; it is stated
here while its interface is unsettled.

## Main definitions

* `ManyBody.HasGroundStateGap` — a unique ground state in a subspace, with a lower bound on the
  gap.
* `ManyBody.productHamiltonian` — `Σ_e T_e - V` on the functions on `G^E`.
* `ManyBody.invariantFunctions` — the functions invariant under a set of two-sided translations.

## Main results

* `ManyBody.SiteResolution.exists_log_ground` — the logarithm of the ground state, with its bound.
* `ManyBody.hasGroundStateGap_productHamiltonian` — the unique ground state and the gap,
  uniformly in the number of sites.
-/

open Finset

noncomputable section

namespace ManyBody

/-- **A unique ground state in an invariant subspace, with a gap at least `δ`**: the operator `H`
has a nonzero eigenvector `Ω` in the subspace `W`, with a real eigenvalue `E₀`, and every nonzero
eigenvector of `H` in `W` is a multiple of `Ω`, with the eigenvalue `E₀`, or has a real eigenvalue
at least `E₀ + δ`. For `δ > 0` and `H` diagonalizable on `W`, as for a Hermitian Hamiltonian, this
is the statement that the lowest level of `H` on `W` is simple and is separated from the others by
at least `δ`. -/
def HasGroundStateGap {M : Type*} [AddCommGroup M] [Module ℂ M] (H : Module.End ℂ M)
    (W : Submodule ℂ M) (δ : ℝ) : Prop :=
  ∃ E₀ : ℝ, ∃ Ω ∈ W, Ω ≠ 0 ∧ H Ω = (E₀ : ℂ) • Ω ∧
    ∀ ψ ∈ W, ψ ≠ 0 → ∀ μ : ℂ, H ψ = μ • ψ →
      ((∃ c : ℂ, ψ = c • Ω) ∧ μ = E₀) ∨ ∃ r : ℝ, μ = r ∧ E₀ + δ ≤ r

/-- A lower bound on the gap may be decreased. -/
theorem HasGroundStateGap.mono {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Module.End ℂ M}
    {W : Submodule ℂ M} {δ δ' : ℝ} (h : HasGroundStateGap H W δ) (hδ : δ' ≤ δ) :
    HasGroundStateGap H W δ' := by
  obtain ⟨E₀, Ω, hΩ, hΩ0, hE, hgap⟩ := h
  exact ⟨E₀, Ω, hΩ, hΩ0, hE, fun ψ hψ hψ0 μ hμ ↦ (hgap ψ hψ hψ0 μ hμ).imp_right
    fun ⟨r, hr, h1⟩ ↦ ⟨r, hr, by linarith⟩⟩

/-- A linear equivalence that intertwines two operators and carries one subspace to the other
transports the ground state and the gap. -/
theorem HasGroundStateGap.of_equiv {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] {H : Module.End ℂ M} {H' : Module.End ℂ M'} {W : Submodule ℂ M}
    {W' : Submodule ℂ M'} {δ : ℝ} (e : M ≃ₗ[ℂ] M') (hH : ∀ ψ, e (H ψ) = H' (e ψ))
    (hW : ∀ ψ, ψ ∈ W ↔ e ψ ∈ W') (h : HasGroundStateGap H' W' δ) : HasGroundStateGap H W δ := by
  obtain ⟨E₀, Ω, hΩ, hΩ0, hE, hgap⟩ := h
  refine ⟨E₀, e.symm Ω, ?_, fun h ↦ hΩ0 (e.symm.map_eq_zero_iff.mp h), ?_,
    fun ψ hψ hψ0 μ hμ ↦ ?_⟩
  · rwa [hW, e.apply_symm_apply]
  · refine e.injective ?_
    rw [hH, e.apply_symm_apply, hE, map_smul, e.apply_symm_apply]
  · have h1 := congrArg e hμ
    rw [hH, map_smul] at h1
    refine (hgap _ ((hW ψ).mp hψ) (fun h ↦ hψ0 (e.map_eq_zero_iff.mp h)) μ h1).imp_left ?_
    rintro ⟨⟨c, hc⟩, hμ'⟩
    exact ⟨⟨c, e.injective (by rw [hc, map_smul, e.apply_symm_apply])⟩, hμ'⟩

/-! ### The exponential -/

section Exponential

variable {Γ : Type*}

/-- The exponential series of a function. -/
theorem hasSum_function_exp [Finite Γ] (F : Γ → ℂ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • F ^ k) fun g ↦ Complex.exp (F g) := by
  rw [Pi.hasSum]
  intro g
  have h := NormedSpace.expSeries_div_hasSum_exp (F g)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun k ↦ ?_
  simp [div_eq_inv_mul]

theorem hasSum_real_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * x ^ k) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun k ↦ by rw [div_eq_inv_mul]

variable [Group Γ] [Fintype Γ] [DecidableEq Γ]

theorem fourierNorm_pow_le (F : Γ → ℂ) (k : ℕ) : fourierNorm (F ^ k) ≤ fourierNorm F ^ k := by
  induction k with
  | zero => simpa using fourierNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (fourierNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (fourierNorm_nonneg _))

/-- **The exponential minus one**: `‖e^F - 1‖ ≤ e^{‖F‖} - 1`. -/
theorem fourierNorm_exp_sub_one_le (F : Γ → ℂ) :
    fourierNorm (fun g ↦ Complex.exp (F g) - 1) ≤ Real.exp (fourierNorm F) - 1 := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_function_exp F)
  have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_real_exp (fourierNorm F))
  simp only [sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    mul_one] at h1 h2
  refine le_of_tendsto_of_tendsto' ((continuous_fourierNorm.tendsto _).comp h1.tendsto_sum_nat)
    h2.tendsto_sum_nat fun n ↦ (fourierNorm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [fourierNorm_smul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (fourierNorm_pow_le F _) (by positivity)

end Exponential

variable {G : Type*} [Group G] [Fintype G] {E : Type*} [Fintype E] [DecidableEq E]

/-! ### The Hamiltonian -/

/-- **The Hamiltonian** `Σ_e T_e - V` on the functions on `G^E`, with `T_e` the operator of the
kernel `c` at the site `e`. -/
def productHamiltonian (c : G → ℂ) (V : (E → G) → ℂ) : Module.End ℂ ((E → G) → ℂ) where
  toFun F x := ∑ e, siteHop c e F x - V x * F x
  map_add' F F' := by
    funext x
    simp only [siteHop, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' z F := by
    funext x
    simp only [siteHop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl fun e _ ↦ sum_congr rfl fun h _ ↦ by ring
    · ring

theorem productHamiltonian_apply (c : G → ℂ) (V F : (E → G) → ℂ) (x : E → G) :
    productHamiltonian c V F x = ∑ e, siteHop c e F x - V x * F x :=
  rfl

omit [Fintype G] [Fintype E] [DecidableEq E] in
variable (G E) in
/-- **The functions invariant under a set `K` of two-sided translations** `x ↦ a x b`. -/
def invariantFunctions (K : Set ((E → G) × (E → G))) : Submodule ℂ ((E → G) → ℂ) where
  carrier := {F | ∀ p ∈ K, ∀ x, F (p.1 * x * p.2) = F x}
  add_mem' hF hF' p hp x := by rw [Pi.add_apply, hF p hp, hF' p hp, Pi.add_apply]
  zero_mem' _ _ _ := rfl
  smul_mem' z F hF p hp x := by rw [Pi.smul_apply, hF p hp, Pi.smul_apply]

omit [Fintype G] [Fintype E] in
/-- The change of `F` under the translation by `h` at the site `e`. -/
def siteSub (e : E) (h : G) (F : (E → G) → ℂ) (x : E → G) : ℂ :=
  F (Pi.mulSingle e h⁻¹ * x) - F x

omit [Fintype E] in
/-- As `Σ_h c(h) = 0`, the operator at the site `e` is a combination of the changes. -/
theorem siteHop_eq_sum_siteSub {c : G → ℂ} (hc : ∑ h, c h = 0) (e : E) (F : (E → G) → ℂ) :
    siteHop c e F = ∑ h, c h • siteSub e h F := by
  funext x
  simp only [siteHop, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, siteSub, mul_sub,
    sum_sub_distrib, ← sum_mul, hc, zero_mul, sub_zero]

/-- The nonlinear part `e^{δ φ} - 1 - δ φ`, with `δ` the change under a translation, of the
equation for the logarithm `φ` of the ground state. -/
def expRemainder (e : E) (h : G) (φ : (E → G) → ℂ) (x : E → G) : ℂ :=
  Complex.exp (siteSub e h φ x) - 1 - siteSub e h φ x

omit [Fintype E] in
/-- A sum over the translations at a site of a function of the changes, with the weights a class
function, is invariant under the two-sided translations that leave `F` invariant. -/
theorem sum_siteSub_invariant {c : G → ℂ} (hc : ∀ g k, c (k * g * k⁻¹) = c g) (u : ℂ → ℂ) (e : E)
    {F : (E → G) → ℂ} {a b : E → G} (hF : ∀ x, F (a * x * b) = F x) (x : E → G) :
    ∑ h, c h * u (siteSub e h F (a * x * b)) = ∑ h, c h * u (siteSub e h F x) := by
  refine Fintype.sum_equiv (MulAut.conj (a e)⁻¹).toEquiv _ _ fun h ↦ ?_
  have h1 : (Pi.mulSingle e h⁻¹ : E → G) * (a * x * b) =
      a * (Pi.mulSingle e ((a e)⁻¹ * h * (a e)⁻¹⁻¹)⁻¹ * x) * b := by
    funext e'
    by_cases he : e' = e
    · subst he
      simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
      group
    · simp [Pi.mulSingle_eq_of_ne he]
  rw [siteSub, siteSub, h1, hF, hF]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
  rw [hc]

namespace SiteResolution

variable [DecidableEq G] {L : Type*} [Fintype L] {c : G → ℂ} {γ : ℝ} (R : SiteResolution L c γ)

theorem comp_siteSub (J : E → L) (e : E) (h : G) (F : (E → G) → ℂ) :
    R.comp J (siteSub e h F) = siteSub e h (R.comp J F) := by
  have h1 : siteSub e h F = (fun x ↦ F (Pi.mulSingle e h⁻¹ * x)) - F := rfl
  rw [h1, map_sub, comp_mul_left]
  rfl

theorem comp_siteSub_eq_zero {J : E → L} {e : E} (hJ : J e = R.zero) (h : G)
    (F : (E → G) → ℂ) : R.comp J (siteSub e h F) = 0 := by
  rw [comp_siteSub]
  funext x
  rw [siteSub, R.comp_mulSingle_mul hJ, sub_self, Pi.zero_apply]

theorem fourierNorm_comp_siteSub_le (J : E → L) (e : E) (h : G) (F : (E → G) → ℂ) :
    fourierNorm (R.comp J (siteSub e h F)) ≤ 2 * fourierNorm (R.comp J F) := by
  rw [comp_siteSub]
  have h1 := fourierNorm_sub_le (fun x ↦ R.comp J F (Pi.mulSingle e h⁻¹ * x)) (R.comp J F)
  rw [fourierNorm_mul_left (R.comp J F), ← two_mul] at h1
  exact h1

theorem fourierNorm_siteSub_le [DecidableEq L] (e : E) (h : G) (F : (E → G) → ℂ) :
    fourierNorm (siteSub e h F) ≤ 2 * R.siteNorm e F := by
  rw [R.fourierNorm_eq_sum_comp, siteNorm, sum_filter, mul_sum]
  refine sum_le_sum fun J _ ↦ ?_
  split_ifs with hJ
  · exact R.fourierNorm_comp_siteSub_le J e h F
  · rw [R.comp_siteSub_eq_zero (not_not.mp hJ), fourierNorm_zero, mul_zero]

/-- The energy `λ(J) = Σ_e λ(J(e))` of a component. -/
def weight (J : E → L) : ℝ :=
  ∑ e, R.energy (J e)

omit [DecidableEq E] in
theorem energy_nonneg (hγ : 0 < γ) (l : L) : 0 ≤ R.energy l := by
  by_cases h : l = R.zero
  · rw [h, R.energy_zero]
  · exact hγ.le.trans (R.le_energy l h)

omit [DecidableEq E] in
theorem weight_nonneg (hγ : 0 < γ) (J : E → L) : 0 ≤ R.weight J :=
  sum_nonneg fun _ _ ↦ R.energy_nonneg hγ _

omit [DecidableEq E] in
theorem weight_pos (hγ : 0 < γ) {J : E → L} (hJ : J ≠ fun _ ↦ R.zero) : 0 < R.weight J := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hJ
  exact sum_pos' (fun _ _ ↦ R.energy_nonneg hγ _)
    ⟨e, mem_univ e, hγ.trans_le (R.le_energy _ he)⟩

theorem comp_sum_siteHop (J : E → L) (F : (E → G) → ℂ) :
    R.comp J (∑ e, siteHop c e F) = (R.weight J : ℂ) • R.comp J F := by
  simp_rw [map_sum, comp_siteHop, siteHop_comp]
  rw [← sum_smul, weight, Complex.ofReal_sum]

/-- **The sum over the sites and the translations is paid by the energy**:
`Σ_{e,h} |c(h)| ‖δ_{e,h} F_J‖ ≤ ρ λ(J) ‖F_J‖`. -/
theorem sum_norm_mul_comp_siteSub_le {ρ : ℝ} (hγ : 0 < γ) (hρ0 : 0 ≤ ρ)
    (hρ : 2 * ∑ h ∈ univ.erase 1, ‖c h‖ ≤ ρ * γ) (J : E → L) (F : (E → G) → ℂ) :
    ∑ e, ∑ h, ‖c h‖ * fourierNorm (R.comp J (siteSub e h F)) ≤
      ρ * (R.weight J * fourierNorm (R.comp J F)) := by
  rw [weight, sum_mul, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  have hn := fourierNorm_nonneg (R.comp J F)
  by_cases hJ : J e = R.zero
  · simp only [R.comp_siteSub_eq_zero hJ, fourierNorm_zero, mul_zero, sum_const_zero]
    exact mul_nonneg hρ0 (mul_nonneg (R.energy_nonneg hγ _) hn)
  · have h1 : siteSub e 1 F = 0 := by
      funext x
      simp [siteSub]
    rw [← add_sum_erase univ _ (mem_univ (1 : G)), h1, map_zero, fourierNorm_zero, mul_zero,
      zero_add]
    calc _ ≤ ∑ h ∈ univ.erase (1 : G), ‖c h‖ * (2 * fourierNorm (R.comp J F)) :=
          sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
            (R.fourierNorm_comp_siteSub_le J e h F) (norm_nonneg _)
      _ = 2 * (∑ h ∈ univ.erase (1 : G), ‖c h‖) * fourierNorm (R.comp J F) := by
          rw [← sum_mul]; ring
      _ ≤ ρ * γ * fourierNorm (R.comp J F) := mul_le_mul_of_nonneg_right hρ hn
      _ ≤ ρ * R.energy (J e) * fourierNorm (R.comp J F) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (R.le_energy _ hJ) hρ0) hn
      _ = _ := by ring

variable [DecidableEq L]

theorem siteNorm_pow_succ_le (hγ : 0 < γ) (hc : ∑ h, c h = 0) (a : E) (F : (E → G) → ℂ) (k : ℕ) :
    R.siteNorm a (F ^ (k + 1)) ≤ (k + 1) * (R.siteNorm a F * fourierNorm F ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ F (k + 1)]
    refine (R.siteNorm_mul_le hγ hc a _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_right ih (fourierNorm_nonneg F)
    have h2 := mul_le_mul_of_nonneg_right (fourierNorm_pow_le F (k + 1)) (R.siteNorm_nonneg a F)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

/-- **The exponential minus its linear part**, in the norm of the dependence on one site. -/
theorem siteNorm_exp_sub_le (hγ : 0 < γ) (hc : ∑ h, c h = 0) (a : E) (F : (E → G) → ℂ) :
    R.siteNorm a (fun g ↦ Complex.exp (F g) - 1 - F g) ≤
      R.siteNorm a F * (Real.exp (fourierNorm F) - 1) := by
  have h1 := (hasSum_nat_add_iff' 2).mpr (hasSum_function_exp F)
  have h2 := ((hasSum_nat_add_iff' 1).mpr (hasSum_real_exp (fourierNorm F))).mul_left
    (R.siteNorm a F)
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, mul_one] at h1 h2
  have h3 : (fun g ↦ Complex.exp (F g) - 1 - F g) = (fun g ↦ Complex.exp (F g)) - (1 + F) := by
    funext g
    simp [sub_sub]
  rw [h3]
  refine le_of_tendsto_of_tendsto' (((R.continuous_siteNorm a).tendsto _).comp h1.tendsto_sum_nat)
    h2.tendsto_sum_nat fun n ↦ (R.siteNorm_sum_le a _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [siteNorm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (R.siteNorm_pow_succ_le hγ hc a F (k + 1))
    (by positivity)).trans (le_of_eq ?_)
  have h4 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ]
  push_cast
  field_simp

/-! ### The logarithm of the ground state -/

section Log

variable (V : (E → G) → ℂ)

/-- The right side of the equation for the logarithm `φ` of the ground state. -/
def logSource (c : G → ℂ) (V φ : (E → G) → ℂ) : (E → G) → ℂ :=
  V - ∑ e, ∑ h, c h • expRemainder e h φ

/-- The map whose fixed points are the logarithms of a ground state. -/
def logMap (φ : (E → G) → ℂ) : (E → G) → ℂ :=
  ∑ J ∈ univ.erase fun _ ↦ R.zero, ((R.weight J : ℂ)⁻¹) • R.comp J (logSource c V φ)

omit [DecidableEq G] [DecidableEq L] [Fintype L] in
theorem continuous_logSource : Continuous (logSource c V) := by
  have h : ∀ (e : E) (h : G), Continuous (expRemainder (E := E) (G := G) e h) := fun e h ↦ by
    refine continuous_pi fun x ↦ ?_
    unfold expRemainder siteSub
    fun_prop
  unfold logSource
  fun_prop

theorem continuous_logMap : Continuous (R.logMap V) := by
  unfold logMap
  refine continuous_finsetSum _ fun J _ ↦ ?_
  have h1 : Continuous fun φ ↦ R.comp J (logSource c V φ) :=
    (LinearMap.continuous_of_finiteDimensional (R.comp J)).comp (continuous_logSource V)
  exact (continuous_const_smul ((R.weight J : ℂ)⁻¹)).comp h1

theorem comp_logMap (φ : (E → G) → ℂ) (J : E → L) :
    R.comp J (R.logMap V φ) = if J = (fun _ ↦ R.zero) then 0 else
      ((R.weight J : ℂ)⁻¹) • R.comp J (logSource c V φ) := by
  simp only [logMap, map_sum, map_smul]
  split_ifs with hJ
  · subst hJ
    exact sum_eq_zero fun J' hJ' ↦ by
      rw [R.comp_comp_of_ne (ne_of_mem_erase hJ').symm, smul_zero]
  · rw [sum_eq_single J (fun J' _ hJ' ↦ by rw [R.comp_comp_of_ne hJ'.symm, smul_zero])
      fun h ↦ (h (mem_erase.mpr ⟨hJ, mem_univ J⟩)).elim, R.comp_comp_self]

variable {V}

omit [DecidableEq L] in
theorem comp_mem_invariantFunctions {K : Set ((E → G) × (E → G))} {F : (E → G) → ℂ}
    (hF : F ∈ invariantFunctions G E K) (J : E → L) : R.comp J F ∈ invariantFunctions G E K := by
  intro p hp x
  have h1 : (fun x ↦ F (p.1 * x * p.2)) = F := funext (hF p hp)
  have h2 := R.comp_mul_left J (fun x ↦ F (x * p.2)) p.1
  simp only [R.comp_mul_right J F p.2, h1] at h2
  exact (congrFun h2 x).symm

omit [DecidableEq G] in
theorem logSource_mem_invariantFunctions (hc : ∀ g k, c (k * g * k⁻¹) = c g)
    {K : Set ((E → G) × (E → G))} {φ : (E → G) → ℂ} (hV : V ∈ invariantFunctions G E K)
    (hφ : φ ∈ invariantFunctions G E K) : logSource c V φ ∈ invariantFunctions G E K := by
  intro p hp x
  simp only [logSource, expRemainder, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hV p hp]
  refine congrArg (fun z : ℂ ↦ V x - z) ?_
  exact sum_congr rfl fun e _ ↦
    sum_siteSub_invariant hc (fun z ↦ Complex.exp z - 1 - z) e (hφ p hp) x

/-- **The logarithm of the ground state** (Kirkwood and Thomas). Let `V` be invariant under the
translations `K`, let `Λ` be a lower bound for the energies of the components of the invariant
functions other than the constants, let `‖V‖_a ≤ B` for every site `a`, let
`2 Σ_{h ≠ 1} |c(h)| ≤ ρ γ` and `B ≤ (Λ / 2) log(1 + t) (1 - ρ t)`. There is a function `φ`,
invariant under `K`, with `Σ_{e,h} c(h) e^{δ_{e,h} φ} - V` constant and `‖δ_{e,h} φ‖ ≤ log (1 + t)`
for all `e` and `h`. -/
theorem exists_log_ground {K : Set ((E → G) × (E → G))} {Λ B ρ t : ℝ} (hc : IsGappedKernel c γ)
    (hΛ : 0 < Λ) (hK : ∀ J : E → L, J ≠ (fun _ ↦ R.zero) →
      ∀ F ∈ invariantFunctions G E K, R.comp J F ≠ 0 → Λ ≤ R.weight J)
    (hV : V ∈ invariantFunctions G E K) (hB : ∀ a, R.siteNorm a V ≤ B) (hρ0 : 0 ≤ ρ)
    (hρ : 2 * ∑ h ∈ univ.erase 1, ‖c h‖ ≤ ρ * γ) (ht : 0 ≤ t)
    (hBt : B ≤ Λ / 2 * Real.log (1 + t) * (1 - ρ * t)) :
    ∃ φ ∈ invariantFunctions G E K,
      (∃ k : ℂ, ∀ x, ∑ e, ∑ h, c h * Complex.exp (siteSub e h φ x) - V x = k) ∧
      ∀ (e : E) h, fourierNorm (siteSub e h φ) ≤ Real.log (1 + t) := by
  classical
  have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  set N : ℝ := Λ / 2 * Real.log (1 + t) with hN
  have hN0 : 0 ≤ N := by positivity
  let W : ((E → G) → ℂ) → E → ℝ := fun φ a ↦
    ∑ J : E → L with J a ≠ R.zero, R.weight J * fourierNorm (R.comp J φ)
  let S : Set ((E → G) → ℂ) :=
    {φ | φ ∈ invariantFunctions G E K ∧ R.comp (fun _ ↦ R.zero) φ = 0 ∧ ∀ a, W φ a ≤ N}
  have hne : ∀ {J : E → L} {a : E}, J a ≠ R.zero → J ≠ fun _ ↦ R.zero := fun h h' ↦
    h (congrFun h' _)
  -- the bound on the changes of the logarithm
  have hflip : ∀ φ ∈ S, ∀ e h, fourierNorm (siteSub e h φ) ≤ Real.log (1 + t) := by
    intro φ hφ e h
    refine (R.fourierNorm_siteSub_le e h φ).trans ?_
    have h1 : Λ * R.siteNorm e φ ≤ W φ e := by
      rw [siteNorm, mul_sum]
      refine sum_le_sum fun J hJ ↦ ?_
      by_cases h0 : R.comp J φ = 0
      · rw [h0, fourierNorm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hK J (hne (mem_filter.mp hJ).2) φ hφ.1 h0)
          (fourierNorm_nonneg _)
    have h2 := h1.trans (hφ.2.2 e)
    rw [hN] at h2
    have h3 : Λ * (2 * R.siteNorm e φ) ≤ Λ * Real.log (1 + t) := by linarith
    exact le_of_mul_le_mul_left h3 hΛ
  -- the self-map
  have hmaps : Set.MapsTo (R.logMap V) S S := by
    intro φ hφ
    refine ⟨?_, by rw [comp_logMap, ite_eq_left rfl], fun a ↦ ?_⟩
    · exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _
        (R.comp_mem_invariantFunctions (logSource_mem_invariantFunctions hc.conj hV hφ.1) J)
    · have h1 : W (R.logMap V φ) a = R.siteNorm a (logSource c V φ) := by
        refine sum_congr rfl fun J hJ ↦ ?_
        have hJ0 := hne (mem_filter.mp hJ).2
        have hw := R.weight_pos hc.pos hJ0
        rw [comp_logMap, ite_eq_right hJ0, fourierNorm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hw.le, mul_inv_cancel_left₀ hw.ne']
      have h2 : R.siteNorm a (∑ e, ∑ h, c h • expRemainder e h φ) ≤ ρ * N * t := by
        have h3 : ∀ e h, R.siteNorm a (c h • expRemainder e h φ) ≤
            ‖c h‖ * R.siteNorm a (siteSub e h φ) * t := fun e h ↦ by
          rw [siteNorm_smul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (R.siteNorm_exp_sub_le hc.pos hc.sum_eq_zero a _).trans
            (mul_le_mul_of_nonneg_left ?_ (R.siteNorm_nonneg _ _))
          have h6 := Real.exp_le_exp.mpr (hflip φ hφ e h)
          rw [Real.exp_log (by linarith)] at h6
          linarith
        have h4 : ∑ e, ∑ h, ‖c h‖ * R.siteNorm a (siteSub e h φ) ≤ ρ * W φ a := by
          simp only [siteNorm, mul_sum, W]
          rw [sum_congr rfl fun e _ ↦ sum_comm, sum_comm]
          exact sum_le_sum fun J _ ↦ R.sum_norm_mul_comp_siteSub_le hc.pos hρ0 hρ J φ
        calc _ ≤ ∑ e, ∑ h, ‖c h‖ * R.siteNorm a (siteSub e h φ) * t :=
              (R.siteNorm_sum_le a _ _).trans (sum_le_sum fun e _ ↦
                (R.siteNorm_sum_le a _ _).trans (sum_le_sum fun h _ ↦ h3 e h))
          _ = (∑ e, ∑ h, ‖c h‖ * R.siteNorm a (siteSub e h φ)) * t := by simp_rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (h4.trans (mul_le_mul_of_nonneg_left (hφ.2.2 a) hρ0)) ht
      rw [h1, logSource, sub_eq_add_neg, ← neg_one_smul ℂ]
      refine (R.siteNorm_add_le a _ _).trans ?_
      rw [siteNorm_smul, norm_neg, norm_one, one_mul]
      have h5 := add_le_add (hB a) h2
      linarith
  -- the domain
  have hWc : ∀ a, Continuous fun φ ↦ W φ a := fun a ↦
    continuous_finsetSum _ fun J _ ↦ continuous_const.mul (R.continuous_fourierNorm_comp J)
  have hclosed : IsClosed S := by
    have h1 : IsClosed (invariantFunctions G E K : Set ((E → G) → ℂ)) :=
      Submodule.isClosed_of_finiteDimensional _
    have h2 : IsClosed (LinearMap.ker (R.comp fun _ : E ↦ R.zero) : Set ((E → G) → ℂ)) :=
      Submodule.isClosed_of_finiteDimensional _
    refine h1.inter (h2.inter (s₂ := {φ | ∀ a, W φ a ≤ N}) ?_)
    rw [show {φ : (E → G) → ℂ | ∀ a, W φ a ≤ N} = ⋂ a, {φ | W φ a ≤ N} by ext; simp]
    exact isClosed_iInter fun a ↦ isClosed_le (hWc a) continuous_const
  have hnorm : ∀ φ ∈ S, fourierNorm φ ≤ Fintype.card (E → L) * (N / γ) := by
    intro φ hφ
    rw [R.fourierNorm_eq_sum_comp, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun J _ ↦ ?_
    by_cases hJ : J = fun _ ↦ R.zero
    · rw [hJ, hφ.2.1, fourierNorm_zero]
      exact div_nonneg hN0 hc.pos.le
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp hJ
      rw [le_div_iff₀ hc.pos, mul_comm]
      have h1 : γ ≤ R.weight J := (R.le_energy _ ha).trans
        (single_le_sum (f := fun e ↦ R.energy (J e)) (fun _ _ ↦ R.energy_nonneg hc.pos _)
          (mem_univ a))
      refine (mul_le_mul_of_nonneg_right h1 (fourierNorm_nonneg _)).trans
        (le_trans ?_ (hφ.2.2 a))
      exact single_le_sum (f := fun J ↦ R.weight J * fourierNorm (R.comp J φ))
        (fun J _ ↦ mul_nonneg (R.weight_nonneg hc.pos J) (fourierNorm_nonneg _))
        (mem_filter.mpr ⟨mem_univ J, ha⟩)
  have hbdd : S ⊆ Metric.closedBall 0
      (Fintype.card (E → G) * (Fintype.card (E → L) * (N / γ))) := by
    intro φ hφ
    have h0 : 0 ≤ N / γ := div_nonneg hN0 hc.pos.le
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun x ↦ (norm_apply_le_fourierNorm φ x).trans
      (mul_le_mul_of_nonneg_left (hnorm φ hφ) (Nat.cast_nonneg _))
  have hcomp : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hclosed hbdd
  have hconv : Convex ℝ S := by
    intro φ hφ φ' hφ' p q hp hq hpq
    have hr : ∀ (r : ℝ) (F : (E → G) → ℂ), r • F = (r : ℂ) • F := fun r F ↦ by
      funext x; simp
    rw [hr, hr]
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hφ.1) (Submodule.smul_mem _ _ hφ'.1),
      by rw [map_add, map_smul, map_smul, hφ.2.1, hφ'.2.1]; simp, fun a ↦ ?_⟩
    calc W ((p : ℂ) • φ + (q : ℂ) • φ') a ≤ p * W φ a + q * W φ' a := by
          simp only [W, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun J _ ↦ ?_
          rw [map_add, map_smul, map_smul]
          have h1 := fourierNorm_add_le ((p : ℂ) • R.comp J φ) ((q : ℂ) • R.comp J φ')
          rw [fourierNorm_smul, fourierNorm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at h1
          exact (mul_le_mul_of_nonneg_left h1 (R.weight_nonneg hc.pos J)).trans
            (le_of_eq (by ring))
      _ ≤ p * N + q * N := add_le_add (mul_le_mul_of_nonneg_left (hφ.2.2 a) hp)
          (mul_le_mul_of_nonneg_left (hφ'.2.2 a) hq)
      _ = N := by rw [← add_mul, hpq, one_mul]
  have hne' : S.Nonempty := ⟨0, Submodule.zero_mem _, map_zero _, fun a ↦ by
    simpa only [W, map_zero, fourierNorm_zero, mul_zero, sum_const_zero] using hN0⟩
  obtain ⟨φ, hφ, hfix⟩ := brouwer_fixedPoint_compactConvex hne' hcomp hconv
    (R.continuous_logMap V).continuousOn hmaps
  refine ⟨φ, hφ.1, ?_, hflip φ hφ⟩
  -- the fixed point solves the equation
  let U : (E → G) → ℂ := ∑ e, siteHop c e φ - logSource c V φ
  have hU : ∀ J : E → L, J ≠ (fun _ ↦ R.zero) → R.comp J U = 0 := by
    intro J hJ
    have h1 := congrArg (R.comp J) hfix
    have hw : (R.weight J : ℂ) ≠ 0 := by exact_mod_cast (R.weight_pos hc.pos hJ).ne'
    rw [comp_logMap, ite_eq_right hJ, inv_smul_eq_iff₀ hw] at h1
    rw [map_sub, comp_sum_siteHop, h1, sub_self]
  have h2 : ∀ x, ∑ e, ∑ h, c h * Complex.exp (siteSub e h φ x) - V x = U x := fun x ↦ by
    have h3 : ∀ e, ∑ h, c h * Complex.exp (siteSub e h φ x) =
        siteHop c e φ x + ∑ h, c h * expRemainder e h φ x := fun e ↦ by
      rw [siteHop_eq_sum_siteSub hc.sum_eq_zero, Finset.sum_apply, ← sum_add_distrib]
      have h4 := hc.sum_eq_zero
      rw [← sub_eq_zero, ← sum_sub_distrib]
      refine (sum_congr rfl fun h _ ↦ ?_).trans h4
      rw [Pi.smul_apply, smul_eq_mul, expRemainder]
      ring
    simp only [h3, sum_add_distrib, U, logSource, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  exact ⟨U 1, fun x ↦ (h2 x).trans (R.eq_of_comp_eq_zero hU x)⟩

end Log

/-! ### The gap -/

/-- **The unique ground state and the gap, uniformly in the number of sites**, for a resolution of
the identity by the energies at one site and a complex function `V`. In the setting of
`ManyBody.SiteResolution.exists_log_ground`, with `ρ t ≤ 1` and `B (2 + t) ≤ Λ t (1 - ρ t)`, the
Hamiltonian `Σ_e T_e - V` has a nowhere vanishing eigenfunction `Ω`, invariant under `K`, with an
eigenvalue `E₀`, such that every invariant eigenfunction is a multiple of `Ω` or has an eigenvalue
`μ` with `Re μ ≥ Re E₀ + Λ (1 - ρ t)`. No constant depends on the number of sites. -/
theorem exists_ground {V : (E → G) → ℂ} {K : Set ((E → G) × (E → G))} {Λ B ρ t : ℝ}
    (hc : IsGappedKernel c γ) (hΛ : 0 < Λ) (hK : ∀ J : E → L, J ≠ (fun _ ↦ R.zero) →
      ∀ F ∈ invariantFunctions G E K, R.comp J F ≠ 0 → Λ ≤ R.weight J)
    (hV : V ∈ invariantFunctions G E K) (hB : ∀ a, R.siteNorm a V ≤ B) (hρ0 : 0 ≤ ρ)
    (hρ : 2 * ∑ h ∈ univ.erase 1, ‖c h‖ ≤ ρ * γ) (ht : 0 ≤ t) (hρt : ρ * t ≤ 1)
    (hBt : B * (2 + t) ≤ Λ * t * (1 - ρ * t)) :
    ∃ (E₀ : ℂ) (Ω : (E → G) → ℂ), (∀ x, Ω x ≠ 0) ∧ Ω ∈ invariantFunctions G E K ∧
      productHamiltonian c V Ω = E₀ • Ω ∧
      ∀ f ∈ invariantFunctions G E K, ∀ μ : ℂ, productHamiltonian c V f = μ • f →
        (∃ z : ℂ, f = z • Ω) ∨ E₀.re + Λ * (1 - ρ * t) ≤ μ.re := by
  classical
  have hBt' : B ≤ Λ / 2 * Real.log (1 + t) * (1 - ρ * t) := by
    have h1 := Real.le_log_one_add_of_nonneg ht
    have h2 : 0 ≤ Λ / 2 * (1 - ρ * t) := mul_nonneg (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : B ≤ Λ / 2 * (1 - ρ * t) * (2 * t / (t + 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith
    linarith
  obtain ⟨φ, hφ, ⟨k, hk⟩, hδ⟩ := R.exists_log_ground hc hΛ hK hV hB hρ0 hρ ht hBt'
  have hexp : ∀ (e : E) (h : G) (x : E → G), Complex.exp (φ (Pi.mulSingle e h⁻¹ * x)) =
      Complex.exp (siteSub e h φ x) * Complex.exp (φ x) := fun e h x ↦ by
    rw [siteSub, ← Complex.exp_add, sub_add_cancel]
  refine ⟨k, fun x ↦ Complex.exp (φ x), fun x ↦ Complex.exp_ne_zero _,
    fun p hp x ↦ congrArg Complex.exp (hφ p hp x), ?_, fun f hf μ hfμ ↦ ?_⟩
  · funext x
    rw [productHamiltonian_apply, Pi.smul_apply, smul_eq_mul, ← hk x, sub_mul, sum_mul]
    simp only [siteHop, hexp, sum_mul, mul_assoc]
  -- the function `u = f e^{-φ}`
  set u : (E → G) → ℂ := fun x ↦ f x * Complex.exp (-φ x) with hu
  have hfu : ∀ x, f x = u x * Complex.exp (φ x) := fun x ↦ by
    rw [hu, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hinv : u ∈ invariantFunctions G E K := fun p hp x ↦ by
    simp only [hu]; rw [hf p hp, hφ p hp]
  have heq : ∀ x, (μ - k) * u x =
      ∑ e, ∑ h, c h * (Complex.exp (siteSub e h φ x) * siteSub e h u x) := by
    intro x
    have h1 := congrFun hfμ x
    rw [productHamiltonian_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [siteHop, hfu, hexp] at h1
    refine mul_right_cancel₀ (Complex.exp_ne_zero (φ x)) ?_
    have h2 : (∑ e, ∑ h, c h * (Complex.exp (siteSub e h φ x) * siteSub e h u x)) *
        Complex.exp (φ x) = ∑ e, ∑ h, c h * (u (Pi.mulSingle e h⁻¹ * x) *
          (Complex.exp (siteSub e h φ x) * Complex.exp (φ x))) -
          (∑ e, ∑ h, c h * Complex.exp (siteSub e h φ x)) * (u x * Complex.exp (φ x)) := by
      simp only [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ ↦ sum_congr rfl fun h _ ↦ ?_
      rw [show siteSub e h u x = u (Pi.mulSingle e h⁻¹ * x) - u x from rfl]
      ring
    rw [h2]
    linear_combination -h1 + u x * Complex.exp (φ x) * hk x
  -- the components of the perturbation
  let D : E → G → (E → G) → ℂ := fun e h ↦
    (fun x ↦ Complex.exp (siteSub e h φ x) - 1) * siteSub e h u
  have hcoeff : ∀ J, ((R.weight J : ℂ) - (μ - k)) • R.comp J u =
      -∑ e, ∑ h, c h • R.comp J (D e h) := by
    intro J
    have h1 : (μ - k) • u = ∑ e, siteHop c e u + ∑ e, ∑ h, c h • D e h := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, heq x]
      simp only [siteHop_eq_sum_siteSub hc.sum_eq_zero, Pi.add_apply, Finset.sum_apply,
        ← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ sum_congr rfl fun h _ ↦ ?_
      simp only [D, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    have h2 := congrArg (R.comp J) h1
    rw [map_smul, map_add, comp_sum_siteHop] at h2
    simp only [map_sum, map_smul] at h2
    rw [sub_smul, h2]
    abel
  have hD : ∑ e, ∑ h, ‖c h‖ * fourierNorm (D e h) ≤
      ρ * t * ∑ J : E → L, R.weight J * fourierNorm (R.comp J u) := by
    have h1 : ∀ e h, fourierNorm (D e h) ≤ t * fourierNorm (siteSub e h u) := fun e h ↦ by
      refine (fourierNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (fourierNorm_nonneg _))
      refine (fourierNorm_exp_sub_one_le _).trans ?_
      have h2 := Real.exp_le_exp.mpr (hδ e h)
      rw [Real.exp_log (by linarith)] at h2
      linarith
    calc _ ≤ ∑ e, ∑ h, ‖c h‖ * (t * fourierNorm (siteSub e h u)) :=
          sum_le_sum fun e _ ↦ sum_le_sum fun h _ ↦
            mul_le_mul_of_nonneg_left (h1 e h) (norm_nonneg _)
      _ = t * ∑ J : E → L, ∑ e, ∑ h, ‖c h‖ * fourierNorm (R.comp J (siteSub e h u)) := by
          simp_rw [R.fourierNorm_eq_sum_comp (siteSub _ _ u), mul_sum]
          rw [sum_congr rfl fun e _ ↦ sum_comm, sum_comm]
          exact sum_congr rfl fun J _ ↦ sum_congr rfl fun e _ ↦ sum_congr rfl fun h _ ↦ by ring
      _ ≤ t * ∑ J : E → L, ρ * (R.weight J * fourierNorm (R.comp J u)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun J _ ↦
            R.sum_norm_mul_comp_siteSub_le hc.pos hρ0 hρ J u) ht
      _ = _ := by rw [← mul_sum]; ring
  have hmain : ∑ J ∈ univ.erase (fun _ : E ↦ R.zero),
      (R.weight J * (1 - ρ * t) - (μ - k).re) * fourierNorm (R.comp J u) ≤ 0 := by
    have h1 : ∀ J, (R.weight J - (μ - k).re) * fourierNorm (R.comp J u) ≤
        ∑ e, ∑ h, ‖c h‖ * fourierNorm (R.comp J (D e h)) := fun J ↦ by
      have h2 : R.weight J - (μ - k).re ≤ ‖(R.weight J - (μ - k) : ℂ)‖ := by
        refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
        simp
      refine (mul_le_mul_of_nonneg_right h2 (fourierNorm_nonneg _)).trans ?_
      rw [← fourierNorm_smul, hcoeff, fourierNorm_neg]
      refine (fourierNorm_sum_le _ _).trans (sum_le_sum fun e _ ↦
        (fourierNorm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun h _ ↦ ?_)))
      rw [fourierNorm_smul]
    have h3 : ∑ J ∈ univ.erase (fun _ : E ↦ R.zero),
        (R.weight J - (μ - k).re) * fourierNorm (R.comp J u) ≤
        ∑ e, ∑ h, ‖c h‖ * fourierNorm (D e h) := by
      refine (sum_le_sum fun J _ ↦ h1 J).trans ?_
      have h4 : ∑ e, ∑ h, ‖c h‖ * fourierNorm (D e h) =
          ∑ J : E → L, ∑ e, ∑ h, ‖c h‖ * fourierNorm (R.comp J (D e h)) := by
        simp_rw [R.fourierNorm_eq_sum_comp (D _ _), mul_sum]
        rw [sum_congr rfl fun e _ ↦ sum_comm, sum_comm]
      rw [h4]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun J _ _ ↦
        sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
          mul_nonneg (norm_nonneg _) (fourierNorm_nonneg _)
    have h4 := h3.trans hD
    have h5 : ∑ J : E → L, R.weight J * fourierNorm (R.comp J u) =
        ∑ J ∈ univ.erase (fun _ : E ↦ R.zero), R.weight J * fourierNorm (R.comp J u) := by
      rw [← add_sum_erase univ _ (mem_univ fun _ : E ↦ R.zero)]
      simp [weight, R.energy_zero]
    rw [h5] at h4
    have h6 : ∑ J ∈ univ.erase (fun _ : E ↦ R.zero),
          (R.weight J * (1 - ρ * t) - (μ - k).re) * fourierNorm (R.comp J u) =
        ∑ J ∈ univ.erase (fun _ : E ↦ R.zero),
          (R.weight J - (μ - k).re) * fourierNorm (R.comp J u) -
          ρ * t * ∑ J ∈ univ.erase (fun _ : E ↦ R.zero),
            R.weight J * fourierNorm (R.comp J u) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    linarith
  -- a nonconstant `u` has another nonzero component
  by_contra! hcon
  obtain ⟨hcon1, hcon2⟩ := hcon
  have hpos : ∀ J ∈ univ.erase (fun _ : E ↦ R.zero), R.comp J u ≠ 0 →
      0 < R.weight J * (1 - ρ * t) - (μ - k).re := fun J hJ h0 ↦ by
    have h2 := mul_le_mul_of_nonneg_right (hK J (ne_of_mem_erase hJ) u hinv h0)
      (sub_nonneg.mpr hρt)
    rw [Complex.sub_re]
    linarith
  obtain ⟨J, hJ, h0⟩ : ∃ J : E → L, J ≠ (fun _ ↦ R.zero) ∧ R.comp J u ≠ 0 := by
    by_contra hz
    push Not at hz
    refine hcon1 (u 1) (funext fun x ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← R.eq_of_comp_eq_zero hz x, ← hfu x]
  have hne : 0 < fourierNorm (R.comp J u) :=
    (fourierNorm_nonneg _).lt_of_ne fun h ↦ h0 (fourierNorm_eq_zero h.symm)
  refine absurd hmain (not_le.mpr (sum_pos' (fun J' hJ' ↦ ?_)
    ⟨J, mem_erase.mpr ⟨hJ, mem_univ J⟩, mul_pos (hpos J (mem_erase.mpr ⟨hJ, mem_univ J⟩) h0)
      hne⟩))
  by_cases hY0 : R.comp J' u = 0
  · rw [hY0, fourierNorm_zero, mul_zero]
  · exact mul_nonneg (hpos J' hJ' hY0).le (fourierNorm_nonneg _)

end SiteResolution

/-! ### Real energies -/

/-- For a kernel with `c(h⁻¹) = c(h)*` and a real function `V` the Hamiltonian is symmetric for the
inner product `Σ_x f(x)* f'(x)`. -/
theorem sum_star_mul_productHamiltonian {c : G → ℂ} {V : (E → G) → ℂ}
    (hc : ∀ g, c g⁻¹ = star (c g)) (hr : ∀ x, star (V x) = V x) (f f' : (E → G) → ℂ) :
    ∑ x, star (f x) * productHamiltonian c V f' x =
      ∑ x, star (productHamiltonian c V f x) * f' x := by
  have h1 : ∀ e, ∑ x, star (f x) * siteHop c e f' x = ∑ x, star (siteHop c e f x) * f' x := by
    intro e
    simp only [siteHop, mul_sum, star_sum, sum_mul, star_mul']
    rw [sum_comm, sum_comm (s := univ (α := E → G)), ← Equiv.sum_comp (Equiv.inv G)]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle e h⁻¹ : E → G))]
    refine sum_congr rfl fun x _ ↦ ?_
    have h1 : (Pi.mulSingle e h⁻¹⁻¹ : E → G) * (Pi.mulSingle e h⁻¹ * x) = x := by
      rw [← mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, one_mul]
    simp only [Equiv.coe_mulLeft, Equiv.inv_apply, h1]
    rw [hc]
    ring
  simp only [productHamiltonian_apply, mul_sub, star_sub, sub_mul, sum_sub_distrib, mul_sum,
    star_sum, sum_mul, star_mul', hr]
  congr 1
  · rw [sum_comm, sum_comm (s := univ (α := E → G))]
    exact sum_congr rfl fun e _ ↦ h1 e
  · exact sum_congr rfl fun x _ ↦ by ring

/-- For a real function `V` every eigenvalue is real. -/
theorem star_eq_of_productHamiltonian_eq_smul {c : G → ℂ} {V : (E → G) → ℂ}
    (hc : ∀ g, c g⁻¹ = star (c g)) (hr : ∀ x, star (V x) = V x) {f : (E → G) → ℂ} {μ : ℂ}
    (hf0 : f ≠ 0) (hf : productHamiltonian c V f = μ • f) : star μ = μ := by
  have h := sum_star_mul_productHamiltonian hc hr f f
  simp only [hf, Pi.smul_apply, smul_eq_mul, star_mul'] at h
  have h1 : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦
    (Complex.normSq_eq_conj_mul_self).symm
  have h2 : ∑ x, star (f x) * f x ≠ 0 := by
    simp_rw [h1]
    rw [← Complex.ofReal_sum]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
    exact_mod_cast (sum_pos' (fun x _ ↦ Complex.normSq_nonneg _)
      ⟨x, mem_univ x, Complex.normSq_pos.mpr hx⟩).ne'
  refine mul_right_cancel₀ h2 ?_
  rw [mul_sum, mul_sum]
  refine Eq.trans ?_ (h.symm.trans ?_) <;> exact sum_congr rfl fun x _ ↦ by ring

/-- **The gap of independent sites with a small diagonal term, uniformly in the number of sites.**
Let `T` be the operator of a gapped kernel `c` with gap `γ`, let `V` be real and invariant under
the translations `K`, and let `R` be a resolution of the identity by the energies of `T`. Let
`Λ > 0` be a lower bound for the energies of the components of the `K`-invariant functions other
than the constants, `‖V‖_a ≤ B` for every site `a`, and `2 Σ_{h ≠ 1} |c(h)| ≤ ρ γ`. If `0 ≤ t`,
`ρ t ≤ 1` and `B (2 + t) ≤ Λ t (1 - ρ t)`, then `Σ_e T_e - V` has a unique ground state among the
`K`-invariant functions, with a gap at least `Λ (1 - ρ t)`. -/
theorem hasGroundStateGap_productHamiltonian [DecidableEq G] {L : Type*} [Fintype L]
    [DecidableEq L] {c : G → ℂ} {γ : ℝ} (R : SiteResolution L c γ) {V : (E → G) → ℂ}
    {K : Set ((E → G) × (E → G))} {Λ B ρ t : ℝ}
    (hc : IsGappedKernel c γ) (hΛ : 0 < Λ) (hK : ∀ J : E → L, J ≠ (fun _ ↦ R.zero) →
      ∀ F ∈ invariantFunctions G E K, R.comp J F ≠ 0 → Λ ≤ R.weight J)
    (hr : ∀ x, star (V x) = V x) (hV : V ∈ invariantFunctions G E K)
    (hB : ∀ a, R.siteNorm a V ≤ B) (hρ0 : 0 ≤ ρ)
    (hρ : 2 * ∑ h ∈ univ.erase 1, ‖c h‖ ≤ ρ * γ) (ht : 0 ≤ t) (hρt : ρ * t ≤ 1)
    (hBt : B * (2 + t) ≤ Λ * t * (1 - ρ * t)) :
    HasGroundStateGap (productHamiltonian c V) (invariantFunctions G E K) (Λ * (1 - ρ * t)) := by
  obtain ⟨E₀, Ω, hΩ, hΩK, hE, hgap⟩ := R.exists_ground hc hΛ hK hV hB hρ0 hρ ht hρt hBt
  have hΩ0 : Ω ≠ 0 := fun h ↦ hΩ 1 (by rw [h, Pi.zero_apply])
  have hE₀ : ((E₀.re : ℝ) : ℂ) = E₀ :=
    Complex.conj_eq_iff_re.mp (star_eq_of_productHamiltonian_eq_smul hc.inv hr hΩ0 hE)
  refine ⟨E₀.re, Ω, hΩK, hΩ0, by rw [hE₀, hE], fun f hf hf0 μ hμ ↦ ?_⟩
  have hμr : ((μ.re : ℝ) : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (star_eq_of_productHamiltonian_eq_smul hc.inv hr hf0 hμ)
  rcases hgap f hf μ hμ with ⟨z, rfl⟩ | h
  · refine Or.inl ⟨⟨z, rfl⟩, ?_⟩
    rw [map_smul, hE, smul_comm] at hμ
    rw [hE₀]
    exact (smul_left_injective ℂ hf0 hμ).symm
  · exact Or.inr ⟨μ.re, hμr.symm, h⟩

/-- **An explicit choice of the parameter** in
`ManyBody.hasGroundStateGap_productHamiltonian`: if `2 (1 + 4 ρ) B ≤ Λ`, then `t = 4 B / Λ` is
admissible and gives the gap `Λ - 4 ρ B`. -/
theorem exists_gap_parameter {Λ B ρ : ℝ} (hΛ : 0 < Λ) (hB0 : 0 ≤ B)
    (hBΛ : 2 * (1 + 4 * ρ) * B ≤ Λ) :
    ∃ t, 0 ≤ t ∧ ρ * t ≤ 1 ∧ B * (2 + t) ≤ Λ * t * (1 - ρ * t) ∧
      Λ * (1 - ρ * t) = Λ - 4 * ρ * B := by
  have ht : Λ * (4 * B / Λ) = 4 * B := mul_div_cancel₀ _ hΛ.ne'
  have h1 : ρ * (4 * B / Λ) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hΛ]
    linarith
  have h2 : 4 * B / Λ * (1 + 4 * ρ) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΛ]
    linarith
  refine ⟨4 * B / Λ, by positivity, by linarith, ?_, by linear_combination -ρ * ht⟩
  rw [ht]
  have h3 := mul_le_mul_of_nonneg_left h2 hB0
  linarith

end ManyBody

end
