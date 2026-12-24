/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingCharges
import LGTLean.Net.LocalSchriefferWolff.Conservation
import LGTLean.Net.LocalSchriefferWolff.InfiniteSolutions

/-!
# Several charges with incommensurate coefficients

Let `Q_i = Σ_x q_{i,x}`, `i ∈ ι`, be finitely many commuting charges, sums of terms on single sites
with integer spectra, and
```
G = λ Σ_i ω_i Q_i + H
```
with real `ω_i` and a sum `H` of local terms. If the `ω_i` are rationally independent, an operator
that commutes with `Σ_i ω_i Q_i` commutes with every `Q_i`, but the spectrum of the sum has no gap,
and the commutator equation has no bounded solution. In a finite region it has one: an operator in
a region with at most `R` sites changes `Q_i` by at most `w R` if the values of the `q_{i,x}` lie in
an interval of length `w`, and only the combinations `Σ_i ω_i k_i` with integers `|k_i| ≤ w R`
occur. The condition is that these are at least `Δ` in absolute value unless `k = 0`
(`ManyBody.NonresonantUpTo`), a condition of finite order. On the regions with more than `R` sites
the operators are kept (`ManyBody.LocalBlockSplitting.gapOn`); their contribution to the effective
Hamiltonian is of the order `e^{-κ' R}`, and is added to the remainder.

**Results.** With `λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')`, for `n ≥ 1`, `n λ₁ ≤ Δ λ` and
`n ln 2 ≤ κ' (R + 1)`:

* there is a local unitary transformation of `G` to `λ Σ_i ω_i Q_i + D̂ + W`, where every term of
  `D̂` commutes with **every** `Q_i`, and `‖W‖_0 ≤ 4 · 2^{-n} ‖H‖_{κ₀}`
  (`ManyBody.IsChargeFamily.exists_unitaryOn`);
* every `Q_i` is conserved per site up to
  `‖q_i‖ (2 e^{κ₀} λ₁ / (Δ λ) + 10 |t| 2^{-n} ‖H‖_{κ₀})`
  (`ManyBody.IsChargeFamily.norm_flow_charge_sub_le`).

If the coefficients satisfy the Diophantine condition `|Σ_i ω_i k_i| ≥ γ / ‖k‖^τ` for all integer
`k ≠ 0`, one can take `Δ = γ / (w R)^τ`, and the time of conservation is
`exp (ln 2 · (λ / Λ₀)^{1 / (τ + 1)})` with an explicit energy `Λ₀`
(`ManyBody.IsChargeFamily.norm_flow_charge_sub_le_of_diophantine`).

The case of one charge, where `|ω k| ≥ |ω|`, is that of arXiv:1509.05386. The coefficients may
also depend on the site (`Σ_v c_v G_v`, with one charge for every site): this uses the same
splitting `ManyBody.LocalBlockSplitting.gapOn`, see
`LGTLean.Reduction.GaussPenaltyConservation`.

**Source:** D. V. Else, W. W. Ho, P. T. Dumitrescu, arXiv:1910.03584, `qp_smooth_driving.tex`,
lines 1495–1546 (a static Hamiltonian `Σ_i ω_i Γ_i + V`), as a consequence of the theorem on
quasiperiodic drives, lines 2100–2139; the Diophantine condition is `eqn:Diophantine`, line 1148
(the theorem prints it with the inequality reversed, line 2104). The exponent `1 / (τ + 1)` is that
of the source. Differences: the source works with a drive and its Fourier components and carries
the small denominators through the norms; here the denominators are cut off at `R` sites, which
needs only a condition of finite order. Its correction to the charge at short times is `O(1 / λ)`,
the one here for a Diophantine condition is `O(λ^{-1 / (τ + 1)})`. The constants of the source for
the static case are not given.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.Potential.ofSites` — the potential of terms on single sites.
* `ManyBody.IsChargeFamily`, `ManyBody.chargeSum`.
* `ManyBody.NonresonantUpTo`, `ManyBody.IsDiophantine`.

## Main results

* `ManyBody.IsChargeFamily.hasGap_chargeSum`, `ManyBody.IsChargeFamily.commute_of_nonresonant`.
* `ManyBody.IsChargeFamily.exists_unitaryOn`, `ManyBody.IsChargeFamily.norm_flow_charge_sub_le`,
  `ManyBody.IsChargeFamily.norm_flow_charge_sub_le_of_diophantine`.
-/

open Finset LGT LGT.PeriodicAverage

/-- **The energy scale of the conservation**, `λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')`. -/
noncomputable def LGT.protectionScale {V A : Type*} [NormedRing A] (H : Finset V → A)
    (κ₀ κ' : ℝ) : ℝ :=
  60 * Real.pi * Real.exp (-κ') * ManyBody.Potential.localNorm κ₀ H / (κ₀ - κ')

namespace ManyBody

open Potential

variable {V A : Type*}

theorem half_pow_eq_exp (n : ℕ) : ((1 : ℝ) / 2) ^ n = Real.exp (-(n * Real.log 2)) := by
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]

/-- `e^{-a} ≤ 2^{-n}` for `n ln 2 ≤ a`. -/
theorem exp_neg_le_half_pow {n : ℕ} {a : ℝ} (h : n * Real.log 2 ≤ a) :
    Real.exp (-a) ≤ (1 / 2) ^ n := by
  rw [half_pow_eq_exp]
  exact Real.exp_le_exp.mpr (neg_le_neg h)

/-! ### Terms on single sites -/

namespace Potential

variable [DecidableEq V]

/-- **The potential of terms `f_x` on single sites**: `f_x` on the region `{x}`, and zero on the
other regions. -/
def ofSites [AddCommMonoid A] (f : V → A) (Z : Finset V) : A := ∑ x ∈ Z with Z = {x}, f x

@[simp] theorem ofSites_singleton [AddCommMonoid A] (f : V → A) (x : V) :
    ofSites f {x} = f x := by
  rw [ofSites, sum_filter, sum_singleton, ite_eq_left rfl]

theorem ofSites_eq_zero [AddCommMonoid A] (f : V → A) {Z : Finset V} (h : ∀ x, Z ≠ {x}) :
    ofSites f Z = 0 := by
  rw [ofSites, filter_false_of_mem fun x _ ↦ h x, sum_empty]

theorem totalOn_ofSites [AddCommMonoid A] (f : V → A) (Λ : Finset V) :
    totalOn Λ (ofSites f) = ∑ x ∈ Λ, f x := by
  have h1 : ∀ Z ∈ Λ.powerset, ofSites f Z = ∑ x ∈ Λ, if Z = {x} then f x else 0 := fun Z hZ ↦ by
    rw [ofSites, sum_filter]
    refine sum_subset (mem_powerset.mp hZ) fun x _ hx ↦ ite_eq_right fun h ↦ hx ?_
    rw [h]
    exact mem_singleton_self x
  rw [totalOn, sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_ite_eq' Λ.powerset {x} fun _ ↦ f x, ite_eq_left]
  exact mem_powerset.mpr (singleton_subset_iff.mpr hx)

theorem isLocal_ofSites [Ring A] [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} {f : V → A}
    (hf : ∀ x, f x ∈ 𝔄.region {x}) : IsLocal 𝔄 (ofSites f) := fun Z ↦
  sum_mem fun x hx ↦ by
    rw [(mem_filter.mp hx).2]
    exact hf x

/-- `‖Φ‖_κ ≤ e^κ sup_x ‖f_x‖` for the potential of the terms `f_x` on single sites. -/
theorem normLE_ofSites [NormedRing A] {f : V → A} {b : ℝ} (hf : ∀ x, ‖f x‖ ≤ b) (κ : ℝ) :
    NormLE κ (ofSites f) (Real.exp κ * b) := fun x Λ ↦ by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf x)
  have h1 : ∀ Z ∈ Λ.powerset.filter (x ∈ ·), Z ≠ {x} → ofSites f Z = 0 := fun Z hZ hne ↦
    ofSites_eq_zero f fun y hy ↦ hne (by
      have h2 := (mem_filter.mp hZ).2
      rw [hy, mem_singleton] at h2
      rw [hy, h2])
  by_cases h : {x} ∈ Λ.powerset.filter (x ∈ ·)
  · rw [sum_eq_single_of_mem _ h fun Z hZ hne ↦ by simp [h1 Z hZ hne]]
    simpa using mul_le_mul_of_nonneg_left (hf x) (Real.exp_pos κ).le
  · rw [sum_eq_zero fun Z hZ ↦ by
      rw [h1 Z hZ fun e ↦ h (e ▸ hZ)]
      simp]
    positivity

end Potential

/-! ### The energy scale -/

section Scale

variable [NormedRing A]

theorem _root_.LGT.protectionScale_nonneg (H : Finset V → A) {κ₀ κ' : ℝ} (h : κ' < κ₀) :
    0 ≤ protectionScale H κ₀ κ' := by
  classical
  have h1 : 0 < κ₀ - κ' := sub_pos.mpr h
  have h2 := localNorm_nonneg κ₀ H
  have h3 := Real.pi_pos
  unfold protectionScale
  positivity

variable [DecidableEq V] [NormedAlgebra ℂ A] {𝔄 : LocalNet ℂ V A} {c : ℝ}

/-- The parts of `H` have the norms `‖D‖ ≤ ‖H‖` and `‖V‖ ≤ 2 ‖H‖`, if `𝒟` is a contraction. -/
theorem _root_.LGT.localNorm_parts_le (C : LocalSplitting 𝔄 c) (κ : ℝ) (H : Finset V → A)
    (hH : HasFiniteNorm κ H := by finite_norm) :
    localNorm κ (fun Z ↦ C.diag Z (H Z)) ≤ localNorm κ H ∧
      localNorm κ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 2 * localNorm κ H :=
  ⟨localNorm_le_of_norm_le fun Z ↦ (C.norm_diag_le Z _).trans_eq (one_mul _),
    localNorm_le_mul zero_le_two fun Z ↦ by
      linarith [norm_sub_le (H Z) (C.diag Z (H Z)), C.norm_diag_le Z (H Z)]⟩

/-- `Δ λ₀ ≤ λ₁` for a splitting with the constant `c = π / (2 Δ)`. -/
theorem _root_.LGT.mul_scale_le_protectionScale {Δ : ℝ} (hΔ : 0 < Δ)
    (hc : 2 * Δ * c = Real.pi) (C : LocalSplitting 𝔄 c) (H : Finset V → A) {κ₀ κ' : ℝ} (h : κ' < κ₀)
    (hH : HasFiniteNorm κ₀ H := by finite_norm) :
    Δ * C.scale H κ₀ κ' ≤ protectionScale H κ₀ κ' := by
  have h1 : 0 < κ₀ - κ' := sub_pos.mpr h
  obtain ⟨h2, h3⟩ := localNorm_parts_le C κ₀ H hH
  calc Δ * C.scale H κ₀ κ' ≤ Δ * (40 * c * Real.exp (-κ') *
        (localNorm κ₀ H + 2 * localNorm κ₀ H) / (κ₀ - κ')) := by
        have h4 := C.nonneg
        rw [LocalSplitting.scale, one_mul]
        gcongr
    _ = _ := by
        rw [protectionScale, ← hc]
        ring

/-- `λ₀ / λ ≤ λ₁ / (Δ λ)`. -/
theorem _root_.LGT.scale_div_le_protectionScale {Δ : ℝ} (hΔ : 0 < Δ)
    (hc : 2 * Δ * c = Real.pi) (C : LocalSplitting 𝔄 c) (H : Finset V → A)
    {κ₀ κ' lam : ℝ} (h : κ' < κ₀) (hl : 0 < lam) (hH : HasFiniteNorm κ₀ H := by finite_norm) :
    C.scale H κ₀ κ' / lam ≤ protectionScale H κ₀ κ' / (Δ * lam) := by
  rw [div_le_div_iff₀ hl (mul_pos hΔ hl)]
  calc _ = Δ * C.scale H κ₀ κ' * lam := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_scale_le_protectionScale hΔ hc C H h hH) hl.le

/-- `n λ₁ ≤ Δ λ` implies `n λ₀ ≤ λ`. -/
theorem _root_.LGT.mul_scale_le_of_protectionScale {Δ : ℝ} (hΔ : 0 < Δ)
    (hc : 2 * Δ * c = Real.pi) (C : LocalSplitting 𝔄 c) (H : Finset V → A)
    {κ₀ κ' lam : ℝ} (h : κ' < κ₀) {n : ℕ} (hlam : n * protectionScale H κ₀ κ' ≤ Δ * lam)
    (hH : HasFiniteNorm κ₀ H := by finite_norm) : n * C.scale H κ₀ κ' ≤ lam := by
  refine le_of_mul_le_mul_left ?_ hΔ
  calc Δ * (n * C.scale H κ₀ κ') = n * (Δ * C.scale H κ₀ κ') := by ring
    _ ≤ n * protectionScale H κ₀ κ' :=
        mul_le_mul_of_nonneg_left (mul_scale_le_protectionScale hΔ hc C H h hH) (Nat.cast_nonneg _)
    _ ≤ _ := hlam

end Scale

/-! ### Nonresonance -/

section Nonresonance

variable {ι : Type*} [Fintype ι]

/-- **Nonresonance of finite order**: the integer combinations `Σ_i ω_i k_i` with `|k_i| ≤ K` are
at least `Δ` in absolute value, except for `k = 0`. -/
def NonresonantUpTo (ω : ι → ℝ) (K Δ : ℝ) : Prop :=
  ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |(k i : ℝ)| ≤ K) → Δ ≤ |∑ i, ω i * k i|

/-- **The Diophantine condition** `|Σ_i ω_i k_i| ≥ γ / ‖k‖^τ` for all integer vectors `k ≠ 0`, with
`‖k‖ = max_i |k_i|`. Source: arXiv:1910.03584, `eqn:Diophantine`, line 1148. -/
def IsDiophantine (ω : ι → ℝ) (γ τ : ℝ) : Prop :=
  ∀ k : ι → ℤ, k ≠ 0 → γ ≤ |∑ i, ω i * k i| * ‖k‖ ^ τ

/-- A Diophantine condition gives nonresonance at every finite order `K`, with `Δ = γ / K^τ`. -/
theorem IsDiophantine.nonresonantUpTo {ω : ι → ℝ} {γ τ K : ℝ} (h : IsDiophantine ω γ τ)
    (hτ : 0 ≤ τ) (hK : 0 < K) : NonresonantUpTo ω K (γ / K ^ τ) := fun k hk hkK ↦ by
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hK τ)]
  refine (h k hk).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine Real.rpow_le_rpow (norm_nonneg k) ((pi_norm_le_iff_of_nonneg hK.le).mpr fun i ↦ ?_) hτ
  rw [Int.norm_eq_abs]
  exact hkK i

/-- One charge: `|ω k| ≥ |ω|`, at every order and with the exponent `τ = 0`. -/
theorem isDiophantine_unique [Unique ι] (ω : ι → ℝ) : IsDiophantine ω |ω default| 0 :=
  fun k hk ↦ by
    have h1 : k default ≠ 0 := fun h ↦ hk (funext fun i ↦ by rw [Unique.eq_default i, h]; rfl)
    rw [Fintype.sum_unique, abs_mul, Real.rpow_zero, mul_one]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    exact_mod_cast Int.one_le_abs h1

end Nonresonance

/-! ### Families of charges -/

section Charges

variable {ι : Type*} [CStarAlgebra A]

/-- **Commuting charges that are sums of terms on single sites**: the terms `q_{i,x}` are
self-adjoint with integer spectrum, localized in `{x}`, and those of one site commute. -/
structure IsChargeFamily (𝔄 : LocalNet ℂ V A) (q : ι → V → A) : Prop where
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ i x, IsSelfAdjoint (q i x)
  /-- The terms have integer spectrum. -/
  hasIntegerSpectrum : ∀ i x, HasIntegerSpectrum (q i x)
  /-- The terms are localized in single sites. -/
  mem_region : ∀ i x, q i x ∈ 𝔄.region {x}
  /-- The terms of one site commute. -/
  commute_site : ∀ i j x, Commute (q i x) (q j x)

/-- **The leading term** `N_Λ = Σ_{x ∈ Λ} Σ_i ω_i q_{i,x}` in a finite region. -/
noncomputable def chargeSum [Fintype ι] (ω : ι → ℝ) (q : ι → V → A) (Λ : Finset V) : A :=
  ∑ x ∈ Λ, ∑ i, ω i • q i x

theorem chargeSum_eq [Fintype ι] (ω : ι → ℝ) (q : ι → V → A) (Λ : Finset V) :
    chargeSum ω q Λ = ∑ i, ω i • ∑ x ∈ Λ, q i x := by
  simp only [chargeSum, smul_sum]
  exact sum_comm

namespace IsChargeFamily

variable {𝔄 : LocalNet ℂ V A} {q : ι → V → A} (hq : IsChargeFamily 𝔄 q)
include hq

theorem commute (i j : ι) (x y : V) : Commute (q i x) (q j y) := by
  rcases eq_or_ne x y with rfl | h
  · exact hq.commute_site i j x
  · exact 𝔄.commute_of_disjoint (by simpa using h) (hq.mem_region i x) (hq.mem_region j y)

theorem commute_sum (i j : ι) (Z Λ : Finset V) :
    Commute (∑ x ∈ Z, q i x) (∑ x ∈ Λ, q j x) :=
  Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦ hq.commute i j x y

theorem isSelfAdjoint_sum (i : ι) (Z : Finset V) : IsSelfAdjoint (∑ x ∈ Z, q i x) :=
  _root_.isSelfAdjoint_sum _ fun x _ ↦ hq.isSelfAdjoint i x

theorem hasIntegerSpectrum_sum (i : ι) (Z : Finset V) :
    HasIntegerSpectrum (∑ x ∈ Z, q i x) := by
  simpa using HasIntegerSpectrum.sum Z (fun _ ↦ 1) (fun x y ↦ hq.commute i i x y)
    (hq.isSelfAdjoint i) (hq.hasIntegerSpectrum i)

/-- **Two values of the charge `Q_i` in a region `Z` differ by at most `w |Z|`**. -/
theorem abs_sub_le_of_mem_spectrum {w : ℝ} (hw : ∀ i x, ∀ μ ∈ spectrum ℝ (q i x),
    ∀ ν ∈ spectrum ℝ (q i x), |μ - ν| ≤ w) {i : ι} {Z : Finset V} {μ ν : ℝ}
    (hμ : μ ∈ spectrum ℝ (∑ x ∈ Z, q i x)) (hν : ν ∈ spectrum ℝ (∑ x ∈ Z, q i x)) :
    |μ - ν| ≤ w * #Z := by
  have h1 : ∑ x ∈ Z, q i x = ∑ x ∈ Z, (1 : ℝ) • q i x := by simp
  rw [h1] at hμ hν
  obtain ⟨g, hg, rfl⟩ := exists_eq_of_mem_spectrum_sum (hq.isSelfAdjoint i)
    (fun x y ↦ hq.commute i i x y) (hq.hasIntegerSpectrum i) hμ
  obtain ⟨g', hg', rfl⟩ := exists_eq_of_mem_spectrum_sum (hq.isSelfAdjoint i)
    (fun x y ↦ hq.commute i i x y) (hq.hasIntegerSpectrum i) hν
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ w fun x hx ↦ ?_).trans_eq ?_)
  · rw [one_mul, one_mul]
    exact hw i x _ (hg x hx) _ (hg' x hx)
  · rw [nsmul_eq_mul, mul_comm]

/-- The differences of the values of all charges in a region `Z` with `w |Z| ≤ K` form an integer
vector `k` with `|k_i| ≤ K`. -/
private theorem exists_int {w K : ℝ} (hw : ∀ i x, ∀ μ ∈ spectrum ℝ (q i x),
    ∀ ν ∈ spectrum ℝ (q i x), |μ - ν| ≤ w) {Z : Finset V} (hZ : w * #Z ≤ K) {g g' : ι → ℝ}
    (hg : ∀ i, g i ∈ spectrum ℝ (∑ x ∈ Z, q i x))
    (hg' : ∀ i, g' i ∈ spectrum ℝ (∑ x ∈ Z, q i x)) :
    ∃ k : ι → ℤ, (∀ i, (k i : ℝ) = g i - g' i) ∧ ∀ i, |(k i : ℝ)| ≤ K := by
  choose a ha using fun i ↦ hq.hasIntegerSpectrum_sum i Z _ (hg i)
  choose a' ha' using fun i ↦ hq.hasIntegerSpectrum_sum i Z _ (hg' i)
  have h1 : ∀ i, ((a i - a' i : ℤ) : ℝ) = g i - g' i := fun i ↦ by
    push_cast
    rw [ha, ha']
  exact ⟨fun i ↦ a i - a' i, h1, fun i ↦ by
    rw [h1]
    exact (hq.abs_sub_le_of_mem_spectrum hw (hg i) (hg' i)).trans hZ⟩

variable [Fintype ι] {ω : ι → ℝ} {w K Δ : ℝ} (hw : ∀ i x, ∀ μ ∈ spectrum ℝ (q i x),
  ∀ ν ∈ spectrum ℝ (q i x), |μ - ν| ≤ w) (hω : NonresonantUpTo ω K Δ)

theorem isSelfAdjoint_chargeSum (ω : ι → ℝ) (Λ : Finset V) : IsSelfAdjoint (chargeSum ω q Λ) :=
  _root_.isSelfAdjoint_sum _ fun x _ ↦ _root_.isSelfAdjoint_sum _ fun i _ ↦
    (IsSelfAdjoint.all _).smul (hq.isSelfAdjoint i x)

/-- The leading term of an infinite system. -/
theorem isCompatible_chargeSum (ω : ι → ℝ) : IsCompatible 𝔄 (chargeSum ω q) :=
  isCompatible_sum fun x ↦ sum_mem fun i _ ↦ by
    rw [← Complex.coe_smul]
    exact (𝔄.region {x}).smul_mem (hq.mem_region i x) _

/-- The leading term commutes with every charge. -/
theorem commute_chargeSum (ω : ι → ℝ) (i : ι) (Z Λ : Finset V) :
    Commute (chargeSum ω q Z) (∑ x ∈ Λ, q i x) := by
  rw [chargeSum_eq]
  exact Commute.sum_left _ _ _ fun j _ ↦ (hq.commute_sum j i Z Λ).smul_left _

include hw hω

/-- **The gap of the leading term in a region** `Z` with `w |Z| ≤ K`, for coefficients that are
nonresonant up to the order `K`. -/
theorem hasGap_chargeSum {Z : Finset V} (hZ : w * #Z ≤ K) :
    GapAverage.HasGap (chargeSum ω q Z) Δ := by
  rw [chargeSum_eq]
  refine hasGap_sum (fun i ↦ hq.isSelfAdjoint_sum i Z) (fun i j ↦ hq.commute_sum i j Z Z)
    (fun i ↦ hq.hasIntegerSpectrum_sum i Z) fun g g' hg hg' hne ↦ ?_
  obtain ⟨k, hk, hkK⟩ := hq.exists_int hw hZ (fun i ↦ hg i (mem_univ i))
    fun i ↦ hg' i (mem_univ i)
  have h1 : ∑ i, ω i * g i - ∑ i, ω i * g' i = ∑ i, ω i * k i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hk, mul_sub]
  rw [h1]
  refine hω k (fun h0 ↦ hne (sub_eq_zero.mp ?_)) hkK
  rw [h1]
  simp [h0]

/-- **An operator in a region `Z` with `w |Z| ≤ K` that commutes with the leading term commutes with
every charge.** -/
theorem commute_of_nonresonant (hΔ : 0 < Δ) {Z Λ : Finset V} (hZ : w * #Z ≤ K) (hΛ : Z ⊆ Λ)
    {X : A} (hX : X ∈ 𝔄.region Z) (h : Commute (chargeSum ω q Λ) X) (i : ι) :
    Commute X (∑ x ∈ Λ, q i x) := by
  have h1 : Commute (chargeSum ω q Z) X := by
    have h2 := (hq.isCompatible_chargeSum ω).commute_sub hΛ X hX
    have h3 := h.symm.sub_right h2
    rw [sub_sub_cancel] at h3
    exact h3.symm
  rw [chargeSum_eq] at h1
  have h4 : Commute X (∑ x ∈ Z, q i x) := by
    refine commute_of_commute_sum (fun i ↦ hq.isSelfAdjoint_sum i Z)
      (fun i j ↦ hq.commute_sum i j Z Z) (fun i ↦ hq.hasIntegerSpectrum_sum i Z) (mem_univ i)
      (fun g g' hg hg' hgg ↦ ?_) h1.symm
    obtain ⟨k, hk, hkK⟩ := hq.exists_int hw hZ (fun i ↦ hg i (mem_univ i))
      fun i ↦ hg' i (mem_univ i)
    by_contra hne
    have h5 := hω k (fun h0 ↦ hne (sub_eq_zero.mp (by rw [← hk i, h0]; simp))) hkK
    have h6 : ∑ i, ω i * (k i : ℝ) = 0 := by
      rw [← sub_eq_zero.mpr hgg, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [hk, mul_sub]
    rw [h6, abs_zero] at h5
    exact absurd h5 (not_le.mpr hΔ)
  exact ((isCompatible_sum (hq.mem_region i)).commute hΛ hX h4.symm).symm

end IsChargeFamily

/-! ### The effective Hamiltonian and the conservation of every charge -/

namespace IsChargeFamily

variable [Fintype ι] {𝔄 : LocalNet ℂ V A} {q : ι → V → A}
  (hq : IsChargeFamily 𝔄 q) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {ω : ι → ℝ} {w Δ : ℝ}
  {R : ℕ} (hw : ∀ i x, ∀ μ ∈ spectrum ℝ (q i x), ∀ ν ∈ spectrum ℝ (q i x), |μ - ν| ≤ w)
  (hw0 : 0 ≤ w) (hω : NonresonantUpTo ω (w * R) Δ) (hΔ : 0 < Δ)

/-- **The splitting for several charges**: the average over the evolution generated by
`Σ_i ω_i Q_i` on the regions with at most `R` sites, and `𝒟_Z = 1` on the others. The constant is
`π / (2 Δ)`. -/
noncomputable def splitting : LocalBlockSplitting 𝔄 (chargeSum ω q) (Real.pi / (2 * Δ)) :=
  .gapOn hcl (hq.isCompatible_chargeSum ω) (hq.isSelfAdjoint_chargeSum ω) hΔ (fun Z ↦ #Z ≤ R)
    fun Z hZ ↦ hq.hasGap_chargeSum hw hω (by gcongr)

theorem isStar_splitting : (hq.splitting hcl hw hw0 hω hΔ).IsStar :=
  LocalBlockSplitting.isStar_gapOn _ _ _ _ _ _

/-- The operators that are kept on the regions with at most `R` sites commute with every charge. -/
theorem commute_of_splitting_diag_eq {Z Λ : Finset V} (hZ : #Z ≤ R) (hΛ : Z ⊆ Λ) {X : A}
    (hX : X ∈ 𝔄.region Z) (h : (hq.splitting hcl hw hw0 hω hΔ).diag Z X = X) (i : ι) :
    Commute X (∑ x ∈ Λ, q i x) :=
  hq.commute_of_nonresonant hw hω hΔ (by gcongr) hΛ hX
    (LocalBlockSplitting.commute_of_gapOn_diag_eq _ _ _ hΔ _ _ hZ hΛ hX h) i

variable [DecidableEq V] {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H)
  {κ₀ κ' lam : ℝ} {n : ℕ} (hHf : HasFiniteNorm κ₀ H) (hl : 0 < lam) (hκ' : 0 ≤ κ')
  (h : κ' < κ₀) (hn : 0 < n) (hlam : n * protectionScale H κ₀ κ' ≤ Δ * lam)
  (hR : n * Real.log 2 ≤ κ' * (R + 1))
include hq hcl hw hw0 hω hΔ hH hHs hHf hl hκ' h hn hlam hR

/-- **The effective Hamiltonian has all the symmetries.** Let `|Σ_i ω_i k_i| ≥ Δ > 0` for all
integer vectors `k ≠ 0` with `|k_i| ≤ w R`, `n ≥ 1`, `n λ₁ ≤ Δ λ` and `n ln 2 ≤ κ' (R + 1)`. There
are local self-adjoint potentials `D̂`, `W` and for every finite region `Λ` a unitary `Y_Λ` with
`Y_Λ (λ Σ_i ω_i Q_i + H_Λ) Y_Λ* = λ Σ_i ω_i Q_i + D̂_Λ + W_Λ`, where every term of `D̂` commutes
with every `Q_i`, `‖D̂‖_{κ'} ≤ 2 ‖H‖_{κ₀}` and `‖W‖_0 ≤ 4 · 2^{-n} ‖H‖_{κ₀}`. The transformation
moves every local potential `Φ` by at most `(λ₁ / (Δ λ)) ‖Φ‖_{κ₀}` in the norm of the rate `κ'`. The
static Hamiltonian of arXiv:1910.03584, lines 1495–1546. -/
theorem exists_unitaryOn :
    ∃ (Y : Finset V → A) (D' W : Finset V → A), (∀ Λ, Y Λ ∈ unitary A) ∧
      IsLocal 𝔄 D' ∧ IsLocal 𝔄 W ∧ star D' = D' ∧ star W = W ∧
      (∀ Λ, Y Λ * (lam • chargeSum ω q Λ + totalOn Λ H) * star (Y Λ) =
        lam • chargeSum ω q Λ + totalOn Λ D' + totalOn Λ W) ∧
      (∀ Z Λ, Z ⊆ Λ → ∀ i, Commute (D' Z) (∑ x ∈ Λ, q i x)) ∧
      NormLE κ' D' (2 * localNorm κ₀ H) ∧ NormLE 0 W (4 * (1 / 2) ^ n * localNorm κ₀ H) ∧
      ∀ Φ p, IsLocal 𝔄 Φ → NormLE κ₀ Φ p → ∃ Ψ, IsLocal 𝔄 Ψ ∧
        (∀ Λ, totalOn Λ Ψ = Y Λ * totalOn Λ Φ * star (Y Λ)) ∧
        NormLE κ' (Ψ - Φ) (protectionScale H κ₀ κ' / (Δ * lam) * p) := by
  set C := hq.splitting hcl hw hw0 hω hΔ with hC
  have hs' := scale_div_le_protectionScale hΔ (by field_simp) C.toLocalSplitting H h hl hHf
  have hs1 := mul_scale_le_of_protectionScale hΔ (by field_simp) C.toLocalSplitting H h hlam hHf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : C.scale H κ₀ κ' ≤ lam :=
    (le_mul_of_one_le_left (C.scale_nonneg h) hn1).trans hs1
  obtain ⟨h1, h2⟩ := localNorm_parts_le C.toLocalSplitting κ₀ H hHf
  have h3 := localNorm_nonneg κ₀ H
  obtain ⟨Y, D', V', hY, hD, hV, hDs, hVs, hconj, hdd, hVn, hDn, hΦ⟩ :=
    LocalBlockSplitting.exists_unitaryOn (hq.isStar_splitting hcl hw hw0 hω hΔ) hcl hH hHs .one
      hHf hl hκ' h hn hs1
  simp only [← hC] at hdd hVn hDn hΦ
  have hv := localNorm_nonneg κ₀ fun Z ↦ H Z - C.diag Z (H Z)
  have hDf : HasFiniteNorm κ₀ fun Z ↦ C.diag Z (H Z) :=
    (hHf.normLE.of_norm_le .one fun Z ↦
      (C.norm_diag_le Z _).trans_eq (one_mul _)).hasFiniteNorm
  have hDn' : NormLE κ' D' (2 * localNorm κ₀ H) := by
    have h4 := hDn.add (hDf.normLE.mono_rate .one h.le) .one
    rw [sub_add_cancel] at h4
    refine h4.mono ?_
    have h5 : C.scale H κ₀ κ' / (2 * lam) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    calc _ ≤ 1 / 2 * (2 * localNorm κ₀ H) + localNorm κ₀ H := by gcongr
      _ = _ := by ring
  refine ⟨Y, fun Z ↦ if #Z ≤ R then D' Z else 0, fun Z ↦ V' Z + if #Z ≤ R then 0 else D' Z, hY,
    fun Z ↦ ?_, fun Z ↦ ?_, funext fun Z ↦ ?_, funext fun Z ↦ ?_, fun Λ ↦ ?_,
    fun Z Λ hZΛ i ↦ ?_, ?_, ?_, fun Φ p hΦl hΦp ↦ ?_⟩
  · dsimp only
    split_ifs
    exacts [hD Z, zero_mem _]
  · dsimp only
    split_ifs
    exacts [add_mem (hV Z) (zero_mem _), add_mem (hV Z) (hD Z)]
  · rw [Pi.star_apply]
    split_ifs
    exacts [congrFun hDs Z, star_zero _]
  · rw [Pi.star_apply, star_add]
    refine congrArg₂ _ (congrFun hVs Z) ?_
    split_ifs
    exacts [star_zero _, congrFun hDs Z]
  · rw [hconj, add_assoc, add_assoc]
    congr 1
    simp only [totalOn, ← sum_add_distrib]
    refine sum_congr rfl fun Z _ ↦ ?_
    split_ifs
    · rw [add_zero]
    · rw [zero_add, add_comm]
  · dsimp only
    split_ifs with hZ
    · exact hq.commute_of_splitting_diag_eq hcl hw hw0 hω hΔ hZ hZΛ (hD Z) (hdd Z) i
    · exact Commute.zero_left _
  · refine hDn'.of_norm_le .one fun Z ↦ ?_
    split_ifs
    exacts [le_rfl, by simp]
  · have h4 : NormLE κ' (fun Z ↦ if #Z ≤ R then 0 else D' Z) (2 * localNorm κ₀ H) :=
      hDn'.of_norm_le .one fun Z ↦ by
        split_ifs
        exacts [by simp, le_rfl]
    have h5 := h4.exp_mul .one hκ' (m := R + 1) fun Z hZ ↦ ite_eq_left (Nat.lt_succ_iff.mp hZ)
    refine ((hVn.mono_rate .one hκ').add h5 .one).mono ?_
    have h6 := exp_neg_le_half_pow hR
    calc _ ≤ (1 / 2) ^ n * (2 * localNorm κ₀ H) + (1 / 2) ^ n * (2 * localNorm κ₀ H) := by
          gcongr
          push_cast
          rwa [sub_zero]
      _ = _ := by ring
  · obtain ⟨Ψ, h4, h5, h6⟩ := hΦ Φ p hΦl hΦp
    refine ⟨Ψ, h4, h5, fun x Λ ↦ (h6 x Λ).trans ?_⟩
    have := @NormLE.nonneg _ _ _ _ _ _ _ _ ⟨x⟩ hΦp
    gcongr

variable {b : ℝ}

/-- **Every charge is conserved for long times.** Let `|Σ_i ω_i k_i| ≥ Δ > 0` for all integer
vectors `k ≠ 0` with `|k_i| ≤ w R`, `n ≥ 1`, `n λ₁ ≤ Δ λ` and `n ln 2 ≤ κ' (R + 1)`. Then for every
charge `Q_i = Σ_x q_{i,x}` with `‖q_{i,x}‖ ≤ b`, every finite region `Λ` and every `t`,
`‖τ_t(Q_i) - Q_i‖ ≤ |Λ| b (2 e^{κ₀} λ₁ / (Δ λ) + 10 |t| 2^{-n} ‖H‖_{κ₀})`. -/
theorem norm_flow_charge_sub_le {i : ι} (hb : ∀ x, ‖q i x‖ ≤ b) (Λ : Finset V) (t : ℝ) :
    ‖flow (lam • chargeSum ω q Λ + totalOn Λ H) t (∑ x ∈ Λ, q i x) - ∑ x ∈ Λ, q i x‖ ≤
      #Λ * (b * (2 * Real.exp κ₀ * (protectionScale H κ₀ κ' / (Δ * lam)) +
        10 * |t| * (1 / 2) ^ n * localNorm κ₀ H)) := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [flow]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb x₀)
  set C := hq.splitting hcl hw hw0 hω hΔ with hC
  have hs' := scale_div_le_protectionScale hΔ (by field_simp) C.toLocalSplitting H h hl hHf
  have hs1 := mul_scale_le_of_protectionScale hΔ (by field_simp) C.toLocalSplitting H h hlam hHf
  obtain ⟨h1, h2⟩ := localNorm_parts_le C.toLocalSplitting κ₀ H hHf
  have h3 := localNorm_nonneg κ₀ H
  have hF : ∀ κ, localNorm κ (ofSites (q i)) ≤ Real.exp κ * b := fun κ ↦
    (normLE_ofSites hb κ).localNorm_le (by positivity)
  have h4 := LocalBlockSplitting.norm_flow_separated_charge_sub_le (P := fun _ ↦ True) (R := R)
    (Λ := Λ) (hq.isStar_splitting hcl hw hw0 hω hΔ) (hq.isSelfAdjoint_chargeSum ω Λ) hcl hH hHs hl
    hκ' h hn hs1 hHf (fun _ hZ ↦ absurd trivial hZ) (fun _ _ _ _ _ ↦ trivial)
    (isLocal_ofSites (hq.mem_region i)) (normLE_ofSites hb κ₀).hasFiniteNorm
    (by rw [totalOn_ofSites]; exact hq.commute_chargeSum ω i Λ Λ)
    (fun Z hZΛ _ hZR X hX hXd ↦ by
      rw [totalOn_ofSites]
      exact hq.commute_of_splitting_diag_eq hcl hw hw0 hω hΔ hZR hZΛ hX hXd i) t
  rw [totalOn_ofSites] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h5 := hF 0
  rw [Real.exp_zero, one_mul] at h5
  have h6 := exp_neg_le_half_pow hR
  have h7 := localNorm_nonneg κ₀ fun Z ↦ C.diag Z (H Z)
  have h8 := localNorm_nonneg κ₀ fun Z ↦ H Z - C.diag Z (H Z)
  have h9 := localNorm_nonneg 0 (ofSites (q i))
  have h10 := localNorm_nonneg κ₀ (ofSites (q i))
  have h11 : 0 ≤ C.scale H κ₀ κ' / lam := div_nonneg (C.scale_nonneg h) hl.le
  calc _ ≤ 2 * (protectionScale H κ₀ κ' / (Δ * lam)) * (Real.exp κ₀ * b) +
        2 * |t| * b * ((1 / 2) ^ n * (2 * localNorm κ₀ H) +
          (1 / 2) ^ n * (localNorm κ₀ H + 2 * localNorm κ₀ H)) := by
        gcongr
        exacts [mul_nonneg zero_le_two (h11.trans hs'), hF κ₀]
    _ = _ := by ring

omit hw0 hω hΔ hn hlam hR in
/-- **Conservation for a time that is a stretched exponential of `λ`.** Let the coefficients satisfy
the Diophantine condition `|Σ_i ω_i k_i| ≥ γ / ‖k‖^τ`, let the values of every `q_{i,x}` lie in an
interval of length `w > 0`, let `r` be an integer with `ln 2 ≤ κ' r`, and let `Λ₀ > 0` with
`λ₁ (w r)^τ ≤ γ Λ₀`. Then for `λ ≥ Λ₀`, every charge `Q_i` with `‖q_{i,x}‖ ≤ b` and every `t`,
`‖τ_t(Q_i) - Q_i‖ ≤ |Λ| b (4 e^{κ₀} (Λ₀ / λ)^{1 / (τ + 1)}
  + 20 |t| ‖H‖_{κ₀} exp (-ln 2 · (λ / Λ₀)^{1 / (τ + 1)}))`.
The exponent is that of arXiv:1910.03584, `eqn:nstar`, line 1302. -/
theorem norm_flow_charge_sub_le_of_diophantine {γ τ E₀ : ℝ} {r : ℕ} (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hωd : IsDiophantine ω γ τ) (hw1 : 0 < w) (hr : Real.log 2 ≤ κ' * r) (hE₀ : 0 < E₀)
    (hE : protectionScale H κ₀ κ' * (w * r) ^ τ ≤ γ * E₀) (hE₀l : E₀ ≤ lam) {i : ι}
    (hb : ∀ x, ‖q i x‖ ≤ b) (Λ : Finset V) (t : ℝ) :
    ‖flow (lam • chargeSum ω q Λ + totalOn Λ H) t (∑ x ∈ Λ, q i x) - ∑ x ∈ Λ, q i x‖ ≤
      #Λ * (b * (4 * Real.exp κ₀ * (E₀ / lam) ^ (τ + 1)⁻¹ + 20 * |t| * localNorm κ₀ H *
        Real.exp (-(Real.log 2 * (lam / E₀) ^ (τ + 1)⁻¹)))) := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [flow]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb x₀)
  have hτ1 : 0 < τ + 1 := by linarith
  have hr0 : 0 < r := by
    rcases r.eq_zero_or_pos with rfl | hr0
    · rw [Nat.cast_zero, mul_zero] at hr
      exact absurd hr (not_le.mpr (Real.log_pos one_lt_two))
    · exact hr0
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  set y : ℝ := (lam / E₀) ^ (τ + 1)⁻¹ with hy
  have hq1 : 1 ≤ lam / E₀ := (one_le_div hE₀).mpr hE₀l
  have hy1 : 1 ≤ y := Real.one_le_rpow hq1 (inv_nonneg.mpr hτ1.le)
  have hy0 : 0 < y := one_pos.trans_le hy1
  set n : ℕ := ⌊y⌋₊ with hn
  have hn0 : 0 < n := Nat.floor_pos.mpr hy1
  have hn0' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hny : (n : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyn : y < n + 1 := Nat.lt_floor_add_one y
  have hyτ : y ^ (τ + 1) = lam / E₀ := by
    rw [hy, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hτ1.ne', Real.rpow_one]
  have hK : 0 < w * (n * r : ℕ) := by
    push_cast
    positivity
  have hs := protectionScale_nonneg H h
  have hΔ' : 0 < γ / (w * (n * r : ℕ)) ^ τ := div_pos hγ (Real.rpow_pos_of_pos hK τ)
  have hlam' : n * protectionScale H κ₀ κ' ≤ γ / (w * (n * r : ℕ)) ^ τ * lam := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hK τ)]
    have h1 : (w * (n * r : ℕ)) ^ τ = (n : ℝ) ^ τ * (w * r) ^ τ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      ring
    calc n * protectionScale H κ₀ κ' * (w * (n * r : ℕ)) ^ τ =
          (n : ℝ) ^ (τ + 1) * (protectionScale H κ₀ κ' * (w * r) ^ τ) := by
          rw [h1, Real.rpow_add_one (by positivity)]
          ring
      _ ≤ y ^ (τ + 1) * (γ * E₀) := by gcongr
      _ = _ := by
          rw [hyτ]
          field_simp
  have hR' : n * Real.log 2 ≤ κ' * ((n * r : ℕ) + 1) := by
    push_cast
    nlinarith
  refine (hq.norm_flow_charge_sub_le hcl hw hw1.le (hωd.nonresonantUpTo hτ hK) hΔ' hH hHs hHf hl
    hκ' h hn0 hlam' hR' hb Λ t).trans ?_
  have h1 : protectionScale H κ₀ κ' / (γ / (w * (n * r : ℕ)) ^ τ * lam) ≤
      2 * (E₀ / lam) ^ (τ + 1)⁻¹ := by
    have h2 : (E₀ / lam) ^ (τ + 1)⁻¹ = y⁻¹ := by
      rw [hy, ← Real.inv_rpow (by positivity), inv_div]
    rw [h2, div_le_iff₀ (mul_pos hΔ' hl)]
    calc _ ≤ 2 * y⁻¹ * (n * protectionScale H κ₀ κ') := by
          rw [← mul_assoc]
          refine le_mul_of_one_le_left hs ?_
          rw [mul_assoc, inv_mul_eq_div, ← mul_div_assoc, one_le_div hy0]
          linarith
      _ ≤ _ := by gcongr
  have h3 : ((1 : ℝ) / 2) ^ n ≤ 2 * Real.exp (-(Real.log 2 * y)) := by
    rw [half_pow_eq_exp]
    nth_rw 2 [← Real.exp_log two_pos]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.log_pos one_lt_two]
  have h5 := localNorm_nonneg κ₀ H
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb0) (Nat.cast_nonneg _)
  calc _ ≤ 2 * Real.exp κ₀ * (2 * (E₀ / lam) ^ (τ + 1)⁻¹) +
        10 * |t| * (2 * Real.exp (-(Real.log 2 * y))) * localNorm κ₀ H := by gcongr
    _ = _ := by ring

end IsChargeFamily

end Charges

end ManyBody
