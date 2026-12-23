/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Powerset

/-!
# Potentials on a net of local algebras and their weighted norms

A potential on a net of local algebras over a finite set of sites `V` assigns to every region
`Z ⊆ V` an element `Φ_Z` of the algebra of that region; its operator is `Σ_Z Φ_Z`. The norm
```
‖Φ‖_κ = sup_x Σ_{Z ∋ x} e^{κ |Z|} ‖Φ_Z‖
```
measures the strength of the potential near a site and stays bounded when the number of sites
grows, although the norm of the operator does not. The commutator of two operators is the
operator of the potential
```
[Q, Φ]_Z = Σ_{Z₁ ∪ Z₂ = Z, Z₁ ∩ Z₂ ≠ ∅} [Q_{Z₁}, Φ_{Z₂}],
```
since terms of disjoint regions commute, and the weighted norms bound it with a loss of decay
rate, for `0 ≤ κ' < κ`:
```
‖[Q, Φ]‖_{κ'} ≤ 4 e^{-κ'} / (e (κ - κ')) ‖Q‖_κ ‖Φ‖_κ.
```

No geometry enters: the sites are an arbitrary finite set and the size of a region is its number
of sites. For a set of sites with an adjacency relation, potentials supported on connected regions
are preserved by the commutator (`SupportedOn.adPot`), so that the sums run over connected
regions as in the source.

This file mentions no gauge theory and belongs in QICLean.

Source: Abanin, De Roeck, Ho and Huveneers, arXiv:1509.05386
(`slowheating_nonperturbative_submitted.tex`), §"Locality and potentials", lines 658–684. The
commutator bound is implicit there; the source expands all orders at once by a cluster expansion.

## Main definitions

* `ManyBody.Potential.localNorm` — the norm `‖Φ‖_κ`.
* `ManyBody.Potential.IsLocal` — `Φ_Z` belongs to the algebra of `Z`.
* `ManyBody.Potential.total` — the operator `Σ_Z Φ_Z`.
* `ManyBody.Potential.adPot` — the potential of a commutator.

## Main results

* `ManyBody.Potential.total_adPot` — `Σ_Z [Q, Φ]_Z = [Σ_Z Q_Z, Σ_Z Φ_Z]`.
* `ManyBody.Potential.localNorm_adPot_le` — the bound of the commutator.
* `ManyBody.Potential.sum_card_mul_norm_le` — `Σ_Z |Z| ‖Φ_Z‖ ≤ |V| ‖Φ‖_0`.
-/

open Finset

namespace ManyBody

namespace Potential

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*}

/-- The operator `Σ_Z Φ_Z` of a potential. -/
def total [AddCommMonoid A] (Φ : Finset V → A) : A := ∑ Z, Φ Z

omit [DecidableEq V] in
theorem total_add [AddCommMonoid A] (Φ Ψ : Finset V → A) : total (Φ + Ψ) = total Φ + total Ψ :=
  sum_add_distrib

omit [DecidableEq V] in
theorem total_sub [AddCommGroup A] (Φ Ψ : Finset V → A) : total (Φ - Ψ) = total Φ - total Ψ :=
  sum_sub_distrib _ _

/-! ### The norm -/

section Norm

variable [NormedRing A]

/-- The strength of a potential at the site `x`: `Σ_{Z ∋ x} e^{κ |Z|} ‖Φ_Z‖`. -/
noncomputable def siteNorm (κ : ℝ) (Φ : Finset V → A) (x : V) : ℝ :=
  ∑ Z with x ∈ Z, Real.exp (κ * #Z) * ‖Φ Z‖

/-- **The norm `‖Φ‖_κ = sup_x Σ_{Z ∋ x} e^{κ |Z|} ‖Φ_Z‖`** of a potential. Source:
arXiv:1509.05386, lines 674–677. -/
noncomputable def localNorm (κ : ℝ) (Φ : Finset V → A) : ℝ :=
  ⨆ x, siteNorm κ Φ x

variable {κ κ' : ℝ} {Φ Ψ Q : Finset V → A}

theorem siteNorm_nonneg (κ : ℝ) (Φ : Finset V → A) (x : V) : 0 ≤ siteNorm κ Φ x :=
  sum_nonneg fun _ _ ↦ by positivity

theorem localNorm_nonneg (κ : ℝ) (Φ : Finset V → A) : 0 ≤ localNorm κ Φ :=
  Real.iSup_nonneg (siteNorm_nonneg κ Φ)

theorem siteNorm_le_localNorm (κ : ℝ) (Φ : Finset V → A) (x : V) :
    siteNorm κ Φ x ≤ localNorm κ Φ :=
  le_ciSup (Set.finite_range _).bddAbove x

theorem localNorm_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, siteNorm κ Φ x ≤ C) : localNorm κ Φ ≤ C :=
  Real.iSup_le h hC

/-- A potential whose terms are bounded by `c` times those of `Φ` has a norm at most `c ‖Φ‖_κ`. -/
theorem localNorm_le_mul {c : ℝ} (hc : 0 ≤ c) (h : ∀ Z, ‖Ψ Z‖ ≤ c * ‖Φ Z‖) :
    localNorm κ Ψ ≤ c * localNorm κ Φ :=
  localNorm_le (mul_nonneg hc (localNorm_nonneg _ _)) fun x ↦
    calc siteNorm κ Ψ x ≤ c * siteNorm κ Φ x := by
          rw [siteNorm, siteNorm, mul_sum]
          exact sum_le_sum fun Z _ ↦ by
            calc _ ≤ Real.exp (κ * #Z) * (c * ‖Φ Z‖) := by gcongr; exact h Z
              _ = _ := by ring
      _ ≤ c * localNorm κ Φ := mul_le_mul_of_nonneg_left (siteNorm_le_localNorm _ _ _) hc

theorem localNorm_le_of_norm_le (h : ∀ Z, ‖Ψ Z‖ ≤ ‖Φ Z‖) : localNorm κ Ψ ≤ localNorm κ Φ := by
  simpa using localNorm_le_mul (κ := κ) zero_le_one (fun Z ↦ by simpa using h Z)

theorem localNorm_add_le (κ : ℝ) (Φ Ψ : Finset V → A) :
    localNorm κ (Φ + Ψ) ≤ localNorm κ Φ + localNorm κ Ψ :=
  localNorm_le (add_nonneg (localNorm_nonneg _ _) (localNorm_nonneg _ _)) fun x ↦ by
    refine le_trans ?_ (add_le_add (siteNorm_le_localNorm κ Φ x) (siteNorm_le_localNorm κ Ψ x))
    rw [siteNorm, siteNorm, siteNorm, ← sum_add_distrib]
    exact sum_le_sum fun Z _ ↦ by
      rw [← mul_add]
      gcongr
      exact norm_add_le _ _

@[simp]
theorem localNorm_neg (κ : ℝ) (Φ : Finset V → A) : localNorm κ (-Φ) = localNorm κ Φ := by
  simp [localNorm, siteNorm]

theorem localNorm_sub_le (κ : ℝ) (Φ Ψ : Finset V → A) :
    localNorm κ (Φ - Ψ) ≤ localNorm κ Φ + localNorm κ Ψ := by
  rw [sub_eq_add_neg, ← localNorm_neg κ Ψ]
  exact localNorm_add_le _ _ _

@[simp]
theorem localNorm_zero (κ : ℝ) : localNorm κ (0 : Finset V → A) = 0 := by
  simp [localNorm, siteNorm]

/-- The norms increase with the decay rate. -/
theorem localNorm_mono (h : κ' ≤ κ) (Φ : Finset V → A) : localNorm κ' Φ ≤ localNorm κ Φ :=
  localNorm_le (localNorm_nonneg _ _) fun x ↦
    (sum_le_sum fun Z _ ↦ by gcongr).trans (siteNorm_le_localNorm κ Φ x)

/-- **Summing over all regions**: `Σ_Z |Z| ‖Φ_Z‖ ≤ |V| ‖Φ‖_0`. -/
theorem sum_card_mul_norm_le (Φ : Finset V → A) :
    ∑ Z, (#Z : ℝ) * ‖Φ Z‖ ≤ Fintype.card V * localNorm 0 Φ := by
  have h : ∑ Z, (#Z : ℝ) * ‖Φ Z‖ = ∑ x, siteNorm 0 Φ x := by
    simp only [siteNorm, zero_mul, Real.exp_zero, one_mul, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Z _ ↦ ?_
    simp
  rw [h, ← nsmul_eq_mul, ← card_univ]
  exact sum_le_card_nsmul _ _ _ fun x _ ↦ siteNorm_le_localNorm 0 Φ x

/-- The decay in the size of the regions: if `Φ_Z = 0` for `|Z| < m`, then
`‖Φ‖_{κ'} ≤ e^{-(κ - κ') m} ‖Φ‖_κ`. -/
theorem localNorm_le_exp_mul (h : κ' ≤ κ) {m : ℕ} (hm : ∀ Z : Finset V, #Z < m → Φ Z = 0) :
    localNorm κ' Φ ≤ Real.exp (-((κ - κ') * m)) * localNorm κ Φ :=
  localNorm_le (mul_nonneg (Real.exp_pos _).le (localNorm_nonneg _ _)) fun x ↦ by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (siteNorm_le_localNorm κ Φ x) (Real.exp_pos _).le)
    rw [siteNorm, siteNorm, mul_sum]
    refine sum_le_sum fun Z _ ↦ ?_
    rcases lt_or_ge (#Z) m with hZ | hZ
    · simp [hm Z hZ]
    · rw [← mul_assoc, ← Real.exp_add]
      gcongr
      have h1 : (m : ℝ) ≤ #Z := by exact_mod_cast hZ
      nlinarith

/-- The norm of the sum of the terms at a site. -/
theorem sum_norm_le_localNorm_zero (Φ : Finset V → A) (x : V) :
    ∑ Z with x ∈ Z, ‖Φ Z‖ ≤ localNorm 0 Φ := by
  simpa [siteNorm] using siteNorm_le_localNorm 0 Φ x

end Norm

/-! ### Local potentials -/

section Local

variable [Ring A] [Algebra ℂ A] (𝔄 : LocalNet ℂ V A)

/-- The terms of the potential are localized: `Φ_Z` belongs to the algebra of the region `Z`. -/
def IsLocal (Φ : Finset V → A) : Prop := ∀ Z, Φ Z ∈ 𝔄.region Z

/-- The potential vanishes on the regions that do not satisfy `P`. -/
def SupportedOn (P : Finset V → Prop) (Φ : Finset V → A) : Prop := ∀ Z, ¬P Z → Φ Z = 0

/-- **The potential of a commutator**:
`[Q, Φ]_Z = Σ_{Z₁ ∪ Z₂ = Z, Z₁ ∩ Z₂ ≠ ∅} [Q_{Z₁}, Φ_{Z₂}]`. Source: arXiv:1509.05386, lines
667–671. -/
def adPot (Q Φ : Finset V → A) (Z : Finset V) : A :=
  ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z, ⁅Q p.1, Φ p.2⁆

variable {𝔄} {Q Φ Ψ : Finset V → A}

omit [Fintype V] [DecidableEq V] in
theorem IsLocal.add (h : IsLocal 𝔄 Φ) (h' : IsLocal 𝔄 Ψ) : IsLocal 𝔄 (Φ + Ψ) :=
  fun Z ↦ add_mem (h Z) (h' Z)

omit [Fintype V] [DecidableEq V] in
theorem IsLocal.sub (h : IsLocal 𝔄 Φ) (h' : IsLocal 𝔄 Ψ) : IsLocal 𝔄 (Φ - Ψ) :=
  fun Z ↦ sub_mem (h Z) (h' Z)

theorem IsLocal.adPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) : IsLocal 𝔄 (adPot Q Φ) := by
  intro Z
  refine sum_mem fun p hp ↦ ?_
  obtain ⟨-, -, h⟩ := mem_filter.mp hp
  have h1 := 𝔄.mem_region_of_subset (h ▸ subset_union_left) (hQ p.1)
  have h2 := 𝔄.mem_region_of_subset (h ▸ subset_union_right) (hΦ p.2)
  rw [Ring.lie_def]
  exact sub_mem (mul_mem h1 h2) (mul_mem h2 h1)

/-- **The operator of the commutator is the commutator of the operators**, as terms of disjoint
regions commute. -/
theorem total_adPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) :
    total (Potential.adPot Q Φ) = ⁅total Q, total Φ⁆ := by
  have h1 : ⁅total Q, total Φ⁆ = ∑ p : Finset V × Finset V, ⁅Q p.1, Φ p.2⁆ := by
    rw [total, total, Ring.lie_def, sum_mul_sum, sum_mul_sum, Fintype.sum_prod_type,
      sum_comm (f := fun i j ↦ Φ i * Q j)]
    simp only [← sum_sub_distrib, Ring.lie_def]
  rw [h1, total]
  simp only [Potential.adPot, ← filter_filter]
  rw [sum_fiberwise, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs with h
  · exact ((𝔄.commute_of_disjoint h (hQ p.1) (hΦ p.2)).lie_eq).symm
  · rfl

omit [Algebra ℂ A] in
/-- Supports: if `P Z₁` and `R Z₂` imply `R (Z₁ ∪ Z₂)` for regions that meet, the commutator with a
potential supported on `P` preserves the potentials supported on `R`. Examples are `P = R` the
connected regions of a graph, and `R` the regions containing a given one. -/
theorem SupportedOn.adPot {P R : Finset V → Prop} (hQ : SupportedOn P Q) (hΦ : SupportedOn R Φ)
    (h : ∀ Z₁ Z₂, P Z₁ → R Z₂ → ¬Disjoint Z₁ Z₂ → R (Z₁ ∪ Z₂)) :
    SupportedOn R (Potential.adPot Q Φ) := by
  intro Z hZ
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨-, hd, rfl⟩ := mem_filter.mp hp
  by_cases h1 : P p.1
  · by_cases h2 : R p.2
    · exact absurd (h _ _ h1 h2 hd) hZ
    · rw [hΦ _ h2, Ring.lie_def, mul_zero, zero_mul, sub_zero]
  · rw [hQ _ h1, Ring.lie_def, mul_zero, zero_mul, sub_zero]

omit [Algebra ℂ A] in
/-- The commutator has no term on the empty region. -/
theorem adPot_empty : Potential.adPot Q Φ ∅ = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨-, hd, h⟩ := mem_filter.mp hp
  rw [union_eq_empty] at h
  exact absurd (h.1 ▸ disjoint_empty_left _) hd

end Local

/-! ### The bound of the commutator -/

section Bound

variable [NormedRing A] {κ κ' : ℝ} {Q Φ : Finset V → A}

/-- `t e^{-ct} ≤ (e c)⁻¹` in the form used for the loss of decay rate. -/
theorem mul_exp_le {c t : ℝ} (hc : 0 < c) :
    t ≤ (Real.exp 1 * c)⁻¹ * Real.exp (c * t) := by
  have h := Real.add_one_le_exp (c * t - 1)
  rw [sub_add_cancel, Real.exp_sub] at h
  rw [← mul_le_mul_iff_right₀ hc]
  calc c * t ≤ Real.exp (c * t) / Real.exp 1 := h
    _ = c * ((Real.exp 1 * c)⁻¹ * Real.exp (c * t)) := by
      have := Real.exp_pos 1
      field_simp

/-- Summing over the regions that meet `Z₂` is bounded by summing over the regions containing `y`,
for every `y ∈ Z₂`. -/
theorem sum_not_disjoint_le_sum {f : Finset V → ℝ} (hf : ∀ Z, 0 ≤ f Z) (Z₂ : Finset V) :
    ∑ Z₁ with ¬Disjoint Z₁ Z₂, f Z₁ ≤ ∑ y ∈ Z₂, ∑ Z₁ with y ∈ Z₁, f Z₁ := by
  have h0 : ∀ Z₁ y, 0 ≤ if y ∈ Z₁ then f Z₁ else 0 := fun Z₁ y ↦ by
    split_ifs
    exacts [hf Z₁, le_rfl]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun Z₁ _ ↦ ?_
  by_cases h : Disjoint Z₁ Z₂
  · simpa [h] using sum_nonneg fun y (_ : y ∈ Z₂) ↦ h0 Z₁ y
  · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h
    refine le_trans (by simp [hy, h]) (single_le_sum (fun z _ ↦ h0 Z₁ z) hy')

/-- Summing over the pairs of regions that meet, with `x` in the second:
`Σ_{Z₂ ∋ x} Σ_{Z₁ ∩ Z₂ ≠ ∅} f(Z₁) g(Z₂) ≤ F Σ_{Z₂ ∋ x} |Z₂| g(Z₂)` if `Σ_{Z₁ ∋ y} f(Z₁) ≤ F` for
every `y`. -/
theorem sum_not_disjoint_le {f g : Finset V → ℝ} (hf : ∀ Z, 0 ≤ f Z) (hg : ∀ Z, 0 ≤ g Z) {F : ℝ}
    (hF : ∀ y, ∑ Z with y ∈ Z, f Z ≤ F) (x : V) :
    ∑ Z₂ with x ∈ Z₂, ∑ Z₁ with ¬Disjoint Z₁ Z₂, f Z₁ * g Z₂ ≤
      F * ∑ Z₂ with x ∈ Z₂, (#Z₂ : ℝ) * g Z₂ := by
  rw [mul_sum]
  refine sum_le_sum fun Z₂ _ ↦ ?_
  rw [← sum_mul]
  have h1 := sum_not_disjoint_le_sum hf Z₂
  have h2 : ∑ y ∈ Z₂, ∑ Z₁ with y ∈ Z₁, f Z₁ ≤ #Z₂ * F := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y _ ↦ hF y
  calc _ ≤ #Z₂ * F * g Z₂ := mul_le_mul_of_nonneg_right (h1.trans h2) (hg Z₂)
    _ = _ := by ring

theorem norm_adPot_le (Q Φ : Finset V → A) (Z : Finset V) :
    ‖adPot Q Φ Z‖ ≤
      ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z,
        2 * (‖Q p.1‖ * ‖Φ p.2‖) := by
  refine norm_sum_le_of_le _ fun p _ ↦ ?_
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le (Q p.1) (Φ p.2), norm_mul_le (Φ p.2) (Q p.1),
    mul_comm ‖Φ p.2‖ ‖Q p.1‖]

/-- **The commutator of two potentials, with a loss of decay rate**: for `0 ≤ κ' < κ`,
`‖[Q, Φ]‖_{κ'} ≤ 4 e^{-κ'} / (e (κ - κ')) ‖Q‖_κ ‖Φ‖_κ`. -/
theorem localNorm_adPot_le (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A) :
    localNorm κ' (adPot Q Φ) ≤
      4 * Real.exp (-κ') / (Real.exp 1 * (κ - κ')) * (localNorm κ Q * localNorm κ Φ) := by
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 := localNorm_nonneg κ Q
  have hΦ0 := localNorm_nonneg κ Φ
  refine localNorm_le (by positivity) fun x ↦ ?_
  set f : Finset V → ℝ := fun Z ↦ Real.exp (κ' * #Z) * ‖Q Z‖ with hf
  set g : Finset V → ℝ := fun Z ↦ Real.exp (κ' * #Z) * ‖Φ Z‖ with hg
  have hf0 : ∀ Z, 0 ≤ f Z := fun Z ↦ by positivity
  have hg0 : ∀ Z, 0 ≤ g Z := fun Z ↦ by positivity
  have hF : ∀ y, ∑ Z with y ∈ Z, f Z ≤ localNorm κ Q := fun y ↦
    (siteNorm_le_localNorm κ' Q y).trans (localNorm_mono h.le Q)
  have hG : ∀ y, ∑ Z with y ∈ Z, g Z ≤ localNorm κ Φ := fun y ↦
    (siteNorm_le_localNorm κ' Φ y).trans (localNorm_mono h.le Φ)
  have hcard : ∀ (Ψ : Finset V → A), ∑ Z with x ∈ Z, (#Z : ℝ) * (Real.exp (κ' * #Z) * ‖Ψ Z‖) ≤
      (Real.exp 1 * (κ - κ'))⁻¹ * localNorm κ Ψ := fun Ψ ↦ by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (siteNorm_le_localNorm κ Ψ x) (by positivity))
    rw [siteNorm, mul_sum]
    refine sum_le_sum fun Z _ ↦ ?_
    have h1 := mul_exp_le (t := (#Z : ℝ)) hδ
    calc (#Z : ℝ) * (Real.exp (κ' * #Z) * ‖Ψ Z‖)
        ≤ ((Real.exp 1 * (κ - κ'))⁻¹ * Real.exp ((κ - κ') * #Z)) *
          (Real.exp (κ' * #Z) * ‖Ψ Z‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.exp 1 * (κ - κ'))⁻¹ * (Real.exp ((κ - κ') * #Z + κ' * #Z) * ‖Ψ Z‖) := by
          rw [Real.exp_add]
          ring
      _ = _ := by
          congr 3
          ring
  -- the pairs of regions, one of which contains `x`
  have hpair : siteNorm κ' (adPot Q Φ) x ≤ 2 * Real.exp (-κ') *
      (∑ Z₂ with x ∈ Z₂, ∑ Z₁ with ¬Disjoint Z₁ Z₂, f Z₁ * g Z₂ +
        ∑ Z₁ with x ∈ Z₁, ∑ Z₂ with ¬Disjoint Z₂ Z₁, g Z₂ * f Z₁) := by
    have e1 : ∑ Z₂ with x ∈ Z₂, ∑ Z₁ with ¬Disjoint Z₁ Z₂, f Z₁ * g Z₂ =
        ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2,
          if x ∈ p.2 then f p.1 * g p.2 else 0 := by
      rw [sum_filter, sum_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun Z₂ _ ↦ ?_
      split_ifs with hx
      · rw [sum_filter]
      · simp
    have e2 : ∑ Z₁ with x ∈ Z₁, ∑ Z₂ with ¬Disjoint Z₂ Z₁, g Z₂ * f Z₁ =
        ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2,
          if x ∈ p.1 then f p.1 * g p.2 else 0 := by
      rw [sum_filter, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun Z₁ _ ↦ ?_
      split_ifs with hx
      · rw [sum_filter]
        refine sum_congr rfl fun Z₂ _ ↦ ?_
        simp only [disjoint_comm, mul_comm]
      · simp
    rw [e1, e2, ← sum_add_distrib, mul_sum]
    calc siteNorm κ' (adPot Q Φ) x
        ≤ ∑ Z with x ∈ Z, ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z,
            Real.exp (κ' * #Z) * (2 * (‖Q p.1‖ * ‖Φ p.2‖)) := by
          refine sum_le_sum fun Z _ ↦ ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (norm_adPot_le Q Φ Z) (Real.exp_pos _).le
      _ = ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2,
            if x ∈ p.1 ∪ p.2 then
              Real.exp (κ' * #(p.1 ∪ p.2)) * (2 * (‖Q p.1‖ * ‖Φ p.2‖)) else 0 := by
          simp only [← filter_filter]
          rw [← sum_fiberwise (g := fun p : Finset V × Finset V ↦ p.1 ∪ p.2)
            (s := univ.filter fun p : Finset V × Finset V ↦ ¬Disjoint p.1 p.2), sum_filter]
          refine sum_congr rfl fun Z _ ↦ ?_
          split_ifs with hx
          · refine sum_congr rfl fun p hp ↦ ?_
            rw [(mem_filter.mp hp).2, ite_eq_left hx]
          · refine (sum_eq_zero fun p hp ↦ ?_).symm
            rw [(mem_filter.mp hp).2, ite_eq_right hx]
      _ ≤ _ := by
          refine sum_le_sum fun p hp ↦ ?_
          have hd := (mem_filter.mp hp).2
          have hkey : Real.exp (κ' * #(p.1 ∪ p.2)) * (2 * (‖Q p.1‖ * ‖Φ p.2‖)) ≤
              2 * Real.exp (-κ') * (f p.1 * g p.2) := by
            have hc : (#(p.1 ∪ p.2) : ℝ) ≤ #p.1 + #p.2 - 1 := by
              have h1 := card_union_add_card_inter p.1 p.2
              have h2 : 0 < #(p.1 ∩ p.2) := by
                rw [card_pos, ← ne_empty_iff_nonempty]
                exact fun h ↦ hd (disjoint_iff_inter_eq_empty.mpr h)
              have h3 : (#(p.1 ∪ p.2) : ℝ) + #(p.1 ∩ p.2) = #p.1 + #p.2 := by exact_mod_cast h1
              have h4 : (1 : ℝ) ≤ #(p.1 ∩ p.2) := by exact_mod_cast h2
              linarith
            have he : Real.exp (κ' * #(p.1 ∪ p.2)) ≤
                Real.exp (-κ') * Real.exp (κ' * #p.1) * Real.exp (κ' * #p.2) := by
              rw [← Real.exp_add, ← Real.exp_add]
              gcongr
              nlinarith
            calc _ ≤ Real.exp (-κ') * Real.exp (κ' * #p.1) * Real.exp (κ' * #p.2) *
                  (2 * (‖Q p.1‖ * ‖Φ p.2‖)) := by gcongr
              _ = _ := by rw [hf, hg]; ring
          have hfg : 0 ≤ f p.1 * g p.2 := mul_nonneg (hf0 _) (hg0 _)
          have hc0 : 0 ≤ 2 * Real.exp (-κ') := by positivity
          have hp := mul_nonneg hc0 hfg
          rw [mul_add]
          by_cases h1 : x ∈ p.1 <;> by_cases h2 : x ∈ p.2 <;>
            simp only [mem_union, h1, h2, or_true, or_false, ite_true, ite_false,
              mul_zero, add_zero, zero_add, le_refl] <;> linarith
  have s1 := (sum_not_disjoint_le hf0 hg0 hF x).trans
    (mul_le_mul_of_nonneg_left (hcard Φ) hQ0)
  have s2 := (sum_not_disjoint_le hg0 hf0 hG x).trans
    (mul_le_mul_of_nonneg_left (hcard Q) hΦ0)
  calc siteNorm κ' (adPot Q Φ) x
      ≤ 2 * Real.exp (-κ') * (localNorm κ Q * ((Real.exp 1 * (κ - κ'))⁻¹ * localNorm κ Φ) +
          localNorm κ Φ * ((Real.exp 1 * (κ - κ'))⁻¹ * localNorm κ Q)) :=
        hpair.trans (mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity))
    _ = _ := by
        rw [div_eq_mul_inv]
        ring

/-- **The norm of a commutator of two potentials**, without loss of decay rate:
`‖[Σ_Z Q_Z, Σ_Z Φ_Z]‖ ≤ 2 |V| ‖Q‖_0 ‖Φ‖_0`. Source: arXiv:1509.05386, lines 1149–1153. -/
theorem norm_lie_total_le [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) :
    ‖⁅total Q, total Φ⁆‖ ≤ 2 * Fintype.card V * (localNorm 0 Q * localNorm 0 Φ) := by
  rw [← total_adPot hQ hΦ, total]
  have h1 : ∑ Z, ‖adPot Q Φ Z‖ ≤
      ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2, 2 * (‖Q p.1‖ * ‖Φ p.2‖) := by
    refine (sum_le_sum fun Z _ ↦ norm_adPot_le Q Φ Z).trans_eq ?_
    simp only [← filter_filter]
    rw [sum_fiberwise]
  have h2 : ∑ p : Finset V × Finset V with ¬Disjoint p.1 p.2, 2 * (‖Q p.1‖ * ‖Φ p.2‖) ≤
      ∑ Z₁, 2 * ‖Q Z₁‖ * (#Z₁ * localNorm 0 Φ) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_le_sum fun Z₁ _ ↦ ?_
    have h3 : ∑ Z₂ with ¬Disjoint Z₁ Z₂, ‖Φ Z₂‖ ≤ ∑ y ∈ Z₁, ∑ Z₂ with y ∈ Z₂, ‖Φ Z₂‖ := by
      simpa only [disjoint_comm] using sum_not_disjoint_le_sum (fun Z ↦ norm_nonneg (Φ Z)) Z₁
    have h4 : ∑ y ∈ Z₁, ∑ Z₂ with y ∈ Z₂, ‖Φ Z₂‖ ≤ #Z₁ * localNorm 0 Φ := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y _ ↦ sum_norm_le_localNorm_zero Φ y
    calc _ = 2 * ‖Q Z₁‖ * ∑ Z₂ with ¬Disjoint Z₁ Z₂, ‖Φ Z₂‖ := by
          rw [mul_sum, sum_filter]
          exact sum_congr rfl fun Z₂ _ ↦ by split_ifs <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
  calc _ ≤ ∑ Z, ‖adPot Q Φ Z‖ := norm_sum_le _ _
    _ ≤ ∑ Z₁, 2 * ‖Q Z₁‖ * (#Z₁ * localNorm 0 Φ) := h1.trans h2
    _ = 2 * localNorm 0 Φ * ∑ Z₁, (#Z₁ : ℝ) * ‖Q Z₁‖ := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * localNorm 0 Φ * (Fintype.card V * localNorm 0 Q) :=
        mul_le_mul_of_nonneg_left (sum_card_mul_norm_le Q)
          (mul_nonneg zero_le_two (localNorm_nonneg _ _))
    _ = _ := by ring

end Bound

end Potential

end ManyBody
