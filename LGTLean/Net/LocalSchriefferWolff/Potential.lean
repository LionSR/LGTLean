/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset

/-!
# Potentials on a net of local algebras and their weighted norms

A potential on a net of local algebras over a set of sites `V`, **finite or infinite**, assigns to
every finite region `Z ⊆ V` an element `Φ_Z` of the algebra of that region. It stands for the
formal sum `Σ_Z Φ_Z`. The norm
```
‖Φ‖_{κ, u} = sup_x Σ_{Z ∋ x} u(Z) e^{κ |Z|} ‖Φ_Z‖
```
measures the strength of the potential near a site. It stays bounded when the number of sites
grows, and it is finite for the usual interactions on an infinite lattice, although `Σ_Z Φ_Z` does
not converge there. The commutator of two formal sums is the formal sum of the potential
```
[Q, Φ]_Z = Σ_{Z₁ ∪ Z₂ = Z, Z₁ ∩ Z₂ ≠ ∅} [Q_{Z₁}, Φ_{Z₂}],
```
a finite sum for every `Z`, since terms of disjoint regions commute. The weighted norms bound it
with a loss of the rate `κ`, for `0 ≤ κ' < κ`:
```
‖[Q, Φ]‖_{κ', u} ≤ 4 e^{-κ'} / (e (κ - κ')) ‖Q‖_{κ, u} ‖Φ‖_{κ, u}.
```

**Operators.** The operator of `Φ` in a finite region `Λ` is `Φ_Λ = Σ_{Z ⊆ Λ} Φ_Z` (`totalOn`). For
every finite `Λ`, and without a condition on `V`, the map `Φ ↦ Φ_Λ` sends the commutator of
potentials to the commutator of operators (`totalOn_adPot`). A finite system is the case `Λ = V`
(`total`).

**The weight** `u ≥ 1` is submultiplicative on regions that meet (`IsWeight`). It is *not*
weakened by the commutator: only the exponential in the *number of sites* `|Z|` is, since a region
`Z₂` meets the regions through each of its `|Z₂|` sites. Hence every decay in the diameter that is
submultiplicative is preserved without a loss:

* `u = 1`, the default, is the norm of the source;
* `u(Z) = e^{μ diam Z}` measures an exponential decay in the diameter;
* `u(Z) = (1 + diam Z)^p` measures a power law. For two-body terms the factor `e^{2 κ}` is a
  constant, so that interactions `|x - y|^{-α}` on `ℤ^d` are covered for `α > p + d`.

A general weight `w(Z) ≥ e^{κ |Z|}`, and terms on a bounded number of sites with any decay in the
diameter, are reduced to this norm in `LGTLean.Net.LocalSchriefferWolff.Weights`.

The exponential in the number of sites cannot be replaced by a weaker function of `|Z|`: the bound
uses `|Z| w_{κ'}(Z) ≤ w_κ(Z) / (e (κ - κ'))` for a family of weights `w_κ`, and if this holds for
all pairs of rates, then a division of the interval of the rates into `m` equal parts gives
`w_κ(Z) ≥ (e (κ - κ') |Z| / m)^m w_{κ'}(Z)`, which for `m ≈ (κ - κ') |Z|` is `e^{(κ - κ') |Z|}`.
For a power law in the number of sites every commutator costs one power, and only a fixed number of
nested commutators can be bounded.

No other geometry enters: the sites are an arbitrary set. For a set of sites with an adjacency
relation, potentials supported on connected regions are preserved by the commutator
(`SupportedOn.adPot`), so that the sums run over connected regions as in the source.

**Finite norms.** The norm is a real number; it is meaningless if the supremum is infinite.
`NormLE κ Φ C u` states that all finite partial sums are at most `C`, and `HasFiniteNorm κ Φ u` that
there is such a `C`. The bounds are proved for `NormLE`. The corollaries for `localNorm` need finite
norms; on a finite set of sites this hypothesis is filled in automatically.

This file mentions no gauge theory and belongs in QICLean.

Source: Abanin, De Roeck, Ho and Huveneers, arXiv:1509.05386
(`slowheating_nonperturbative_submitted.tex`), §"Locality and potentials", lines 658–684, for a
finite system and `u = 1`. The commutator bound is implicit there; the source expands all orders at
once by a cluster expansion.

## Main definitions

* `ManyBody.IsWeight` — submultiplicative weights.
* `ManyBody.Potential.NormLE`, `ManyBody.Potential.HasFiniteNorm`,
  `ManyBody.Potential.localNorm` — the norm `‖Φ‖_{κ, u}`.
* `ManyBody.Potential.IsLocal` — `Φ_Z` belongs to the algebra of `Z`.
* `ManyBody.Potential.totalOn`, `ManyBody.Potential.total` — the operators `Σ_{Z ⊆ Λ} Φ_Z` and
  `Σ_Z Φ_Z`.
* `ManyBody.Potential.adPot` — the potential of a commutator.

## Main results

* `ManyBody.Potential.totalOn_adPot` — `[Q, Φ]_Λ = [Q_Λ, Φ_Λ]`.
* `ManyBody.Potential.NormLE.adPot`, `ManyBody.Potential.localNorm_adPot_le` — the bound of the
  commutator.
* `ManyBody.Potential.NormLE.sum_card_mul_norm_le` — `Σ_{Z ⊆ Λ} |Z| ‖Φ_Z‖ ≤ |Λ| ‖Φ‖_0`.
-/

open Finset

namespace ManyBody

/-- **A weight of finite regions**: `u ≥ 1` and `u(Z ∪ W) ≤ u(Z) u(W)` for regions that meet.
Examples are `1`, `e^{μ diam Z}` and `(1 + diam Z)^p`. -/
structure IsWeight {V : Type*} [DecidableEq V] (u : Finset V → ℝ) : Prop where
  /-- The weight is at least one. -/
  one_le : ∀ Z, 1 ≤ u Z
  /-- The weight is submultiplicative on regions that meet. -/
  union_le : ∀ Z W, ¬Disjoint Z W → u (Z ∪ W) ≤ u Z * u W

namespace IsWeight

variable {V : Type*} [DecidableEq V] {u u' : Finset V → ℝ}

theorem one : IsWeight (1 : Finset V → ℝ) := ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩

theorem nonneg (hu : IsWeight u) (Z : Finset V) : 0 ≤ u Z := zero_le_one.trans (hu.one_le Z)

theorem mul (hu : IsWeight u) (hu' : IsWeight u') : IsWeight (u * u') where
  one_le Z := one_le_mul_of_one_le_of_one_le (hu.one_le Z) (hu'.one_le Z)
  union_le Z W h := by
    calc u (Z ∪ W) * u' (Z ∪ W) ≤ u Z * u W * (u' Z * u' W) :=
          mul_le_mul (hu.union_le Z W h) (hu'.union_le Z W h) (hu'.nonneg _)
            (mul_nonneg (hu.nonneg _) (hu.nonneg _))
      _ = _ := by simp only [Pi.mul_apply]; ring

/-- `e^{μ d(Z)}` is a weight if `d ≥ 0` is subadditive on regions that meet, such as the
diameter. -/
theorem exp {d : Finset V → ℝ} (hd : ∀ Z, 0 ≤ d Z)
    (h : ∀ Z W, ¬Disjoint Z W → d (Z ∪ W) ≤ d Z + d W) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsWeight fun Z ↦ Real.exp (μ * d Z) where
  one_le Z := Real.one_le_exp (mul_nonneg hμ (hd Z))
  union_le Z W hZ := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h Z W hZ) hμ)

/-- `(1 + d(Z))^p` is a weight if `d ≥ 0` is subadditive on regions that meet, such as the
diameter: power laws need no loss of the exponent. -/
theorem one_add_rpow {d : Finset V → ℝ} (hd : ∀ Z, 0 ≤ d Z)
    (h : ∀ Z W, ¬Disjoint Z W → d (Z ∪ W) ≤ d Z + d W) {p : ℝ} (hp : 0 ≤ p) :
    IsWeight fun Z ↦ (1 + d Z) ^ p where
  one_le Z := Real.one_le_rpow (by linarith [hd Z]) hp
  union_le Z W hZ := by
    have h1 := hd Z
    have h2 := hd W
    have h3 := hd (Z ∪ W)
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp
    nlinarith [h Z W hZ, mul_nonneg h1 h2]

end IsWeight

/-- Closes a goal `IsWeight u` by a hypothesis or for the weight `1`. -/
macro "region_weight" : tactic => `(tactic| first | assumption | exact ManyBody.IsWeight.one)

namespace Potential

variable {V : Type*} {A : Type*}

/-! ### Operators -/

/-- **The operator of a potential in the finite region `Λ`**: `Φ_Λ = Σ_{Z ⊆ Λ} Φ_Z`. -/
def totalOn [AddCommMonoid A] (Λ : Finset V) (Φ : Finset V → A) : A := ∑ Z ∈ Λ.powerset, Φ Z

/-- The operator `Σ_Z Φ_Z` of a potential on a finite set of sites. -/
def total [Fintype V] [AddCommMonoid A] (Φ : Finset V → A) : A := ∑ Z, Φ Z

theorem totalOn_univ [Fintype V] [AddCommMonoid A] (Φ : Finset V → A) :
    totalOn univ Φ = total Φ := by
  rw [totalOn, powerset_univ, total]

theorem totalOn_add [AddCommMonoid A] (Λ : Finset V) (Φ Ψ : Finset V → A) :
    totalOn Λ (Φ + Ψ) = totalOn Λ Φ + totalOn Λ Ψ :=
  sum_add_distrib

theorem totalOn_neg [AddCommGroup A] (Λ : Finset V) (Φ : Finset V → A) :
    totalOn Λ (-Φ) = -totalOn Λ Φ :=
  sum_neg_distrib _

theorem totalOn_star [AddCommMonoid A] [StarAddMonoid A] (Λ : Finset V) (Φ : Finset V → A) :
    totalOn Λ (star Φ) = star (totalOn Λ Φ) :=
  (star_sum _ _).symm

theorem isSelfAdjoint_totalOn [AddCommMonoid A] [StarAddMonoid A] {Φ : Finset V → A}
    (hΦ : star Φ = Φ) (Λ : Finset V) : IsSelfAdjoint (totalOn Λ Φ) := by
  rw [IsSelfAdjoint, ← totalOn_star, hΦ]

theorem isSelfAdjoint_total [Fintype V] [AddCommMonoid A] [StarAddMonoid A] {Φ : Finset V → A}
    (hΦ : star Φ = Φ) : IsSelfAdjoint (total Φ) := by
  simpa only [totalOn_univ] using isSelfAdjoint_totalOn hΦ univ

theorem totalOn_sub [AddCommGroup A] (Λ : Finset V) (Φ Ψ : Finset V → A) :
    totalOn Λ (Φ - Ψ) = totalOn Λ Φ - totalOn Λ Ψ :=
  sum_sub_distrib _ _

theorem total_add [Fintype V] [AddCommMonoid A] (Φ Ψ : Finset V → A) :
    total (Φ + Ψ) = total Φ + total Ψ :=
  sum_add_distrib

theorem total_sub [Fintype V] [AddCommGroup A] (Φ Ψ : Finset V → A) :
    total (Φ - Ψ) = total Φ - total Ψ :=
  sum_sub_distrib _ _

/-! ### The norm -/

section Norm

variable [DecidableEq V] [NormedRing A]

/-- **All finite partial sums of the norm are at most `C`**:
`Σ_{x ∈ Z ⊆ Λ} u(Z) e^{κ |Z|} ‖Φ_Z‖ ≤ C` for every site `x` and every finite region `Λ`. -/
def NormLE (κ : ℝ) (Φ : Finset V → A) (C : ℝ) (u : Finset V → ℝ := 1) : Prop :=
  ∀ (x : V) (Λ : Finset V), ∑ Z ∈ Λ.powerset with x ∈ Z, u Z * (Real.exp (κ * #Z) * ‖Φ Z‖) ≤ C

/-- The norm `‖Φ‖_{κ, u}` is finite. -/
def HasFiniteNorm (κ : ℝ) (Φ : Finset V → A) (u : Finset V → ℝ := 1) : Prop := ∃ C, NormLE κ Φ C u

omit [DecidableEq V] in
/-- The strength of a potential at the site `x`: `Σ_{Z ∋ x} u(Z) e^{κ |Z|} ‖Φ_Z‖`. -/
noncomputable def siteNorm (κ : ℝ) (Φ : Finset V → A) (x : V) (u : Finset V → ℝ := 1) : ℝ :=
  ∑' Z : {Z : Finset V // x ∈ Z}, u Z * (Real.exp (κ * #Z.val) * ‖Φ Z‖)

omit [DecidableEq V] in
/-- **The norm `‖Φ‖_{κ, u} = sup_x Σ_{Z ∋ x} u(Z) e^{κ |Z|} ‖Φ_Z‖`** of a potential, with `u = 1` by
default. Source: arXiv:1509.05386, lines 674–677. -/
noncomputable def localNorm (κ : ℝ) (Φ : Finset V → A) (u : Finset V → ℝ := 1) : ℝ :=
  ⨆ x, siteNorm κ Φ x u

variable {κ κ' C C' : ℝ} {Φ Ψ Q : Finset V → A} {u : Finset V → ℝ}

namespace NormLE

/-- Partial sums over any finite family of regions containing `x`. -/
theorem sum_le (h : NormLE κ Φ C u) (hu : IsWeight u) (x : V) (F : Finset (Finset V))
    (hF : ∀ Z ∈ F, x ∈ Z) : ∑ Z ∈ F, u Z * (Real.exp (κ * #Z) * ‖Φ Z‖) ≤ C := by
  refine (sum_le_sum_of_subset_of_nonneg (fun Z hZ ↦ ?_) fun Z _ _ ↦
    mul_nonneg (hu.nonneg Z) (by positivity)).trans (h x (F.biUnion id))
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_biUnion_of_mem id hZ), hF Z hZ⟩

theorem hasFiniteNorm (h : NormLE κ Φ C u) : HasFiniteNorm κ Φ u := ⟨C, h⟩

theorem mono (h : NormLE κ Φ C u) (hC : C ≤ C') : NormLE κ Φ C' u := fun x Λ ↦ (h x Λ).trans hC

theorem nonneg [Nonempty V] (h : NormLE κ Φ C u) : 0 ≤ C := by
  obtain ⟨x⟩ := ‹Nonempty V›
  simpa [filter_singleton] using h x ∅

theorem summable (h : NormLE κ Φ C u) (hu : IsWeight u) (x : V) :
    Summable fun Z : {Z : Finset V // x ∈ Z} ↦ u Z * (Real.exp (κ * #Z.val) * ‖Φ Z‖) :=
  summable_of_sum_le (fun Z ↦ mul_nonneg (hu.nonneg Z) (by positivity)) fun F ↦ by
    have h1 := h.sum_le hu x (F.map ⟨_, Subtype.val_injective⟩) (by simp +contextual)
    rwa [sum_map] at h1

theorem siteNorm_le (h : NormLE κ Φ C u) (hu : IsWeight u) (x : V) : siteNorm κ Φ x u ≤ C :=
  Real.tsum_le_of_sum_le (fun Z ↦ mul_nonneg (hu.nonneg Z) (by positivity)) fun F ↦ by
    have h1 := h.sum_le hu x (F.map ⟨_, Subtype.val_injective⟩) (by simp +contextual)
    rwa [sum_map] at h1

theorem localNorm_le (h : NormLE κ Φ C u) (hC : 0 ≤ C) (hu : IsWeight u := by region_weight) :
    localNorm κ Φ u ≤ C :=
  Real.iSup_le (h.siteNorm_le hu) hC

/-- The norms increase with the rate. -/
theorem mono_rate (h : NormLE κ Φ C u) (hu : IsWeight u) (hκ : κ' ≤ κ) : NormLE κ' Φ C u :=
  fun x Λ ↦ (sum_le_sum fun Z _ ↦ by
    have := hu.nonneg Z
    gcongr).trans (h x Λ)

/-- A weight `u ≥ 1` can be dropped. -/
theorem one_weight (h : NormLE κ Φ C u) (hu : IsWeight u) : NormLE κ Φ C := fun x Λ ↦
  (sum_le_sum fun Z _ ↦ by
    rw [Pi.one_apply]
    gcongr
    exact hu.one_le Z).trans (h x Λ)

/-- The norm of the sum of the terms at a site. -/
theorem sum_norm_le (h : NormLE 0 Φ C) (x : V) (Λ : Finset V) :
    ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ ≤ C := by
  simpa using h x Λ

theorem of_norm_le_mul {c : ℝ} (hc : 0 ≤ c) (hΨ : NormLE κ Φ C u) (hu : IsWeight u)
    (h : ∀ Z, ‖Ψ Z‖ ≤ c * ‖Φ Z‖) : NormLE κ Ψ (c * C) u := fun x Λ ↦ by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hΨ x Λ) hc)
  rw [mul_sum]
  refine sum_le_sum fun Z _ ↦ ?_
  have := hu.nonneg Z
  calc _ ≤ u Z * (Real.exp (κ * #Z) * (c * ‖Φ Z‖)) := by gcongr; exact h Z
    _ = _ := by ring

theorem of_norm_le (hΦ : NormLE κ Φ C u) (hu : IsWeight u) (h : ∀ Z, ‖Ψ Z‖ ≤ ‖Φ Z‖) :
    NormLE κ Ψ C u := by
  simpa using of_norm_le_mul zero_le_one hΦ hu (fun Z ↦ by simpa using h Z)

theorem add (h : NormLE κ Φ C u) (h' : NormLE κ Ψ C' u) (hu : IsWeight u) :
    NormLE κ (Φ + Ψ) (C + C') u := fun x Λ ↦ by
  refine le_trans ?_ (add_le_add (h x Λ) (h' x Λ))
  rw [← sum_add_distrib]
  refine sum_le_sum fun Z _ ↦ ?_
  have := hu.nonneg Z
  rw [← mul_add, ← mul_add]
  gcongr
  exact norm_add_le _ _

theorem neg (h : NormLE κ Φ C u) : NormLE κ (-Φ) C u := fun x Λ ↦ by
  simpa using h x Λ

theorem sub (h : NormLE κ Φ C u) (h' : NormLE κ Ψ C' u) (hu : IsWeight u) :
    NormLE κ (Φ - Ψ) (C + C') u := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hu

theorem zero (κ : ℝ) (u : Finset V → ℝ) : NormLE κ (0 : Finset V → A) 0 u := fun x Λ ↦ by simp

/-- **Summing over all regions in `Λ`**: `Σ_{Z ⊆ Λ} |Z| ‖Φ_Z‖ ≤ |Λ| ‖Φ‖_0`. -/
theorem sum_card_mul_norm_le (h : NormLE 0 Φ C) (Λ : Finset V) :
    ∑ Z ∈ Λ.powerset, (#Z : ℝ) * ‖Φ Z‖ ≤ #Λ * C := by
  have h1 : ∑ Z ∈ Λ.powerset, (#Z : ℝ) * ‖Φ Z‖ =
      ∑ x ∈ Λ, ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Z hZ ↦ ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hZ), sum_const,
      nsmul_eq_mul]
  rw [h1, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ ↦ h.sum_norm_le x Λ

/-- The decay in the size of the regions: if `Φ_Z = 0` for `|Z| < m`, then
`‖Φ‖_{κ'} ≤ e^{-(κ - κ') m} ‖Φ‖_κ`. -/
theorem exp_mul (h : NormLE κ Φ C u) (hu : IsWeight u) (hκ : κ' ≤ κ) {m : ℕ}
    (hm : ∀ Z : Finset V, #Z < m → Φ Z = 0) :
    NormLE κ' Φ (Real.exp (-((κ - κ') * m)) * C) u := fun x Λ ↦ by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x Λ) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun Z _ ↦ ?_
  have h0 := hu.nonneg Z
  rcases lt_or_ge (#Z) m with hZ | hZ
  · simp [hm Z hZ]
  · rw [mul_left_comm (Real.exp _), ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
    gcongr
    have h1 : (m : ℝ) ≤ #Z := by exact_mod_cast hZ
    nlinarith

end NormLE

namespace HasFiniteNorm

/-- On a finite set of sites every norm is finite. -/
theorem of_finite [Finite V] (κ : ℝ) (Φ : Finset V → A) (u : Finset V → ℝ) :
    HasFiniteNorm κ Φ u := by
  let _ := Fintype.ofFinite V
  refine ⟨∑ Z, |u Z * (Real.exp (κ * #Z) * ‖Φ Z‖)|, fun x Λ ↦ ?_⟩
  exact (sum_le_sum fun Z _ ↦ le_abs_self _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Z _ _ ↦ abs_nonneg _)

/-- The norm is the best constant. -/
theorem normLE (h : HasFiniteNorm κ Φ u) (hu : IsWeight u := by region_weight) :
    NormLE κ Φ (localNorm κ Φ u) u := fun x Λ ↦ by
  obtain ⟨C, hC⟩ := h
  have h1 : ∑ Z ∈ Λ.powerset with x ∈ Z, u Z * (Real.exp (κ * #Z) * ‖Φ Z‖) ≤ siteNorm κ Φ x u := by
    have h2 := (hC.summable hu x).sum_le_tsum ((Λ.powerset.filter (x ∈ ·)).subtype (x ∈ ·))
      fun Z _ ↦ mul_nonneg (hu.nonneg Z) (by positivity)
    rw [sum_subtype_eq_sum_filter
      (f := fun Z ↦ u Z * (Real.exp (κ * #Z) * ‖Φ Z‖)), filter_filter] at h2
    simp only [and_self] at h2
    exact h2
  exact h1.trans (le_ciSup (f := fun x ↦ siteNorm κ Φ x u)
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC.siteNorm_le hu x⟩ x)

theorem mono_rate (h : HasFiniteNorm κ Φ u) (hκ : κ' ≤ κ) (hu : IsWeight u := by region_weight) :
    HasFiniteNorm κ' Φ u :=
  h.imp fun _ hC ↦ hC.mono_rate hu hκ

end HasFiniteNorm

/-- Closes a goal `HasFiniteNorm κ Φ u` by a hypothesis or on a finite set of sites. -/
macro "finite_norm" : tactic => `(tactic| first
  | assumption
  | exact ManyBody.Potential.HasFiniteNorm.of_finite _ _ _)

/-- The norm of a potential with one term. -/
theorem normLE_single (κ : ℝ) (S₀ : Finset V) (K : A) (hu : IsWeight u) :
    NormLE κ (Pi.single S₀ K : Finset V → A) (u S₀ * (Real.exp (κ * #S₀) * ‖K‖)) u := fun x Λ ↦ by
  have h0 : 0 ≤ u S₀ * (Real.exp (κ * #S₀) * ‖K‖) := mul_nonneg (hu.nonneg _) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (subset_insert S₀ _) fun Z _ _ ↦
    mul_nonneg (hu.nonneg Z) (by positivity)).trans ?_
  rw [sum_eq_single_of_mem S₀ (mem_insert_self _ _) fun Z _ hZ ↦ by simp [hZ], Pi.single_eq_same]

theorem localNorm_single_le (κ : ℝ) (S₀ : Finset V) (K : A) :
    localNorm κ (Pi.single S₀ K : Finset V → A) ≤ Real.exp (κ * #S₀) * ‖K‖ := by
  simpa using (normLE_single κ S₀ K .one).localNorm_le
    (mul_nonneg zero_le_one (by positivity))

omit [DecidableEq V] in
/-- On a finite set of sites the strength at `x` is a finite sum. -/
theorem siteNorm_eq_sum [Fintype V] [DecidableEq V] (κ : ℝ) (Φ : Finset V → A) (x : V)
    (u : Finset V → ℝ) :
    siteNorm κ Φ x u = ∑ Z with x ∈ Z, u Z * (Real.exp (κ * #Z) * ‖Φ Z‖) := by
  rw [siteNorm, tsum_fintype]
  exact (sum_subtype_eq_sum_filter (s := univ)
    (fun Z ↦ u Z * (Real.exp (κ * #Z) * ‖Φ Z‖))).symm.trans (by simp) |>.symm

/-- On a finite set of sites, for the weight `1`: `Σ_{Z ∋ x} e^{κ |Z|} ‖Φ_Z‖`. -/
theorem siteNorm_eq [Fintype V] (κ : ℝ) (Φ : Finset V → A) (x : V) :
    siteNorm κ Φ x = ∑ Z with x ∈ Z, Real.exp (κ * #Z) * ‖Φ Z‖ := by
  simp [siteNorm_eq_sum]

theorem siteNorm_nonneg (κ : ℝ) (Φ : Finset V → A) (x : V) (hu : IsWeight u := by region_weight) :
    0 ≤ siteNorm κ Φ x u :=
  tsum_nonneg fun Z ↦ mul_nonneg (hu.nonneg Z) (by positivity)

theorem localNorm_nonneg (κ : ℝ) (Φ : Finset V → A) (hu : IsWeight u := by region_weight) :
    0 ≤ localNorm κ Φ u :=
  Real.iSup_nonneg fun x ↦ siteNorm_nonneg κ Φ x hu

theorem siteNorm_le_localNorm (κ : ℝ) (Φ : Finset V → A) (x : V)
    (hu : IsWeight u := by region_weight) (hΦ : HasFiniteNorm κ Φ u := by finite_norm) :
    siteNorm κ Φ x u ≤ localNorm κ Φ u :=
  (hΦ.normLE hu).siteNorm_le hu x

omit [DecidableEq V] in
theorem localNorm_le (hC : 0 ≤ C) (h : ∀ x, siteNorm κ Φ x u ≤ C) : localNorm κ Φ u ≤ C :=
  Real.iSup_le h hC

/-- A potential whose terms are bounded by `c` times those of `Φ` has a norm at most `c ‖Φ‖_κ`. -/
theorem localNorm_le_mul {c : ℝ} (hc : 0 ≤ c) (h : ∀ Z, ‖Ψ Z‖ ≤ c * ‖Φ Z‖)
    (hu : IsWeight u := by region_weight) (hΦ : HasFiniteNorm κ Φ u := by finite_norm) :
    localNorm κ Ψ u ≤ c * localNorm κ Φ u :=
  ((hΦ.normLE hu).of_norm_le_mul hc hu h).localNorm_le
    (mul_nonneg hc (localNorm_nonneg _ _ hu)) hu

theorem localNorm_le_of_norm_le (h : ∀ Z, ‖Ψ Z‖ ≤ ‖Φ Z‖) (hu : IsWeight u := by region_weight)
    (hΦ : HasFiniteNorm κ Φ u := by finite_norm) : localNorm κ Ψ u ≤ localNorm κ Φ u :=
  ((hΦ.normLE hu).of_norm_le hu h).localNorm_le (localNorm_nonneg _ _ hu) hu

theorem localNorm_add_le (κ : ℝ) (Φ Ψ : Finset V → A) (hu : IsWeight u := by region_weight)
    (hΦ : HasFiniteNorm κ Φ u := by finite_norm) (hΨ : HasFiniteNorm κ Ψ u := by finite_norm) :
    localNorm κ (Φ + Ψ) u ≤ localNorm κ Φ u + localNorm κ Ψ u :=
  ((hΦ.normLE hu).add (hΨ.normLE hu) hu).localNorm_le
    (add_nonneg (localNorm_nonneg _ _ hu) (localNorm_nonneg _ _ hu)) hu

omit [DecidableEq V] in
@[simp]
theorem localNorm_neg (κ : ℝ) (Φ : Finset V → A) : localNorm κ (-Φ) u = localNorm κ Φ u := by
  simp [localNorm, siteNorm]

theorem localNorm_sub_le (κ : ℝ) (Φ Ψ : Finset V → A) (hu : IsWeight u := by region_weight)
    (hΦ : HasFiniteNorm κ Φ u := by finite_norm) (hΨ : HasFiniteNorm κ Ψ u := by finite_norm) :
    localNorm κ (Φ - Ψ) u ≤ localNorm κ Φ u + localNorm κ Ψ u :=
  ((hΦ.normLE hu).sub (hΨ.normLE hu) hu).localNorm_le
    (add_nonneg (localNorm_nonneg _ _ hu) (localNorm_nonneg _ _ hu)) hu

omit [DecidableEq V] in
@[simp]
theorem localNorm_zero (κ : ℝ) : localNorm κ (0 : Finset V → A) u = 0 := by
  simp [localNorm, siteNorm]

/-- The norms increase with the decay rate. -/
theorem localNorm_mono (h : κ' ≤ κ) (Φ : Finset V → A) (hu : IsWeight u := by region_weight)
    (hΦ : HasFiniteNorm κ Φ u := by finite_norm) : localNorm κ' Φ u ≤ localNorm κ Φ u :=
  ((hΦ.normLE hu).mono_rate hu h).localNorm_le (localNorm_nonneg _ _ hu) hu

omit [DecidableEq V] in
/-- **Summing over all regions**: `Σ_Z |Z| ‖Φ_Z‖ ≤ |V| ‖Φ‖_0`. -/
theorem sum_card_mul_norm_le [Fintype V] (Φ : Finset V → A) :
    ∑ Z, (#Z : ℝ) * ‖Φ Z‖ ≤ Fintype.card V * localNorm 0 Φ := by
  classical
  have h := (HasFiniteNorm.of_finite 0 Φ 1).normLE.sum_card_mul_norm_le univ
  rwa [powerset_univ, card_univ] at h

/-- The decay in the size of the regions: if `Φ_Z = 0` for `|Z| < m`, then
`‖Φ‖_{κ'} ≤ e^{-(κ - κ') m} ‖Φ‖_κ`. -/
theorem localNorm_le_exp_mul (h : κ' ≤ κ) {m : ℕ} (hm : ∀ Z : Finset V, #Z < m → Φ Z = 0)
    (hu : IsWeight u := by region_weight) (hΦ : HasFiniteNorm κ Φ u := by finite_norm) :
    localNorm κ' Φ u ≤ Real.exp (-((κ - κ') * m)) * localNorm κ Φ u :=
  ((hΦ.normLE hu).exp_mul hu h hm).localNorm_le
    (mul_nonneg (Real.exp_pos _).le (localNorm_nonneg _ _ hu)) hu

/-- The norm of the sum of the terms at a site. -/
theorem sum_norm_le_localNorm_zero [Fintype V] (Φ : Finset V → A) (x : V) :
    ∑ Z with x ∈ Z, ‖Φ Z‖ ≤ localNorm 0 Φ := by
  have h := siteNorm_le_localNorm 0 Φ x
  rw [siteNorm_eq] at h
  simpa using h

end Norm

/-! ### Local potentials -/

section Local

variable [DecidableEq V] [Ring A] [Algebra ℂ A] (𝔄 : LocalNet ℂ V A)

/-- The terms of the potential are localized: `Φ_Z` belongs to the algebra of the region `Z`. -/
def IsLocal (Φ : Finset V → A) : Prop := ∀ Z, Φ Z ∈ 𝔄.region Z

/-- The potential vanishes on the regions that do not satisfy `P`. -/
def SupportedOn (P : Finset V → Prop) (Φ : Finset V → A) : Prop := ∀ Z, ¬P Z → Φ Z = 0

/-- **The potential of a commutator**:
`[Q, Φ]_Z = Σ_{Z₁ ∪ Z₂ = Z, Z₁ ∩ Z₂ ≠ ∅} [Q_{Z₁}, Φ_{Z₂}]`. Source: arXiv:1509.05386, lines
667–671. -/
def adPot (Q Φ : Finset V → A) (Z : Finset V) : A :=
  ∑ p ∈ Z.powerset ×ˢ Z.powerset with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z, ⁅Q p.1, Φ p.2⁆

omit [Algebra ℂ A] in
/-- Summing over the union of two regions that meet, inside a finite region `Λ`. -/
theorem sum_powerset_pairs {M : Type*} [AddCommMonoid M] (Λ : Finset V)
    (f : Finset V → Finset V × Finset V → M) :
    ∑ Z ∈ Λ.powerset, ∑ p ∈ Z.powerset ×ˢ Z.powerset with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z, f Z p =
      ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2, f (p.1 ∪ p.2) p := by
  have hm : ∀ p ∈ (Λ.powerset ×ˢ Λ.powerset).filter fun p ↦ ¬Disjoint p.1 p.2,
      p.1 ∪ p.2 ∈ Λ.powerset := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_powerset.mpr (union_subset (mem_powerset.mp h1) (mem_powerset.mp h2))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun Z hZ ↦ ?_
  have hs : ((Λ.powerset ×ˢ Λ.powerset).filter fun p ↦ ¬Disjoint p.1 p.2).filter
      (fun p ↦ p.1 ∪ p.2 = Z) =
      (Z.powerset ×ˢ Z.powerset).filter fun p ↦ ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z := by
    ext p
    simp only [mem_filter, mem_product, mem_powerset, and_assoc]
    constructor
    · rintro ⟨-, -, h, rfl⟩
      exact ⟨subset_union_left, subset_union_right, h, rfl⟩
    · rintro ⟨h1, h2, h, h'⟩
      exact ⟨h1.trans (mem_powerset.mp hZ), h2.trans (mem_powerset.mp hZ), h, h'⟩
  rw [hs]
  exact sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2.2]

variable {𝔄} {Q Φ Ψ : Finset V → A}

omit [DecidableEq V] in
theorem IsLocal.add (h : IsLocal 𝔄 Φ) (h' : IsLocal 𝔄 Ψ) : IsLocal 𝔄 (Φ + Ψ) :=
  fun Z ↦ add_mem (h Z) (h' Z)

omit [DecidableEq V] in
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

/-- **The operator of the commutator is the commutator of the operators**, in every finite region,
as terms of disjoint regions commute. -/
theorem totalOn_adPot (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) :
    totalOn Λ (Potential.adPot Q Φ) = ⁅totalOn Λ Q, totalOn Λ Φ⁆ := by
  have h1 : ⁅totalOn Λ Q, totalOn Λ Φ⁆ = ∑ p ∈ Λ.powerset ×ˢ Λ.powerset, ⁅Q p.1, Φ p.2⁆ := by
    rw [totalOn, totalOn, Ring.lie_def, sum_mul_sum, sum_mul_sum, sum_product,
      sum_comm (f := fun i j ↦ Φ i * Q j)]
    simp only [← sum_sub_distrib, Ring.lie_def]
  rw [h1, totalOn]
  simp only [Potential.adPot]
  rw [sum_powerset_pairs Λ fun _ p ↦ ⁅Q p.1, Φ p.2⁆, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs with h
  · exact ((𝔄.commute_of_disjoint h (hQ p.1) (hΦ p.2)).lie_eq).symm
  · rfl

theorem total_adPot [Fintype V] (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ) :
    total (Potential.adPot Q Φ) = ⁅total Q, total Φ⁆ := by
  simp only [← totalOn_univ, totalOn_adPot hQ hΦ]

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

variable [DecidableEq V] [NormedRing A] {κ κ' : ℝ} {Q Φ : Finset V → A}

omit [DecidableEq V] [NormedRing A] in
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
theorem sum_not_disjoint_le_sum {f : Finset V → ℝ} (hf : ∀ Z, 0 ≤ f Z) (Z₂ : Finset V)
    {F : Finset (Finset V)} :
    ∑ Z₁ ∈ F with ¬Disjoint Z₁ Z₂, f Z₁ ≤ ∑ y ∈ Z₂, ∑ Z₁ ∈ F with y ∈ Z₁, f Z₁ := by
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
`Σ_{Z₂ ∋ x} Σ_{Z₁ ∩ Z₂ ≠ ∅} f(Z₁) g(Z₂) ≤ B Σ_{Z₂ ∋ x} |Z₂| g(Z₂)` if `Σ_{Z₁ ∋ y} f(Z₁) ≤ B` for
every `y`. -/
theorem sum_not_disjoint_le {f g : Finset V → ℝ} (hf : ∀ Z, 0 ≤ f Z) (hg : ∀ Z, 0 ≤ g Z) {B : ℝ}
    {F : Finset (Finset V)} (hF : ∀ y, ∑ Z ∈ F with y ∈ Z, f Z ≤ B) (x : V) :
    ∑ Z₂ ∈ F with x ∈ Z₂, ∑ Z₁ ∈ F with ¬Disjoint Z₁ Z₂, f Z₁ * g Z₂ ≤
      B * ∑ Z₂ ∈ F with x ∈ Z₂, (#Z₂ : ℝ) * g Z₂ := by
  rw [mul_sum]
  refine sum_le_sum fun Z₂ _ ↦ ?_
  rw [← sum_mul]
  have h1 := sum_not_disjoint_le_sum hf Z₂ (F := F)
  have h2 : ∑ y ∈ Z₂, ∑ Z₁ ∈ F with y ∈ Z₁, f Z₁ ≤ #Z₂ * B := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y _ ↦ hF y
  calc _ ≤ #Z₂ * B * g Z₂ := mul_le_mul_of_nonneg_right (h1.trans h2) (hg Z₂)
    _ = _ := by ring

theorem norm_adPot_le (Q Φ : Finset V → A) (Z : Finset V) :
    ‖adPot Q Φ Z‖ ≤
      ∑ p ∈ Z.powerset ×ˢ Z.powerset with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z,
        2 * (‖Q p.1‖ * ‖Φ p.2‖) := by
  refine norm_sum_le_of_le _ fun p _ ↦ ?_
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le (Q p.1) (Φ p.2), norm_mul_le (Φ p.2) (Q p.1),
    mul_comm ‖Φ p.2‖ ‖Q p.1‖]

/-- **The commutator of two potentials, with a loss of decay rate**: for `0 ≤ κ' < κ`,
`‖[Q, Φ]‖_{κ', u} ≤ 4 e^{-κ'} / (e (κ - κ')) ‖Q‖_{κ, u} ‖Φ‖_{κ, u}`. -/
theorem NormLE.adPot {C C' : ℝ} {u : Finset V → ℝ} (hQ : NormLE κ Q C u) (hΦ : NormLE κ Φ C' u)
    (hu : IsWeight u) (hκ' : 0 ≤ κ') (h : κ' < κ) :
    NormLE κ' (Potential.adPot Q Φ)
      (4 * Real.exp (-κ') / (Real.exp 1 * (κ - κ')) * (C * C')) u := by
  intro x Λ
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 : 0 ≤ C := @NormLE.nonneg _ _ _ _ _ _ _ _ ⟨x⟩ hQ
  have hΦ0 : 0 ≤ C' := @NormLE.nonneg _ _ _ _ _ _ _ _ ⟨x⟩ hΦ
  have hu0 := hu.nonneg
  set f : Finset V → ℝ := fun Z ↦ u Z * (Real.exp (κ' * #Z) * ‖Q Z‖) with hf
  set g : Finset V → ℝ := fun Z ↦ u Z * (Real.exp (κ' * #Z) * ‖Φ Z‖) with hg
  have hf0 : ∀ Z, 0 ≤ f Z := fun Z ↦ mul_nonneg (hu0 Z) (by positivity)
  have hg0 : ∀ Z, 0 ≤ g Z := fun Z ↦ mul_nonneg (hu0 Z) (by positivity)
  have hF : ∀ y, ∑ Z ∈ Λ.powerset with y ∈ Z, f Z ≤ C := fun y ↦ (hQ.mono_rate hu h.le) y Λ
  have hG : ∀ y, ∑ Z ∈ Λ.powerset with y ∈ Z, g Z ≤ C' := fun y ↦ (hΦ.mono_rate hu h.le) y Λ
  have hcard : ∀ (Ψ : Finset V → A) (B : ℝ), NormLE κ Ψ B u →
      ∑ Z ∈ Λ.powerset with x ∈ Z, (#Z : ℝ) * (u Z * (Real.exp (κ' * #Z) * ‖Ψ Z‖)) ≤
        (Real.exp 1 * (κ - κ'))⁻¹ * B := fun Ψ B hΨ ↦ by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hΨ x Λ) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun Z _ ↦ ?_
    have h1 := mul_exp_le (t := (#Z : ℝ)) hδ
    calc (#Z : ℝ) * (u Z * (Real.exp (κ' * #Z) * ‖Ψ Z‖))
        ≤ ((Real.exp 1 * (κ - κ'))⁻¹ * Real.exp ((κ - κ') * #Z)) *
          (u Z * (Real.exp (κ' * #Z) * ‖Ψ Z‖)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hu0 Z) (by positivity))
      _ = (Real.exp 1 * (κ - κ'))⁻¹ * (u Z * (Real.exp ((κ - κ') * #Z + κ' * #Z) * ‖Ψ Z‖)) := by
          rw [Real.exp_add]
          ring
      _ = _ := by
          congr 4
          ring
  -- the pairs of regions, one of which contains `x`
  have hpair : ∑ Z ∈ Λ.powerset with x ∈ Z,
      u Z * (Real.exp (κ' * #Z) * ‖Potential.adPot Q Φ Z‖) ≤ 2 * Real.exp (-κ') *
      (∑ Z₂ ∈ Λ.powerset with x ∈ Z₂, ∑ Z₁ ∈ Λ.powerset with ¬Disjoint Z₁ Z₂, f Z₁ * g Z₂ +
        ∑ Z₁ ∈ Λ.powerset with x ∈ Z₁, ∑ Z₂ ∈ Λ.powerset with ¬Disjoint Z₂ Z₁, g Z₂ * f Z₁) := by
    have e1 : ∑ Z₂ ∈ Λ.powerset with x ∈ Z₂, ∑ Z₁ ∈ Λ.powerset with ¬Disjoint Z₁ Z₂, f Z₁ * g Z₂ =
        ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2,
          if x ∈ p.2 then f p.1 * g p.2 else 0 := by
      rw [sum_filter, sum_filter, sum_product_right]
      refine sum_congr rfl fun Z₂ _ ↦ ?_
      split_ifs with hx
      · rw [sum_filter]
      · simp
    have e2 : ∑ Z₁ ∈ Λ.powerset with x ∈ Z₁, ∑ Z₂ ∈ Λ.powerset with ¬Disjoint Z₂ Z₁, g Z₂ * f Z₁ =
        ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2,
          if x ∈ p.1 then f p.1 * g p.2 else 0 := by
      rw [sum_filter, sum_filter, sum_product]
      refine sum_congr rfl fun Z₁ _ ↦ ?_
      split_ifs with hx
      · rw [sum_filter]
        refine sum_congr rfl fun Z₂ _ ↦ ?_
        simp only [disjoint_comm, mul_comm]
      · simp
    rw [e1, e2, ← sum_add_distrib, mul_sum]
    calc _ ≤ ∑ Z ∈ Λ.powerset,
          ∑ p ∈ Z.powerset ×ˢ Z.powerset with ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z,
            if x ∈ Z then u Z * (Real.exp (κ' * #Z) * (2 * (‖Q p.1‖ * ‖Φ p.2‖))) else 0 := by
          rw [sum_filter]
          refine sum_le_sum fun Z _ ↦ ?_
          split_ifs with hx
          · rw [← mul_sum, ← mul_sum]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_adPot_le Q Φ Z) (Real.exp_pos _).le) (hu0 Z)
          · simp
      _ = ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2,
            if x ∈ p.1 ∪ p.2 then u (p.1 ∪ p.2) *
              (Real.exp (κ' * #(p.1 ∪ p.2)) * (2 * (‖Q p.1‖ * ‖Φ p.2‖))) else 0 :=
          sum_powerset_pairs Λ fun Z p ↦
            if x ∈ Z then u Z * (Real.exp (κ' * #Z) * (2 * (‖Q p.1‖ * ‖Φ p.2‖))) else 0
      _ ≤ _ := by
          refine sum_le_sum fun p hp ↦ ?_
          have hd := (mem_filter.mp hp).2
          have hkey : u (p.1 ∪ p.2) *
              (Real.exp (κ' * #(p.1 ∪ p.2)) * (2 * (‖Q p.1‖ * ‖Φ p.2‖))) ≤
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
            calc _ ≤ u p.1 * u p.2 *
                  (Real.exp (-κ') * Real.exp (κ' * #p.1) * Real.exp (κ' * #p.2) *
                    (2 * (‖Q p.1‖ * ‖Φ p.2‖))) :=
                  mul_le_mul (hu.union_le _ _ hd) (by gcongr) (by positivity)
                    (mul_nonneg (hu0 _) (hu0 _))
              _ = _ := by rw [hf, hg]; ring
          have hfg : 0 ≤ f p.1 * g p.2 := mul_nonneg (hf0 _) (hg0 _)
          have hc0 : 0 ≤ 2 * Real.exp (-κ') := by positivity
          have hp := mul_nonneg hc0 hfg
          rw [mul_add]
          by_cases h1 : x ∈ p.1 <;> by_cases h2 : x ∈ p.2 <;>
            simp only [mem_union, h1, h2, or_true, or_false, ite_true, ite_false,
              mul_zero, add_zero, zero_add, le_refl] <;> linarith
  have s1 := (sum_not_disjoint_le hf0 hg0 hF x).trans
    (mul_le_mul_of_nonneg_left (hcard Φ C' hΦ) hQ0)
  have s2 := (sum_not_disjoint_le hg0 hf0 hG x).trans
    (mul_le_mul_of_nonneg_left (hcard Q C hQ) hΦ0)
  calc _ ≤ 2 * Real.exp (-κ') * (C * ((Real.exp 1 * (κ - κ'))⁻¹ * C') +
          C' * ((Real.exp 1 * (κ - κ'))⁻¹ * C)) :=
        hpair.trans (mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity))
    _ = _ := by
        rw [div_eq_mul_inv]
        ring

/-- The commutator of two potentials, with a loss of decay rate, for `localNorm`. -/
theorem localNorm_adPot_le {u : Finset V → ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ) (Q Φ : Finset V → A)
    (hu : IsWeight u := by region_weight) (hQ : HasFiniteNorm κ Q u := by finite_norm)
    (hΦ : HasFiniteNorm κ Φ u := by finite_norm) :
    localNorm κ' (adPot Q Φ) u ≤
      4 * Real.exp (-κ') / (Real.exp 1 * (κ - κ')) * (localNorm κ Q u * localNorm κ Φ u) := by
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  have hQ0 := localNorm_nonneg κ Q hu
  have hΦ0 := localNorm_nonneg κ Φ hu
  exact ((hQ.normLE hu).adPot (hΦ.normLE hu) hu hκ' h).localNorm_le (by positivity) hu

/-- **The norm of a commutator of two potentials in a finite region**, without loss of decay rate:
`‖[Q_Λ, Φ_Λ]‖ ≤ 2 |Λ| ‖Q‖_0 ‖Φ‖_0`. Source: arXiv:1509.05386, lines 1149–1153. -/
theorem NormLE.norm_lie_totalOn_le [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} {C C' : ℝ}
    (hQn : NormLE 0 Q C) (hΦn : NormLE 0 Φ C') (hQ : IsLocal 𝔄 Q) (hΦ : IsLocal 𝔄 Φ)
    (Λ : Finset V) : ‖⁅totalOn Λ Q, totalOn Λ Φ⁆‖ ≤ 2 * #Λ * (C * C') := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h : ∀ Ψ : Finset V → A, totalOn Λ Ψ = Ψ ∅ := fun Ψ ↦ by
      rw [totalOn, Subsingleton.elim Λ ∅, powerset_empty, sum_singleton]
    rw [h, h, (𝔄.commute_of_disjoint (disjoint_empty_left ∅) (hQ ∅) (hΦ ∅)).lie_eq,
      Subsingleton.elim Λ ∅]
    simp
  have hC' := hΦn.nonneg
  rw [← totalOn_adPot hQ hΦ, totalOn]
  have h1 : ∑ Z ∈ Λ.powerset, ‖Potential.adPot Q Φ Z‖ ≤
      ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2, 2 * (‖Q p.1‖ * ‖Φ p.2‖) :=
    (sum_le_sum fun Z _ ↦ norm_adPot_le Q Φ Z).trans_eq
      (sum_powerset_pairs Λ fun _ p ↦ 2 * (‖Q p.1‖ * ‖Φ p.2‖))
  have h2 : ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2, 2 * (‖Q p.1‖ * ‖Φ p.2‖) ≤
      ∑ Z₁ ∈ Λ.powerset, 2 * ‖Q Z₁‖ * (#Z₁ * C') := by
    rw [sum_filter, sum_product]
    refine sum_le_sum fun Z₁ _ ↦ ?_
    have h3 : ∑ Z₂ ∈ Λ.powerset with ¬Disjoint Z₁ Z₂, ‖Φ Z₂‖ ≤
        ∑ y ∈ Z₁, ∑ Z₂ ∈ Λ.powerset with y ∈ Z₂, ‖Φ Z₂‖ := by
      simpa only [disjoint_comm] using
        sum_not_disjoint_le_sum (fun Z ↦ norm_nonneg (Φ Z)) Z₁ (F := Λ.powerset)
    have h4 : ∑ y ∈ Z₁, ∑ Z₂ ∈ Λ.powerset with y ∈ Z₂, ‖Φ Z₂‖ ≤ #Z₁ * C' := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y _ ↦ hΦn.sum_norm_le y Λ
    calc _ = 2 * ‖Q Z₁‖ * ∑ Z₂ ∈ Λ.powerset with ¬Disjoint Z₁ Z₂, ‖Φ Z₂‖ := by
          rw [mul_sum, sum_filter]
          exact sum_congr rfl fun Z₂ _ ↦ by split_ifs <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
  calc _ ≤ ∑ Z ∈ Λ.powerset, ‖Potential.adPot Q Φ Z‖ := norm_sum_le _ _
    _ ≤ ∑ Z₁ ∈ Λ.powerset, 2 * ‖Q Z₁‖ * (#Z₁ * C') := h1.trans h2
    _ = 2 * C' * ∑ Z₁ ∈ Λ.powerset, (#Z₁ : ℝ) * ‖Q Z₁‖ := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * C' * (#Λ * C) :=
        mul_le_mul_of_nonneg_left (hQn.sum_card_mul_norm_le Λ) (by positivity)
    _ = _ := by ring

omit [DecidableEq V] in
/-- The norm of a commutator of two potentials on a finite set of sites:
`‖[Σ_Z Q_Z, Σ_Z Φ_Z]‖ ≤ 2 |V| ‖Q‖_0 ‖Φ‖_0`. -/
theorem norm_lie_total_le [Fintype V] [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} (hQ : IsLocal 𝔄 Q)
    (hΦ : IsLocal 𝔄 Φ) :
    ‖⁅total Q, total Φ⁆‖ ≤ 2 * Fintype.card V * (localNorm 0 Q * localNorm 0 Φ) := by
  classical
  simpa only [totalOn_univ, card_univ] using
    (HasFiniteNorm.of_finite 0 Q 1).normLE.norm_lie_totalOn_le
      (HasFiniteNorm.of_finite 0 Φ 1).normLE hQ hΦ univ

end Bound

end Potential

end ManyBody
