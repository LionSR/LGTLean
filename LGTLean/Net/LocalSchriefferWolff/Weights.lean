/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Theorem
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The local Schrieffer–Wolff transformation for general decay of the interaction

The theorems of `LGTLean.Net.LocalSchriefferWolff.Theorem` use the norm
`‖Φ‖_{κ, u} = sup_x Σ_{Z ∋ x} u(Z) e^{κ |Z|} ‖Φ_Z‖` with a submultiplicative weight `u`, which is
kept, and an exponential in the number of sites `|Z|`, whose rate decreases. This file reduces other
kinds of decay to this norm. Write `‖Φ‖_w` for the norm with the weight `w` alone, `κ = 0`.

* **A general weight.** Let `w ≥ 1` be submultiplicative on regions that meet and
  `w(Z) ≥ e^{κ |Z|}`. Then `‖Φ‖_{θκ, w^{1-θ}} ≤ ‖Φ‖_w` for `0 ≤ θ ≤ 1` (`NormLE.rpow_weight`). The
  transformation exists for `λ ≥ n λ₀` with `λ₀` of the order `‖H‖_w / (θ κ)`, and the weight
  `w^{1-θ}` remains (`LocalBlockSplitting.exists_unitsOn_of_weight`).
* **Terms on at most `k` sites.** Then `‖Φ‖_{κ, u} ≤ e^{κ k} ‖Φ‖_u` for every weight `u`
  (`NormLE.of_card_le`). The transformation exists for `λ₀` of the order `e k ‖H‖_u`, and `u`
  remains without any loss (`LocalBlockSplitting.exists_unitsOn_of_card_le`), although the terms of
  the new potentials act on arbitrarily many sites. This includes power laws in the diameter,
  `u(Z) = (1 + diam Z)^p`: two-body terms `|x - y|^{-α}` on `ℤ^d` with `α > p + d`.
* **An exponential in the diameter**, `u(Z) = e^{μ diam Z}`, for terms on arbitrarily many sites
  with `|Z| ≤ a + b diam Z`, as for the intervals of a chain (`NormLE.of_card_le_add`).

**The exponential in the number of sites is necessary** for a norm of this kind. The lower bound
`w(Z) ≥ e^{κ |Z|}` cannot be replaced by a power of `|Z|`, whatever the loss of the exponent. Let
the sites be those of a chain, `Q = i ε Σ_x σ^z_x σ^z_{x+1}` and `Φ_Z = Π_{x ∈ Z} σ^x_x` for a
region `Z` whose points are at distances at least three. Then
```
e^Q Φ_Z e^{-Q} = Π_{x ∈ Z} σ^x_x (c - i s σ^z_x σ^z_{x-1}) (c - i s σ^z_x σ^z_{x+1})
```
with `c = cos 2ε`, `s = sin 2ε`, up to the sign of `ε`. The `4^{|Z|}` products are supported on
different regions, all of which contain `Z`, and the sum of their norms is `(|c| + |s|)^{2 |Z|}`. A
potential `Σ_m m^{-q} Φ_{Z_m}`, with one region `Z_m ∋ 0` of `m` points for each `m`, is thus
transformed into terms at the site `0` whose norms are not summable, for every `q` and every small
`ε ≠ 0`. In particular a power law in the number of
sites is not preserved by a single step, while a power law in the diameter needs no loss. An
exponential in the diameter alone is not covered for terms that fill balls of a lattice of
dimension `d ≥ 2`, where `|Z|` is of the order `(diam Z)^d`; there one would have to group the
commutators differently, for example with conditional expectations onto regions, which a net of
algebras need not have.

This file mentions no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, lines 658–684 and `thm: mainstatic`, lines 777–813, for the exponential in
the number of sites; the other weights are not in the source.

## Main results

* `ManyBody.IsWeight.rpow`, `ManyBody.IsWeight.exp_diam`, `ManyBody.IsWeight.one_add_diam_rpow`.
* `ManyBody.Potential.NormLE.of_weight_le` — the comparison of two weights, and its cases
  `ManyBody.Potential.NormLE.rpow_weight`, `.of_card_le`, `.of_card_le_add`.
* `ManyBody.LocalSplitting.scale_le_of_normLE` — `λ₀` in terms of a bound of `‖H‖`.
* `ManyBody.LocalBlockSplitting.exists_unitsOn_of_weight`,
  `ManyBody.LocalBlockSplitting.exists_unitsOn_of_card_le`.
-/

open Finset

namespace ManyBody

/-! ### Weights -/

namespace IsWeight

variable {V : Type*} [DecidableEq V]

/-- A power `w^θ`, `θ ≥ 0`, of a weight is a weight. -/
theorem rpow {w : Finset V → ℝ} (hw : IsWeight w) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsWeight fun Z ↦ w Z ^ θ where
  one_le Z := Real.one_le_rpow (hw.one_le Z) hθ
  union_le Z W h := by
    rw [← Real.mul_rpow (hw.nonneg Z) (hw.nonneg W)]
    exact Real.rpow_le_rpow (hw.nonneg _) (hw.union_le Z W h) hθ

variable [PseudoMetricSpace V]

/-- The diameter is subadditive on regions that meet. -/
theorem diam_union_le (Z W : Finset V) (h : ¬Disjoint Z W) :
    Metric.diam ((Z ∪ W : Finset V) : Set V) ≤
      Metric.diam (Z : Set V) + Metric.diam (W : Set V) := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
  rw [coe_union]
  exact Metric.diam_union' ⟨x, hx, hx'⟩

/-- `e^{μ diam Z}` is a weight. -/
theorem exp_diam {μ : ℝ} (hμ : 0 ≤ μ) :
    IsWeight fun Z : Finset V ↦ Real.exp (μ * Metric.diam (Z : Set V)) :=
  .exp (fun _ ↦ Metric.diam_nonneg) diam_union_le hμ

/-- `(1 + diam Z)^p` is a weight: a power law in the diameter. -/
theorem one_add_diam_rpow {p : ℝ} (hp : 0 ≤ p) :
    IsWeight fun Z : Finset V ↦ (1 + Metric.diam (Z : Set V)) ^ p :=
  .one_add_rpow (fun _ ↦ Metric.diam_nonneg) diam_union_le hp

end IsWeight

/-! ### Comparison of the norms -/

namespace Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] {κ κ' C : ℝ} {Φ : Finset V → A}
  {u u' : Finset V → ℝ}

/-- **Comparison of two weights**: if `u'(Z) e^{κ' |Z|} ≤ K u(Z) e^{κ |Z|}` for the regions `Z`
with `Φ_Z ≠ 0`, then `‖Φ‖_{κ', u'} ≤ K ‖Φ‖_{κ, u}`. -/
theorem NormLE.of_weight_le (h : NormLE κ Φ C u) {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ Z, Φ Z ≠ 0 → u' Z * Real.exp (κ' * #Z) ≤ K * (u Z * Real.exp (κ * #Z))) :
    NormLE κ' Φ (K * C) u' := fun x Λ ↦ by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x Λ) hK)
  rw [mul_sum]
  refine sum_le_sum fun Z _ ↦ ?_
  by_cases hZ : Φ Z = 0
  · simp [hZ]
  · rw [← mul_assoc, ← mul_assoc (u Z), ← mul_assoc K]
    exact mul_le_mul_of_nonneg_right (hu Z hZ) (norm_nonneg _)

/-- **A general weight**: if `w(Z) ≥ e^{κ |Z|}` for the regions `Z` with `Φ_Z ≠ 0`, then
`‖Φ‖_{θκ, w^{1-θ}} ≤ ‖Φ‖_w` for `θ ≥ 0`. A part `θ` of the weight pays for the commutators, the
rest is kept. -/
theorem NormLE.rpow_weight {w : Finset V → ℝ} (h : NormLE 0 Φ C w) {θ : ℝ} (hθ : 0 ≤ θ)
    (hw : ∀ Z, Φ Z ≠ 0 → Real.exp (κ * #Z) ≤ w Z) :
    NormLE (θ * κ) Φ C fun Z ↦ w Z ^ (1 - θ) := by
  have h1 := h.of_weight_le (κ' := θ * κ) (u' := fun Z ↦ w Z ^ (1 - θ)) zero_le_one fun Z hZ ↦ by
    have h2 : 0 < w Z := (Real.exp_pos _).trans_le (hw Z hZ)
    calc w Z ^ (1 - θ) * Real.exp (θ * κ * #Z) = w Z ^ (1 - θ) * Real.exp (κ * #Z) ^ θ := by
          rw [← Real.exp_mul]
          ring_nf
      _ ≤ w Z ^ (1 - θ) * w Z ^ θ := by gcongr; exact hw Z hZ
      _ = 1 * (w Z * Real.exp (0 * #Z)) := by
          rw [← Real.rpow_add h2]
          simp
  rwa [one_mul] at h1

/-- **Terms on at most `k` sites**: `‖Φ‖_{κ, u} ≤ e^{κ k} ‖Φ‖_u` for every weight `u`, such as a
power of the diameter. -/
theorem NormLE.of_card_le (h : NormLE 0 Φ C u) (hu : IsWeight u) (hκ : 0 ≤ κ) {k : ℕ}
    (hk : ∀ Z, Φ Z ≠ 0 → #Z ≤ k) : NormLE κ Φ (Real.exp (κ * k) * C) u :=
  h.of_weight_le (Real.exp_pos _).le fun Z hZ ↦ by
    have h1 : (#Z : ℝ) ≤ k := by exact_mod_cast hk Z hZ
    have h2 := hu.nonneg Z
    rw [zero_mul, Real.exp_zero, mul_one, mul_comm]
    gcongr

/-- **An exponential decay in `d(Z)`, such as the diameter, for regions with
`|Z| ≤ a + b d(Z)`**: `‖Φ‖_{κ, e^{(μ - κ b) d}} ≤ e^{κ a} ‖Φ‖_{e^{μ d}}`. -/
theorem NormLE.of_card_le_add {d : Finset V → ℝ} {μ a b : ℝ}
    (h : NormLE 0 Φ C fun Z ↦ Real.exp (μ * d Z)) (hκ : 0 ≤ κ)
    (hd : ∀ Z, Φ Z ≠ 0 → (#Z : ℝ) ≤ a + b * d Z) :
    NormLE κ Φ (Real.exp (κ * a) * C) fun Z ↦ Real.exp ((μ - κ * b) * d Z) :=
  h.of_weight_le (Real.exp_pos _).le fun Z hZ ↦ by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left (hd Z hZ) hκ]

end Potential

open Potential

/-! ### The transformation -/

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {𝔄 : LocalNet ℂ V A} {H : Finset V → A} {κ₀ κ' c M E : ℝ} {u : Finset V → ℝ}

namespace LocalSplitting

variable (C : LocalSplitting 𝔄 c M)

theorem localNorm_diag_le (hH : NormLE κ₀ H E u) (hE : 0 ≤ E) (hu : IsWeight u) :
    localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u ≤ M * E :=
  (hH.of_norm_le_mul (zero_le_one.trans C.one_le) hu fun Z ↦ C.norm_diag_le Z _).localNorm_le
    (mul_nonneg (zero_le_one.trans C.one_le) hE) hu

theorem localNorm_offDiag_le (hH : NormLE κ₀ H E u) (hE : 0 ≤ E) (hu : IsWeight u) :
    localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u ≤ (1 + M) * E := by
  have h0 := zero_le_one.trans C.one_le
  refine (hH.of_norm_le_mul (c := 1 + M) (by linarith) hu fun Z ↦ ?_).localNorm_le
    (by positivity) hu
  linarith [norm_sub_le (H Z) (C.diag Z (H Z)), C.norm_diag_le Z (H Z)]

/-- The energy `λ₀` for a potential with `‖H‖_{κ₀} ≤ E`:
`λ₀ ≤ 40 M (1 + 2 M) c e^{-κ'} E / (κ₀ - κ')`. -/
theorem scale_le_of_normLE (hH : NormLE κ₀ H E u) (hE : 0 ≤ E) (hu : IsWeight u) (h : κ' < κ₀) :
    C.scale H κ₀ κ' u ≤ 40 * (M * (1 + 2 * M) * c) * Real.exp (-κ') * E / (κ₀ - κ') := by
  have h1 : 0 < κ₀ - κ' := sub_pos.mpr h
  have h2 := C.bound_nonneg
  have h3 := C.localNorm_diag_le hH hE hu
  have h4 := C.localNorm_offDiag_le hH hE hu
  calc C.scale H κ₀ κ' u ≤ 40 * (M * c) * Real.exp (-κ') * (M * E + (1 + M) * E) / (κ₀ - κ') := by
        rw [scale]
        gcongr
    _ = _ := by ring

end LocalSplitting

namespace LocalBlockSplitting

variable [CompleteSpace A] {N : Finset V → A} (C : LocalBlockSplitting 𝔄 N c M)
  (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H) {lam : ℝ} {n : ℕ}
include hcl hH

/-- The transformation with `κ' = 0` and all bounds in terms of `‖H‖_{κ₀, u} ≤ E`. -/
theorem exists_unitsOn_of_normLE (hu : IsWeight u) (hκ₀ : 0 < κ₀) (hE : 0 ≤ E)
    (hHE : NormLE κ₀ H E u) (hl : 0 < lam) (hn : 0 < n)
    (hlam : n * (40 * (M * (1 + 2 * M) * c) * E / κ₀) ≤ lam) :
    ∃ (Y : Finset V → Aˣ) (D' V' : Finset V → A), IsLocal 𝔄 D' ∧ IsLocal 𝔄 V' ∧
      (∀ Λ, Y Λ * (lam • N Λ + totalOn Λ H) * ↑(Y Λ)⁻¹ =
        lam • N Λ + totalOn Λ D' + totalOn Λ V') ∧
      (∀ Z, C.diag Z (D' Z) = D' Z) ∧ NormLE 0 V' ((1 / 2) ^ n * ((1 + M) * E)) u ∧
      NormLE 0 (D' - fun Z ↦ C.diag Z (H Z))
        (40 * (M * (1 + 2 * M) * c) * E / κ₀ / (2 * lam) * ((1 + M) * E)) u := by
  have h0 := zero_le_one.trans C.one_le
  have hs := C.scale_le_of_normLE hHE hE hu hκ₀
  rw [neg_zero, Real.exp_zero, mul_one, sub_zero] at hs
  have hv := C.localNorm_offDiag_le hHE hE hu
  have hv0 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) hu
  have hs0 := C.scale_nonneg (H := H) hκ₀ hu
  obtain ⟨Y, D', V', h1, h2, h3, h4, h5, h6, -⟩ := C.exists_unitsOn hcl hH hu hHE.hasFiniteNorm hl
    le_rfl hκ₀ hn ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans hlam)
  refine ⟨Y, D', V', h1, h2, h3, h4, h5.mono (by gcongr), h6.mono ?_⟩
  exact mul_le_mul (div_le_div_of_nonneg_right hs (by positivity)) hv hv0
    (div_nonneg (hs0.trans hs) (by positivity))

/-- **The transformation for a general weight.** Let `w` be submultiplicative on regions that meet
and `w(Z) ≥ e^{κ |Z|}`, `κ > 0`, for the regions `Z` with `H_Z ≠ 0`. Let `‖H‖_w ≤ E`, `0 < θ ≤ 1`,
`n ≥ 1` and `λ ≥ n · 40 M (1 + 2 M) c E / (θ κ)`. Then there are local potentials `D̂`, `V̂` and for
every finite region `Λ` an invertible `Y_Λ` with
`Y_Λ (λ N_Λ + H_Λ) Y_Λ⁻¹ = λ N_Λ + D̂_Λ + V̂_Λ`, `𝒟(D̂) = D̂` term by term, and, in the norm of the
weight `w^{1-θ}`, `‖V̂‖ ≤ 2^{-n} (1 + M) E` and `‖D̂ - 𝒟(H)‖ = O(1 / λ)`. For `θ = 1` only the norm
without a weight is left. -/
theorem exists_unitsOn_of_weight {w : Finset V → ℝ} (hw : IsWeight w) {κ θ : ℝ} (hκ : 0 < κ)
    (hwκ : ∀ Z, H Z ≠ 0 → Real.exp (κ * #Z) ≤ w Z) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hE : 0 ≤ E)
    (hHE : NormLE 0 H E w) (hl : 0 < lam) (hn : 0 < n)
    (hlam : n * (40 * (M * (1 + 2 * M) * c) * E / (θ * κ)) ≤ lam) :
    ∃ (Y : Finset V → Aˣ) (D' V' : Finset V → A), IsLocal 𝔄 D' ∧ IsLocal 𝔄 V' ∧
      (∀ Λ, Y Λ * (lam • N Λ + totalOn Λ H) * ↑(Y Λ)⁻¹ =
        lam • N Λ + totalOn Λ D' + totalOn Λ V') ∧
      (∀ Z, C.diag Z (D' Z) = D' Z) ∧
      NormLE 0 V' ((1 / 2) ^ n * ((1 + M) * E)) (fun Z ↦ w Z ^ (1 - θ)) ∧
      NormLE 0 (D' - fun Z ↦ C.diag Z (H Z))
        (40 * (M * (1 + 2 * M) * c) * E / (θ * κ) / (2 * lam) * ((1 + M) * E))
        (fun Z ↦ w Z ^ (1 - θ)) :=
  C.exists_unitsOn_of_normLE hcl hH (hw.rpow (sub_nonneg.mpr hθ1)) (mul_pos hθ hκ) hE
    (hHE.rpow_weight hθ.le hwκ) hl hn hlam

/-- **The transformation for terms on at most `k` sites, with any decay in the diameter.** Let `u`
be submultiplicative on regions that meet, such as `1`, `e^{μ diam Z}` or a power law
`(1 + diam Z)^p`, let `H_Z = 0` for `|Z| > k`, `‖H‖_u ≤ E`, `n ≥ 1` and
`λ ≥ n · 40 e k M (1 + 2 M) c E`. Then there are local potentials `D̂`, `V̂` and for every finite
region `Λ` an invertible `Y_Λ` with `Y_Λ (λ N_Λ + H_Λ) Y_Λ⁻¹ = λ N_Λ + D̂_Λ + V̂_Λ`, `𝒟(D̂) = D̂`
term by term, and, in the norm of the same weight `u`, `‖V̂‖_u ≤ 2^{-n} (1 + M) e E` and
`‖D̂ - 𝒟(H)‖_u = O(1 / λ)`: the exponent of a power law does not decrease. -/
theorem exists_unitsOn_of_card_le (hu : IsWeight u) {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ Z, H Z ≠ 0 → #Z ≤ k) (hE : 0 ≤ E) (hHE : NormLE 0 H E u) (hl : 0 < lam) (hn : 0 < n)
    (hlam : n * (40 * (M * (1 + 2 * M) * c) * (Real.exp 1 * E) * k) ≤ lam) :
    ∃ (Y : Finset V → Aˣ) (D' V' : Finset V → A), IsLocal 𝔄 D' ∧ IsLocal 𝔄 V' ∧
      (∀ Λ, Y Λ * (lam • N Λ + totalOn Λ H) * ↑(Y Λ)⁻¹ =
        lam • N Λ + totalOn Λ D' + totalOn Λ V') ∧
      (∀ Z, C.diag Z (D' Z) = D' Z) ∧
      NormLE 0 V' ((1 / 2) ^ n * ((1 + M) * (Real.exp 1 * E))) u ∧
      NormLE 0 (D' - fun Z ↦ C.diag Z (H Z)) (40 * (M * (1 + 2 * M) * c) * (Real.exp 1 * E) * k /
        (2 * lam) * ((1 + M) * (Real.exp 1 * E))) u := by
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have h1 := hHE.of_card_le hu (inv_pos.mpr hk0').le hk
  rw [inv_mul_cancel₀ hk0'.ne'] at h1
  simpa only [div_inv_eq_mul] using C.exists_unitsOn_of_normLE hcl hH hu (inv_pos.mpr hk0')
    (by positivity) h1 hl hn (by rwa [div_inv_eq_mul])

end LocalBlockSplitting

end ManyBody
