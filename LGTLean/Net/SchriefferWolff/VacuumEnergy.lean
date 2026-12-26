/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalTerms
import LGTLean.Net.SchriefferWolff.LocalTerms
import LGTLean.Net.SchriefferWolff.LowestEnergy

/-!
# The ground state energy to second order, with an error proportional to the volume

Let `T` be a self-adjoint operator, bounded or not, whose ground state is a local vacuum: there are
a finite set of sites, projections `P_Z` onto the states that are in the vacuum on the region `Z`,
and the energy above the vacuum energy `e₀` is at least `Δ` for every excited site,
```
⟨x, (T - e₀) x⟩ ≥ Δ Σ_l ‖x - P_{l} x‖²        (`ManyBody.IsLocalVacuum`).
```
Let `V = Σ_a V_a` be a sum of terms on at most `k` sites, of strength `Σ_{a ∋ l} ‖V_a‖ ≤ J` at every
site, with the splitting `V_a = D_a + [T, S_a]`, `‖S_a‖ ≤ c ‖V_a‖`, into a part `D_a` that commutes
with the projection onto the vacuum of its support and the commutator with a generator
(`ManyBody.LocalStep`). If `8 J ≤ Δ` and `4 c k J ≤ 1`, the lowest energy of `T + V` satisfies
```
|E₀ - e₀ - Σ_a ⟨Ω, D_a Ω⟩ - Σ_{a ∼ b} ⟨Ω, ½ [S_a, V_b + D_b] Ω⟩| ≤ 8 (c k J)² Σ_a ‖V_a‖
```
(`ManyBody.IsLocalVacuum.abs_lowestEnergy_sub_le`). For `c = 1 / Δ` the error is at most
`8 k² (J³ / Δ²)` for each site. The conditions and the constants do not contain the number of
sites.

**The proof.** The upper bound is the trial state `e^{-S} Ω`. For the lower bound, each
block-diagonal term is bounded below by its vacuum value minus `2 ‖D_a‖` times the number of excited
sites in its support, so that the sum of these terms is controlled by `(2 J / Δ) (T - e₀)`; the
terms of second order have in addition a part that connects the vacuum of the region with excited
states, which costs an energy of fourth order for each term. A second rotation is not needed.

**The gap.** The lower bound holds in the stronger form
`⟨x, (T + V) x⟩ ≥ (E₂ - err) ‖x‖² + (Δ - 8 J) Σ_l ‖y - P_{l} y‖²`, `y = e^S x`
(`ManyBody.IsLocalVacuum.le_inner`). The vectors orthogonal to the trial state therefore have energy
at least `E₂ - err + Δ - 8 J` (`ManyBody.IsLocalVacuum.le_inner_of_inner_eq_zero`). Since `err` is
proportional to the volume, this is a gap only if `Σ_a ‖V_a‖ (c k J)²` is small compared to `Δ`; no
gap uniform in the volume is proved here for general `V`. If all the terms are block-diagonal, the
vacuum is an eigenvector and the gap is at least `Δ - 2 J`, uniformly in the volume
(`ManyBody.IsLocalVacuum.gap_of_blockDiagonal`).

This file mentions no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `thm:local` (line 1938) and Lemma `lemma:new` (line 1558).

**Scope restriction (nondegenerate local vacuum, second order):** the source has an arbitrary ground
space at every site, terms of every order, and finite-dimensional sites with `V` a sum of two-site
terms. Here every site has one ground state and the order is two, the terms act on any number of
sites, and `T` may be unbounded. See `docs/paper-gaps/bdl11_local_vacuum.tex`.

## Main definitions

* `ManyBody.IsLocalVacuum` — a gap for every excited site.
* `ManyBody.IsVacuumScalar` — `P Y P = ⟨Ω, Y Ω⟩ P`.

## Main results

* `ManyBody.IsLocalVacuum.le_inner`, `ManyBody.IsLocalVacuum.exists_trial` — the two bounds.
* `ManyBody.IsLocalVacuum.le_inner_add_of_commute` — the lower bound for a degenerate vacuum.
* `ManyBody.IsLocalVacuum.abs_lowestEnergy_sub_le` — the ground state energy.
* `ManyBody.IsLocalVacuum.gap_of_blockDiagonal` — the uniform gap for block-diagonal terms.
-/

open NormedSpace Finset
open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### One term -/

/-- **`Y` is a scalar on the vacuum of its region**: `P Y P = ⟨Ω, Y Ω⟩ P`, for the projection `P`
onto the states that are in the vacuum on the region where `Y` acts. This holds for the operators
of a region if the vacuum of the region is not degenerate. -/
def IsVacuumScalar (P : E →L[ℂ] E) (Ω : E) (Y : E →L[ℂ] E) : Prop :=
  P * Y * P = ⟪Ω, Y Ω⟫_ℂ • P

variable [CompleteSpace E]

section Term

variable {P Y : E →L[ℂ] E} {Ω : E}

/-- **The energy of one term is bounded below by its vacuum value**, up to the weight of the states
that are excited in its region: if `‖Y‖ ≤ y` and `‖P Y (1 - P)‖² ≤ α β`, then
`⟨x, Y x⟩ ≥ ⟨Ω, Y Ω⟩ ‖x‖² - (2 y + α) ‖x - P x‖² - β ‖x‖²`. -/
theorem IsVacuumScalar.le_inner (hP : IsStarProjection P) (hΩ : ‖Ω‖ = 1)
    (hY : IsSelfAdjoint Y) (h : IsVacuumScalar P Ω Y) {y α β : ℝ} (hy : ‖Y‖ ≤ y) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : ‖P * Y * (1 - P)‖ ^ 2 ≤ α * β) (x : E) :
    (⟪Ω, Y Ω⟫_ℂ).re * ‖x‖ ^ 2 - (2 * y + α) * ‖x - P x‖ ^ 2 - β * ‖x‖ ^ 2 ≤
      (⟪x, Y x⟫_ℂ).re := by
  set w := (⟪Ω, Y Ω⟫_ℂ).re
  set p := P x with hp
  set q := x - P x with hq
  have hPP : ∀ z, P (P z) = P z := fun z ↦
    congrArg (fun A : E →L[ℂ] E ↦ A z) hP.isIdempotentElem
  have hPs : ∀ z z', ⟪P z, z'⟫_ℂ = ⟪z, P z'⟫_ℂ := fun z z' ↦ hP.isSelfAdjoint.isSymmetric z z'
  have hYs : ∀ z z', ⟪Y z, z'⟫_ℂ = ⟪z, Y z'⟫_ℂ := fun z z' ↦ hY.isSymmetric z z'
  have hx : x = p + q := by rw [hq, hp]; abel
  have hpq : ⟪p, q⟫_ℂ = 0 := by
    rw [hp, hq, hPs, map_sub, hPP, sub_self, inner_zero_right]
  have hn : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    conv_lhs => rw [hx]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p q hpq
  have hw : |w| ≤ y := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := Y.le_opNorm Ω
    rw [hΩ, mul_one] at this
    rw [hΩ, one_mul]
    exact this.trans hy
  have h1 : (⟪p, Y p⟫_ℂ).re = w * ‖p‖ ^ 2 := by
    have h2 : P (Y p) = ⟪Ω, Y Ω⟫_ℂ • p := congrArg (fun A : E →L[ℂ] E ↦ A x) h
    have h3 : ⟪p, Y p⟫_ℂ = ⟪Ω, Y Ω⟫_ℂ * ⟪p, p⟫_ℂ := by
      rw [← inner_smul_right, ← h2, ← hPs, hp, hPP]
    have h4 : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [h3, h4, Complex.re_mul_ofReal]
  have h2 : (⟪x, Y x⟫_ℂ).re =
      (⟪p, Y p⟫_ℂ).re + 2 * (⟪p, Y q⟫_ℂ).re + (⟪q, Y q⟫_ℂ).re := by
    conv_lhs => rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right]
    have : (⟪q, Y p⟫_ℂ).re = (⟪p, Y q⟫_ℂ).re := by
      rw [← hYs]
      exact inner_re_symm (𝕜 := ℂ) _ _
    simp only [Complex.add_re, this]
    ring
  have hYn : ∀ (Z : E →L[ℂ] E) (z z' : E), |(⟪z, Z z'⟫_ℂ).re| ≤ ‖Z‖ * (‖z‖ * ‖z'‖) := fun Z z z' ↦
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (Z.le_opNorm z') (norm_nonneg z)).trans_eq (by ring)))
  have h3 := abs_le.mp (hYn Y q q)
  have h4 := abs_le.mp (hYn (P * Y * (1 - P)) p q)
  have h4' : ⟪p, (P * Y * (1 - P)) q⟫_ℂ = ⟪p, Y q⟫_ℂ := by
    have : (P * Y * (1 - P)) q = P (Y q) := by
      change P (Y (q - P q)) = _
      rw [hq, map_sub P, hPP, sub_self, sub_zero]
    rw [this, ← hPs, hp, hPP]
  rw [h4'] at h4
  set c := ‖P * Y * (1 - P)‖
  have h5 : 2 * (c * (‖p‖ * ‖q‖)) ≤ α * ‖q‖ ^ 2 + β * ‖p‖ ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h6 : c ^ 2 * (‖p‖ * ‖q‖) ^ 2 ≤ α * β * (‖p‖ * ‖q‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (α * ‖q‖ ^ 2 - β * ‖p‖ ^ 2)]
  have h6 : ‖Y‖ * (‖q‖ * ‖q‖) ≤ y * ‖q‖ ^ 2 := by
    rw [← sq]
    gcongr
  have h7 : w * ‖q‖ ^ 2 ≤ y * ‖q‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self w).trans hw) (by positivity)
  have h8 : 0 ≤ β * ‖q‖ ^ 2 := by positivity
  rw [h2, h1, hn]
  nlinarith [h3.1, h4.1]

/-- **A block-diagonal term**: if `Y` commutes with `P`, then
`⟨x, Y x⟩ ≥ ⟨Ω, Y Ω⟩ ‖x‖² - 2 y ‖x - P x‖²`. -/
theorem IsVacuumScalar.le_inner_of_commute (hP : IsStarProjection P) (hΩ : ‖Ω‖ = 1)
    (hY : IsSelfAdjoint Y) (h : IsVacuumScalar P Ω Y) (hc : Commute P Y) {y : ℝ} (hy : ‖Y‖ ≤ y)
    (x : E) : (⟪Ω, Y Ω⟫_ℂ).re * ‖x‖ ^ 2 - 2 * y * ‖x - P x‖ ^ 2 ≤ (⟪x, Y x⟫_ℂ).re := by
  have h1 : P * Y * (1 - P) = 0 := by
    rw [hc.eq, mul_assoc, mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self, mul_zero]
  simpa using h.le_inner hP hΩ hY hy le_rfl le_rfl (by rw [h1]; simp) x

end Term

/-! ### The rotation of an unbounded operator -/

/-- **One rotation of a self-adjoint operator**: if `[T, S] = R`, then `e^S` maps the graph of
`T + W` onto the graph of `T + W'`, with `W'` as in `ManyBody.rotated`. -/
theorem mem_graph_exp_rotated_iff {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) {S R W : E →L[ℂ] E}
    (hS : star S = -S) (hR : IsSelfAdjoint R) (hW : IsSelfAdjoint W)
    (h : (S, R) ∈ (operatorDerivation T).graph) {x y : E} :
    (exp S x, exp S y) ∈ (((rotated S R W : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph ↔
      (x, y) ∈ ((W : E →ₗ[ℂ] E) +ᵥ T).graph := by
  have hd := hT.dense_domain
  have h1 := (isClosedDerivation_operatorDerivation hd hT.isClosed).exp_mem_rotated h W
  have h2 := isSkewSymmetric_operatorDerivation hT h1
  rw [DirectRotation.star_exp hS, star_sub, star_mul, star_mul,
    (isSelfAdjoint_rotated hS hR hW).star_eq, hW.star_eq, DirectRotation.star_exp hS] at h2
  rw [mem_graph_operatorDerivation hd] at h1 h2
  set U := exp S
  set U' := exp (-S)
  set B := rotated S R W
  have hU : ∀ x, U' (U x) = x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x)
    (DirectRotation.exp_neg_mul_exp S)
  rw [LinearPMap.mem_graph_vadd_iff, LinearPMap.mem_graph_vadd_iff]
  constructor
  · intro h
    have h3 := h2 _ _ h
    rw [hU] at h3
    convert h3 using 2
    change y - W x = U' (U y - B (U x)) + -(W (U' (U x)) - U' (B (U x)))
    rw [map_sub, hU, hU]
    abel
  · intro h
    convert h1 _ _ h using 2
    change U y - B (U x) = U (y - W x) + (U (W x) - B (U x))
    rw [map_sub]
    abel

/-- The exponential of a skew-adjoint operator preserves inner products. -/
theorem inner_exp_exp {S : E →L[ℂ] E} (hS : star S = -S) (x y : E) :
    ⟪exp S x, exp S y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    DirectRotation.star_exp hS]
  exact congrArg _ (congrArg (fun A : E →L[ℂ] E ↦ A y) (DirectRotation.exp_neg_mul_exp S))

theorem norm_exp_apply {S : E →L[ℂ] E} (hS : star S = -S) (x : E) : ‖exp S x‖ = ‖x‖ := by
  have h1 := re_inner_self (exp S x)
  rw [inner_exp_exp hS, re_inner_self] at h1
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1).symm

/-! ### Local vacuum -/

/-- **A local vacuum**: the normalized vector `Ω` is an eigenvector of `T` with eigenvalue `e₀`;
`P_Z` is the projection onto the states that are in the vacuum on the region `Z`, with
`1 - P_Z ≤ Σ_{l ∈ Z} (1 - P_{l})`; and `T - e₀ ≥ Δ Σ_l (1 - P_{l})`: every excited site costs an
energy at least `Δ`. An example is a sum of terms on single sites, each with a unique ground state
and a gap `Δ`. Source: arXiv:1105.0675, lines 1488–1513. -/
structure IsLocalVacuum {Λ : Type*} [Fintype Λ] (T : E →ₗ.[ℂ] E) (P : Finset Λ → E →L[ℂ] E) (Ω : E)
    (e₀ Δ : ℝ) : Prop where
  /-- The projections onto the vacuum of a region. -/
  isStarProjection Z : IsStarProjection (P Z)
  /-- A region is excited only if one of its sites is. -/
  norm_sub_sq_le Z x : ‖x - P Z x‖ ^ 2 ≤ ∑ l ∈ Z, ‖x - P {l} x‖ ^ 2
  /-- Every excited site costs the energy `Δ`. -/
  le_inner_graph {x y : E} (h : (x, y) ∈ T.graph) :
    e₀ * ‖x‖ ^ 2 + Δ * ∑ l, ‖x - P {l} x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re
  /-- The vacuum is normalized. -/
  norm_vacuum : ‖Ω‖ = 1
  /-- The vacuum is an eigenvector. -/
  vacuum_mem : (Ω, (e₀ : ℂ) • Ω) ∈ T.graph

namespace IsLocalVacuum

variable {Λ : Type*} [Fintype Λ] {T : E →ₗ.[ℂ] E} {P : Finset Λ → E →L[ℂ] E} {Ω : E}
  {e₀ Δ : ℝ} (hv : IsLocalVacuum T P Ω e₀ Δ)
include hv

/-- The vacuum is the vacuum of every region. -/
theorem apply_vacuum (hΔ : 0 < Δ) (Z : Finset Λ) : P Z Ω = Ω := by
  have h1 := hv.le_inner_graph hv.vacuum_mem
  have h2 : (⟪Ω, (e₀ : ℂ) • Ω⟫_ℂ).re = e₀ * ‖Ω‖ ^ 2 := by
    rw [inner_smul_right, Complex.re_ofReal_mul, re_inner_self]
  have h3 : ∑ l, ‖Ω - P {l} Ω‖ ^ 2 ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := Δ) ?_ hΔ
    linarith
  have h4 : ‖Ω - P Z Ω‖ ^ 2 ≤ 0 := (hv.norm_sub_sq_le Z Ω).trans
    ((sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans h3)
  have h5 : ‖Ω - P Z Ω‖ = 0 := by
    have := sq_nonneg ‖Ω - P Z Ω‖
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 this)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h5)).symm

/-- **Local terms are controlled by the number of excited sites**: if the terms at every site have
total strength at most `J`, then `Σ_e y_e ‖x - P_{Z_e} x‖² ≤ J Σ_l ‖x - P_{l} x‖²`. -/
theorem sum_mul_norm_sub_sq_le [DecidableEq Λ] {κ : Type*} (s : Finset κ) {Z : κ → Finset Λ}
    {y : κ → ℝ} (hy : ∀ e ∈ s, 0 ≤ y e) {J : ℝ} (hJ : ∀ l, ∑ e ∈ s with l ∈ Z e, y e ≤ J) (x : E) :
    ∑ e ∈ s, y e * ‖x - P (Z e) x‖ ^ 2 ≤ J * ∑ l, ‖x - P {l} x‖ ^ 2 := by
  calc _ ≤ ∑ e ∈ s, y e * ∑ l ∈ Z e, ‖x - P {l} x‖ ^ 2 :=
        sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hv.norm_sub_sq_le _ _) (hy e he)
    _ = ∑ l, (∑ e ∈ s with l ∈ Z e, y e) * ‖x - P {l} x‖ ^ 2 := by
        have h1 : ∀ e, ∑ l ∈ Z e, ‖x - P {l} x‖ ^ 2 =
            ∑ l, if l ∈ Z e then ‖x - P {l} x‖ ^ 2 else 0 := fun e ↦ by
          rw [← sum_filter, filter_univ_mem]
        simp only [h1, mul_sum, sum_mul, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun l _ ↦ sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> simp
    _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hJ l) (by positivity)

/-! ### The energy to second order -/

section Energy

variable [DecidableEq Λ] {ι : Type*} [Fintype ι] {supp : ι → Finset Λ} {V D S : ι → E →L[ℂ] E}
  {v : ι → ℝ} {c J : ℝ} {k : ℕ}

omit hv [Fintype Λ] [DecidableEq Λ] in
/-- **The energy to second order**
`E₂ = e₀ + Σ_a ⟨Ω, D_a Ω⟩ + Σ_{a, b} ⟨Ω, ½ [S_a, V_b + D_b] Ω⟩`. -/
noncomputable def secondOrderEnergy (Ω : E) (e₀ : ℝ) (V D S : ι → E →L[ℂ] E) : ℝ :=
  e₀ + ∑ a, (⟪Ω, D a Ω⟫_ℂ).re + ∑ p, (⟪Ω, LocalStep.secondTerm V D S p Ω⟫_ℂ).re

variable (h : LocalStep (operatorDerivation T) (fun a b ↦ ¬Disjoint (supp a) (supp b)) V D S v c)
  (hVs : ∀ a, IsSelfAdjoint (V a)) (hDs : ∀ a, IsSelfAdjoint (D a))
  (hDc : ∀ a, Commute (P (supp a)) (D a)) (hD : ∀ a, IsVacuumScalar (P (supp a)) Ω (D a))
  (hX : ∀ a b, ¬Disjoint (supp a) (supp b) →
    IsVacuumScalar (P (supp a ∪ supp b)) Ω (LocalStep.secondTerm V D S (a, b)))
  (hk : ∀ a, #(supp a) ≤ k) (hJ0 : 0 ≤ J) (hJ : ∀ l, ∑ a with l ∈ supp a, v a ≤ J)

include hDs hDc hD hJ in
/-- **Block-diagonal terms are controlled by the number of excited sites**:
`⟨x, Σ_a D_a x⟩ ≥ Σ_a ⟨Ω, D_a Ω⟩ ‖x‖² - 2 J Σ_l ‖x - P_{l} x‖²`. -/
theorem le_inner_sum_of_commute (hv0 : ∀ a, 0 ≤ v a) (hDn : ∀ a, ‖D a‖ ≤ v a) (x : E) :
    (∑ a, (⟪Ω, D a Ω⟫_ℂ).re) * ‖x‖ ^ 2 - 2 * J * ∑ l, ‖x - P {l} x‖ ^ 2 ≤
      (⟪x, (∑ a, D a) x⟫_ℂ).re := by
  have h1 := hv.sum_mul_norm_sub_sq_le univ (Z := supp) (fun a _ ↦ hv0 a) hJ x
  have h2 := sum_le_sum fun a (_ : a ∈ univ) ↦ (hD a).le_inner_of_commute (hv.isStarProjection _)
    hv.norm_vacuum (hDs a) (hDc a) (hDn a) x
  rw [_root_.sum_apply, inner_sum, Complex.re_sum]
  refine le_trans ?_ h2
  rw [sum_sub_distrib, ← sum_mul]
  have h3 : ∑ a, 2 * v a * ‖x - P (supp a) x‖ ^ 2 =
      2 * ∑ a, v a * ‖x - P (supp a) x‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [h3]
  linarith

include h hk hJ0 hJ in
/-- **A family of terms for the pairs of overlapping regions**, each a scalar on the vacuum of its
region and of the size of a term of second order: with `K = k J` and `4 c K ≤ 1`,
`⟨x, Σ_p Y_p x⟩ ≥ Σ_p ⟨Ω, Y_p Ω⟩ ‖x‖² - 6 J Σ_l ‖x - P_{l} x‖² - 2 (c K)² Σ_a v_a ‖x‖²`. -/
theorem le_inner_sum_pairs {Y : ι × ι → E →L[ℂ] E} (hYs : ∀ p, IsSelfAdjoint (Y p))
    (hYn : ∀ p, ‖Y p‖ ≤ 2 * c * (v p.1 * v p.2))
    (hY0 : ∀ p, Disjoint (supp p.1) (supp p.2) → Y p = 0)
    (hY : ∀ a b, ¬Disjoint (supp a) (supp b) → IsVacuumScalar (P (supp a ∪ supp b)) Ω (Y (a, b)))
    (hc : 4 * (c * (k * J)) ≤ 1) (x : E) :
    (∑ p, (⟪Ω, Y p Ω⟫_ℂ).re) * ‖x‖ ^ 2 -
        6 * J * ∑ l, ‖x - P {l} x‖ ^ 2 - 2 * (c * (k * J)) ^ 2 * (∑ a, v a) * ‖x‖ ^ 2 ≤
      (⟪x, (∑ p, Y p) x⟫_ℂ).re := by
  set K : ℝ := k * J with hKdef
  have hK0 : 0 ≤ K := by positivity
  have h0 := h.bound_nonneg
  have hc0 := h.nonneg
  have hK : ∀ a, ∑ b with ¬Disjoint (supp a) (supp b), v b ≤ K := fun a ↦ by
    have h1 := ProductFormula.sum_norm_meets_le v supp hk hJ0
      (fun l ↦ by simpa only [Real.norm_of_nonneg (h0 _)] using hJ l) a
    simpa only [Real.norm_of_nonneg (h0 _)] using h1
  have hr : ∀ a b, ¬Disjoint (supp a) (supp b) → ¬Disjoint (supp b) (supp a) := fun a b hab ↦ by
    rwa [disjoint_comm]
  set s : Finset (ι × ι) := univ.filter fun p ↦ ¬Disjoint (supp p.1) (supp p.2) with hs
  have hsum : ∀ f : ι × ι → ℝ, (∀ p, ¬¬Disjoint (supp p.1) (supp p.2) → f p = 0) →
      ∑ p, f p = ∑ p ∈ s, f p := fun f hf ↦ by
    rw [hs, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · exact hf p (not_not.mpr hp)
    · rfl
  -- the bound of each term
  have hterm : ∀ p ∈ s, (⟪Ω, Y p Ω⟫_ℂ).re * ‖x‖ ^ 2 -
      (4 * c + 2 / K) * (v p.1 * v p.2 * ‖x - P (supp p.1 ∪ supp p.2) x‖ ^ 2) -
        2 * c ^ 2 * K * (v p.1 * v p.2) * ‖x‖ ^ 2 ≤
      (⟪x, Y p x⟫_ℂ).re := fun p hp ↦ by
    have hp' : ¬Disjoint (supp p.1) (supp p.2) := (mem_filter.mp hp).2
    have hv1 := h0 p.1
    have hv2 := h0 p.2
    have hn := hYn p
    have hP := hv.isStarProjection (supp p.1 ∪ supp p.2)
    have h2 := (hY p.1 p.2 hp').le_inner hP hv.norm_vacuum (hYs p)
      hn (α := 2 * (v p.1 * v p.2) / K) (β := 2 * c ^ 2 * K * (v p.1 * v p.2)) (by positivity)
      (by positivity) ?_ x
    · refine le_trans (le_of_eq ?_) h2
      ring
    · have hle : ‖P (supp p.1 ∪ supp p.2) * Y p *
          (1 - P (supp p.1 ∪ supp p.2))‖ ≤ 2 * c * (v p.1 * v p.2) := by
        refine (norm_mul_le _ _).trans (le_trans ?_ hn)
        refine (mul_le_of_le_one_right (norm_nonneg _) hP.one_sub.norm_le).trans ?_
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)
      rcases hK0.eq_or_lt with hK1 | hK1
      · have h3 : v p.2 = 0 := by
          refine le_antisymm ?_ hv2
          rw [hK1]
          exact (single_le_sum (f := v) (fun b _ ↦ h0 b) (mem_filter.mpr ⟨mem_univ _, hp'⟩)).trans
            (hK p.1)
        rw [h3, mul_zero, mul_zero] at hle
        rw [le_antisymm hle (norm_nonneg _), h3]
        simp
      · calc _ ≤ (2 * c * (v p.1 * v p.2)) ^ 2 := by gcongr
          _ = _ := by field_simp
  have h1 := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul, ← mul_sum] at h1
  -- the number of excited sites
  have h2 : ∑ p ∈ s, v p.1 * v p.2 * ‖x - P (supp p.1 ∪ supp p.2) x‖ ^ 2 ≤
      2 * (J * K) * ∑ l, ‖x - P {l} x‖ ^ 2 := by
    refine hv.sum_mul_norm_sub_sq_le s (Z := fun p ↦ supp p.1 ∪ supp p.2)
      (fun p _ ↦ mul_nonneg (h0 _) (h0 _)) (fun l ↦ ?_) x
    have h3 := h.sum_pair_le_of hr hK (Q := fun a ↦ l ∈ supp a) hK0 (hJ l)
    refine le_trans (le_of_eq ?_) h3
    rw [hs, filter_filter]
    simp only [mem_union]
  have h3 := h.sum_overlap_le hK
  have h4 : (4 * c + 2 / K) * (2 * (J * K) * ∑ l, ‖x - P {l} x‖ ^ 2) ≤
      6 * J * ∑ l, ‖x - P {l} x‖ ^ 2 := by
    have h5 : (4 * c + 2 / K) * (2 * (J * K)) ≤ 6 * J := by
      have h6 : 2 / K * (2 * (J * K)) ≤ 4 * J := by
        rcases hK0.eq_or_lt with hK1 | hK1
        · rw [← hK1]
          simpa using hJ0
        · exact le_of_eq (by field_simp; ring)
      have h7 : 4 * c * (2 * (J * K)) ≤ 2 * J := by nlinarith
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 (sum_nonneg fun _ _ ↦ by positivity)
  have h5 : 2 * c ^ 2 * K * (∑ p ∈ s, v p.1 * v p.2) * ‖x‖ ^ 2 ≤
      2 * (c * K) ^ 2 * (∑ a, v a) * ‖x‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ 2 * c ^ 2 * K * (K * ∑ a, v a) := by gcongr
      _ = _ := by ring
  have h6 : (4 * c + 2 / K) * ∑ p ∈ s, v p.1 * v p.2 * ‖x - P (supp p.1 ∪ supp p.2) x‖ ^ 2 ≤
      (4 * c + 2 / K) * (2 * (J * K) * ∑ l, ‖x - P {l} x‖ ^ 2) := by gcongr
  rw [_root_.sum_apply, inner_sum, Complex.re_sum,
    hsum _ fun p hp ↦ by rw [hY0 p (not_not.1 hp)]; simp,
    hsum _ fun p hp ↦ by rw [hY0 p (not_not.1 hp)]; simp]
  linarith

include h hVs hDs hX hk hJ0 hJ in
/-- **The terms of second order**: with `K = k J` and `4 c K ≤ 1`,
`⟨x, Σ_p X_p x⟩ ≥ Σ_p ⟨Ω, X_p Ω⟩ ‖x‖² - 6 J Σ_l ‖x - P_{l} x‖² - 2 (c K)² Σ_a v_a ‖x‖²`. -/
theorem le_inner_sum_secondTerm (hc : 4 * (c * (k * J)) ≤ 1) (x : E) :
    (∑ p, (⟪Ω, LocalStep.secondTerm V D S p Ω⟫_ℂ).re) * ‖x‖ ^ 2 -
        6 * J * ∑ l, ‖x - P {l} x‖ ^ 2 - 2 * (c * (k * J)) ^ 2 * (∑ a, v a) * ‖x‖ ^ 2 ≤
      (⟪x, (∑ p, LocalStep.secondTerm V D S p) x⟫_ℂ).re := by
  exact hv.le_inner_sum_pairs h hk hJ0 hJ (h.isSelfAdjoint_secondTerm hVs hDs) h.norm_secondTerm_le
    (fun p hp ↦ h.secondTerm_eq_zero (not_not.2 hp)) hX hc x

omit hv [Fintype Λ] in
include h hk hJ0 hJ in
/-- The transformed terms in a state, up to the error of third order. -/
private theorem abs_re_inner_rotated_sub_le (z : E) :
    |(⟪z, rotated (∑ a, S a) (∑ a, V a - ∑ a, D a) (∑ a, V a) z⟫_ℂ).re -
        ((⟪z, (∑ a, D a) z⟫_ℂ).re + (⟪z, (∑ p, LocalStep.secondTerm V D S p) z⟫_ℂ).re)| ≤
      16 / 3 * (c * (k * J)) ^ 2 * (∑ a, v a) * ‖z‖ ^ 2 := by
  have h0 := h.bound_nonneg
  have hK : ∀ a, ∑ b with ¬Disjoint (supp a) (supp b), v b ≤ k * J := fun a ↦ by
    have h1 := ProductFormula.sum_norm_meets_le v supp hk hJ0
      (fun l ↦ by simpa only [Real.norm_of_nonneg (h0 _)] using hJ l) a
    simpa only [Real.norm_of_nonneg (h0 _)] using h1
  have h1 := h.norm_rotated_sub_le (fun a b hab ↦ by rwa [disjoint_comm]) hK
  set W := rotated (∑ a, S a) (∑ a, V a - ∑ a, D a) (∑ a, V a)
  set Y := ∑ a, D a + ∑ p, LocalStep.secondTerm V D S p with hY
  have h2 : (⟪z, W z⟫_ℂ).re - ((⟪z, (∑ a, D a) z⟫_ℂ).re +
      (⟪z, (∑ p, LocalStep.secondTerm V D S p) z⟫_ℂ).re) = (⟪z, (W - Y) z⟫_ℂ).re := by
    rw [hY, sub_apply, add_apply, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  rw [h2]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc _ ≤ ‖z‖ * (16 / 3 * (c * (k * J)) ^ 2 * (∑ a, v a) * ‖z‖) := by
        gcongr
        exact (W - Y).le_of_opNorm_le h1 z
    _ = _ := by ring

include h hVs hDs hDc hD hX hk hJ0 hJ

/-- **The lower bound**: for `K = k J`, `4 c K ≤ 1` and every `x` in the domain of `T + V`,
`⟨x, (T + V) x⟩ ≥ (E₂ - 8 (c K)² Σ_a v_a) ‖x‖² + (Δ - 8 J) Σ_l ‖y - P_{l} y‖²` with `y = e^S x`. -/
theorem le_inner (hT : IsSelfAdjoint T) (hc : 4 * (c * (k * J)) ≤ 1) {x y : E}
    (hxy : (x, y) ∈ (((∑ a, V a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph) :
    (secondOrderEnergy Ω e₀ V D S - 8 * (c * (k * J)) ^ 2 * ∑ a, v a) * ‖x‖ ^ 2 +
        (Δ - 8 * J) * ∑ l, ‖exp (∑ a, S a) x - P {l} (exp (∑ a, S a) x)‖ ^ 2 ≤
      (⟪x, y⟫_ℂ).re := by
  have hS := h.star_sum_gen
  have hVV : IsSelfAdjoint (∑ a, V a) := isSelfAdjoint_sum _ fun a _ ↦ hVs a
  have hDD : IsSelfAdjoint (∑ a, D a) := isSelfAdjoint_sum _ fun a _ ↦ hDs a
  have h1 := (mem_graph_exp_rotated_iff hT hS (hVV.sub hDD) hVV h.sum_mem_graph).mpr hxy
  rw [LinearPMap.mem_graph_vadd_iff] at h1
  have h2 := hv.le_inner_graph h1
  have h3 := hv.le_inner_sum_of_commute hDs hDc hD hJ h.bound_nonneg h.norm_diag_le
    (exp (∑ a, S a) x)
  have h4 := hv.le_inner_sum_secondTerm h hVs hDs hX hk hJ0 hJ hc (exp (∑ a, S a) x)
  have h5 := (abs_le.mp (abs_re_inner_rotated_sub_le h hk hJ0 hJ (exp (∑ a, S a) x))).1
  rw [inner_sub_right, inner_exp_exp hS, Complex.sub_re] at h2
  have h6 : 0 ≤ (c * (k * J)) ^ 2 * (∑ a, v a) * ‖x‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ h.bound_nonneg a)) (sq_nonneg _)
  rw [norm_exp_apply hS] at h2 h3 h4 h5
  rw [ContinuousLinearMap.coe_coe] at h2
  rw [secondOrderEnergy]
  linarith

omit hX in
/-- **The lower bound for a degenerate second order.** The terms of second order need not be scalars
on the vacuum of their regions: they are `X_p = Y_p + (X_p - Y_p)` with scalars `Y_p`, and the sum
`N` of the rests commutes with the generator, for example because it is a conserved number. Then
`⟨x, (T + V) x⟩ ≥ (E₂ - 8 (c K)² Σ_a v_a) ‖x‖² + ⟨x, N x⟩`, where `E₂` is the energy to second order
with `Y_p` in place of `X_p`. -/
theorem le_inner_add_of_commute {Y : ι × ι → E →L[ℂ] E} (hYs : ∀ p, IsSelfAdjoint (Y p))
    (hYn : ∀ p, ‖Y p‖ ≤ 2 * c * (v p.1 * v p.2))
    (hY0 : ∀ p, Disjoint (supp p.1) (supp p.2) → Y p = 0)
    (hY : ∀ a b, ¬Disjoint (supp a) (supp b) → IsVacuumScalar (P (supp a ∪ supp b)) Ω (Y (a, b)))
    {N : E →L[ℂ] E} (hN : ∑ p, LocalStep.secondTerm V D S p = ∑ p, Y p + N)
    (hNS : Commute N (∑ a, S a)) (hT : IsSelfAdjoint T) (hJΔ : 8 * J ≤ Δ)
    (hc : 4 * (c * (k * J)) ≤ 1) {x y : E}
    (hxy : (x, y) ∈ (((∑ a, V a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph) :
    (e₀ + ∑ a, (⟪Ω, D a Ω⟫_ℂ).re + ∑ p, (⟪Ω, Y p Ω⟫_ℂ).re -
        8 * (c * (k * J)) ^ 2 * ∑ a, v a) * ‖x‖ ^ 2 + (⟪x, N x⟫_ℂ).re ≤ (⟪x, y⟫_ℂ).re := by
  have hS := h.star_sum_gen
  have hVV : IsSelfAdjoint (∑ a, V a) := isSelfAdjoint_sum _ fun a _ ↦ hVs a
  have hDD : IsSelfAdjoint (∑ a, D a) := isSelfAdjoint_sum _ fun a _ ↦ hDs a
  have h1 := (mem_graph_exp_rotated_iff hT hS (hVV.sub hDD) hVV h.sum_mem_graph).mpr hxy
  rw [LinearPMap.mem_graph_vadd_iff] at h1
  have h2 := hv.le_inner_graph h1
  have h3 := hv.le_inner_sum_of_commute hDs hDc hD hJ h.bound_nonneg h.norm_diag_le
    (exp (∑ a, S a) x)
  have h4 := hv.le_inner_sum_pairs h hk hJ0 hJ hYs hYn hY0 hY hc (exp (∑ a, S a) x)
  have h5 := (abs_le.mp (abs_re_inner_rotated_sub_le h hk hJ0 hJ (exp (∑ a, S a) x))).1
  rw [inner_sub_right, inner_exp_exp hS, Complex.sub_re] at h2
  have h6 : 0 ≤ (c * (k * J)) ^ 2 * (∑ a, v a) * ‖x‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ h.bound_nonneg a)) (sq_nonneg _)
  have h7 : ⟪exp (∑ a, S a) x, N (exp (∑ a, S a) x)⟫_ℂ = ⟪x, N x⟫_ℂ := by
    have h8 : N (exp (∑ a, S a) x) = exp (∑ a, S a) (N x) :=
      congrArg (fun A : E →L[ℂ] E ↦ A x) hNS.exp_right.eq
    rw [h8, inner_exp_exp hS]
  have h8 : 0 ≤ (Δ - 8 * J) *
      ∑ l, ‖exp (∑ a, S a) x - P {l} (exp (∑ a, S a) x)‖ ^ 2 :=
    mul_nonneg (by linarith) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hN, add_apply, inner_add_right, Complex.add_re, h7] at h5
  rw [norm_exp_apply hS] at h2 h3 h4 h5
  rw [ContinuousLinearMap.coe_coe] at h2
  linarith

omit hDc hD hX in
/-- **The trial state** `e^{-S} Ω` is a unit vector of the domain with energy at most
`E₂ + 8 (c K)² Σ_a v_a`, `K = k J`. -/
theorem exists_trial (hT : IsSelfAdjoint T) :
    ∃ y, (exp (-∑ a, S a) Ω, y) ∈ (((∑ a, V a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph ∧
      ‖exp (-∑ a, S a) Ω‖ = 1 ∧ (⟪exp (-∑ a, S a) Ω, y⟫_ℂ).re ≤
        secondOrderEnergy Ω e₀ V D S + 8 * (c * (k * J)) ^ 2 * ∑ a, v a := by
  have hS := h.star_sum_gen
  have hS' : star (-∑ a, S a) = - -∑ a, S a := by rw [star_neg, hS]
  have hVV : IsSelfAdjoint (∑ a, V a) := isSelfAdjoint_sum _ fun a _ ↦ hVs a
  have hDD : IsSelfAdjoint (∑ a, D a) := isSelfAdjoint_sum _ fun a _ ↦ hDs a
  have hU : ∀ x, exp (∑ a, S a) (exp (-∑ a, S a) x) = x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (DirectRotation.exp_mul_exp_neg _)
  set W := rotated (∑ a, S a) (∑ a, V a - ∑ a, D a) (∑ a, V a) with hW
  have h1 : (exp (∑ a, S a) (exp (-∑ a, S a) Ω),
      exp (∑ a, S a) (exp (-∑ a, S a) ((e₀ : ℂ) • Ω + W Ω))) ∈
        ((W : E →ₗ[ℂ] E) +ᵥ T).graph := by
    rw [hU, hU, LinearPMap.mem_graph_vadd_iff, ContinuousLinearMap.coe_coe, add_sub_cancel_right]
    exact hv.vacuum_mem
  refine ⟨_, (mem_graph_exp_rotated_iff hT hS (hVV.sub hDD) hVV h.sum_mem_graph).mp h1,
    (norm_exp_apply hS' _).trans hv.norm_vacuum, ?_⟩
  have h5 := (abs_le.mp (abs_re_inner_rotated_sub_le h hk hJ0 hJ Ω)).2
  rw [← hW, hv.norm_vacuum, _root_.sum_apply, _root_.sum_apply, inner_sum, inner_sum,
    Complex.re_sum, Complex.re_sum] at h5
  have h6 : 0 ≤ (c * (k * J)) ^ 2 * (∑ a, v a) :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ h.bound_nonneg a)
  rw [inner_exp_exp hS', inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    re_inner_self, hv.norm_vacuum, secondOrderEnergy]
  linarith

/-- **The ground state energy to second order with an error proportional to the volume**: if
`8 J ≤ Δ` and `4 c k J ≤ 1`, then `|E₀ - E₂| ≤ 8 (c k J)² Σ_a v_a`. Source: arXiv:1105.0675,
`thm:local`, line 1938. -/
theorem abs_lowestEnergy_sub_le (hT : IsSelfAdjoint T) (hJΔ : 8 * J ≤ Δ)
    (hc : 4 * (c * (k * J)) ≤ 1) :
    |lowestEnergy (((∑ a, V a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T) - secondOrderEnergy Ω e₀ V D S| ≤
      8 * (c * (k * J)) ^ 2 * ∑ a, v a := by
  obtain ⟨y, h1, h2, h3⟩ := hv.exists_trial h hVs hDs hk hJ0 hJ hT
  have h4 := lowestEnergy_mem_Icc
    (a := secondOrderEnergy Ω e₀ V D S - 8 * (c * (k * J)) ^ 2 * ∑ a, v a)
    (fun x y hxy ↦ by
      have h5 := hv.le_inner h hVs hDs hDc hD hX hk hJ0 hJ hT hc hxy
      have h6 : 0 ≤ (Δ - 8 * J) *
          ∑ l, ‖exp (∑ a, S a) x - P {l} (exp (∑ a, S a) x)‖ ^ 2 :=
        mul_nonneg (by linarith) (sum_nonneg fun _ _ ↦ by positivity)
      linarith) h1 h2 h3
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2]

/-- **The energies above the trial state**: if in addition only the vacuum is in the vacuum at every
site, every vector `x` orthogonal to the trial state `e^{-S} Ω` has
`⟨x, (T + V) x⟩ ≥ (E₂ - 8 (c K)² Σ_a v_a + Δ - 8 J) ‖x‖²`. -/
theorem le_inner_of_inner_eq_zero (hT : IsSelfAdjoint T) (hJΔ : 8 * J ≤ Δ)
    (hc : 4 * (c * (k * J)) ≤ 1) (hP : ∀ x, P univ x = ⟪Ω, x⟫_ℂ • Ω) {x y : E}
    (hxy : (x, y) ∈ (((∑ a, V a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph)
    (hx : ⟪exp (-∑ a, S a) Ω, x⟫_ℂ = 0) :
    (secondOrderEnergy Ω e₀ V D S - 8 * (c * (k * J)) ^ 2 * ∑ a, v a + (Δ - 8 * J)) * ‖x‖ ^ 2 ≤
      (⟪x, y⟫_ℂ).re := by
  have h1 := hv.le_inner h hVs hDs hDc hD hX hk hJ0 hJ hT hc hxy
  have hS := h.star_sum_gen
  set z := exp (∑ a, S a) x with hz
  have h2 : ⟪Ω, z⟫_ℂ = 0 := by
    have h3 := inner_exp_exp hS (exp (-∑ a, S a) Ω) x
    rwa [hx, show exp (∑ a, S a) (exp (-∑ a, S a) Ω) = Ω from
      congrArg (fun A : E →L[ℂ] E ↦ A Ω) (DirectRotation.exp_mul_exp_neg _)] at h3
  have h3 := hv.norm_sub_sq_le univ z
  rw [hP, h2, zero_smul, sub_zero, hz, norm_exp_apply hS, ← hz] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hJΔ)
  rw [add_mul]
  linarith

omit h hVs hX hk hJ0 in
/-- **A uniform gap for block-diagonal terms**: if every term `D_a` commutes with the projection
onto the vacuum of its support, the vacuum is an eigenvector of `T + Σ_a D_a`, and the vectors
orthogonal to it have energy larger by at least `Δ - 2 J`, for any number of sites. For a
nondegenerate vacuum this sharpens arXiv:1105.0675, Lemma `lemma:new` (line 1558), which has no
statement on the gap and the condition `2^{k+2} J < Δ` for terms on `k` sites. -/
theorem gap_of_blockDiagonal (hv0 : ∀ a, 0 ≤ v a) (hDn : ∀ a, ‖D a‖ ≤ v a) (hΔ : 0 < Δ)
    (hJΔ : 2 * J ≤ Δ) (hP : ∀ x, P univ x = ⟪Ω, x⟫_ℂ • Ω) :
    (Ω, ((e₀ + ∑ a, (⟪Ω, D a Ω⟫_ℂ).re : ℝ) : ℂ) • Ω) ∈
        (((∑ a, D a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph ∧
      ∀ x y, (x, y) ∈ (((∑ a, D a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph → ⟪Ω, x⟫_ℂ = 0 →
        (e₀ + ∑ a, (⟪Ω, D a Ω⟫_ℂ).re + (Δ - 2 * J)) * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  constructor
  · rw [LinearPMap.mem_graph_vadd_iff]
    convert hv.vacuum_mem using 2
    have h1 : ∀ a, D a Ω = ((⟪Ω, D a Ω⟫_ℂ).re : ℂ) • Ω := fun a ↦ by
      have hΩ := hv.apply_vacuum hΔ (supp a)
      have h2 : P (supp a) (D a (P (supp a) Ω)) = ⟪Ω, D a Ω⟫_ℂ • P (supp a) Ω :=
        congrArg (fun A : E →L[ℂ] E ↦ A Ω) (hD a)
      have h3 : P (supp a) (D a Ω) = D a (P (supp a) Ω) :=
        congrArg (fun A : E →L[ℂ] E ↦ A Ω) (hDc a).eq
      rw [hΩ] at h2 h3
      rw [h3] at h2
      have h4 : ((⟪Ω, D a Ω⟫_ℂ).re : ℂ) = ⟪Ω, D a Ω⟫_ℂ := by
        refine Complex.conj_eq_iff_re.mp ?_
        rw [inner_conj_symm]
        exact (hDs a).isSymmetric Ω Ω
      rw [h4]
      exact h2
    rw [ContinuousLinearMap.coe_coe, _root_.sum_apply, sum_congr rfl fun a _ ↦ h1 a, ← sum_smul,
      ← sub_smul]
    push_cast
    rw [add_sub_cancel_right]
  · intro x y hxy hx
    rw [LinearPMap.mem_graph_vadd_iff] at hxy
    have h1 := hv.le_inner_graph hxy
    have h2 := hv.le_inner_sum_of_commute hDs hDc hD hJ hv0 hDn x
    have h3 := hv.norm_sub_sq_le univ x
    rw [hP, hx, zero_smul, sub_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hJΔ)
    rw [inner_sub_right, Complex.sub_re, ContinuousLinearMap.coe_coe] at h1
    linarith

end Energy

end IsLocalVacuum

end ManyBody
