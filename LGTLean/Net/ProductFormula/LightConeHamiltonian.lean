/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LatticePowerSum
import LGTLean.Net.LightConeSteps
import LGTLean.Net.ProductFormula.OrderBound

/-!
# The light cone of a product formula and the evolution of a local observable

Let `H` be a sum of terms on a finite part of `ℤ^d` and let `O` be supported in a ball of radius
`x₀`. A formula with `Υ` stages and `r` steps reaches a ball of radius `x₀ + r Γ ℓ`, `Γ = Υ + 1`, if
the terms are grouped into shells of width `ℓ`. Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854,
`app.tex`, `prop:pf-local-obs`, compare the evolution of `O` under `H` with the evolution under a
Hamiltonian `H_lc` with support in this ball: for power laws of exponent `α > 2d` and a formula of
order `p` the error is

`O(t (x₀ + r Γ ℓ)^{d-1} (ℓ^{-(α-d-1)} + ℓ t^p / r^p))`.

This file proves the bound with explicit constants that do not depend on the finite part `Λ` of
`ℤ^d`, for all times and on-site terms of any size, where `H_lc` consists of all terms that are
supported in the ball:

* `ProductFormula.norm_flow_sub_flow_lightCone_le` — for terms on at most `m` sites whose norms
  decay like a power law of exponent `α > d + 1` in the diameter of the support;
* `ProductFormula.norm_flow_sub_flow_lightCone_le_of_range` — for terms of range at most `ℓ`, where
  the first term is absent;
* `ProductFormula.norm_flow_sub_flow_lightCone_le_of_powerLaw` — for the two-body power laws of the
  source, for which `α > d + 1` is weaker than `α > 2d`.

The proof does not go through the formula. In each of the `r` steps the terms that reach across one
of the `Γ` shells are removed, and the evolutions under the remaining terms are compared by the
Lieb–Robinson bound, which gives the power `(|t| / r)^p` for every `p ≤ Γ`
(`ManyBody.norm_flow_sub_flow_ball_le_of_steps`). The formula enters through its order `p` alone,
which is at most `Υ + 1 = Γ` (`ProductFormula.IsFormulaOfOrder.le_stages_add_one`). The differences
from the argument of the source are described in `docs/paper-gaps/cstwz19_local_observables.tex`.

These statements mention no gauge theory and belong in QICLean.
-/

open Finset ManyBody
open LGT.PeriodicAverage (flow)

noncomputable section

namespace ProductFormula

variable {A τ : Type*} [CStarAlgebra A] [Fintype τ] {d : ℕ} {𝔄 : LocalNet ℂ (Fin d → ℤ) A}
  {X : τ → Finset (Fin d → ℤ)} {T : τ → A} {K : (Fin d → ℤ) → A} {Λ : Finset (Fin d → ℤ)}

/-- **The evolution of a local observable and the ball of the light cone, for power laws**, in the
form of arXiv:1912.08854, `app.tex`, `prop:pf-local-obs`. Let `H = ∑_{v ∈ Λ} K_v + ∑_a T_a` on a
finite set `Λ ⊆ ℤ^d`, `d ≥ 1`, with self-adjoint on-site terms `K_v` of any size and self-adjoint
terms `T_a` on sets `X_a ⊆ Λ` of at most `m` sites. For every site `v` let the norms of the terms
that act on `v` have sum at most `J`, and those of the terms that act on `v` and on a site at
distance more than `R ≥ ℓ` from `v` sum at most `J₁ R^{-(α - d)}`, where `α > d + 1`. Let `O` be
localized in the ball of radius `x₀ ≥ 0` around `x`, and let `H_lc` be the sum of the terms that are
supported in the ball of radius `L = x₀ + r (Υ + 1) ℓ` around `x`, `r ≥ 1`, `ℓ ≥ 1`. For every time
and every `p ≤ Υ + 1`

`‖e^{itH} O e^{-itH} - e^{itH_lc} O e^{-itH_lc}‖ ≤ 24 d^{3/2} 3^{d-1} ‖O‖ |t| L^{d-1}
  (4 (Υ + 1) J₁ (α - d) / (α - d - 1) ℓ^{-(α - d - 1)}
    + J ℓ (2 e m J / (Υ + 1))^p (|t| / r)^p)`.

The order of a formula with `Υ` stages is at most `Υ + 1`
(`ProductFormula.IsFormulaOfOrder.le_stages_add_one`). -/
theorem norm_flow_sub_flow_lightCone_le (hd : 0 < d) (hK : ∀ v, K v ∈ 𝔄.region {v})
    (hKs : ∀ v, IsSelfAdjoint (K v)) (hTX : ∀ a, T a ∈ 𝔄.region (X a))
    (hT : ∀ a, IsSelfAdjoint (T a)) (hX : ∀ a, X a ⊆ Λ) {m : ℕ} (hm : ∀ a, #(X a) ≤ m)
    {J J₁ α ℓ : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ v ∈ Λ, ∑ a with v ∈ X a, ‖T a‖ ≤ J) (hα : d + 1 < α)
    (hℓ : 1 ≤ ℓ) (hJ₁0 : 0 ≤ J₁) (hJ₁ : ∀ v ∈ Λ, ∀ R, ℓ ≤ R → open scoped Classical in
      ∑ a with v ∈ X a ∧ ∃ w ∈ X a, R < dist (latticePoint w) (latticePoint v), ‖T a‖ ≤
        J₁ * R ^ (-(α - d))) {x : EuclideanSpace ℝ (Fin d)} {O : A} {D₀ : Finset (Fin d → ℤ)}
    (hO : O ∈ 𝔄.region D₀) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hD₀ : ∀ v ∈ D₀, dist (latticePoint v) x ≤ x₀) {Υ p r : ℕ} (hp : p ≤ Υ + 1) (hr : 0 < r)
    (t : ℝ) :
    ‖flow (∑ v ∈ Λ, K v + ∑ a, T a) t O - flow (ballHamiltonian K T X Λ
        (fun v ↦ dist (latticePoint v) x) (x₀ + r * (Υ + 1) * ℓ)) t O‖ ≤
      24 * d * √d * 3 ^ (d - 1) * ‖O‖ * |t| * (x₀ + r * (Υ + 1) * ℓ) ^ (d - 1) *
        (4 * (Υ + 1) * J₁ * ((α - d) / (α - d - 1)) * ℓ ^ (-(α - d - 1)) +
          J * ℓ * (2 * Real.exp 1 * m * J / (Υ + 1)) ^ p * (|t| / r) ^ p) := by
  set L := x₀ + r * (Υ + 1) * ℓ with hL
  have h := norm_flow_sub_flow_ball_le_of_steps (Γ := Υ + 1) (r := r) (p := p) (K := K)
    (ρ := fun v ↦ dist (latticePoint v) x) (L := L) (Λ := Λ) (J := J)
    (n := 6 * d * √d * ℓ * (3 * L) ^ (d - 1))
    (C := 12 * d * √d * (3 * L) ^ (d - 1) * J₁ * ((α - d) / (α - d - 1)) * ℓ ^ (-(α - d - 1)))
    hK hKs hTX hT hX hm hJ0 (fun v hv ↦ by convert hJ v hv) Υ.succ_pos hr
    (by linarith) (by rw [hL]; push_cast; ring)
    (fun s hs hsL ↦ sum_norm_crossing_le hX hd (by linarith) hℓ hJ₁0 hJ₁ x
      (by linarith) (by linarith)) (fun s hs hsL ↦ ?_) hO hD₀ hp t
  · refine h.trans_eq ?_
    rw [show 2 * Real.exp 1 * m * J * |t| / (r * ((Υ + 1 : ℕ) : ℝ)) =
      2 * Real.exp 1 * m * J / (Υ + 1) * (|t| / r) by push_cast; field_simp, mul_pow, mul_pow]
    push_cast
    ring
  · have h1 := card_latticeShell_le hd x hℓ (by linarith : 1 ≤ s + ℓ) Λ
    rw [add_sub_cancel_right] at h1
    have : (3 * (s + ℓ)) ^ (d - 1) ≤ (3 * L) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans (mul_le_mul_of_nonneg_left this (by positivity))

/-- **The evolution of a local observable and the ball of the light cone, for terms of finite
range.** If in `ProductFormula.norm_flow_sub_flow_lightCone_le` the supports have diameter at most
`ℓ`, then the first term of the bound is absent. -/
theorem norm_flow_sub_flow_lightCone_le_of_range (hd : 0 < d) (hK : ∀ v, K v ∈ 𝔄.region {v})
    (hKs : ∀ v, IsSelfAdjoint (K v)) (hTX : ∀ a, T a ∈ 𝔄.region (X a))
    (hT : ∀ a, IsSelfAdjoint (T a)) (hX : ∀ a, X a ⊆ Λ) {m : ℕ} (hm : ∀ a, #(X a) ≤ m) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ v ∈ Λ, ∑ a with v ∈ X a, ‖T a‖ ≤ J) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hrange : ∀ a, ∀ u ∈ X a, ∀ v ∈ X a, dist (latticePoint u) (latticePoint v) ≤ ℓ)
    {x : EuclideanSpace ℝ (Fin d)} {O : A} {D₀ : Finset (Fin d → ℤ)} (hO : O ∈ 𝔄.region D₀)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hD₀ : ∀ v ∈ D₀, dist (latticePoint v) x ≤ x₀) {Υ p r : ℕ}
    (hp : p ≤ Υ + 1) (hr : 0 < r) (t : ℝ) :
    ‖flow (∑ v ∈ Λ, K v + ∑ a, T a) t O - flow (ballHamiltonian K T X Λ
        (fun v ↦ dist (latticePoint v) x) (x₀ + r * (Υ + 1) * ℓ)) t O‖ ≤
      24 * d * √d * 3 ^ (d - 1) * ‖O‖ * |t| * (x₀ + r * (Υ + 1) * ℓ) ^ (d - 1) *
        (J * ℓ * (2 * Real.exp 1 * m * J / (Υ + 1)) ^ p * (|t| / r) ^ p) := by
  refine (norm_flow_sub_flow_lightCone_le hd hK hKs hTX hT hX hm hJ0 hJ (lt_add_one _) hℓ le_rfl
    (fun v _ R hR ↦ ?_) hO hx₀ hD₀ hp hr t).trans_eq (by ring)
  rw [zero_mul, filter_false_of_mem, sum_empty]
  rintro a - ⟨hv, w, hw, h⟩
  exact ((hrange a w hw v hv).trans hR).not_gt h

/-! ### Two-body power laws -/

/-- The bound `24 d^{3/2} 6^{d-1} (α - d + 1) / (α - d) J₀` of the sum of the norms of the terms
that act on one site of `ℤ^d`, for two-body terms with `‖h_{ij}‖ ≤ J₀ |i - j|^{-α}`, `α > d`. -/
def powerLawMoment (d : ℕ) (α J₀ : ℝ) : ℝ :=
  24 * d * √d * 6 ^ (d - 1) * ((α - d + 1) / (α - d)) * J₀

/-- The terms of a two-body power law that act on the site `v` and on a site at distance at least
`R`. -/
private theorem sum_norm_twoBody_le (hd : 0 < d) {h : (Fin d → ℤ) → (Fin d → ℤ) → A} {α J₀ : ℝ}
    (hα : d < α) (hJ₀ : 0 ≤ J₀)
    (hh : ∀ i j, i ≠ j → ‖h i j‖ ≤ J₀ * dist (latticePoint i) (latticePoint j) ^ (-α)) {R : ℝ}
    (hR : 1 ≤ R) (v : Fin d → ℤ) :
    open scoped Classical in ∑ a : {q // q ∈ Λ.offDiag} with v ∈ ({a.val.1, a.val.2} : Finset _) ∧
      ∃ w ∈ ({a.val.1, a.val.2} : Finset _), R ≤ dist (latticePoint w) (latticePoint v),
        ‖h a.val.1 a.val.2‖ ≤ powerLawMoment d α J₀ * R ^ (-(α - d)) := by
  classical
  let W : Finset (Fin d → ℤ) := {w ∈ Λ | R ≤ dist (latticePoint w) (latticePoint v)}
  have hself : ¬R ≤ dist (latticePoint v) (latticePoint v) := by
    rw [dist_self]
    linarith
  have hW : ∀ w ∈ W, w ≠ v ∧ ‖h v w‖ ≤ J₀ * dist (latticePoint w) (latticePoint v) ^ (-α) ∧
      ‖h w v‖ ≤ J₀ * dist (latticePoint w) (latticePoint v) ^ (-α) := fun w hw ↦ by
    have hne : w ≠ v := fun h ↦ hself (h ▸ (mem_filter.1 hw).2)
    exact ⟨hne, dist_comm (latticePoint w) (latticePoint v) ▸ hh v w hne.symm, hh w v hne⟩
  have h1 := sum_dist_rpow_le hd hα hR v Λ
  rw [sum_filter, sum_coe_sort Λ.offDiag (fun q ↦ if v ∈ ({q.1, q.2} : Finset _) ∧
    ∃ w ∈ ({q.1, q.2} : Finset _), R ≤ dist (latticePoint w) (latticePoint v)
      then ‖h q.1 q.2‖ else 0), ← sum_filter]
  calc _ ≤ ∑ q ∈ W.image (fun w ↦ (v, w)) ∪ W.image (fun w ↦ (w, v)), ‖h q.1 q.2‖ := by
        refine sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦ norm_nonneg _
        obtain ⟨hq, hv, w, hw, hwR⟩ := mem_filter.1 hq
        obtain ⟨hq1, hq2, -⟩ := mem_offDiag.1 hq
        simp only [mem_insert, mem_singleton] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact absurd hwR hself
        · exact mem_union_left _ (mem_image.2 ⟨q.2, mem_filter.2 ⟨hq2, hwR⟩, rfl⟩)
        · exact mem_union_right _ (mem_image.2 ⟨q.1, mem_filter.2 ⟨hq1, hwR⟩, rfl⟩)
        · exact absurd hwR hself
    _ ≤ ∑ w ∈ W, ‖h v w‖ + ∑ w ∈ W, ‖h w v‖ := by
        refine (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
          ((sum_union_inter (s₁ := W.image fun w ↦ (v, w))
            (s₂ := W.image fun w ↦ (w, v))).trans_le (add_le_add ?_ ?_))
        · rw [sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
        · rw [sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
    _ ≤ 2 * (J₀ * ∑ w ∈ W, dist (latticePoint w) (latticePoint v) ^ (-α)) := by
        rw [two_mul, mul_sum]
        exact add_le_add (sum_le_sum fun w hw ↦ (hW w hw).2.1)
          (sum_le_sum fun w hw ↦ (hW w hw).2.2)
    _ ≤ 2 * (J₀ * (12 * d * √d * 6 ^ (d - 1) * ((α - d + 1) / (α - d)) * R ^ (-(α - d)))) := by
        gcongr
    _ = _ := by
        rw [powerLawMoment]
        ring

/-- A sum over all pairs is the sum over the diagonal and over the pairs of distinct sites. -/
private theorem sum_sum_eq_add_offDiag (h : (Fin d → ℤ) → (Fin d → ℤ) → A)
    (Λ : Finset (Fin d → ℤ)) :
    ∑ i ∈ Λ, ∑ j ∈ Λ, h i j = ∑ i ∈ Λ, h i i + ∑ q ∈ Λ.offDiag, h q.1 q.2 := by
  rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]

/-- **The evolution of a local observable and the Hamiltonian of the light cone of a product
formula, for two-body power laws**: arXiv:1912.08854, `app.tex`, `prop:pf-local-obs`. Let
`H = ∑_{i, j ∈ Λ} h_{ij}` on a finite set `Λ ⊆ ℤ^d`, `d ≥ 1`, with self-adjoint terms `h_{ij}` on
the sites `i, j` such that `‖h_{ij}‖ ≤ J₀ |i - j|^{-α}` for `i ≠ j`, as in `eq:power-law-def` of the
source, where `J₀ = 1`; the terms `h_{ii}` can have any size. Let `α > d + 1`, which follows from
the assumption `α > 2d` of the source. Let `O` be localized in the ball of radius `x₀ ≥ 0` around
`x`, and let `H_lc` be the sum of the terms with both sites in the ball of radius `L = x₀ + r Γ ℓ`,
where `r ≥ 1`, `ℓ ≥ 1` and `Γ = Υ + 1`. Let a formula with `Υ` stages have order `p`, where the
relative order of two of the parts is reversed from each stage to the next, as in `eq:loc_pf` of the
source. Then for every time

`‖e^{itH} O e^{-itH} - e^{itH_lc} O e^{-itH_lc}‖ ≤ 24 d^{3/2} 3^{d-1} J ‖O‖ |t| L^{d-1}
  (4 Γ (α - d) / (α - d - 1) ℓ^{-(α - d - 1)} + ℓ (4 e J / Γ)^p (|t| / r)^p)`

with `J = 24 d^{3/2} 6^{d-1} (α - d + 1) / (α - d) J₀` (`ProductFormula.powerLawMoment`). -/
theorem norm_flow_sub_flow_lightCone_le_of_powerLaw (hd : 0 < d)
    {h : (Fin d → ℤ) → (Fin d → ℤ) → A} (hhX : ∀ i j, h i j ∈ 𝔄.region {i, j})
    (hhs : ∀ i j, IsSelfAdjoint (h i j)) {α J₀ : ℝ} (hα : d + 1 < α) (hJ₀ : 0 ≤ J₀)
    (hh : ∀ i j, i ≠ j → ‖h i j‖ ≤ J₀ * dist (latticePoint i) (latticePoint j) ^ (-α))
    {x : EuclideanSpace ℝ (Fin d)} {O : A} {D₀ : Finset (Fin d → ℤ)} (hO : O ∈ 𝔄.region D₀)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hD₀ : ∀ v ∈ D₀, dist (latticePoint v) x ≤ x₀) {Υ M p : ℕ}
    {a : Fin Υ → Fin M → ℝ} {π : Fin Υ → Equiv.Perm (Fin M)}
    (hS : IsFormulaOfOrder (stages a π) p) {i₀ j₀ : Fin M} (hij : i₀ ≠ j₀)
    (hπ : ∀ υ : Fin Υ, if Even (υ : ℕ) then (π υ).symm i₀ < (π υ).symm j₀
      else (π υ).symm j₀ < (π υ).symm i₀) {r : ℕ} (hr : 0 < r) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {L : ℝ}
    (hL : L = x₀ + r * (Υ + 1) * ℓ) (t : ℝ) :
    ‖flow (∑ i ∈ Λ, ∑ j ∈ Λ, h i j) t O -
        flow (∑ i ∈ Λ with dist (latticePoint i) x ≤ L,
          ∑ j ∈ Λ with dist (latticePoint j) x ≤ L, h i j) t O‖ ≤
      24 * d * √d * 3 ^ (d - 1) * powerLawMoment d α J₀ * ‖O‖ * |t| * L ^ (d - 1) *
        (4 * (Υ + 1) * ((α - d) / (α - d - 1)) * ℓ ^ (-(α - d - 1)) +
          ℓ * (4 * Real.exp 1 * powerLawMoment d α J₀ / (Υ + 1)) ^ p * (|t| / r) ^ p) := by
  classical
  subst hL
  have hα' : 0 < α - d := by linarith
  have hJ0 : 0 ≤ powerLawMoment d α J₀ := by
    unfold powerLawMoment
    positivity
  have key := norm_flow_sub_flow_lightCone_le (τ := {q // q ∈ Λ.offDiag}) (𝔄 := 𝔄) (Λ := Λ)
    (K := fun v ↦ h v v) (T := fun q ↦ h q.val.1 q.val.2) (X := fun q ↦ {q.val.1, q.val.2}) (m := 2)
    (J := powerLawMoment d α J₀) (J₁ := powerLawMoment d α J₀) hd
    (fun v ↦ by simpa using hhX v v) (fun v ↦ hhs v v) (fun q ↦ hhX _ _) (fun q ↦ hhs _ _)
    (fun q ↦ by
      have := mem_offDiag.1 q.property
      simp [insert_subset_iff, this.1, this.2.1]) (fun q ↦ card_le_two) hJ0 (fun v _ ↦ ?_) hα hℓ hJ0
    (fun v _ R hR ↦ ?_) hO hx₀ hD₀ (hS.le_stages_add_one hij hπ) hr t
  · have h1 : ∑ i ∈ Λ, h i i + ∑ q : {q // q ∈ Λ.offDiag}, h q.val.1 q.val.2 =
        ∑ i ∈ Λ, ∑ j ∈ Λ, h i j := by
      rw [sum_sum_eq_add_offDiag, sum_coe_sort Λ.offDiag fun q ↦ h q.1 q.2]
    have h2 : ballHamiltonian (fun v ↦ h v v) (fun q : {q // q ∈ Λ.offDiag} ↦ h q.val.1 q.val.2)
        (fun q ↦ {q.val.1, q.val.2}) Λ (fun v ↦ dist (latticePoint v) x) (x₀ + r * (Υ + 1) * ℓ) =
        ∑ i ∈ Λ with dist (latticePoint i) x ≤ x₀ + r * (Υ + 1) * ℓ,
          ∑ j ∈ Λ with dist (latticePoint j) x ≤ x₀ + r * (Υ + 1) * ℓ, h i j := by
      rw [sum_sum_eq_add_offDiag, ballHamiltonian]
      congr 1
      rw [sum_filter, sum_coe_sort Λ.offDiag fun q ↦
        if ∀ v ∈ ({q.1, q.2} : Finset _), dist (latticePoint v) x ≤ x₀ + r * (Υ + 1) * ℓ
          then h q.1 q.2 else 0, ← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext q
      simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      tauto
    rw [h1, h2] at key
    refine key.trans_eq ?_
    push_cast
    ring_nf
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦ norm_nonneg _)
      ((sum_norm_twoBody_le (Λ := Λ) hd (by linarith) hJ₀ hh le_rfl v).trans_eq
        (by rw [Real.one_rpow, mul_one]))
    have hv := (mem_filter.1 hq).2
    have hne := (mem_offDiag.1 q.property).2.2
    refine mem_filter.2 ⟨mem_univ _, hv, ?_⟩
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact ⟨_, Or.inr rfl, one_le_dist_latticePoint hne.symm⟩
    · exact ⟨_, Or.inl rfl, one_le_dist_latticePoint hne⟩
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦ norm_nonneg _)
      (sum_norm_twoBody_le (Λ := Λ) hd (by linarith) hJ₀ hh (hℓ.trans hR) v)
    obtain ⟨-, hv, w, hw, h1⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨mem_univ _, hv, w, hw, h1.le⟩

end ProductFormula
