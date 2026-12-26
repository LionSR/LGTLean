/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Window
import LGTLean.Net.SchriefferWolff.LowestMinMax
import LGTLean.Net.SchriefferWolff.VacuumConfigurations

/-!
# A lower bound of the energy to second order for a degenerate vacuum with a conserved number

As in `LGTLean/Net/SchriefferWolff/VacuumConfigurations.lean`, let `H = ω + Σ_a V_a` act on the
finite combinations of configurations, with a diagonal energy `ω`, unbounded in general, and bounded
symmetric terms that act in regions of at most `K` sites. A predicate `exc l k` says that the site
`l` is excited in the configuration `k`, and each excited site costs the energy `Δ`. **There may be
many configurations without an excited site**, for example if some sites have a free internal state
that costs nothing. Every `V_a` creates from a configuration that is not excited in its region
excited configurations with the additional energy `e_a`, and

`⟨j| V_a V_a |k⟩ = δ_{jk} (w_a - e_a g_a(k))`

for the configurations `j`, `k` that are not excited in the region of `a`, while `V_a V_b` for
`a ≠ b` has no elements between those that are not excited in the two regions. If the sum
`ν = Σ_a g_a` is conserved by all terms, then for every combination `x` of configurations with the
value `ν`

`⟨x, H x⟩ ≥ (ω₀ - Σ_a w_a / e_a + ν - err) ‖x‖²`, `err = 16 (K J / Δ)² Σ_a C_a`

(`ManyBody.IsDegenerateVacuum.mul_le_re_basisInner`), where `‖V_a‖ ≤ C_a`, `Σ_{a ∋ l} 2 C_a ≤ J`,
`8 J ≤ Δ`, `4 K J ≤ Δ`. The degeneracy is lifted to second order only by the conserved number `ν`,
and the error is proportional to the number of terms, not to its square.

*Proof.* The local Schrieffer–Wolff rotation of `LGTLean/Net/SchriefferWolff/VacuumEnergy.lean`. The
second order of `a` is `-w_a / e_a + g_a` on the vacuum of the region, a number plus a part of `ν`;
the total `ν` commutes with the rotation (`ManyBody.IsLocalVacuum.le_inner_add_of_commute`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### The second order between projections -/

section Corner

variable {A : Type*} [CStarAlgebra A] {P p q x y : A} {e : ℝ}

/-- For terms without elements in their blocks `p x p`, the second order between projections below
the blocks is `-(x y + y x) / (2 e)`. -/
theorem corner_lie_blockGen (hp : IsStarProjection p) (hx : IsSelfAdjoint x) (hPp : P * p = P)
    (hpP : p * P = P) (hPq : P * q = P) (hqP : q * P = P) (hxp : p * x * p = 0)
    (hyq : q * y * q = 0) :
    P * ((2⁻¹ : ℝ) • ⁅blockGen p x e, y + diag q y⁆) * P =
      -(((2 * e)⁻¹ : ℝ) : ℂ) • (P * (x * y) * P + P * (y * x) * P) := by
  have h1 : blockGen p x e = ((e⁻¹ : ℝ) : ℂ) • (x * p - p * x) := by
    rw [blockGen, star_smul_block hp hx, ← smul_sub]
    congr 1
    have : (1 - p) * x * p - p * x * (1 - p) = x * p - p * x * p - (p * x - p * x * p) := by
      noncomm_ring
    rw [this, hxp, sub_zero, sub_zero]
  have h2 : diag q y = y - q * y - y * q := by
    have : diag q y = q * y * q + (y - q * y - y * q + q * y * q) := by
      rw [diag]
      noncomm_ring
    rw [this, hyq, zero_add, add_zero]
  have h3 : P * x * p = 0 := by rw [← hPp, mul_assoc P p x, mul_assoc, hxp, mul_zero]
  have h4 : p * x * P = 0 := by rw [← hpP, ← mul_assoc, hxp, zero_mul]
  have h5 : P * y * q = 0 := by rw [← hPq, mul_assoc P q y, mul_assoc, hyq, mul_zero]
  have h6 : q * y * P = 0 := by rw [← hqP, ← mul_assoc, hyq, zero_mul]
  have h7 : P * (x * p - p * x) = -(P * x) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h3, hPp, zero_sub]
  have h8 : (x * p - p * x) * P = x * P := by rw [sub_mul, mul_assoc, hpP, h4, sub_zero]
  have h9 : P * (y + (y - q * y - y * q)) = P * y := by
    have : P * (y + (y - q * y - y * q)) = P * y + P * y - P * q * y - P * y * q := by noncomm_ring
    rw [this, hPq, h5]
    abel
  have h10 : (y + (y - q * y - y * q)) * P = y * P := by
    have : (y + (y - q * y - y * q)) * P = y * P + y * P - q * y * P - y * (q * P) := by
      noncomm_ring
    rw [this, hqP, h6]
    abel
  have h11 : P * ⁅x * p - p * x, y + (y - q * y - y * q)⁆ * P =
      -(P * (x * y) * P + P * (y * x) * P) := by
    have : P * ⁅x * p - p * x, y + (y - q * y - y * q)⁆ * P =
        P * (x * p - p * x) * ((y + (y - q * y - y * q)) * P) -
          P * (y + (y - q * y - y * q)) * ((x * p - p * x) * P) := by
      rw [Ring.lie_def]
      noncomm_ring
    rw [this, h7, h8, h9, h10]
    noncomm_ring
  have h12 : ∀ (z : ℂ) (u w : A), ⁅z • u, w⁆ = z • ⁅u, w⁆ := fun z u w ↦ by
    rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [h1, h2, h12, ← Complex.coe_smul, smul_smul, mul_smul_comm, smul_mul_assoc, h11, smul_neg,
    neg_smul]
  congr 2
  push_cast
  rw [mul_inv]

end Corner

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- Bounded operators that agree on the basis are equal. -/
theorem ext_toL2_basis (b : Module.Basis κ ℂ M) {X Y : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (h : ∀ k, X (toL2 b (b k)) = Y (toL2 b (b k))) : X = Y :=
  ContinuousLinearMap.ext fun x ↦ ((hasSum_smul_toL2_basis (b := b) x).mapL X).unique (by
    simpa only [map_smul, h] using (hasSum_smul_toL2_basis (b := b) x).mapL Y)

/-! ### The perturbation -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {τ : Type*} [Fintype τ] [DecidableEq τ]
  {H : Module.End ℂ M} {ω : κ → ℝ} {exc : Λ → κ → Prop} {k₀ : κ} {V : τ → Module.End ℂ M}
  {C : τ → ℝ} {supp : τ → Finset Λ} {e w : τ → ℝ} {g : τ → κ → ℝ} {Δ J : ℝ} {K : ℕ}

variable (b H ω exc k₀ V C supp e w g Δ J K) in
/-- **A perturbation of a degenerate vacuum whose second order is a number plus a part of a
conserved number**, see the head of the file. -/
structure IsDegenerateVacuum : Prop extends IsDiagonalAddTerms b H ω V C where
  /-- Every excited site costs the energy `Δ`. -/
  add_le k (s : Finset Λ) : (∀ l ∈ s, exc l k) → ω k₀ + Δ * #s ≤ ω k
  /-- The reference configuration has no excited site. -/
  vacuum l : ¬exc l k₀
  /-- The gap is positive. -/
  gap_pos : 0 < Δ
  /-- A term changes the excitations in its region only. -/
  exc_iff a l : l ∉ supp a → ∀ k j, b.repr (V a (b k)) j ≠ 0 → (exc l j ↔ exc l k)
  /-- Terms on disjoint regions commute. -/
  commute a a' : Disjoint (supp a) (supp a') → Commute (V a) (V a')
  /-- A term excites a region that is not excited, with one energy. -/
  creation a k j : (∀ l ∈ supp a, ¬exc l k) → b.repr (V a (b k)) j ≠ 0 →
    (∃ l ∈ supp a, exc l j) ∧ ω j = ω k + e a
  /-- The energy is at least the gap. -/
  gap_le a : Δ ≤ e a
  /-- Different terms do not return to the vacuum. -/
  cross a a' k j : a ≠ a' → (∀ l ∈ supp a ∪ supp a', ¬exc l k) →
    (∀ l ∈ supp a ∪ supp a', ¬exc l j) → b.repr (V a (V a' (b k))) j = 0
  /-- The square of a term on the vacuum of its region. -/
  square a k j : (∀ l ∈ supp a, ¬exc l k) → (∀ l ∈ supp a, ¬exc l j) →
    b.repr (V a (V a (b k))) j = b.repr (b k) j * ((w a - e a * g a k : ℝ) : ℂ)
  /-- The parts of the conserved number are of second order. -/
  abs_le a k : |g a k| ≤ 6 * C a ^ 2 / Δ
  /-- The sum of the parts is conserved. -/
  conserved a k j : b.repr (V a (b k)) j ≠ 0 → ∑ a', g a' j = ∑ a', g a' k
  /-- The regions are not empty. -/
  nonempty a : (supp a).Nonempty
  /-- The size of the regions. -/
  card_le a : #(supp a) ≤ K
  /-- The strength is not negative. -/
  strength_nonneg : 0 ≤ J
  /-- The strength of the terms at a site. -/
  strength_le l : ∑ a with l ∈ supp a, 2 * C a ≤ J
  /-- The terms are weak. -/
  weak : 8 * J ≤ Δ
  /-- The terms are weak in comparison with the size of their regions. -/
  weak' : 4 * (K * J) ≤ Δ

namespace IsDegenerateVacuum

variable (h : IsDegenerateVacuum b H ω exc k₀ V C supp e w g Δ J K)

include h

omit [Fintype Λ] in
theorem norm_square_le (a : τ) (k : κ) :
    ‖((w a - e a * g a k : ℝ) : ℂ)‖ ≤ |w a| + |e a| * (6 * C a ^ 2 / Δ) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.abs_le a k) (abs_nonneg _)

/-- The product of two terms between the projections onto the vacuum of their regions. -/
theorem proj_mul_proj (a a' : τ) :
    vacuumProj exc (supp a ∪ supp a') * (extendL2 b (V a) * extendL2 b (V a')) *
        vacuumProj exc (supp a ∪ supp a') =
      if a = a' then vacuumProj exc (supp a ∪ supp a') *
        diagonalL2 (fun k ↦ ((w a - e a * g a k : ℝ) : ℂ)) * vacuumProj exc (supp a ∪ supp a')
      else 0 := by
  classical
  have hbd := h.norm_square_le a
  refine ext_toL2_basis b fun k ↦ lp.ext (funext fun j ↦ ?_)
  by_cases hk : ∀ l ∈ supp a ∪ supp a', ¬exc l k
  · have h1 : (vacuumProj exc (supp a ∪ supp a') * (extendL2 b (V a) * extendL2 b (V a')) *
        vacuumProj exc (supp a ∪ supp a')) (toL2 b (b k)) =
        vacuumProj exc (supp a ∪ supp a') (toL2 b (V a (V a' (b k)))) := by
      rw [mul_apply_eq_comp, vacuumProj_toL2_of_vacuum hk, mul_apply_eq_comp, mul_apply_eq_comp,
        extendL2_toL2 (h.bounded a'), extendL2_toL2 (h.bounded a)]
    rw [h1, vacuumProj_apply, toL2_apply]
    by_cases haa : a = a'
    · subst haa
      rw [ite_eq_left rfl, mul_apply_eq_comp, vacuumProj_toL2_of_vacuum hk, mul_apply_eq_comp,
        vacuumProj_apply, diagonalL2_apply hbd, toL2_apply]
      split_ifs with hj
      · rw [union_self] at hk hj
        rw [h.square a k j hk hj, b.repr_self, Finsupp.single_apply]
        split_ifs with hkj
        · rw [hkj, mul_comm]
        · simp
      · rfl
    · rw [ite_eq_right haa]
      split_ifs with hj
      · rw [h.cross a a' k j haa hk hj]
        rfl
      · rfl
  · have h1 : ∀ X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), (X * vacuumProj exc (supp a ∪ supp a'))
        (toL2 b (b k)) = 0 := fun X ↦ by
      rw [mul_apply_eq_comp, vacuumProj_toL2_of_not_vacuum hk, map_zero]
    rw [h1]
    split_ifs
    · rw [h1]
    · rfl

/-- A term has no elements between the configurations without excitations in its region. -/
theorem proj_mul_term_mul_proj (a : τ) :
    vacuumProj exc (supp a) * extendL2 b (V a) * vacuumProj exc (supp a) = 0 := by
  classical
  refine ext_toL2_basis b fun k ↦ lp.ext (funext fun j ↦ ?_)
  by_cases hk : ∀ l ∈ supp a, ¬exc l k
  · rw [mul_apply_eq_comp, vacuumProj_toL2_of_vacuum hk, mul_apply_eq_comp,
      extendL2_toL2 (h.bounded a), vacuumProj_apply, toL2_apply]
    split_ifs with hj
    · by_contra h1
      obtain ⟨⟨l, hl, h2⟩, -⟩ := h.creation a k j hk h1
      exact hj l hl h2
    · rfl
  · rw [mul_apply_eq_comp, vacuumProj_toL2_of_not_vacuum hk, map_zero]
    rfl

omit [DecidableEq Λ] [DecidableEq τ] h in
/-- A bounded operator is a scalar on the vacuum if it is a number between the projections. -/
theorem _root_.ManyBody.isVacuumScalar_of_eq_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P Y : E →L[ℂ] E} {Ω : E} {z : ℂ}
    (hP : IsStarProjection P) (hΩ : P Ω = Ω) (hn : ‖Ω‖ = 1) (hY : P * Y * P = z • P) :
    IsVacuumScalar P Ω Y ∧ ⟪Ω, Y Ω⟫_ℂ = z := by
  have h1 : ⟪Ω, Y Ω⟫_ℂ = z := by
    have h2 : ⟪Ω, (P * Y * P) Ω⟫_ℂ = ⟪Ω, Y Ω⟫_ℂ := by
      have h3 : ⟪P Ω, Y Ω⟫_ℂ = ⟪Ω, P (Y Ω)⟫_ℂ := hP.isSelfAdjoint.isSymmetric Ω (Y Ω)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hΩ, ← h3, hΩ]
    rw [← h2, hY]
    change ⟪Ω, z • P Ω⟫_ℂ = z
    rw [hΩ, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp
  exact ⟨by rw [IsVacuumScalar, h1, hY], h1⟩

theorem isSelfAdjoint_extendL2 (a : τ) : IsSelfAdjoint (extendL2 b (V a)) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_extendL2 (h.bounded a)
    (h.symm a))

/-- **The splitting of the terms** for the local Schrieffer–Wolff rotation, with any bounds
`u ≥ C`. -/
theorem localStep {u : τ → ℝ} (hu : ∀ a, C a ≤ u a) :
    LocalStep (operatorDerivation (diagonalOperator ω)) (fun a a' ↦ ¬Disjoint (supp a) (supp a'))
      (fun a ↦ extendL2 b (V a)) (fun a ↦ diag (vacuumProj exc (supp a)) (extendL2 b (V a)))
      (fun a ↦ blockGen (vacuumProj exc (supp a)) (extendL2 b (V a)) (e a)) u Δ⁻¹ := by
  have hΔ := h.gap_pos
  have hPs := fun Z ↦ (isLocalVacuum_diagonalOperator (exc := exc) b h.add_le).isStarProjection Z
  have hT := isSelfAdjoint_diagonalOperator ω
  have hVs := h.isSelfAdjoint_extendL2
  refine .ofEnergy (isSkewSymmetric_operatorDerivation hT) (inv_pos.2 hΔ) (fun a ↦ hPs _) hVs
    (fun a ↦ (norm_extendL2_le (h.nonneg a) (h.bounded a)).trans (hu a))
    (fun a ↦ by rw [inv_inv]; exact h.gap_le a) (fun a ↦ ?_)
    (fun a a' haa ↦ commute_extendL2 (h.bounded a) (h.bounded a') (h.commute a a'
      (not_not.1 haa))) (fun a a' haa ↦ (commute_extendL2_vacuumProj (h.bounded a')
        fun l hl ↦ h.exc_iff a' l (disjoint_left.1 (not_not.1 haa) hl)).symm)
    (fun a a' haa ↦ commute_extendL2_vacuumProj (h.bounded a) fun l hl ↦
      h.exc_iff a l (disjoint_right.1 (not_not.1 haa) hl))
    fun a a' _ ↦ commute_vacuumProj _ _
  refine mem_graph_operatorDerivation_diagonalOperator b fun k j hj ↦ ?_
  by_cases hk : ∀ l ∈ supp a, ¬exc l k
  · rw [mul_apply_eq_comp, vacuumProj_toL2_of_vacuum hk, mul_apply_eq_comp,
      extendL2_toL2 (h.bounded a)] at hj
    change (toL2 b (V a (b k)) - vacuumProj exc (supp a) (toL2 b (V a (b k)))) j ≠ 0 at hj
    rw [sub_vacuumProj_apply, toL2_apply] at hj
    split_ifs at hj
    · exact absurd rfl hj
    · exact (h.creation a k j hk hj).2
  · rw [mul_apply_eq_comp, vacuumProj_toL2_of_not_vacuum hk, map_zero] at hj
    exact absurd rfl hj

/-- **The lower bound of the energy to second order** on the combinations of configurations with the
value `ν` of the conserved number. -/
theorem mul_le_re_basisInner {ν : ℝ} {x : M} (hx : ∀ k, b.repr x k ≠ 0 → ∑ a, g a k = ν) :
    (ω k₀ - ∑ a, w a / e a + ν - 16 * (K * J / Δ) ^ 2 * ∑ a, C a) * (basisInner b x x).re ≤
      (basisInner b x (H x)).re := by
  classical
  have hΔ := h.gap_pos
  have hv := isLocalVacuum_diagonalOperator (exc := exc) b h.add_le
  have hPs := fun Z ↦ hv.isStarProjection Z
  have hΩ : ∀ Z, vacuumProj exc Z (toL2 b (b k₀)) = toL2 b (b k₀) := fun Z ↦
    vacuumProj_toL2_of_vacuum fun l _ ↦ h.vacuum l
  have hT := isSelfAdjoint_diagonalOperator ω
  have hVs := h.isSelfAdjoint_extendL2
  have he0 : ∀ a, 0 < e a := fun a ↦ hΔ.trans_le (h.gap_le a)
  have h1 := h.localStep (u := fun a ↦ 2 * C a) fun a ↦ by linarith [h.nonneg a]
  have h1' := h.localStep fun _ ↦ le_rfl
  set D := fun a ↦ diag (vacuumProj exc (supp a)) (extendL2 b (V a)) with hD
  set S := fun a ↦ blockGen (vacuumProj exc (supp a)) (extendL2 b (V a)) (e a) with hS
  set X := LocalStep.secondTerm (fun a ↦ extendL2 b (V a)) D S with hX
  have hDs : ∀ a, IsSelfAdjoint (D a) := fun a ↦ by
    rw [IsSelfAdjoint, star_diag (hPs (supp a)).isSelfAdjoint, (hVs a).star_eq]
  -- the parts of the conserved number
  have hgb : ∀ a k, ‖(g a k : ℂ)‖ ≤ 6 * C a ^ 2 / Δ := fun a k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h.abs_le a k
  have hg0 : ∀ a, 0 ≤ 6 * C a ^ 2 / Δ := fun a ↦ by positivity
  let G : τ × τ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun p ↦
    if p.1 = p.2 then diagonalL2 (fun k ↦ (g p.1 k : ℂ)) else 0
  have hGs : ∀ p, IsSelfAdjoint (G p) := fun p ↦ by
    by_cases hp : p.1 = p.2
    · simp only [G, ite_eq_left hp]
      refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun y z ↦ ?_
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      change ⟪(diagonalL2 _ y) k, z k⟫_ℂ = ⟪y k, (diagonalL2 _ z) k⟫_ℂ
      rw [diagonalL2_apply (hgb p.1), diagonalL2_apply (hgb p.1), ← smul_eq_mul, ← smul_eq_mul,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    · simp only [G, ite_eq_right hp]
      exact .zero _
  have hYs : ∀ p, IsSelfAdjoint (X p - G p) := fun p ↦
    (h1'.isSelfAdjoint_secondTerm hVs hDs p).sub (hGs p)
  have hYn : ∀ p, ‖X p - G p‖ ≤ 2 * Δ⁻¹ * (2 * C p.1 * (2 * C p.2)) := fun p ↦ by
    have h2 := h1'.norm_secondTerm_le p
    have h3 := h.nonneg p.1
    have h4 := h.nonneg p.2
    have h5 : 0 ≤ Δ⁻¹ := (inv_pos.2 hΔ).le
    have h6 : 0 ≤ Δ⁻¹ * (C p.1 * C p.2) := by positivity
    refine (norm_sub_le _ _).trans ?_
    by_cases hp : p.1 = p.2
    · have h7 : ‖G p‖ ≤ 6 * C p.1 ^ 2 / Δ := by
        simp only [G, ite_eq_left hp]
        exact norm_diagonalL2_le (hg0 _) (hgb _)
      refine (add_le_add h2 h7).trans (le_of_eq ?_)
      rw [← hp]
      ring
    · have h7 : ‖G p‖ = 0 := by simp only [G, ite_eq_right hp, norm_zero]
      rw [h7, add_zero]
      refine h2.trans ?_
      nlinarith
  have hY0 : ∀ p : τ × τ, Disjoint (supp p.1) (supp p.2) → X p - G p = 0 := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := fun h2 ↦ by
      rw [← h2, disjoint_self] at hp
      exact (h.nonempty p.1).ne_empty hp
    simp only [G, ite_eq_right hne, sub_zero]
    exact h1'.secondTerm_eq_zero (not_not.2 hp)
  -- the second order between the projections
  have hmain : ∀ a a', vacuumProj exc (supp a ∪ supp a') * (X (a, a') - G (a, a')) *
      vacuumProj exc (supp a ∪ supp a') = ((if a = a' then -(w a / e a) else 0 : ℝ) : ℂ) •
        vacuumProj exc (supp a ∪ supp a') := fun a a' ↦ by
    have hsub : ∀ {Z W : Finset Λ}, W ⊆ Z → vacuumProj exc Z * vacuumProj exc W =
        vacuumProj (κ := κ) exc Z ∧ vacuumProj exc W * vacuumProj exc Z =
          vacuumProj (κ := κ) exc Z := fun {Z W} hZW ↦ by
      have h2 : vacuumProj exc W * vacuumProj exc Z = vacuumProj (κ := κ) exc Z := by
        refine ContinuousLinearMap.ext fun y ↦ lp.ext (funext fun k ↦ ?_)
        rw [mul_apply_eq_comp, vacuumProj_apply, vacuumProj_apply]
        split_ifs with h3 h4 h4
        · rfl
        · rfl
        · exact absurd (fun l hl ↦ h4 l (hZW hl)) h3
        · rfl
      exact ⟨(commute_vacuumProj Z W).eq.trans h2, h2⟩
    obtain ⟨ha1, ha2⟩ := hsub (subset_union_left (s₁ := supp a) (s₂ := supp a'))
    obtain ⟨hb1, hb2⟩ := hsub (subset_union_right (s₁ := supp a) (s₂ := supp a'))
    have h2 := corner_lie_blockGen (e := e a) (hPs (supp a)) (hVs a) ha1 ha2 hb1 hb2
      (h.proj_mul_term_mul_proj a) (h.proj_mul_term_mul_proj a')
    have h3 : vacuumProj exc (supp a ∪ supp a') * X (a, a') * vacuumProj exc (supp a ∪ supp a') =
      _ := h2
    have h4 := h.proj_mul_proj a a'
    have h5 := h.proj_mul_proj a' a
    rw [union_comm (supp a')] at h5
    rw [mul_sub, sub_mul, h3, h4, h5]
    by_cases haa : a = a'
    · subst haa
      simp only [G, ite_true]
      have h6 : ∀ (f : κ → ℂ) (B : ℝ), (∀ k, ‖f k‖ ≤ B) → ∀ (y : ℓ²(κ, ℂ)) j,
          (vacuumProj exc (supp a ∪ supp a) * diagonalL2 f *
            vacuumProj exc (supp a ∪ supp a)) y j =
              f j * vacuumProj exc (supp a ∪ supp a) y j := fun f B hf y j ↦ by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, vacuumProj_apply, diagonalL2_apply hf,
          vacuumProj_apply]
        split_ifs <;> simp
      refine ContinuousLinearMap.ext fun y ↦ lp.ext (funext fun j ↦ ?_)
      have h7 := h6 _ _ (h.norm_square_le a) y j
      have h8 := h6 _ _ (hgb a) y j
      set P := vacuumProj exc (supp a ∪ supp a)
      set Q₁ := P * diagonalL2 (fun k ↦ ((w a - e a * g a k : ℝ) : ℂ)) * P
      set Q₂ := P * diagonalL2 (fun k ↦ (g a k : ℂ)) * P
      change -(((2 * e a)⁻¹ : ℝ) : ℂ) * ((Q₁ y) j + (Q₁ y) j) - (Q₂ y) j =
        ((-(w a / e a) : ℝ) : ℂ) * (P y) j
      rw [h7, h8]
      have h9 : (e a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (he0 a).ne'
      push_cast
      field_simp
      ring
    · simp [G, haa, Ne.symm haa]
  have hYsc := fun a a' ↦ isVacuumScalar_of_eq_smul (hPs _) (hΩ _) hv.norm_vacuum (hmain a a')
  have hDsc := fun a ↦ isVacuumScalar_of_eq_smul (z := 0) (hPs (supp a)) (hΩ _) hv.norm_vacuum
    (Y := D a) (by
      have h2 : vacuumProj exc (supp a) * vacuumProj exc (supp a) = vacuumProj (κ := κ) exc
        (supp a) := (hPs (supp a)).isIdempotentElem
      have h3 : (vacuumProj exc (supp a) * (1 - vacuumProj exc (supp a)) :
          ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) = 0 := (hPs (supp a)).mul_one_sub_self
      rw [zero_smul, hD]
      dsimp only
      rw [diag, h.proj_mul_term_mul_proj, zero_add, ← mul_assoc, ← mul_assoc, h3, zero_mul,
        zero_mul, zero_mul])
  -- the conserved number
  have hνb : ∀ k, ‖((∑ a, g a k : ℝ) : ℂ)‖ ≤ ∑ a, 6 * C a ^ 2 / Δ := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ h.abs_le a k)
  set N := diagonalL2 (fun k ↦ ((∑ a, g a k : ℝ) : ℂ)) with hNdef
  have hGN : ∑ p, G p = N := by
    refine ext_toL2_basis b fun k ↦ ?_
    rw [Fintype.sum_prod_type, _root_.sum_apply, hNdef, diagonalL2_toL2_basis b hνb]
    push_cast
    rw [sum_smul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_eq_single a (fun a' _ haa ↦ by simp only [G, ite_eq_right haa.symm]; rfl)
      fun h2 ↦ absurd (mem_univ a) h2]
    simp only [G, ite_true]
    exact diagonalL2_toL2_basis b (hgb a) k
  have hNP : ∀ Z, Commute N (vacuumProj exc Z) := fun Z ↦
    ContinuousLinearMap.ext fun y ↦ lp.ext (funext fun k ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hNdef, diagonalL2_apply hνb, vacuumProj_apply,
        vacuumProj_apply, diagonalL2_apply hνb]
      split_ifs <;> simp)
  have hNV : ∀ a, Commute N (extendL2 b (V a)) := fun a ↦ by
    refine ext_toL2_basis b fun k ↦ lp.ext (funext fun j ↦ ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, extendL2_toL2 (h.bounded a), hNdef,
      diagonalL2_apply hνb, diagonalL2_toL2_basis b hνb, map_smul, extendL2_toL2 (h.bounded a),
      lp.coeFn_smul, Pi.smul_apply, toL2_apply, smul_eq_mul]
    by_cases h2 : b.repr (V a (b k)) j = 0
    · rw [h2, mul_zero, mul_zero]
    · rw [h.conserved a k j h2]
  have key := hv.le_inner_add_of_commute h1 hVs hDs (fun a ↦ commute_diag
      (hPs (supp a)).isIdempotentElem _) (fun a ↦ (hDsc a).1) h.card_le h.strength_nonneg
    h.strength_le hYs hYn hY0 (fun a a' _ ↦ (hYsc a a').1) (N := N)
    (by rw [← hGN, ← sum_add_distrib]; exact sum_congr rfl fun p _ ↦ (sub_add_cancel _ _).symm)
    (Commute.sum_right _ _ _ fun a _ ↦ commute_blockGen (hPs _) (hVs a) _ (hNP _) (hNV a)) hT
    h.weak (by
      rw [← mul_assoc, mul_comm 4, mul_assoc, inv_mul_le_iff₀ hΔ, mul_one]
      exact h.weak') (x := toL2 b x) (y := toL2 b (H x)) (by
        have h2 := h.toIsDiagonalAddTerms.toL2_mem_graph x
        rwa [show extendL2 b (∑ a, V a) = ∑ a, extendL2 b (V a) from
          extendL2_eq_of_toL2 (h.toIsDiagonalAddTerms.isL2Bounded_sum univ) fun x ↦ by
            rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
            exact sum_congr rfl fun a _ ↦ extendL2_toL2 (h.bounded a) x] at h2)
  have hNx : N (toL2 b x) = (ν : ℂ) • toL2 b x := lp.ext (funext fun k ↦ by
    rw [hNdef, diagonalL2_apply hνb, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toL2_apply]
    by_cases h2 : b.repr x k = 0
    · rw [h2, mul_zero, mul_zero]
    · rw [hx k h2])
  have hsumY : ∑ p : τ × τ, (⟪toL2 b (b k₀), (X p - G p) (toL2 b (b k₀))⟫_ℂ).re =
      -∑ a, w a / e a := by
    rw [Fintype.sum_prod_type, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [(hYsc a _).2, Complex.ofReal_re]
    simp
  rw [hNx, inner_smul_right, Complex.re_ofReal_mul, re_inner_self, hsumY,
    sum_eq_zero fun a _ ↦ by rw [(hDsc a).2, Complex.zero_re], inner_toL2, norm_sq_toL2,
    ← mul_sum] at key
  refine le_trans (le_of_eq ?_) key
  ring

end IsDegenerateVacuum

end ManyBody

end
