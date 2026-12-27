/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrderedPottsLevels
import LGTLean.Net.TimeTwist

/-!
# One invariant level on the ordered side of the quantum Potts model

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`,
`d ≥ 1`, `X = α Σ_e 1{s_{src e} = s_{dst e}} + β Σ_y E_y`, `α, β > 0`
(`LGT.SpaceTime.pottsMatrix`).

* `Matrix.IsHermitian.le_trace_mul_exp_two`: two orthonormal invariant eigenvectors give two terms
  in the trace over the invariant functions.
* `LGT.SpaceTime.exists_invariant_level`: **let the ends of a bond in time be joined by the other
  bonds with nearly the same probability on the tori with `M` and with `k M` units of time, `k ≤ 3`
  (`LGT.SpaceTime.RejoinedAgree`), and let the bad chains decay with a free boundary
  (`LGT.SpaceTime.BadDecays`). Then there is `Δ > 0`, such that for all large `M` any two
  eigenvectors that are invariant under the global group and have eigenvalues above
  `max X - Δ` are proportional.**

So of the `q` largest eigenvalues, which lie within `e^{-c' M}` of each other
(`LGT.SpaceTime.RejoinedAgree.exists_levels`), only one belongs to an invariant function.

*Proof.* The trace of `e^{M X}` is nearly `q e^{M E}`, and the invariant functions have only the
share `1/q` of it (`LGT.SpaceTime.BadDecays.exists_trace_globalSum_le`). With two invariant levels
near `E` they would have at least nearly `2/q`.

**What is assumed.** Both `RejoinedAgree` and `BadDecays` are hypotheses here. This file mentions no
gauge theory. It moves to QICLean together with `LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace Matrix.IsHermitian

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {H P : Matrix Y Y ℝ} {q : ℝ}

/-- **Two orthonormal invariant eigenvectors.** -/
theorem le_trace_mul_exp_two (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = q • P)
    (hq : 0 < q) {r r' : Y → ℝ} (hr : P *ᵥ r = q • r) (hr' : P *ᵥ r' = q • r') (h1 : r ⬝ᵥ r = 1)
    (h1' : r' ⬝ᵥ r' = 1) (h0 : r ⬝ᵥ r' = 0) {x x' : ℝ} (hx : H *ᵥ r = x • r)
    (hx' : H *ᵥ r' = x' • r') (k : ℝ) :
    q * (Real.exp (k * x) + Real.exp (k * x')) ≤ (P * NormedSpace.exp (k • H)).trace := by
  -- the inequality of Bessel
  have hB : ∀ i, q * ((r ⬝ᵥ hH.eigenfunction i) ^ 2 + (r' ⬝ᵥ hH.eigenfunction i) ^ 2) ≤
      hH.element P i i := fun i ↦ by
    set e := hH.eigenfunction i with he
    set w := P *ᵥ e with hw
    have h2 : ∀ r : Y → ℝ, P *ᵥ r = q • r → r ⬝ᵥ w = q * (r ⬝ᵥ e) := fun r hr ↦ by
      rw [hw, dotProduct_mulVec_comm hP, hr, smul_dotProduct, smul_eq_mul]
    set a := q * (r ⬝ᵥ e) with ha
    set a' := q * (r' ⬝ᵥ e) with ha'
    have h3 : 0 ≤ (w - a • r - a' • r') ⬝ᵥ (w - a • r - a' • r') :=
      sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h4 := hH.mul_element_self hP hP2 i
    rw [← he, ← hw] at h4
    have h5 : r' ⬝ᵥ r = 0 := by rw [dotProduct_comm, h0]
    have h6 : (w - a • r - a' • r') ⬝ᵥ (w - a • r - a' • r') = w ⬝ᵥ w - a ^ 2 - a' ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm w r, dotProduct_comm w r', h2 r hr, h2 r' hr', h0, h5, h1, h1']
      rw [← ha, ← ha']
      ring
    rw [h6, ← h4] at h3
    refine le_of_mul_le_mul_left ?_ hq
    rw [ha, ha'] at h3
    linarith
  have hterm : ∀ (r : Y → ℝ) (x : ℝ), H *ᵥ r = x • r → ∀ i,
      (r ⬝ᵥ hH.eigenfunction i) ^ 2 * Real.exp (k * x) =
        Real.exp (k * hH.eigenvalues i) * (r ⬝ᵥ hH.eigenfunction i) ^ 2 := fun r x hx i ↦ by
    by_cases h : r ⬝ᵥ hH.eigenfunction i = 0
    · rw [h]
      ring
    · rw [hH.eigenvalues_eq_of_dotProduct_ne hx h, mul_comm]
  have hsum : q * (Real.exp (k * x) + Real.exp (k * x')) = ∑ i, Real.exp (k * hH.eigenvalues i) *
      (q * ((r ⬝ᵥ hH.eigenfunction i) ^ 2 + (r' ⬝ᵥ hH.eigenfunction i) ^ 2)) := by
    have h2 := hH.sum_dotProduct_eigenfunction_sq r
    have h2' := hH.sum_dotProduct_eigenfunction_sq r'
    calc q * (Real.exp (k * x) + Real.exp (k * x')) =
        q * ((∑ i, (r ⬝ᵥ hH.eigenfunction i) ^ 2) * Real.exp (k * x) +
          (∑ i, (r' ⬝ᵥ hH.eigenfunction i) ^ 2) * Real.exp (k * x')) := by
          rw [h2, h2', h1, h1', one_mul, one_mul]
      _ = _ := by
          rw [sum_mul, sum_mul, ← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [hterm r x hx i, hterm r' x' hx' i]
          ring
  rw [hsum, hH.trace_mul_exp_smul]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hB i) (Real.exp_pos _).le

/-- An eigenvector gives one of the eigenvalues. -/
theorem exists_eigenvalues_eq (hH : H.IsHermitian) {r : Y → ℝ} (hr : r ≠ 0) {x : ℝ}
    (hx : H *ᵥ r = x • r) : ∃ i, hH.eigenvalues i = x := by
  by_contra! h
  have h1 := hH.sum_dotProduct_eigenfunction_sq r
  rw [sum_eq_zero fun i _ ↦ by
    rw [not_not.1 (mt (hH.eigenvalues_eq_of_dotProduct_ne hx) (h i))]
    ring] at h1
  exact hr (dotProduct_self_eq_zero.1 h1.symm)

end Matrix.IsHermitian

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d : ℕ}

theorem exists_normalized {Y : Type*} [Fintype Y] {r : Y → ℝ} (hr : r ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (c • r) ⬝ᵥ (c • r) = 1 := by
  have h1 : 0 < r ⬝ᵥ r := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hr
    exact sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨s, mem_univ s, mul_self_pos.2 hs⟩
  refine ⟨(√(r ⬝ᵥ r))⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.2 h1), ?_⟩
  rw [dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, ← mul_inv,
    Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- **One invariant level near the top.** See the module docstring. -/
theorem exists_invariant_level {α β t : ℝ} (hd : 1 ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (H : RejoinedAgree K d (α * Real.exp t) (β * Real.exp (-t)))
    (HB : BadDecays K d (Fintype.card K) α β t) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ lam : ℝ,
      (∀ i, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) (α * Real.exp t)
        (β * Real.exp (-t))).eigenvalues i ≤ lam) →
      ∀ (u u' : ((Fin d → ZMod M) → K) → ℝ) (x x' : ℝ),
        (∀ (k : K) s, u (fun v ↦ k * s v) = u s) → (∀ (k : K) s, u' (fun v ↦ k * s v) = u' s) →
        pottsMatrix 1 (α * Real.exp t) (β * Real.exp (-t)) *ᵥ u = x • u →
        pottsMatrix 1 (α * Real.exp t) (β * Real.exp (-t)) *ᵥ u' = x' • u' →
        u ≠ 0 → lam - Δ < x → lam - Δ < x' → ∃ c : ℝ, u' = c • u := by
  have hα' : 0 < α * Real.exp t := by positivity
  have hβ' : 0 < β * Real.exp (-t) := by positivity
  obtain ⟨c₂, hc₂, M₂, HB⟩ := HB.exists_trace_globalSum_le hd hα hβ
  set α' := α * Real.exp t
  set β' := β * Real.exp (-t)
  obtain ⟨Δ, c₁, hΔ, hc₁, M₁, H⟩ := H.exists_levels hα'
  have hq : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.2 Fintype.card_pos
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have e1 := eventually_mul_pow_le (half_lt_self hc₁) (2 / Δ) 0
  have e2 := eventually_mul_pow_le (half_lt_self hc₁) 8 1
  have e3 := eventually_mul_pow_le (half_lt_self hc₂) 8 0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨Δ / 2, by positivity, max (max M₀ M₁) (max M₂ 1), fun M _ hM lam hlam u u' x x' hu hu'
    hx hx' hu0 hlt hlt' ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM₀ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hM1 : (1 : ℝ) ≤ M := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have h12 : ∀ c : ℝ, 0 < c → Real.exp (-(c / 2 * M)) ≤ 1 := fun c hc ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h4 := h12 c₁ hc₁
  have h5 := h12 c₂ hc₂
  simp only [pow_zero, mul_one, pow_one] at h1 h2 h3
  obtain ⟨E, S, hS, hnear, hfar, hsum⟩ := H M ((le_max_right _ _).trans
    ((le_max_left _ _).trans hM)) β' ⟨hβ', le_rfl⟩
  have hB := HB M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  set hX := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α' β' with hXdef
  set κ := Real.exp (-(c₁ * M)) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : 8 * M * κ ≤ 1 := h2.trans h4
  have hκ2 : κ ≤ Δ / 2 := by
    have h6 := h1.trans h4
    rw [div_mul_eq_mul_div, div_le_one hΔ] at h6
    linarith
  -- the eigenvalues are near `E`
  obtain ⟨i₁, hi₁⟩ : S.Nonempty := card_pos.1 (hS ▸ Fintype.card_pos)
  have hlamE : E - κ ≤ lam := by
    linarith [(abs_le.1 (hnear i₁ hi₁)).1, hlam i₁]
  have hval : ∀ (u : ((Fin d → ZMod M) → K) → ℝ) (x : ℝ), u ≠ 0 →
      pottsMatrix 1 α' β' *ᵥ u = x • u → lam - Δ / 2 < x → E - κ ≤ x := fun u x hu0 hx hlt ↦ by
    obtain ⟨i, hi⟩ := hX.exists_eigenvalues_eq hu0 hx
    by_cases h : i ∈ S
    · linarith [(abs_le.1 (hnear i h)).1]
    · linarith [hfar i h]
  by_contra! hno
  -- two orthonormal vectors
  obtain ⟨c, hc, hc1⟩ := exists_normalized hu0
  set r := c • u with hr
  set u'' := u' - (r ⬝ᵥ u') • r with hu''
  have hu''0 : u'' ≠ 0 := fun h ↦ hno ((r ⬝ᵥ u') * c) (by
    rw [mul_smul, ← hr]
    exact sub_eq_zero.1 h)
  have hr0 : r ≠ 0 := smul_ne_zero hc hu0
  have hrx : pottsMatrix 1 α' β' *ᵥ r = x • r := by rw [hr, mulVec_smul, hx, smul_comm]
  have hu''x : pottsMatrix 1 α' β' *ᵥ u'' = x' • u'' := by
    by_cases h : r ⬝ᵥ u' = 0
    · rw [hu'', h, zero_smul, sub_zero, hx']
    · have h6 := IsHermitian.dotProduct_mulVec_comm hX r u'
      rw [hrx, hx', dotProduct_smul, smul_dotProduct x r u'] at h6
      have h7 : x' = x := mul_right_cancel₀ h h6
      rw [hu'', mulVec_sub, mulVec_smul, hrx, hx', h7, smul_sub, smul_comm (r ⬝ᵥ u') x r]
  have hru : r ⬝ᵥ u'' = 0 := by
    rw [hu'', dotProduct_sub, dotProduct_smul, hc1, smul_eq_mul, mul_one, sub_self]
  obtain ⟨c', hc', hc1'⟩ := exists_normalized hu''0
  have hP : ∀ f : ((Fin d → ZMod M) → K) → ℝ, (∀ (k : K) s, f (fun v ↦ k * s v) = f s) →
      globalSum d M K *ᵥ f = (Fintype.card K : ℝ) • f := fun f hf ↦ globalSum_mulVec_of_invariant hf
  have hPr : globalSum d M K *ᵥ r = (Fintype.card K : ℝ) • r := by
    rw [hr, mulVec_smul, hP u hu, smul_comm]
  have hPu : globalSum d M K *ᵥ (c' • u'') = (Fintype.card K : ℝ) • (c' • u'') := by
    rw [mulVec_smul, hu'', mulVec_sub, mulVec_smul, hPr, hP u' hu',
      smul_comm (r ⬝ᵥ u') (Fintype.card K : ℝ), ← smul_sub, smul_comm]
  have hlow := hX.le_trace_mul_exp_two isHermitian_globalSum globalSum_mul_self hq0 hPr hPu hc1 hc1'
    (by rw [dotProduct_smul, hru, smul_zero]) hrx
    (by rw [mulVec_smul, hu''x, smul_comm]) M
  -- the numbers
  have hZ : (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α' β')).trace ≤
      Real.exp (M * E) * (Fintype.card K + κ) := by
    rw [hX.trace_exp_smul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum (Real.exp_pos (M * E)).le)
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp : ∀ x, E - κ ≤ x → Real.exp (M * E) * (7 / 8) ≤ Real.exp (M * x) := fun x hx ↦ by
    have h6 : Real.exp (M * x) = Real.exp (M * E) * Real.exp (M * (x - E)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h6]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos _).le
    have h7 : M * (-κ) ≤ M * (x - E) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h6 := hexp x (hval u x hu0 hx hlt)
  have h7 := hexp x' (hval u'' x' hu''0 hu''x hlt')
  have hη : Real.exp (-(c₂ * M)) ≤ 1 / 8 := by linarith
  have hκ8 : κ ≤ 1 / 8 := by nlinarith
  have hE := Real.exp_pos (M * E)
  have h8 : Fintype.card K * (Real.exp (M * E) * (7 / 4)) ≤
      (1 + 1 / 8) * (Real.exp (M * E) * (Fintype.card K + 1 / 8)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hq0.le) (hlow.trans (hB.trans ?_))
    refine mul_le_mul (by linarith) (hZ.trans (mul_le_mul_of_nonneg_left (by linarith) hE.le))
      (trace_exp_pottsMatrix_pos _ _ _ _).le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hq hE.le]

end LGT.SpaceTime

end
