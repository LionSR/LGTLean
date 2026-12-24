/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.PlaquetteExpectation
import LGTLean.Examples.PEPS.RectangleExpansion

/-!
# The Wilson loops around rectangles of width one

For the pure gauge `SU(2)` state of arXiv:1607.08115 with `t = x = 0` on the `L × L` torus,
`L ≥ 3`, with a staggering of the vertices, and for real `z`, the Wilson loops around the
`l × 1` and the `1 × l` rectangles with `1 ≤ l < L` have the expansion

`⟨W(l × 1)⟩ = ⟨W(1 × l)⟩ = (4/3) (3z⁴/8)^l + O(z^{4l+2})`

(`LGT.RectangleExpansion.expect_wilsonLoop_rectangle_isBigO`). The source finds this value
numerically, `≈ 4(3z⁴/8)^l/3` up to `l = 15` and `z = 0.14`, lines 1584–1586; here it is the exact
lowest order. The condition `l < L` says that the rectangle does not close around the torus.

## Main results

* `LGT.RectangleExpansion.eval_amplitude_sq` — the square of the amplitude as a sum of minors.
* `LGT.RectangleExpansion.star_eval_amplitude` — the amplitude has real coefficients.
* `LGT.RectangleExpansion.expect_wilsonLoop_rectangle_isBigO` — the expansion of the loops.
-/

open Finset Matrix ManyBody MeasureTheory Asymptotics Topology Polynomial ManyBody.FibreL2
open scoped ComplexConjugate Kronecker

noncomputable section

namespace LGT

namespace RectangleExpansion

open PlaquetteExpansion RectangleTransfer RectangleAverage RectangleMinor FermionicPEPS
  FermionFock FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus
open scoped FermionFock

open private ε_mul_ε ε_mul_ε_mul doublet_inv_transpose
  from LGTLean.Examples.PEPS.PlaquetteCoefficient

/-! ### Quotients of two expansions -/

/-- The quotient of two polynomials with a denominator that starts with one. -/
theorem isBigO_eval_div_eval {P Q : ℂ[X]} (hQ : Q.coeff 0 = 1) {K : ℕ}
    (hP : ∀ k < K, P.coeff k = 0) :
    (fun w : ℂ ↦ P.eval w / Q.eval w - P.coeff K * w ^ K) =O[𝓝 0] fun w ↦ ‖w‖ ^ (K + 1) := by
  obtain ⟨R, hR⟩ : X ^ (K + 1) ∣ P - C (P.coeff K) * X ^ K * Q := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | rfl
    · rw [hP d h, ite_eq_right (by lia), mul_zero, sub_zero]
    · rw [ite_eq_left le_rfl, Nat.sub_self, hQ, mul_one, sub_self]
  have hc : ContinuousAt (fun w : ℂ ↦ R.eval w / Q.eval w) 0 :=
    R.continuous.continuousAt.div Q.continuous.continuousAt (by
      rw [← coeff_zero_eq_eval_zero, hQ]
      exact one_ne_zero)
  have h0 : ∀ᶠ w : ℂ in 𝓝 0, Q.eval w ≠ 0 :=
    Q.continuous.continuousAt.eventually_ne (by
      rw [← coeff_zero_eq_eval_zero, hQ]
      exact one_ne_zero)
  have h1 : (fun w : ℂ ↦ P.eval w / Q.eval w - P.coeff K * w ^ K) =ᶠ[𝓝 0]
      fun w ↦ w ^ (K + 1) * (R.eval w / Q.eval w) := h0.mono fun w hw ↦ by
    have h2 := congrArg (eval w) hR
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h2
    field_simp
    linear_combination h2
  refine (h1.trans_isBigO ((isBigO_refl _ _).mul (hc.isBigO_one ℂ))).trans ?_
  simp only [mul_one]
  exact isBigO_of_le _ fun w ↦ by simp

/-! ### The amplitude -/

variable {L : ℕ} [NeZero L] {even : ZMod L × ZMod L → Prop} [DecidablePred even]

/-- The sum of the principal minors of size `k`. -/
def minorSum (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2) (k : ℕ) : ℂ :=
  ∑ T ∈ univ.powersetCard k, minor a g T

variable (L) in
/-- The number of directed links of one direction, with their colours. -/
def modeCount : ℕ :=
  Fintype.card (((ZMod L × ZMod L) × Bool) × Fin 2)

theorem det_one_add_smul_bridge (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2) (w : ℂ) :
    (1 + w • bridge a g).det = ∑ k ∈ range (modeCount L + 1), minorSum a g k * w ^ k := by
  have h1 : (1 + w • bridge a g).det =
      ((1 + (X : ℂ[X]) • (bridge a g).map C : Matrix _ _ ℂ[X]).det).eval w := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij, mul_comm w]
  have h2 : ((1 + (X : ℂ[X]) • (bridge a g).map C : Matrix _ _ ℂ[X]).det).natDegree <
      modeCount L + 1 := by
    have h3 := natDegree_det_X_add_C_le (bridge a g) 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), add_comm] at h3
    exact Nat.lt_succ_of_le h3
  rw [h1, eval_eq_sum_range' h2]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_det_one_add_X_smul_eq_sum_minors]
  rfl

/-- **The square of the amplitude as a sum of minors.** -/
theorem eval_amplitude_sq
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) (a : Bool) (z : ℂ) :
    (amplitude even η g).eval z ^ 2 =
      ∑ k ∈ range (modeCount L + 1), minorSum a g k * (-z ^ 2) ^ k := by
  rw [eval_amplitude_sq_eq_bridge hbip η g a, ← det_one_add_smul_bridge, neg_smul, sub_eq_add_neg]

/-- The complex conjugate of the doublet. -/
theorem map_star_doublet (g : SU2) : (doublet g).map conj = -(ε * doublet g * ε) := by
  rw [← doublet_inv_transpose]
  rfl

/-- The matrix of the two steps is conjugate to its complex conjugate. -/
theorem star_bridge (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2)
    (p q : (ZMod L × ZMod L) × Bool) (s s' : Fin 2) :
    conj (bridge a g (p, s) (q, s')) =
      -(ε * (of fun r r' ↦ bridge a g (p, r) (q, r')) * ε) s s' := by
  obtain ⟨x, o⟩ := p
  obtain ⟨y, o'⟩ := q
  have h1 : (of fun r r' ↦ bridge a g ((x, o), r) ((y, o'), r')) = ∑ p : Bool,
      (if y = nbr (nbr x (a, o)) (!a, p) then 1 / 2 * (if p = a ∧ o ≠ o' then (-1 : ℂ) else 1)
        else 0) • (doublet (legElement g x (a, o)) *
          doublet (legElement g (nbr x (a, o)) (!a, p))) := by
    ext r r'
    rw [of_apply, bridge_apply, Matrix.sum_apply]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul]
  have h2 : ∀ D D' : SU2, (doublet D * doublet D').map conj =
      -(ε * (doublet D * doublet D') * ε) := fun D D' ↦ by
    rw [Matrix.map_mul, map_star_doublet, map_star_doublet]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, ε_mul_ε_mul, neg_neg]
  rw [h1, bridge_apply, map_sum, mul_sum, sum_mul, Matrix.sum_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have h3 := congrFun₂ (h2 (legElement g x (a, o)) (legElement g (nbr x (a, o)) (!a, p))) s s'
  rw [Matrix.map_apply, Matrix.neg_apply] at h3
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← mul_neg, ← h3]
  have h4 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  split_ifs <;> simp [h4]

theorem star_det_one_add_smul_bridge (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2) (w : ℂ) :
    conj (1 + conj w • bridge a g).det = (1 + w • bridge a g).det := by
  let V : Matrix (((ZMod L × ZMod L) × Bool) × Fin 2) (((ZMod L × ZMod L) × Bool) × Fin 2) ℂ :=
    1 ⊗ₖ ε
  have hV : V * V = -1 := by
    have h : V * V = 1 ⊗ₖ (-1) := by
      rw [← ε_mul_ε, ← mul_kronecker_mul 1 1, Matrix.one_mul]
    rw [h]
    ext ⟨p, s⟩ ⟨q, s'⟩
    rw [kronecker_apply, Matrix.neg_apply, Matrix.neg_apply, mul_neg, ← kronecker_apply,
      one_kronecker_one]
  have h1 : (bridge a g).map conj = -(V * bridge a g * V) := by
    ext ⟨p, s⟩ ⟨q, s'⟩
    rw [Matrix.map_apply, star_bridge, Matrix.neg_apply]
    simp [V, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Fin.sum_univ_two]
  have h2 : (1 + conj w • bridge a g).map conj = -(V * (1 + w • bridge a g) * V) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV, Matrix.mul_smul, Matrix.smul_mul,
      neg_add, neg_neg, ← smul_neg, ← h1]
    ext i j
    simp [Matrix.one_apply, apply_ite conj]
  have h3 : -(V * (1 + w • bridge a g) * V) = -V * (1 + w • bridge a g) * V := by
    rw [Matrix.neg_mul, Matrix.neg_mul]
  have h4 : (-V).det * V.det = 1 := by
    rw [← det_mul, Matrix.neg_mul, hV, neg_neg, det_one]
  rw [RingHom.map_det]
  change ((1 + conj w • bridge a g).map conj).det = _
  rw [h2, h3, det_mul, det_mul, mul_right_comm, h4, one_mul]

/-- **The amplitude has real coefficients.** -/
theorem star_eval_amplitude
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℂ) :
    conj ((amplitude even η g).eval z) = (amplitude even η g).eval (conj z) := by
  let A := amplitude even η g
  have h1 : (A.map (starRingEnd ℂ)) ^ 2 = A ^ 2 := by
    refine Polynomial.funext fun w ↦ ?_
    have h2 := eval_map_apply (p := A) (starRingEnd ℂ) (conj w)
    rw [Complex.conj_conj] at h2
    rw [eval_pow, eval_pow, h2, ← map_pow, eval_amplitude_sq_eq_bridge hbip η g false,
      eval_amplitude_sq_eq_bridge hbip η g false, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul,
      ← neg_smul, ← star_det_one_add_smul_bridge]
    simp
  have h3 : A.map (starRingEnd ℂ) = A := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
    · exact h
    · have h4 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h
      simp only [coeff_map, coeff_neg, A, coeff_amplitude_zero, map_one] at h4
      norm_num at h4
  calc conj (A.eval z) = (A.map (starRingEnd ℂ)).eval (conj z) :=
        (eval_map_apply (p := A) (starRingEnd ℂ) z).symm
    _ = _ := by rw [h3]

/-- For real `z` the weight of a background field is the square of the amplitude. -/
theorem norm_eval_amplitude_sq
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℝ) :
    ((‖(amplitude even η g).eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (amplitude even η g).eval (z : ℂ) ^ 2 := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', star_eval_amplitude hbip, Complex.conj_ofReal, sq]

/-! ### The averages -/

theorem minorSum_zero (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2) : minorSum a g 0 = 1 := by
  rw [minorSum, powersetCard_zero, sum_singleton, minor, det_isEmpty]

theorem continuous_minorSum (a : Bool) (k : ℕ) :
    Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ minorSum a g k :=
  continuous_finsetSum _ fun T _ ↦ continuous_minor a T

/-- The average of a continuous weight times the square of the amplitude. -/
theorem integral_mul_eval_amplitude_sq
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ) (a : Bool)
    {F : ((ZMod L × ZMod L) × Bool → SU2) → ℂ} (hF : Continuous F) (z : ℂ) :
    ∫ g, F g * (amplitude even η g).eval z ^ 2 ∂Measure.pi (fun _ ↦ haarSU2) =
      (∑ k ∈ range (modeCount L + 1),
        monomial k (∫ g, F g * minorSum a g k ∂Measure.pi (fun _ ↦ haarSU2))).eval (-z ^ 2) := by
  have hi : ∀ k, Integrable (fun g ↦ F g * minorSum a g k) (Measure.pi fun _ ↦ haarSU2) :=
    fun k ↦ (hF.mul (continuous_minorSum a k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [eval_finsetSum, eval_monomial, eval_amplitude_sq hbip η _ a, mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun k _ ↦ (hi k).mul_const _]
  simp only [integral_mul_const]

theorem coeff_sum_monomial (m : ℕ → ℂ) (N k : ℕ) :
    (∑ j ∈ range N, monomial j (m j)).coeff k = if k < N then m k else 0 := by
  simp only [finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range]

/-- **The Wilson loops around rectangles of width one at small `z`**: for `t = x = 0`, real `z`
and `1 ≤ l < L`, `⟨W⟩ = (4/3) (3z⁴/8)^l + O(z^{4l+2})`, for the `l × 1` rectangle (`a = false`)
and for the `1 × l` rectangle (`a = true`) at every vertex. Source: arXiv:1607.08115, lines
1584–1586, where the value is found numerically. -/
theorem expect_wilsonLoop_rectangle_isBigO
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (hL : 3 ≤ L)
    (η : ℂ) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (h0 : 1 ≤ l) (hl : l < L) :
    (fun z : ℝ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop
            (rectanglePath a x l))
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState) -
      ((4 / 3 * (3 * z ^ 4 / 8) ^ l : ℝ) : ℂ)) =O[𝓝 0] fun z ↦ |z| ^ (4 * l + 2) := by
  have hone : ‖(1 : Fock (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))‖ = 1 := by
    have h := coe_norm_sq_eq_fockInner (1 : Fock (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))
    rw [fockInner_one_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)
  let W : ((ZMod L × ZMod L) × Bool → SU2) → ℂ := fun g ↦
    (doublet ((rectanglePath a x l).holonomy g)).trace
  have hW : Continuous W := continuous_trace_rectanglePath a x l
  let m : ℕ → ℂ := fun k ↦ ∫ g : (ZMod L × ZMod L) × Bool → SU2,
    W g * minorSum a g k ∂Measure.pi (fun _ ↦ haarSU2)
  let n : ℕ → ℂ := fun k ↦ ∫ g : (ZMod L × ZMod L) × Bool → SU2,
    1 * minorSum a g k ∂Measure.pi (fun _ ↦ haarSU2)
  let P : ℂ[X] := ∑ k ∈ range (modeCount L + 1), monomial k (m k)
  let Q : ℂ[X] := ∑ k ∈ range (modeCount L + 1), monomial k (n k)
  have hm : ∀ k, m k = ∑ T ∈ univ.powersetCard k,
      ∫ g, W g * minor a g T ∂Measure.pi (fun _ ↦ haarSU2) := fun k ↦ by
    simp only [m, minorSum, mul_sum]
    exact integral_finsetSum _ fun T _ ↦ integrable_boundary_mul_minor a x l T
  have hQ : Q.coeff 0 = 1 := by
    simp only [Q]
    rw [coeff_sum_monomial, ite_eq_left (Nat.succ_pos _)]
    simp [n, minorSum_zero]
  have hP : ∀ k < 2 * l, P.coeff k = 0 := fun k hk ↦ by
    simp only [P]
    rw [coeff_sum_monomial, hm, sum_eq_zero, ite_self]
    exact fun T hT ↦ integral_boundary_mul_minor_of_card_lt hL a x hl
      (by rwa [(mem_powersetCard.mp hT).2])
  have hP' : P.coeff (2 * l) = 4 / 3 * (3 / 8) ^ l := by
    have h1 : 2 * l < modeCount L + 1 := by
      rw [← card_stripSet hL a x hl fun _ ↦ default]
      exact Nat.lt_succ_of_le (card_le_univ _)
    simp only [P]
    rw [coeff_sum_monomial, ite_eq_left h1, hm]
    exact sum_integral_boundary_mul_minor hL a x hl h0
  have main := (isBigO_eval_div_eval hQ hP).comp_tendsto (k := fun z : ℝ ↦ -(z : ℂ) ^ 2)
    (l' := 𝓝 0) (by
      have h1 : Continuous fun z : ℝ ↦ -(z : ℂ) ^ 2 := by fun_prop
      simpa using h1.tendsto 0)
  refine (main.congr (fun z ↦ ?_) fun z ↦ ?_)
  · simp only [Function.comp_apply]
    rw [CompactGroup.expect_wilsonLoop]
    have h1 : ∀ g : (ZMod L × ZMod L) × Bool → SU2,
        ‖(torusState hbip η 0 0 z).projectedState g‖ ^ 2 =
        ‖(amplitude even η g).eval (z : ℂ)‖ ^ 2 := fun g ↦ by
      rw [torusState_projectedState, norm_smul, hone, mul_one]
    have h2 : ((∫ g, ‖(amplitude even η g).eval (z : ℂ)‖ ^ 2
        ∂Measure.pi (fun _ ↦ haarSU2) : ℝ) : ℂ) = Q.eval (-(z : ℂ) ^ 2) := by
      rw [← integral_complex_ofReal]
      simp only [norm_eval_amplitude_sq hbip]
      rw [← integral_mul_eval_amplitude_sq hbip η a continuous_const]
      simp only [one_mul]
    have h3 : ∫ g, W g * (density (Measure.pi fun _ ↦ haarSU2)
        (torusState hbip η 0 0 z).projectedState g : ℂ) ∂Measure.pi (fun _ ↦ haarSU2) =
          P.eval (-(z : ℂ) ^ 2) / Q.eval (-(z : ℂ) ^ 2) := by
      simp only [density, h1, Complex.ofReal_div, h2, norm_eval_amplitude_sq hbip, ← mul_div_assoc]
      rw [integral_div, integral_mul_eval_amplitude_sq hbip η a hW]
    rw [h3, hP']
    congr 1
    push_cast
    rw [pow_mul, neg_sq, mul_div_right_comm, mul_pow (3 / 8 : ℂ), mul_assoc, ← pow_mul (z : ℂ)]
  · simp only [Function.comp_apply]
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
    ring_nf

end RectangleExpansion

end LGT

end
