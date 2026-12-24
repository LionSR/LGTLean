/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChirpedSteps
import LGTLean.Net.ProductFormula.FreeStep
import LGTLean.Net.ProductFormula.QuadraticPhases

/-!
# Protection of a conserved quantity for an unbounded free part, uniformly in the energy

Let `H = D + W` on a Hilbert space, with `D` self-adjoint and unbounded and `W = Σ_a T_a` bounded,
and let `K` be a bounded operator that is conserved by `D` but not by `W`. Let `N` be a charge, a
self-adjoint operator that commutes with `D` and `K`, and let the rotation `e^{-iθ_k N}` follow the
step `k` of a digital simulation with steps `e^{-iτH}`. For equal angles the terms of `W` that
violate the conservation of `K` average to zero in each state in which the energy differences of `D`
are small compared with `1/τ`, but not in the resonant states, in which the free evolution over one
step undoes the rotation (`LGTLean.Net.Leakage.KickedResonance`). For angles that grow linearly with
`k` no state stays at a resonance, and the conservation holds in the operator norm.

**Theorem** (`ManyBody.UnitaryFlow.norm_conj_chirped_sub_le`). Let `[W, K] = Σ_b C_b`, where every
`C_b` changes the charge by one number, `e^{iθN} C_b e^{-iθN} = e^{iθ m_b} C_b` with
`1 ≤ |m_b| ≤ μ`, and the energy by a function of the state,
`e^{isD} C_b e^{-isD} = C_b Θ_b(s)` for a unitary group `Θ_b` that commutes with `D` and `N`. Let
the angles be `θ_k = 2π (2k + 1) / (4 μ n)`, `k < n`. Then the circuit `𝒞` of `n` steps satisfies,
with the total time `t = n τ`,
```
‖𝒞* K 𝒞 - K‖ ≤ Σ_b ‖C_b‖ ( √(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_b |t|) + ν_b |t| |τ| / 2 ),
```
where `ν_b = 2 Σ_a ‖T_a‖` over the terms `T_a` that do not commute with `C_b` or with `Θ_b`. For
fixed `t` and `τ → 0` the bound is of the order `√(τ ln (1/τ))`. Neither `D` nor the number of the
terms nor the size of `N` enters.

**Generality.** Any Hilbert space; `D` and `N` are given by their unitary groups. The terms `C_b`
exist for a finite sum of operators that shift the quantum numbers on which `D` and `N` depend.
Only the terms that violate the conservation of `K` need this form; nothing is assumed of the
commutators of the other terms with `N`. The spectrum of `N` need not be discrete.

This file mentions no gauge theory and belongs in QICLean.

*Source.* Gauge transformations between the steps of a simulation, with equal, optimized or random
angles, are used by Tran, Su, Carney and Taylor, arXiv:2006.16248 (`main-arxiv.tex`), lines 247–333,
for bounded Hamiltonians. Angles that grow linearly and the bound are not in the source.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The angles** `θ_k = 2π (2k + 1) / (4 μ n)`, `k < n`, which add up to `2π k² / (4 μ n)`. -/
def chirpAngle (μ : ℝ) (n k : ℕ) : ℝ := 2 * Real.pi * (2 * k + 1) / (4 * μ * n)

/-- **The circuit** `(e^{-iθ_{n-1}N} U(τ)) ⋯ (e^{-iθ_0 N} U(τ))` with the angles
`ManyBody.UnitaryFlow.chirpAngle`. -/
def chirpedCircuit (R U : UnitaryFlow E) (μ τ : ℝ) (n : ℕ) : unitary (E →L[ℂ] E) :=
  stepProd (fun k ↦ R.toUnitary (chirpAngle μ n k) * U.toUnitary τ) n

theorem stepProd_chirpAngle (R : UnitaryFlow E) (μ : ℝ) (n k : ℕ) :
    stepProd (fun k ↦ R.toUnitary (chirpAngle μ n k)) k =
      R.toUnitary (2 * Real.pi * k ^ 2 / (4 * μ * n)) := by
  induction k with
  | zero => exact Subtype.ext (by simp [toCLM_zero])
  | succ k ih =>
    rw [stepProd_succ, ih, toUnitary_mul_toUnitary, chirpAngle]
    congr 1
    push_cast
    ring

omit [CompleteSpace E] in
theorem conj_eq_of_commute {V : UnitaryFlow E} {t : ℝ} {X : E →L[ℂ] E}
    (h : Commute (V.toCLM t) X) : V.conj t X = X := by
  rw [conj, mul_assoc, ← h.eq, ← mul_assoc, toCLM_mul_toCLM, neg_add_cancel, toCLM_zero, one_mul]

omit [CompleteSpace E] in
theorem commute_of_conj {V : UnitaryFlow E} {t : ℝ} {Q X : E →L[ℂ] E}
    (h : Commute (V.conj (-t) Q) X) : Commute Q (V.conj t X) := by
  have h1 := congrArg (V.conj t) h.eq
  rwa [conj_mul, conj_mul, conj_neg_conj] at h1

variable (V : UnitaryFlow E) {ι : Type*} [Fintype ι] {T : ι → E →L[ℂ] E} {c : ι → ℝ}
  (hT : ∀ a, ‖T a‖ ≤ c a) (hW : ((∑ a, T a : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric)
  {R : UnitaryFlow E} (hVR : ∀ s t, Commute (V.toCLM s) (R.toCLM t))
  {K : E →L[ℂ] E} (hVK : ∀ s, Commute (V.toCLM s) K) (hRK : ∀ s, Commute (R.toCLM s) K)
  {β : Type*} [Fintype β] {C : β → E →L[ℂ] E} (hC : ⁅∑ a, T a, K⁆ = ∑ b, C b)
  {Θ : β → UnitaryFlow E} (hΘ : ∀ b s, V.conj s (C b) = C b * (Θ b).toCLM s)
  (hVΘ : ∀ b s t, Commute (V.toCLM s) ((Θ b).toCLM t))
  (hRΘ : ∀ b s t, Commute (R.toCLM s) ((Θ b).toCLM t))
  {m : β → ℝ} (hm : ∀ b t, R.conj t (C b) = Complex.exp (Complex.I * (t * m b : ℝ)) • C b)
  {μ : ℝ} (hm1 : ∀ b, 1 ≤ |m b|) (hmμ : ∀ b, |m b| ≤ μ)
  {near : β → Finset ι} (hfar : ∀ b, ∀ a ∉ near b, Commute (T a) (C b))
  (hfarΘ : ∀ b, ∀ a ∉ near b, ∀ s, Commute (T a) ((Θ b).toCLM s))

include hT hVR hVK hRK hC hΘ hVΘ hRΘ hm hm1 hmμ hfar hfarΘ in
/-- **Conservation of `K` under steps with an unbounded free part, interlaced with rotations of
linearly growing angle.** Let `V t = e^{-itD}`, let `U` be generated by `D + Σ_a T_a` with
`‖T_a‖ ≤ c_a`, let `K` and the rotations `R(θ) = e^{-iθN}` commute with `V` and with each other, and
let `[Σ_a T_a, K] = Σ_b C_b` with
* `V(-s) C_b V(s) = C_b Θ_b(s)` for unitary groups `Θ_b` that commute with `V` and `R`;
* `R(-θ) C_b R(θ) = e^{iθ m_b} C_b`, `1 ≤ |m_b| ≤ μ`.

Let the terms `T_a` outside a finite set `near b` commute with `C_b` and `Θ_b`, and
`ν_b = 2 Σ_{a ∈ near b} c_a`. Then the circuit `𝒞` of `n ≥ 1` steps `U(τ)`, the step `k` followed by
`R(2π (2k + 1) / (4 μ n))`, satisfies with `t = n τ`
`‖𝒞* K 𝒞 - K‖ ≤`
`Σ_b ‖C_b‖ (√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_b |t|) + ν_b |t| |τ| / 2)`. -/
theorem norm_conj_chirped_sub_le {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖conjIsometry (chirpedCircuit R (V.perturb _ hW) μ τ n) K - K‖ ≤
      ∑ b, ‖C b‖ * (√(|n * τ| * |τ| * (1 + 2 * μ * (1 + Real.log n))) *
          (1 + 2 * (∑ a ∈ near b, c a) * |n * τ|) +
        2 * (∑ a ∈ near b, c a) * |n * τ| * |τ| / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hT a)
  set ν : β → ℝ := fun b ↦ 2 * ∑ a ∈ near b, c a with hν
  have hν0 : ∀ b, 0 ≤ ν b := fun b ↦ mul_nonneg zero_le_two (Finset.sum_nonneg fun a _ ↦ hc0 a)
  -- operators that commute with the free evolution of `C b`
  let Q : β → Set (E →L[ℂ] E) := fun b ↦
    {X | Commute X (C b) ∧ ∀ s, Commute X ((Θ b).toCLM s)}
  have hQV : ∀ b s, ∀ X ∈ Q b, V.conj s X ∈ Q b := fun b s X hX ↦ by
    have h1 : ∀ Y, Commute X (V.conj (-s) Y) → Commute (V.conj s X) Y := fun Y hY ↦
      (commute_of_conj hY.symm).symm
    refine ⟨h1 _ ?_, fun t ↦ h1 _ ?_⟩
    · rw [hΘ]
      exact hX.1.mul_right (hX.2 _)
    · rw [conj_eq_of_commute (hVΘ b _ t)]
      exact hX.2 t
  let L : β → Submodule ℂ (E →L[ℂ] E) := fun b ↦ Subalgebra.toSubmodule
    (Subalgebra.centralizer ℂ (Q b))
  have hmemL : ∀ b X, X ∈ L b ↔ ∀ Y ∈ Q b, Commute Y X := fun b X ↦
    Subalgebra.mem_centralizer_iff ℂ
  have hLV : ∀ b s, ∀ X ∈ L b, V.conj s X ∈ L b := fun b s X hX ↦ (hmemL b _).mpr fun Y hY ↦
    commute_of_conj ((hmemL b X).mp hX _ (hQV b (-s) Y hY))
  have hCL : ∀ b, C b ∈ L b := fun b ↦ (hmemL b _).mpr fun Y hY ↦ hY.1
  have hTL : ∀ b, ∀ X ∈ L b, ‖⁅∑ a, T a, X⁆‖ ≤ ν b * ‖X‖ := fun b X hX ↦ by
    classical
    have h1 : ⁅∑ a, T a, X⁆ = ∑ a ∈ near b, ⁅T a, X⁆ := by
      rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.subset_univ (near b)) fun a _ ha ↦ ?_).symm
      exact sub_eq_zero.mpr ((hmemL b X).mp hX (T a) ⟨hfar b a ha, hfarΘ b a ha⟩).eq
    rw [h1]
    change _ ≤ 2 * (∑ a ∈ near b, c a) * ‖X‖
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    calc ‖⁅T a, X⁆‖ ≤ ‖T a‖ * ‖X‖ + ‖X‖ * ‖T a‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖T a‖ * ‖X‖ := by ring
      _ ≤ _ := by gcongr; exact hT a
  have hWL : ∀ b r, ∀ X ∈ L b, ‖⁅V.conj r (∑ a, T a), X⁆‖ ≤ ν b * ‖X‖ := fun b r X hX ↦ by
    rw [← V.conj_neg_conj r X, ← conj_lie]
    refine (V.norm_conj_le _ _).trans ((hTL b _ (hLV b (-r) X hX)).trans ?_)
    rw [conj_neg_conj]
    exact mul_le_mul_of_nonneg_left (V.norm_conj_le _ _) (hν0 b)
  -- the terms of one step
  let X : β → E →L[ℂ] E := fun b ↦ Complex.I • (C b * (Θ b).integral τ)
  have hXn : ∀ b, ‖X b‖ ≤ ‖C b‖ * |τ| := fun b ↦ by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((Θ b).norm_integral_le τ)
      (norm_nonneg _))
  have hstar : star (V.toUnitary τ) * (V.perturb _ hW).toUnitary τ = V.freeStep hW τ := rfl
  have hstep := V.norm_freeStep_sub_sub_le hW (K := K) (fun s ↦ conj_eq_of_commute (hVK s)) hC hΘ
    (D := fun b ↦ ν b * ‖C b‖) (fun b ↦ mul_nonneg (hν0 b) (norm_nonneg _))
    (fun b r s ↦ (hWL b r _ (hLV b s _ (hCL b))).trans
      (mul_le_mul_of_nonneg_left (V.norm_conj_le _ _) (hν0 b))) τ
  have hθθ : ∀ b s, Commute ((Θ b).toCLM s) ((Θ b).integral τ) := fun b s ↦
    commute_integral (fun t ↦ by
      rw [commute_iff_eq, toCLM_mul_toCLM, toCLM_mul_toCLM, add_comm]) τ
  have hmain := norm_conjIsometry_stepProd_sub_le_of_free (u := V.toUnitary τ)
    (U := (V.perturb _ hW).toUnitary τ) (R := fun k ↦ R.toUnitary (chirpAngle μ n k)) (K := K)
    (hVK τ) (fun k ↦ hRK _) (fun k ↦ hVR _ _) (X := X) (θ := fun b ↦ (Θ b).toCLM τ)
    (fun b ↦ by
      rw [conjIsometry_toUnitary, ← conjIsometry_toUnitary, map_smul, conjIsometry_toUnitary,
        conj_mul, hΘ, conj_eq_of_commute (commute_integral (fun t ↦ hVΘ b τ t) τ), smul_mul_assoc,
        mul_assoc, mul_assoc, (hθθ b τ).eq])
    (fun b ↦ hVΘ b τ τ)
    (φ := fun b k ↦ Complex.exp (Complex.I *
      (2 * Real.pi * (m b / (4 * μ * n) * (k : ℝ) ^ 2) : ℝ)))
    (fun b k ↦ by
      rw [stepProd_chirpAngle, conjIsometry_toUnitary, ← conjIsometry_toUnitary, map_smul,
        conjIsometry_toUnitary, conj_mul, hm,
        conj_eq_of_commute (commute_integral (fun t ↦ hRΘ b _ t) τ), smul_mul_assoc,
        smul_comm Complex.I]
      congr 4
      ring)
    (fun b k ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]) (n := n)
    (η := fun b ↦ ν b * |τ|) (c := √(n * (1 + 2 * μ * (1 + Real.log n))))
    (ξ := (∑ b, ν b * ‖C b‖) * τ ^ 2 / 2)
    (fun b ↦ mul_nonneg (hν0 b) (abs_nonneg _)) (by rw [hstar]; exact hstep) (L := L)
    (fun b ↦ (L b).smul_mem _ ((hmemL b _).mpr fun Y hY ↦
      hY.1.mul_right (commute_integral hY.2 τ)))
    (fun b Z hZ ↦ by rw [star_toUnitary, conjIsometry_toUnitary]; exact hLV b _ Z hZ)
    (fun b Z hZ ↦ by
      rw [hstar]
      refine (V.norm_freeStep_sub_le hW (mul_nonneg (hν0 b) (norm_nonneg Z))
        fun s ↦ hWL b s Z hZ).trans_eq ?_
      ring)
    (fun b k hk ↦ by
      have hμ : 0 < μ := (zero_lt_one.trans_le (hm1 b)).trans_le (hmμ b)
      have hm0 : 0 < |m b| := zero_lt_one.trans_le (hm1 b)
      have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have habs : |m b / (4 * μ * n)| = |m b| / (4 * μ * n) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * μ * n)]
      refine Real.le_sqrt_of_sq_le ((norm_sq_sum_quadraticPhase_le (θ := (Θ b).toCLM τ)
        ((Θ b).toUnitary τ).property (div_ne_zero (abs_pos.mp hm0) (by positivity)) hk ?_).trans ?_)
      · rw [habs]
        calc 4 * (|m b| / (4 * μ * n)) * n = |m b| / μ := by field_simp
          _ ≤ 1 := (div_le_one hμ).mpr (hmμ b)
      · rw [habs, mul_add, mul_one]
        refine add_le_add le_rfl ?_
        calc (1 + Real.log n) / (2 * (|m b| / (4 * μ * n)))
            = n * (2 * μ * (1 + Real.log n)) / |m b| := by field_simp; ring
          _ ≤ _ := div_le_self (by positivity) (hm1 b))
  refine hmain.trans ?_
  have hnτ : (n : ℝ) * |τ| = |n * τ| := by rw [abs_mul, abs_of_pos hn0]
  set g := 1 + 2 * μ * (1 + Real.log n) with hg
  have hsq : |τ| * √(n * g) = √(|n * τ| * |τ| * g) := by
    rw [← hnτ, show n * |τ| * |τ| * g = |τ| ^ 2 * (n * g) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg τ)]
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hν' : 0 ≤ ν b := hν0 b
  calc ‖X b‖ * √(n * g) * (1 + n * (ν b * |τ|)) + n * (ν b * ‖C b‖ * τ ^ 2 / 2)
      ≤ ‖C b‖ * |τ| * √(n * g) * (1 + n * (ν b * |τ|)) + n * (ν b * ‖C b‖ * τ ^ 2 / 2) := by
        gcongr
        exact hXn b
    _ = ‖C b‖ * ((|τ| * √(n * g)) * (1 + ν b * (n * |τ|)) + ν b * (n * |τ|) * |τ| / 2) := by
        rw [← sq_abs τ]
        ring
    _ = _ := by rw [hsq, hnτ]

end UnitaryFlow

end ManyBody

end
