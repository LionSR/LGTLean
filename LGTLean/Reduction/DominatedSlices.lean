/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DominatedFunctions
import LGTLean.Reduction.PositiveTrace

/-!
# Domination of operators, and time slices

Let a Hilbert space be identified with the `L²` space of a finite measure. An operator `A` is
*dominated* by `B` if `|f| ≤ g` implies `|A f| ≤ B g` (`LGT.OpDominated`). Sums, products and strong
limits preserve this relation.

**Time slices.** Let `U(s)`, `s ≥ 0`, be a semigroup of operators that preserve the functions that
are not negative, let `P_{ab}`, `a, b ∈ K`, `|K| = k`, and `P₀` be operators that commute with it,
`Σ_c P_{ac} P_{cb} = P_{ab}` and `P₀ P₀ = P₀`. If `U(s) P_{ab}` is dominated by `ε U(s) P₀` for all
`a` and `b`, then for every `m ≥ 1` and `t ≥ m s`

`U(t) P_{ab}` is dominated by `k^{m-1} ε^m U(t) P₀` (`LGT.OpDominated.slices`).

So an estimate for one short time gives a rate for all longer times. For the traces with
`U(t) = e^{-tH}` see `LGT.IsThermalFamily.norm_twistedPartition_le_of_opDominated`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]

section Operators

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}
  {A A' B B' : 𝓗 →L[ℂ] 𝓗}

/-- **Domination of operators**: `|f| ≤ g` implies `|A f| ≤ B g`. -/
def OpDominated (J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) (A B : 𝓗 →L[ℂ] 𝓗) : Prop :=
  ∀ f g, Dominated J f g → Dominated J (A f) (B g)

namespace OpDominated

theorem mul (h : OpDominated J A B) (h' : OpDominated J A' B') : OpDominated J (A * A') (B * B') :=
  fun f g hfg ↦ h _ _ (h' f g hfg)

theorem smul (h : OpDominated J A B) {c : ℂ} {r : ℝ} (hc : ‖c‖ ≤ r) :
    OpDominated J (c • A) ((r : ℂ) • B) := fun f g hfg ↦ (h f g hfg).smul hc

theorem sum {K : Type*} (s : Finset K) {A B : K → 𝓗 →L[ℂ] 𝓗}
    (h : ∀ k ∈ s, OpDominated J (A k) (B k)) : OpDominated J (∑ k ∈ s, A k) (∑ k ∈ s, B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun f g _ ↦ by simpa using Dominated.zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact fun f g hfg ↦ (h k (Finset.mem_insert_self k s) f g hfg).add
      (ih (fun l hl ↦ h l (Finset.mem_insert_of_mem hl)) f g hfg)

theorem of_tendsto {A' B' : ℕ → 𝓗 →L[ℂ] 𝓗} (hA : ∀ f, Tendsto (fun n ↦ A' n f) atTop (𝓝 (A f)))
    (hB : ∀ f, Tendsto (fun n ↦ B' n f) atTop (𝓝 (B f))) (h : ∀ n, OpDominated J (A' n) (B' n)) :
    OpDominated J A B :=
  fun f g hfg ↦ Dominated.of_tendsto (hA f) (hB g) (.of_forall fun n ↦ h n f g hfg)

theorem of_posCone (h : ∀ x ∈ posCone J, A x ∈ posCone J) : OpDominated J A A :=
  fun _ _ hfg ↦ hfg.map_of_posCone (P := A.toLinearMap) h

/-- **Time slices.** -/
theorem slices {K : Type*} [Fintype K] {U : ℝ → 𝓗 →L[ℂ] 𝓗}
    (hU : ∀ s t, 0 ≤ s → 0 ≤ t → U (s + t) = U s * U t)
    (hpos : ∀ s, 0 ≤ s → OpDominated J (U s) (U s))
    {P : K → K → 𝓗 →L[ℂ] 𝓗} {P₀ : 𝓗 →L[ℂ] 𝓗} (hP : ∀ a b, ∑ c, P a c * P c b = P a b)
    (hP₀ : P₀ * P₀ = P₀) (hPU : ∀ a b s, 0 ≤ s → P a b * U s = U s * P a b)
    (hP₀U : ∀ s, 0 ≤ s → P₀ * U s = U s * P₀) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (h : ∀ a b, OpDominated J (U s * P a b) ((ε : ℂ) • (U s * P₀))) (m : ℕ) {t : ℝ}
    (ht : (m + 1) * s ≤ t) (a b : K) :
    OpDominated J (U t * P a b)
      ((((Fintype.card K : ℝ) ^ m * ε ^ (m + 1) : ℝ) : ℂ) • (U t * P₀)) := by
  -- the time `(m + 1) s`
  have key : ∀ (m : ℕ) a b, OpDominated J (U ((m + 1) * s) * P a b)
      ((((Fintype.card K : ℝ) ^ m * ε ^ (m + 1) : ℝ) : ℂ) • (U ((m + 1) * s) * P₀)) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      intro a b
      have h0 : 0 ≤ ((m : ℝ) + 1) * s := by positivity
      have e1 : (((m + 1 : ℕ) : ℝ) + 1) * s = s + (m + 1) * s := by push_cast; ring
      have e2 : U (s + (m + 1) * s) * P a b =
          ∑ c, (U s * P a c) * (U ((m + 1) * s) * P c b) := by
        rw [hU _ _ hs h0]
        conv_lhs => rw [← hP a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [mul_assoc, mul_assoc, ← mul_assoc (P a c), hPU _ _ _ h0, mul_assoc]
      have e3 : ((((Fintype.card K : ℝ) ^ (m + 1) * ε ^ (m + 1 + 1) : ℝ) : ℂ)) •
          (U (s + (m + 1) * s) * P₀) =
          ∑ _c : K, ((ε : ℂ) • (U s * P₀)) *
            ((((Fintype.card K : ℝ) ^ m * ε ^ (m + 1) : ℝ) : ℂ) • (U ((m + 1) * s) * P₀)) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm,
          smul_smul]
        congr 1
        · push_cast
          ring
        · rw [hU _ _ hs h0, mul_assoc, mul_assoc, ← mul_assoc P₀, hP₀U _ h0, mul_assoc, hP₀]
      rw [e1, e2, e3]
      exact sum _ fun c _ ↦ (h a c).mul (ih c b)
  have h0 : 0 ≤ ((m : ℝ) + 1) * s := by positivity
  have h1 : U t = U (t - (m + 1) * s) * U ((m + 1) * s) := by
    rw [← hU _ _ (sub_nonneg.2 ht) h0, sub_add_cancel]
  have h2 := (hpos _ (sub_nonneg.2 ht)).mul (key m a b)
  rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← h1] at h2
  exact h2

end OpDominated

end Operators

section Trace

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β z : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {J : ℓ²(Z, ℂ) ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

/-- **Domination of traces**: if `e^{-β H} Γ` is dominated by `r e^{-β H} Γ'`, then
`|Tr (e^{-β H} Γ)| ≤ r Re Tr (e^{-β H} Γ')`. The energies are shifted by a constant `c` to be
positive. -/
theorem IsThermalFamily.norm_twistedPartition_le_of_opDominated
    (h : IsThermalFamily u T β ψ lam p z) {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} (hv : ⇑v = ψ)
    (hβ : 0 ≤ β) {c : ℝ} (hlam : ∀ k, 0 ≤ lam k + c) {Γ Γ' : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {r : ℝ}
    (hd : OpDominated J (expOp v hlam hβ * Γ) ((r : ℂ) • (expOp v hlam hβ * Γ'))) :
    ‖twistedPartition β ψ lam Γ‖ ≤ r * (twistedPartition β ψ lam Γ').re := by
  have h0 := h.add_smul_one c
  -- a phase
  obtain ⟨θ, hθ, hθΓ⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧
      θ * twistedPartition β ψ lam Γ = ‖twistedPartition β ψ lam Γ‖ := by
    by_cases h1 : twistedPartition β ψ lam Γ = 0
    · exact ⟨1, norm_one, by simp [h1]⟩
    · refine ⟨star (twistedPartition β ψ lam Γ) / ‖twistedPartition β ψ lam Γ‖, ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h1)]
      · have h2 : star (twistedPartition β ψ lam Γ) * twistedPartition β ψ lam Γ =
            (‖twistedPartition β ψ lam Γ‖ : ℂ) ^ 2 := Complex.conj_mul' _
        have h3 : (‖twistedPartition β ψ lam Γ‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)
        rw [div_mul_eq_mul_div, h2, sq, mul_div_cancel_right₀ _ h3]
  set Δ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) := (r : ℂ) • Γ' - θ • Γ with hΔ
  have hsum : ∀ Q : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ), Summable fun k ↦
      (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Q (ψ k)⟫_ℂ := fun Q ↦ by
    refine Summable.of_norm_bounded (h.summable_exp.mul_right ‖Q‖) fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_pos _).le
    rw [h.orthonormal.1, one_mul]
    exact (Q.le_opNorm _).trans_eq (by rw [h.orthonormal.1, mul_one])
  have hlin : twistedPartition β ψ lam Δ =
      r * twistedPartition β ψ lam Γ' - ‖twistedPartition β ψ lam Γ‖ := by
    rw [← hθΓ, twistedPartition, twistedPartition, twistedPartition, ← tsum_mul_left,
      ← tsum_mul_left, ← ((hsum Γ').mul_left _).tsum_sub ((hsum Γ).mul_left _)]
    refine tsum_congr fun k ↦ ?_
    change _ * ⟪ψ k, (r : ℂ) • Γ' (ψ k) - θ • Γ (ψ k)⟫_ℂ = _
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    ring
  have key := re_tsum_inner_nonneg_of_indicator (ρ := ρ)
    (w := fun k ↦ Real.exp (-(β * (lam k + c)))) (ψ := fun k ↦ J (ψ k))
    (χ := fun k ↦ J (ContinuousLinearMap.adjoint Δ (ψ k)))
    (C := ‖ContinuousLinearMap.adjoint Δ‖) (h0.summable_exp.congr fun k ↦ by simp)
    (fun k ↦ by rw [J.norm_map, h.orthonormal.1]) (fun k ↦ by
      rw [J.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h.orthonormal.1, mul_one]))
    fun {S} hS ↦ by
      set e := J.symm (indicatorL2 ρ hS) with he
      have hJe : J e = indicatorL2 ρ hS := J.apply_symm_apply _
      have h1 : ∀ k, ⟪indicatorL2 ρ hS, J (ψ k)⟫_ℂ *
          ⟪J (ContinuousLinearMap.adjoint Δ (ψ k)), indicatorL2 ρ hS⟫_ℂ =
            ⟪e, ψ k⟫_ℂ * ⟪ψ k, Δ e⟫_ℂ := fun k ↦ by
        rw [← hJe, J.inner_map_map, J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
      simp only [h1]
      have h2 := hasSum_inner_expOp v hlam hβ e (Δ e)
      rw [hv] at h2
      have h3 := (hd e e (.of_mem_posCone (symm_indicatorL2_mem_posCone hS))).norm_le S hS
      rw [h2.tsum_eq, ← J.inner_map_map, hJe]
      have h4 : expOp v hlam hβ (Δ e) =
          ((r : ℂ) • (expOp v hlam hβ * Γ')) e - θ • (expOp v hlam hβ * Γ) e := by
        change expOp v hlam hβ ((r : ℂ) • Γ' e - θ • Γ e) =
          (r : ℂ) • expOp v hlam hβ (Γ' e) - θ • expOp v hlam hβ (Γ e)
        rw [map_sub, map_smul, map_smul]
      rw [h4, map_sub, map_smul, inner_sub_right, inner_smul_right, Complex.sub_re, sub_nonneg]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hθ, one_mul]
      exact h3
  have h1 : ∀ k, (Real.exp (-(β * (lam k + c))) : ℂ) *
      ⟪J (ContinuousLinearMap.adjoint Δ (ψ k)), J (ψ k)⟫_ℂ =
      (Real.exp (-(β * c)) : ℂ) * ((Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Δ (ψ k)⟫_ℂ) := fun k ↦ by
    rw [J.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
      show -(β * (lam k + c)) = -(β * c) + -(β * lam k) by ring, Real.exp_add]
    push_cast
    ring
  rw [tsum_congr h1, tsum_mul_left, Complex.re_ofReal_mul] at key
  have h5 := nonneg_of_mul_nonneg_right key (Real.exp_pos _)
  change 0 ≤ (twistedPartition β ψ lam Δ).re at h5
  rw [hlin, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h5
  linarith

end Trace

end LGT

end
