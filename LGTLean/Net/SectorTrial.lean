/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalEntropy

/-!
# The mutual information of a Gibbs state on a subspace with sectors

Let `ρ = ∑_κ p_κ |ψ_κ⟩⟨ψ_κ|` be the Gibbs state of `H = u_X + u_Y + S_X ⊗ 1 + 1 ⊗ S_Y + C` on a
subspace of `ℓ²(Y × X)`, for example that of the gauge-invariant functions
(`LGTLean/Net/ThermalEntropy.lean`). The product of the marginals is in general not a state on the
subspace. Let the eigenvectors of the marginals be grouped into sectors `k`: those of `ρ_X` are
`u_{k,α,s}` and those of `ρ_Y` are `v_{k,α,t}`, `α = 1, …, d_k`, with the eigenvalues
`a_{k,s} / d_k` and `b_{k,t} / d_k` that do not depend on `α`, and let the weight
`P_k = ∑_s a_{k,s} = ∑_t b_{k,t}` be the same on both sides. Let the vectors

`φ_{k,s,t} = d_k^{-1/2} ∑_α v_{k,α,t} ⊗ u_{k,α,s}` (`LGT.pairVector`)

belong to the subspace. Then

`S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2 β ‖C‖ + ∑_k (η(P_k) + 2 P_k log d_k)`, `η t = -t log t`

(`LGT.IsThermalFamily.marginalEntropy_add_le_of_pairs`). The case of one sector with `d = 1` is the
bound on all states.

*Proof.* The variational principle with the trial state with the eigenvectors `φ_{k,s,t}` and the
eigenvalues `a_{k,s} b_{k,t} / P_k`. It has the marginals `ρ_X` and `ρ_Y`, and its entropy is
`S(ρ_X) + S(ρ_Y)` minus the last sum.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-! ### Sums over pairs of eigenvectors -/

section Sums

variable {K : Type*} {d : K → ℕ} {ι ι' : K → Type*} {P : K → ℝ}

/-- **Averages over the second index**: a sum over the pairs with the weights `b_{k,t} / P_k`. -/
theorem hasSum_pairs {b : ∀ k, ι' k → ℝ} (hb0 : ∀ k t, 0 ≤ b k t) (hb : ∀ k, HasSum (b k) (P k))
    {c : (Σ k, Fin (d k) × ι k) → ℂ} (hP : ∀ j : Σ k, Fin (d k) × ι k, P j.1 ≠ 0) {t : ℂ}
    (hc : HasSum c t) :
    HasSum (fun q : Σ k, ι k × ι' k ↦
      ((b q.1 q.2.2 / P q.1 : ℝ) : ℂ) * ∑ α, c ⟨q.1, α, q.2.1⟩) t := by
  have hb1 : ∀ j : Σ k, Fin (d k) × ι k, HasSum (fun i ↦ b j.1 i / P j.1) 1 := fun j ↦ by
    have h1 := (hb j.1).div_const (P j.1)
    rwa [div_self (hP j)] at h1
  have hP0 : ∀ k, 0 ≤ P k := fun k ↦ (hb k).nonneg (hb0 k)
  set G : (Σ j : (Σ k, Fin (d k) × ι k), ι' j.1) → ℂ :=
    fun q ↦ ((b q.1.1 q.2 / P q.1.1 : ℝ) : ℂ) * c q.1 with hG
  have h1 : ∀ j, HasSum (fun i ↦ G ⟨j, i⟩) (c j) := fun j ↦ by
    have h2 := (Complex.hasSum_ofReal.2 (hb1 j)).mul_right (c j)
    rwa [Complex.ofReal_one, one_mul] at h2
  have h2 : ∀ j, HasSum (fun i ↦ ‖G ⟨j, i⟩‖) ‖c j‖ := fun j ↦ by
    have h3 := (hb1 j).mul_right ‖c j‖
    rw [one_mul] at h3
    refine h3.congr_fun fun i ↦ ?_
    rw [hG]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hb0 _ _) (hP0 _))]
  have h3 : Summable G := by
    refine Summable.of_norm ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun j ↦ (h2 j).summable, ?_⟩)
    exact hc.summable.norm.congr fun j ↦ (h2 j).tsum_eq.symm
  have h4 : HasSum G t := by
    have h5 := h3.hasSum
    rwa [(h5.sigma h1).unique hc] at h5
  let E : (Σ q : (Σ k, ι k × ι' k), Fin (d q.1)) ≃ Σ j : (Σ k, Fin (d k) × ι k), ι' j.1 :=
    ⟨fun q ↦ ⟨⟨q.1.1, q.2, q.1.2.1⟩, q.1.2.2⟩, fun q ↦ ⟨⟨q.1.1, q.1.2.2, q.2⟩, q.1.2.1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h5 := (E.hasSum_iff.2 h4).sigma fun q ↦ hasSum_fintype _
  refine h5.congr_fun fun q ↦ ?_
  rw [Finset.mul_sum]
  rfl

theorem tsum_pairs_sector {I I' : Type*} {D : ℕ} {b : I' → ℝ} {Q : ℝ} (hb0 : ∀ t, 0 ≤ b t)
    (hb : HasSum b Q) (c : Fin D × I → ℝ≥0∞) (hQ : Fin D × I → Q ≠ 0) :
    ∑' q : I × I', ENNReal.ofReal (b q.2 / Q) * ∑ α, c (α, q.1) = ∑' j, c j := by
  have hQ0 : 0 ≤ Q := hb.nonneg hb0
  rw [tsum_prod', tsum_prod', tsum_comm (f := fun (α : Fin D) (s : I) ↦ c (α, s))]
  refine tsum_congr fun s ↦ ?_
  have h2 : ∑' t : I', ENNReal.ofReal (b t / Q) * ∑ α, c (α, s) =
      (∑' t, ENNReal.ofReal (b t / Q)) * ∑ α, c (α, s) := ENNReal.tsum_mul_right
  refine h2.trans ?_
  rw [tsum_fintype (fun α : Fin D ↦ c (α, s))]
  by_cases h : Nonempty (Fin D)
  · obtain ⟨α⟩ := h
    have h1 := hb.div_const Q
    rw [div_self (hQ (α, s))] at h1
    rw [tsum_ofReal_eq_one (fun i ↦ div_nonneg (hb0 i) hQ0) h1, one_mul]
  · rw [not_nonempty_iff] at h
    simp

/-- The same for sums in `[0, ∞]`. -/
theorem tsum_pairs {b : ∀ k, ι' k → ℝ} (hb0 : ∀ k t, 0 ≤ b k t) (hb : ∀ k, HasSum (b k) (P k))
    {c : (Σ k, Fin (d k) × ι k) → ℝ≥0∞} (hP : ∀ j : Σ k, Fin (d k) × ι k, P j.1 ≠ 0) :
    ∑' q : Σ k, ι k × ι' k, ENNReal.ofReal (b q.1 q.2.2 / P q.1) * ∑ α, c ⟨q.1, α, q.2.1⟩ =
      ∑' j, c j := by
  rw [tsum_sigma', tsum_sigma']
  exact tsum_congr fun k ↦
    tsum_pairs_sector (hb0 k) (hb k) (fun j ↦ c ⟨k, j⟩) fun j ↦ hP ⟨k, j⟩

/-- The entropy of a family of weights with the sum `P`, by the normalized weights. -/
theorem tsum_negMulLog_of_div {I : Type*} {c : I → ℝ} {P : ℝ} (h0 : 0 < P) (hP1 : P ≤ 1)
    (hc0 : ∀ i, 0 ≤ c i / P) (hc1 : ∀ i, c i / P ≤ 1)
    (hc : ∑' i, ENNReal.ofReal (c i / P) = 1) :
    ∑' i, ENNReal.ofReal (Real.negMulLog (c i)) = ENNReal.ofReal (Real.negMulLog P) +
      ENNReal.ofReal P * ∑' i, ENNReal.ofReal (Real.negMulLog (c i / P)) := by
  have hη := Real.negMulLog_nonneg h0.le hP1
  have h2 : ∀ i, ENNReal.ofReal (Real.negMulLog (c i)) =
      ENNReal.ofReal (c i / P) * ENNReal.ofReal (Real.negMulLog P) +
        ENNReal.ofReal P * ENNReal.ofReal (Real.negMulLog (c i / P)) := fun i ↦ by
    rw [← ENNReal.ofReal_mul (hc0 i), ← ENNReal.ofReal_mul h0.le,
      ← ENNReal.ofReal_add (mul_nonneg (hc0 i) hη)
        (mul_nonneg h0.le (Real.negMulLog_nonneg (hc0 i) (hc1 i))), ← Real.negMulLog_mul,
      mul_div_cancel₀ _ h0.ne']
  simp only [h2]
  rw [tsum_add, ENNReal.tsum_mul_right, hc, one_mul, ENNReal.tsum_mul_left]

/-- **The entropy of the products of weights in one sector**: for `∑_s a_s = ∑_t b_t = P`,
`∑_{s,t} η(a_s b_t / P) + η(P) = ∑_s η(a_s) + ∑_t η(b_t)`. -/
theorem tsum_negMulLog_pair {I I' : Type*} {a : I → ℝ} {b : I' → ℝ} {P : ℝ} (ha0 : ∀ s, 0 ≤ a s)
    (hb0 : ∀ t, 0 ≤ b t) (ha : HasSum a P) (hb : HasSum b P) (hP1 : P ≤ 1) :
    ∑' q : I × I', ENNReal.ofReal (Real.negMulLog (a q.1 * b q.2 / P)) +
      ENNReal.ofReal (Real.negMulLog P) =
        ∑' s, ENNReal.ofReal (Real.negMulLog (a s)) +
          ∑' t, ENNReal.ofReal (Real.negMulLog (b t)) := by
  have hP0 : 0 ≤ P := ha.nonneg ha0
  rcases hP0.eq_or_lt with h0 | h0
  · subst h0
    have h1 : a = 0 := (hasSum_zero_iff_of_nonneg ha0).1 ha
    have h2 : b = 0 := (hasSum_zero_iff_of_nonneg hb0).1 hb
    simp [h1, h2]
  have ha1 : HasSum (fun i ↦ a i / P) 1 := by
    have h2 := ha.div_const P
    rwa [div_self h0.ne'] at h2
  have hb1 : HasSum (fun i ↦ b i / P) 1 := by
    have h2 := hb.div_const P
    rwa [div_self h0.ne'] at h2
  have ha2 : ∀ s, 0 ≤ a s / P := fun s ↦ div_nonneg (ha0 s) h0.le
  have hb2 : ∀ t, 0 ≤ b t / P := fun t ↦ div_nonneg (hb0 t) h0.le
  have ha3 : ∀ s, a s / P ≤ 1 := fun s ↦ by
    simpa using sum_le_hasSum {s} (fun j _ ↦ ha2 j) ha1
  have hb3 : ∀ t, b t / P ≤ 1 := fun t ↦ by
    simpa using sum_le_hasSum {t} (fun j _ ↦ hb2 j) hb1
  have h2 := tsum_negMulLog_mul ha2 hb2 ha1 hb1
  have h3 : ∑' q : I × I', ENNReal.ofReal (Real.negMulLog (a q.1 * b q.2 / P)) =
      ENNReal.ofReal (Real.negMulLog P) + ENNReal.ofReal P *
        ∑' q : I × I', ENNReal.ofReal (Real.negMulLog (a q.1 / P * (b q.2 / P))) := by
    have h4 : ∀ q : I × I', a q.1 * b q.2 / P / P = a q.1 / P * (b q.2 / P) := fun q ↦ by
      field_simp
    have h5 : ∑' q : I × I', ENNReal.ofReal (a q.1 * b q.2 / P / P) = 1 := by
      have h6 := ha1.mul hb1 (ha1.summable.mul_of_nonneg hb1.summable ha2 hb2)
      rw [one_mul] at h6
      simp only [h4]
      exact tsum_ofReal_eq_one (fun q ↦ mul_nonneg (ha2 q.1) (hb2 q.2)) h6
    have h6 := tsum_negMulLog_of_div h0 hP1 (c := fun q : I × I' ↦ a q.1 * b q.2 / P)
      (fun q ↦ by rw [h4]; exact mul_nonneg (ha2 q.1) (hb2 q.2))
      (fun q ↦ by rw [h4]; exact (mul_le_of_le_one_left (hb2 q.2) (ha3 q.1)).trans (hb3 q.2)) h5
    simpa only [h4] using h6
  rw [h3, h2, tsum_negMulLog_of_div h0 hP1 ha2 ha3 (tsum_ofReal_eq_one ha2 ha1),
    tsum_negMulLog_of_div h0 hP1 hb2 hb3 (tsum_ofReal_eq_one hb2 hb1), mul_add]
  ring

end Sums

/-! ### The vectors of the trial state -/

section Pair

variable {X Y Z : Type*} (e : Z ≃ Y × X) {d : ℕ}

/-- **The vector** `d^{-1/2} ∑_α v_α ⊗ u_α`. -/
def pairVector (v : Fin d → ℓ²(Y, ℂ)) (u : Fin d → ℓ²(X, ℂ)) : ℓ²(Z, ℂ) :=
  ((√(d : ℝ) : ℝ) : ℂ)⁻¹ • ∑ α, tensorL2 e (v α) (u α)

theorem pairVector_swap (v : Fin d → ℓ²(Y, ℂ)) (u : Fin d → ℓ²(X, ℂ)) :
    pairVector e v u = pairVector (e.trans (Equiv.prodComm Y X)) u v := by
  simp only [pairVector, tensorL2_swap e]

theorem inv_sqrt_mul_inv_sqrt (d : ℕ) :
    ((√(d : ℝ) : ℝ) : ℂ)⁻¹ * ((√(d : ℝ) : ℝ) : ℂ)⁻¹ = ((1 / d : ℝ) : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div,
    Complex.ofReal_inv]

/-- The expectation value of an operator on one part in products, between two vectors. -/
theorem inner_tensorL2_ampliation' (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (v v' : ℓ²(Y, ℂ))
    (u u' : ℓ²(X, ℂ)) : ⟪tensorL2 e v u, ampliation e O (tensorL2 e v' u')⟫_ℂ =
      ⟪v, v'⟫_ℂ * ⟪u, O u'⟫_ℂ := by
  refine (hasSum_inner_sliceL2 e _ _).unique ?_
  refine ((lp.hasSum_inner (𝕜 := ℂ) v v').mul_right ⟪u, O u'⟫_ℂ).congr_fun fun y ↦ ?_
  rw [sliceL2_ampliation, sliceL2_tensorL2, sliceL2_tensorL2, map_smul, inner_smul_left,
    inner_smul_right, RCLike.inner_apply]
  ring

/-- **An operator on one part in the vector of a pair**: the mean over `α`. -/
theorem inner_pairVector_ampliation {v : Fin d → ℓ²(Y, ℂ)} (hv : Orthonormal ℂ v)
    (u : Fin d → ℓ²(X, ℂ)) (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ⟪pairVector e v u, ampliation e O (pairVector e v u)⟫_ℂ =
      ((1 / d : ℝ) : ℂ) * ∑ α, ⟪u α, O (u α)⟫_ℂ := by
  classical
  rw [pairVector, map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, inv_sqrt_mul_inv_sqrt, map_sum, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single α]
  · rw [inner_tensorL2_ampliation', orthonormal_iff_ite.1 hv, ite_eq_left rfl, one_mul]
  · intro β _ h
    rw [inner_tensorL2_ampliation', orthonormal_iff_ite.1 hv, ite_eq_right h.symm, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ α)).elim

/-- The inner product of two vectors of pairs. -/
theorem inner_pairVector {d' : ℕ} (v : Fin d → ℓ²(Y, ℂ)) (u : Fin d → ℓ²(X, ℂ))
    (v' : Fin d' → ℓ²(Y, ℂ)) (u' : Fin d' → ℓ²(X, ℂ)) :
    ⟪pairVector e v u, pairVector e v' u'⟫_ℂ = ((√(d : ℝ) : ℝ) : ℂ)⁻¹ * ((√(d' : ℝ) : ℝ) : ℂ)⁻¹ *
      ∑ α, ∑ β, ⟪v α, v' β⟫_ℂ * ⟪u α, u' β⟫_ℂ := by
  rw [pairVector, pairVector, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun β _ ↦ inner_tensorL2 e _ _ _ _

/-- **A function of one part in the vector of a pair.** -/
theorem potentialEnergy_pairVector {v : Fin d → ℓ²(Y, ℂ)} (hv : Orthonormal ℂ v)
    (u : Fin d → ℓ²(X, ℂ)) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    potentialEnergy (fun z ↦ w (e z).2) (pairVector e v u) =
      ENNReal.ofReal (1 / d) * ∑ α, potentialEnergy w (u α) := by
  have h1 : ∀ x, ∑' y, ENNReal.ofReal (‖pairVector e v u (e.symm (y, x))‖ ^ 2) =
      ENNReal.ofReal (1 / d) * ∑ α, ENNReal.ofReal (‖u α x‖ ^ 2) := fun x ↦ by
    set f : ℓ²(Y, ℂ) := ((√(d : ℝ) : ℝ) : ℂ)⁻¹ • ∑ α, u α x • v α with hf
    have h2 : ∀ y, pairVector e v u (e.symm (y, x)) = f y := fun y ↦ by
      rw [pairVector, hf, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, lp.coeFn_sum,
        lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [tensorL2_apply, e.apply_symm_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have h3 : ‖f‖ ^ 2 = 1 / d * ∑ α, ‖u α x‖ ^ 2 := by
      have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
      rw [hf, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
        inv_sqrt_mul_inv_sqrt, hv.inner_sum] at h4
      rw [← hf] at h4
      refine Complex.ofReal_injective ?_
      push_cast
      refine h4.symm.trans ?_
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun α _ ↦ Complex.conj_mul' _
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (LGT.FluxTail.summable_norm_sq f),
      (LGT.FluxTail.hasSum_norm_sq f).tsum_eq, h3, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  rw [potentialEnergy, ← e.symm.tsum_eq, tsum_prod', tsum_comm]
  simp only [e.apply_symm_apply, ENNReal.ofReal_mul (hw _), ENNReal.tsum_mul_left, h1,
    potentialEnergy]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]

end Pair

/-! ### The bound -/

section Bound

variable {X Y Z η : Type*} (e : Z ≃ Y × X) {uX : X → ℝ} {uY : Y → ℝ}
  {SX : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {SY : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)} {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ} {z : ℝ} {K : Type*} {d : K → ℕ} {ι ι' : K → Type*}
  {a : ∀ k, ι k → ℝ} {b : ∀ k, ι' k → ℝ} {P : K → ℝ}
  {u : (Σ k, Fin (d k) × ι k) → ℓ²(X, ℂ)} {v : (Σ k, Fin (d k) × ι' k) → ℓ²(Y, ℂ)}

/-- The entropy of the eigenvalues `a_{k,s} / d_k` with the multiplicity `d_k`. -/
theorem tsum_negMulLog_div_card (hd : ∀ k, 0 < d k) (ha0 : ∀ k s, 0 ≤ a k s)
    (ha : ∀ k, HasSum (a k) (P k)) (hP1 : ∀ k, P k ≤ 1) :
    ∑' j : Σ k, Fin (d k) × ι k, ENNReal.ofReal (Real.negMulLog (a j.1 j.2.2 / d j.1)) =
      ∑' k, (∑' s, ENNReal.ofReal (Real.negMulLog (a k s)) +
        ENNReal.ofReal (P k * Real.log (d k))) := by
  rw [tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  have hd1 : (1 : ℝ) ≤ d k := by exact_mod_cast hd k
  have ha1 : ∀ s, a k s ≤ 1 := fun s ↦ le_trans (by
    simpa using sum_le_hasSum {s} (fun i _ ↦ ha0 k i) (ha k)) (hP1 k)
  have h2 := (ha k).mul_right (Real.log (d k))
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (ha0 k j) (Real.log_nonneg hd1)) h2.summable, ← tsum_add,
    tsum_prod', tsum_comm]
  refine tsum_congr fun s ↦ ?_
  have h3 : (d k : ℝ) * Real.negMulLog (a k s / d k) =
      Real.negMulLog (a k s) + a k s * Real.log (d k) := by
    rcases (ha0 k s).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.negMulLog, Real.negMulLog, Real.log_div h0.ne' (by positivity)]
      field_simp
      ring
  change ∑' _ : Fin (d k), ENNReal.ofReal (Real.negMulLog (a k s / d k)) = _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h3,
    ENNReal.ofReal_add (Real.negMulLog_nonneg (ha0 k s) (ha1 s))
      (mul_nonneg (ha0 k s) (Real.log_nonneg hd1))]

/-- **The mutual information of a Gibbs state on a subspace with sectors.** -/
theorem IsThermalFamily.marginalEntropy_add_le_of_pairs
    (h : IsThermalFamily (fun z ↦ uX (e z).2 + uY (e z).1)
      (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C) β ψ lam p z)
    (hX : ∀ x, 0 ≤ uX x) (hY : ∀ y, 0 ≤ uY y)
    (hT : IsSelfAdjoint (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C))
    (hβ : 0 < β) (hd : ∀ k, 0 < d k)
    (hu : IsEigenfamily (marginalFamily e ψ p) u fun j ↦ a j.1 j.2.2 / d j.1)
    (hv : IsEigenfamily (marginalFamily (e.trans (Equiv.prodComm Y X)) ψ p) v
      fun j ↦ b j.1 j.2.2 / d j.1)
    (ha : ∀ k, HasSum (a k) (P k)) (hb : ∀ k, HasSum (b k) (P k))
    (hφ : ∀ k s t, HasSum (fun κ ↦ ‖⟪ψ κ, pairVector e (fun α ↦ v ⟨k, α, t⟩)
      fun α ↦ u ⟨k, α, s⟩⟫_ℂ‖ ^ 2) 1) :
    marginalEntropy e ψ p + marginalEntropy (e.trans (Equiv.prodComm Y X)) ψ p ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) + ENNReal.ofReal (2 * β * ‖C‖) +
        ∑' k, (ENNReal.ofReal (Real.negMulLog (P k)) +
          2 * ENNReal.ofReal (P k * Real.log (d k))) := by
  classical
  set e' := e.trans (Equiv.prodComm Y X) with he'
  have hp0 := fun k ↦ (h.weight_pos k).le
  have hψ1 := h.orthonormal.1
  have hX1 := hasSum_norm_sq_marginalFamily e hp0 hψ1 h.hasSum
  have hY1 := hasSum_norm_sq_marginalFamily e' hp0 hψ1 h.hasSum
  have hdR : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hd k
  have ha0 : ∀ k s, 0 < a k s := fun k s ↦ by
    have h1 := hu.pos ⟨k, ⟨0, hd k⟩, s⟩
    exact (div_pos_iff_of_pos_right (hdR k)).1 h1
  have hb0 : ∀ k t, 0 < b k t := fun k t ↦ by
    have h1 := hv.pos ⟨k, ⟨0, hd k⟩, t⟩
    exact (div_pos_iff_of_pos_right (hdR k)).1 h1
  have ha0' := fun k s ↦ (ha0 k s).le
  have hb0' := fun k t ↦ (hb0 k t).le
  have hP0 : ∀ k, 0 ≤ P k := fun k ↦ (ha k).nonneg (ha0' k)
  have hPa : ∀ k (_ : ι k), P k ≠ 0 := fun k s h0 ↦ by
    have h1 := (hasSum_zero_iff_of_nonneg (ha0' k)).1 (h0 ▸ ha k)
    exact (ha0 k s).ne' (congrFun h1 s)
  have hPb : ∀ k (_ : ι' k), P k ≠ 0 := fun k s h0 ↦ by
    have h1 := (hasSum_zero_iff_of_nonneg (hb0' k)).1 (h0 ▸ hb k)
    exact (hb0 k s).ne' (congrFun h1 s)
  -- the weights of the sectors
  have hPs : HasSum P 1 := by
    have h1 := hu.hasSum_eigenvalues hX1
    refine h1.sigma fun k ↦ ?_
    have h2 : HasSum (fun q : Fin (d k) × ι k ↦ a k q.2 / d k) (∑ _α : Fin (d k), P k / d k) := by
      have h3 : Summable fun q : Fin (d k) × ι k ↦ a k q.2 / d k :=
        by
          have hs := h1.summable.comp_injective (sigma_mk_injective (i := k))
          exact hs
      have h4 := h3.hasSum.prod_fiberwise fun α ↦ (ha k).div_const (d k : ℝ)
      rw [← (h4.unique (hasSum_fintype _))]
      exact h3.hasSum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (hdR k).ne'] at h2
    exact h2
  have hP1 : ∀ k, P k ≤ 1 := fun k ↦ by
    simpa using sum_le_hasSum {k} (fun i _ ↦ hP0 i) hPs
  -- the trial state
  set φ : (Σ k, ι k × ι' k) → ℓ²(Z, ℂ) := fun q ↦
    pairVector e (fun α ↦ v ⟨q.1, α, q.2.2⟩) fun α ↦ u ⟨q.1, α, q.2.1⟩ with hφdef
  set q : (Σ k, ι k × ι' k) → ℝ := fun j ↦ a j.1 j.2.1 * b j.1 j.2.2 / P j.1 with hqdef
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg (mul_nonneg (ha0' _ _) (hb0' _ _)) (hP0 _)
  have huo := orthonormal_iff_ite.1 hu.orthonormal
  have hvo := orthonormal_iff_ite.1 hv.orthonormal
  have huα : ∀ k s, Orthonormal ℂ fun α ↦ u ⟨k, α, s⟩ := fun k s ↦
    hu.orthonormal.comp _ fun α β h1 ↦ by simpa using h1
  have hvα : ∀ k t, Orthonormal ℂ fun α ↦ v ⟨k, α, t⟩ := fun k s ↦
    hv.orthonormal.comp _ fun α β h1 ↦ by simpa using h1
  have hφo : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, s, t⟩ ⟨k', s', t'⟩
    rw [hφdef]
    simp only
    rw [inner_pairVector]
    simp only [huo, hvo]
    by_cases hk : k = k'
    · subst hk
      by_cases hst : (s, t) = (s', t')
      · obtain ⟨rfl, rfl⟩ : s = s' ∧ t = t' := by simpa using hst
        rw [ite_eq_left rfl, inv_sqrt_mul_inv_sqrt]
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, and_true, true_and, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : (d k : ℂ) ≠ 0 := by exact_mod_cast (hd k).ne'
        push_cast
        field_simp
      · rw [ite_eq_right fun h1 ↦ hst (by simpa using h1)]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_)
        by_cases hs : s = s'
        · have ht : t ≠ t' := fun h1 ↦ hst (by rw [hs, h1])
          rw [ite_eq_right fun h1 ↦ ht (by simpa using (by simpa using h1 : α = β ∧ t = t').2),
            zero_mul]
        · rw [ite_eq_right (c := (⟨k, α, s⟩ : Σ k, Fin (d k) × ι k) = ⟨k, β, s'⟩)
            fun h1 ↦ hs (by simpa using (by simpa using h1 : α = β ∧ s = s').2), mul_zero]
    · rw [ite_eq_right fun h1 ↦ hk (congrArg Sigma.fst h1)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_)
      rw [ite_eq_right fun h1 ↦ hk (congrArg Sigma.fst h1), zero_mul]
  -- sums over the trial state
  let sw : (Σ k, ι k × ι' k) ≃ Σ k, ι' k × ι k := Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _
  have hmeanX : ∀ {f : (Σ k, Fin (d k) × ι k) → ℂ} {t : ℂ},
      HasSum (fun j ↦ ((a j.1 j.2.2 / d j.1 : ℝ) : ℂ) * f j) t →
      HasSum (fun j : Σ k, ι k × ι' k ↦ (q j : ℂ) *
        (((1 / d j.1 : ℝ) : ℂ) * ∑ α, f ⟨j.1, α, j.2.1⟩)) t := fun {f t} hf ↦ by
    refine (hasSum_pairs hb0' hb (fun j ↦ hPa j.1 j.2.2) hf).congr_fun fun j ↦ ?_
    simp only [hqdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    push_cast
    ring
  have hmeanY : ∀ {f : (Σ k, Fin (d k) × ι' k) → ℂ} {t : ℂ},
      HasSum (fun j ↦ ((b j.1 j.2.2 / d j.1 : ℝ) : ℂ) * f j) t →
      HasSum (fun j : Σ k, ι k × ι' k ↦ (q j : ℂ) *
        (((1 / d j.1 : ℝ) : ℂ) * ∑ α, f ⟨j.1, α, j.2.2⟩)) t := fun {f t} hf ↦ by
    refine (sw.hasSum_iff.2 (hasSum_pairs ha0' ha (fun j ↦ hPb j.1 j.2.2) hf)).congr_fun
      fun j ↦ ?_
    simp only [hqdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change _ = ((a j.1 j.2.1 / P j.1 : ℝ) : ℂ) * (((b j.1 j.2.2 / d j.1 : ℝ) : ℂ) *
      f ⟨j.1, α, j.2.2⟩)
    push_cast
    ring
  have hq1 : HasSum q 1 := by
    have h1 := Complex.hasSum_ofReal.2 (hu.hasSum_eigenvalues hX1)
    have h2 := hmeanX (f := fun _ ↦ 1) (h1.congr_fun fun j ↦ mul_one _)
    refine Complex.hasSum_ofReal.1 (h2.congr_fun fun j ↦ ?_)
    have h3 : (d j.1 : ℂ) ≠ 0 := by exact_mod_cast (hd j.1).ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  -- the mean of the potential
  have hadd : ∀ χ : ℓ²(Z, ℂ), potentialEnergy (fun z ↦ uX (e z).2 + uY (e z).1) χ =
      potentialEnergy (fun z ↦ uX (e z).2) χ + potentialEnergy (fun z ↦ uY (e z).1) χ := fun χ ↦ by
    simp only [potentialEnergy]
    rw [← tsum_add]
    refine tsum_congr fun z ↦ ?_
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hX _) (sq_nonneg _))
      (mul_nonneg (hY _) (sq_nonneg _))]
  have hU : ∑' j, ENNReal.ofReal (q j) *
      potentialEnergy (fun z ↦ uX (e z).2 + uY (e z).1) (φ j) =
        ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun z ↦ uX (e z).2 + uY (e z).1) (ψ k) := by
    have h1 := (hu.tsum_potential hX1.summable hX).trans (tsum_potential_marginalFamily e hp0 hX)
    have h2 := (hv.tsum_potential hY1.summable hY).trans (tsum_potential_marginalFamily e' hp0 hY)
    simp only [hadd, mul_add, tsum_add]
    refine congrArg₂ _ (Eq.trans ?_ h1) (Eq.trans ?_ h2)
    · rw [← tsum_pairs hb0' hb fun j ↦ hPa j.1 j.2.2]
      refine tsum_congr fun j ↦ ?_
      rw [hφdef]
      simp only
      rw [potentialEnergy_pairVector e (hvα _ _) _ hX, ← mul_assoc, ← ENNReal.ofReal_mul (hq0 j),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (hb0' _ _) (hP0 _))]
      congr 2
      rw [hqdef]
      ring
    · rw [← tsum_pairs ha0' ha fun j ↦ hPb j.1 j.2.2, ← sw.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      rw [hφdef]
      simp only
      rw [pairVector_swap]
      change _ * potentialEnergy (fun z ↦ uY (e' z).2) (pairVector e' _ _) = _
      rw [potentialEnergy_pairVector e' (huα _ _) _ hY, ← mul_assoc,
        ← ENNReal.ofReal_mul (hq0 j), Finset.mul_sum]
      change _ = ENNReal.ofReal (a j.1 j.2.1 / P j.1) * ∑ α, ENNReal.ofReal (b j.1 j.2.2 / d j.1) *
        potentialEnergy uY (v ⟨j.1, α, j.2.2⟩)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (ha0' _ _) (hP0 _))]
      congr 2
      rw [hqdef]
      ring
  -- the means of the bounded operators
  have hTX := hmeanX (hu.hasSum_expectation hX1.summable SX)
  have hTX' := hasSum_inner_marginalFamily e hp0 hψ1 h.hasSum SX
  have hTY := hmeanY (hv.hasSum_expectation hY1.summable SY)
  have hTY' := hasSum_inner_marginalFamily e' hp0 hψ1 h.hasSum SY
  obtain ⟨c, hc, hc1⟩ := exists_hasSum_inner_le C hp0 h.hasSum hψ1
  obtain ⟨c', hc', hc1'⟩ := exists_hasSum_inner_le C hq0 hq1 hφo.1
  have ht := hasSum_re_inner_add hTX' hTY' hc
  have htX := hTX.congr_fun fun j ↦ show (q j : ℂ) * ⟪φ j, ampliation e SX (φ j)⟫_ℂ = _ by
    rw [hφdef]
    simp only
    rw [inner_pairVector_ampliation e (hvα _ _)]
  have htY := hTY.congr_fun fun j ↦ show (q j : ℂ) * ⟪φ j, ampliation e' SY (φ j)⟫_ℂ = _ by
    rw [hφdef]
    simp only
    rw [pairVector_swap, ← he', inner_pairVector_ampliation e' (huα _ _)]
  have ht' := hasSum_re_inner_add htX htY hc'
  have hmain := h.tsum_negMulLog_le (fun z ↦ add_nonneg (hX _) (hY _)) hT hβ hφo
    (fun j ↦ hφ j.1 j.2.1 j.2.2) hq0 hq1 hU.le ht ht'
  -- the entropies
  have hent : marginalEntropy e ψ p + marginalEntropy e' ψ p =
      ∑' j, ENNReal.ofReal (Real.negMulLog (q j)) +
        ∑' k, (ENNReal.ofReal (Real.negMulLog (P k)) +
          2 * ENNReal.ofReal (P k * Real.log (d k))) := by
    rw [marginalEntropy, marginalEntropy, hu.entanglementEntropy_eq hX1,
      hv.entanglementEntropy_eq hY1, tsum_negMulLog_div_card hd ha0' ha hP1,
      tsum_negMulLog_div_card hd hb0' hb hP1, tsum_sigma', ← tsum_add, ← tsum_add]
    refine tsum_congr fun k ↦ ?_
    have h1 := tsum_negMulLog_pair (ha0' k) (hb0' k) (ha k) (hb k) (hP1 k)
    calc _ = (∑' s, ENNReal.ofReal (Real.negMulLog (a k s)) +
          ∑' t, ENNReal.ofReal (Real.negMulLog (b k t))) +
            2 * ENNReal.ofReal (P k * Real.log (d k)) := by ring
      _ = _ := by rw [← h1, add_assoc]
  rw [hent]
  refine add_le_add (hmain.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))) le_rfl
  have h1 := abs_le.1 hc1
  have h2 := abs_le.1 hc1'
  simp only [Complex.add_re]
  nlinarith

end Bound

end LGT

end
