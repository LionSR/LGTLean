/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterCircuit
import LGTLean.Net.ThermalCompression
import LGTLean.Net.ThermalNetwork
import LGTLean.Reduction.BoxCompression

/-!
# Tensor networks for Gibbs states of sites with infinitely many states

Let `H = ∑_e u_e + ∑_k T_k` on `ℓ²(𝔼 → κ)`, with functions `u_e ≥ 0` of the state of the site `e`,
not bounded, and bounded local terms `T_k`. Let `ρ` be its Gibbs state on the vectors fixed by
commuting local projections `P_i`, for example the gauge-invariant ones.
`LGT.exists_network_thermal`: if `ρ` has the weight at most `t` outside a finite product set of
states, with at most `D₀` states of every site, then `ρ` is within `2 (2 t + β ‖∑_k T_k‖
t^{1/2})^{1/2} + ε` of a density matrix that is a tensor network with a bond dimension of the order
`D₀^{O(n l)}`, `n = O(1 + β)`, `l = O(log(n N/ε))`. The distance is in the trace norm, stated
through the expectation values of all bounded operators.

*Proof.* **Not the Gibbs state is truncated but the Hamiltonian.** Its matrix `Q H Q` between the
states that are kept is again a sum of energies of the sites and of bounded local terms, with
finitely many states of every site. So `ManyBody.exists_network_gibbs` applies to its Gibbs state,
and `LGT.IsThermalFamily.norm_expectation_sub_trace_le` bounds the distance of the two Gibbs states.
No property of the `T_k` other than locality, the norm and the symmetry is used; in particular it
does not matter by how much a `T_k` changes the `u_e`.

This file mentions no gauge theory.
-/

open Finset ManyBody Matrix SimpleGraph
open scoped InnerProductSpace lp ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### Matrices between finitely many basis states -/

section Compression

variable {A Z : Type*} [Fintype A] (j : A ↪ Z)

/-- The matrix of an operator that does not lead from the outside into the finite set of basis
states acts as the operator. -/
theorem compressMatrix_mulVec_of_conserve {X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hX : ∀ a, ∀ x, (∀ b, j b ≠ x) → X (ketL2 x) (j a) = 0) (f : ℓ²(Z, ℂ)) :
    compressMatrix j X *ᵥ (fun a ↦ f (j a)) = fun a ↦ X f (j a) := by
  classical
  funext a
  have h1 := ((hasSum_smul_ketL2 f).mapL X).mapL (innerSL ℂ (ketL2 (j a)))
  have h2 : HasSum (fun x ↦ f x * X (ketL2 x) (j a)) (X f (j a)) := by
    rw [innerSL_apply_apply, inner_ketL2] at h1
    refine h1.congr_fun fun x ↦ ?_
    rw [innerSL_apply_apply, map_smul, inner_smul_right, inner_ketL2]
  have h3 : HasSum (fun x ↦ f x * X (ketL2 x) (j a))
      (∑ x ∈ univ.map j, f x * X (ketL2 x) (j a)) :=
    hasSum_sum_of_ne_finset_zero fun x hx ↦ by
      rw [hX a x fun b hb ↦ hx (mem_map.2 ⟨b, mem_univ b, hb⟩), mul_zero]
  rw [h2.unique h3, sum_map, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun b _ ↦ mul_comm _ _

theorem compressMatrix_mul_of_conserve {X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hX : ∀ a, ∀ x, (∀ b, j b ≠ x) → X (ketL2 x) (j a) = 0) (Y : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    compressMatrix j (X * Y) = compressMatrix j X * compressMatrix j Y := by
  ext a b
  exact (congrFun (compressMatrix_mulVec_of_conserve j hX (Y (ketL2 (j b)))) a).symm

/-- The matrix of a projection, and commutation with the matrix of a self-adjoint operator. -/
theorem commute_compressMatrix_of_conserve {X Y : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hX : ∀ a, ∀ x, (∀ b, j b ≠ x) → X (ketL2 x) (j a) = 0) (hXs : IsSelfAdjoint X)
    (hYs : IsSelfAdjoint Y) (h : Commute X Y) :
    Commute (compressMatrix j X) (compressMatrix j Y) := by
  have h1 := congrArg conjTranspose (compressMatrix_mul_of_conserve j hX Y)
  rw [conjTranspose_mul, conjTranspose_compressMatrix, conjTranspose_compressMatrix,
    conjTranspose_compressMatrix, hXs.adjoint_eq, hYs.adjoint_eq,
    ← ContinuousLinearMap.star_eq_adjoint, star_mul, hXs.star_eq, hYs.star_eq, ← h.eq,
    compressMatrix_mul_of_conserve j hX] at h1
  exact h1

end Compression

/-! ### Products of commuting projections -/

section Projections

variable {A ν : Type*} [Fintype A] [DecidableEq A] {O : ν → Matrix A A ℂ}

theorem list_prod_projections (hO : ∀ i, (O i).IsHermitian) (hO2 : ∀ i, O i * O i = O i)
    (hc : ∀ i i', Commute (O i) (O i')) (L : List ν) :
    (L.map O).prod.IsHermitian ∧ (L.map O).prod * (L.map O).prod = (L.map O).prod ∧
      ∀ i ∈ L, O i * (L.map O).prod = (L.map O).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h4 : ∀ i', Commute (O i') (L.map O).prod := fun i' ↦
      Commute.list_prod_right _ _ fun M hM ↦ by
        obtain ⟨i'', -, rfl⟩ := List.mem_map.1 hM
        exact hc i' i''
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_, fun i' hi' ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_mul, h1.eq, (hO i).eq, (h4 i).eq]
    · calc O i * (L.map O).prod * (O i * (L.map O).prod)
          = O i * ((L.map O).prod * O i) * (L.map O).prod := by simp only [Matrix.mul_assoc]
        _ = O i * O i * ((L.map O).prod * (L.map O).prod) := by
          rw [← (h4 i).eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hO2, h2]
    · rcases List.mem_cons.1 hi' with rfl | hi'
      · rw [← Matrix.mul_assoc, hO2]
      · rw [← Matrix.mul_assoc, (hc i' i).eq, Matrix.mul_assoc, h3 i' hi']

end Projections

/-! ### The theorem -/

/-- **Tensor networks for Gibbs states of sites with infinitely many states.** For every `J ≥ 0` and
`Δ` there is `τ₀ > 0` with the following property. Let `H = ∑_e u_e + ∑_k T_k` on `ℓ²(𝔼 → κ)`, with
functions `u_e ≥ 0` of the state of the site `e`, not bounded, and self-adjoint `T_k`, `‖T_k‖ ≤ J`,
each on at most `q` sites and overlapping with at most `Δ` others. Let `P_i` be commuting
projections, each on at most `q` sites, at most `r` of them at a site, that commute with the `T_k`
and do not change any `u_e`. Let `ρ` be the Gibbs state of `H` at the inverse temperature `β` on the
vectors fixed by all `P_i`. Keep a finite set `s e` of at most `D₀` states of every site, a union of
level sets of `u_e`, and let `t < 1` bound the weight of `ρ` outside.

Then for even `n > 0` with `β/n ≤ τ₀` and `4 n N 2^{-l} ≤ ε ≤ 1`, `N` the number of the `T_k`, there
is a density matrix `σ` on the kept states, fixed by the `P_i`, with

`|tr (ρ O) - tr (σ O)| ≤ ‖O‖ (2 (2 t + β ‖∑_k T_k‖ t^{1/2})^{1/2} + ε)` for all bounded `O`,

that is a tensor network with bond dimensions at most
`(1 + D₀^{2q})^r (1 + (Δ + 1) l max(1, Δ²)^l D₀^{2 q l})^n`. -/
theorem exists_network_thermal (J : ℝ) (hJ0 : 0 ≤ J) (Δ : ℕ) :
    ∃ τ₀ > 0, ∀ {𝔼 κ ι ν η B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Nonempty 𝔼] [DecidableEq κ]
      [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype B] [DecidableEq B] {inc : 𝔼 → B → Prop}
      {u : 𝔼 → κ → ℝ} {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : ι → Finset 𝔼}
      {P : ν → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {R : ν → Finset 𝔼} {q r D₀ : ℕ} {β z : ℝ}
      {ψ : η → ConfigL2 𝔼 κ} {lam p : η → ℝ},
      (∀ b, ∃ e, inc e b) → (∀ e x, 0 ≤ u e x) →
      (∀ k, T k ∈ (configNet 𝔼 κ).region (S k)) → (∀ k, IsSelfAdjoint (T k)) →
      (∀ k, ‖T k‖ ≤ J) → (∀ k, (S k).Nonempty) → (∀ k, IsBondConnected inc (S k)) →
      (∀ k, #(S k) ≤ q) → (∀ k, (overlapGraph S).degree k ≤ Δ) →
      (∀ i, P i ∈ (configNet 𝔼 κ).region (R i)) → (∀ i, IsStarProjection (P i)) →
      (∀ i, (R i).Nonempty) → (∀ i, IsBondConnected inc (R i)) → (∀ i, #(R i) ≤ q) →
      (∀ e, #{i | e ∈ R i} ≤ r) → (∀ i i', Commute (P i) (P i')) →
      (∀ i k, Commute (P i) (T k)) →
      (∀ i x y, P i (ketL2 y) x ≠ 0 → ∀ e, u e (x e) = u e (y e)) →
      0 < β → IsThermalFamily (fun x : 𝔼 → κ ↦ ∑ e, u e (x e)) (∑ k, T k) β ψ lam p z →
      (∀ k i, P i (ψ k) = ψ k) →
      (∀ x, (∀ i, P i x = x) → HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) →
      ∀ {s : 𝔼 → Finset κ}, (∀ e, ∀ x ∈ s e, ∀ y, u e x = u e y → y ∈ s e) →
      1 ≤ D₀ → (∀ e, #(s e) ≤ D₀) → ∀ {t : ℝ}, 0 < t → t < 1 →
      ∑' k, p k * (1 - ∑ x : ∀ e, s e, ‖ψ k fun e ↦ x e‖ ^ 2) ≤ t →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {n l : ℕ}, 0 < n → Even n → β / n ≤ τ₀ →
      4 * (n * (Fintype.card ι * (1 / 2) ^ l)) ≤ ε →
      ∃ (σ : Matrix (∀ e, s e) (∀ e, s e) ℂ) (d : B → ℕ), σ.PosSemidef ∧ σ.trace = 1 ∧
        (∀ i, compressMatrix (boxConfig s) (P i) * σ = σ) ∧ HasOperatorNetwork inc d σ ∧
        (∀ b, d b ≤ (1 + D₀ ^ (2 * q)) ^ r *
          (1 + (Δ + 1) * (l * max 1 (Δ ^ 2) ^ l) * D₀ ^ (2 * (q * l))) ^ n) ∧
        ∀ (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) {x : ℂ},
          HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
          ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤
            ‖O‖ * (2 * √(2 * t + β * ‖∑ k, T k‖ * √t) + ε) := by
  obtain ⟨τ₀, hτ₀, key⟩ := exists_network_gibbs J hJ0 Δ
  refine ⟨τ₀, hτ₀, ?_⟩
  intro 𝔼 κ ι ν η B _ _ _ _ _ _ _ _ _ inc u T S P R q r D₀ β z ψ lam p hinc hu hTS hTs hTJ hS hSc
    hSq hΔ hPR hPp hR hRc hRq hr hPP hPT hPu hβ h hPψ hcomp s hs hD₀ hsD t ht0 ht1 ht ε hε hε1 n l
    hn heven hβn hl
  classical
  set j := boxConfig s with hj
  have hcons : ∀ i a, ∀ x, (∀ b, j b ≠ x) → P i (ketL2 x) (j a) = 0 := by
    intro i a x hx
    by_contra hne
    have h1 := hPu i (j a) x hne
    exact hx (fun e ↦ ⟨x e, hs e _ (a e).property _ (h1 e)⟩) rfl
  have hPs : ∀ i, IsSelfAdjoint (P i) := fun i ↦ (hPp i).isSelfAdjoint
  set U : 𝔼 → Matrix (Config fun e ↦ s e) (Config fun e ↦ s e) ℂ :=
    fun e ↦ diagonal fun x ↦ (u e (x e) : ℂ) with hU
  set hT : ι → Matrix (Config fun e ↦ s e) (Config fun e ↦ s e) ℂ :=
    fun k ↦ compressMatrix j (T k) with hhT
  set O' : ν → Matrix (Config fun e ↦ s e) (Config fun e ↦ s e) ℂ :=
    fun i ↦ compressMatrix j (P i) with hO'
  have hherm : ∀ {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, IsSelfAdjoint X →
      (compressMatrix j X).IsHermitian := fun hX ↦ by
    rw [IsHermitian, conjTranspose_compressMatrix, hX.adjoint_eq]
  have hUmem : ∀ e, U e ∈ supportedOperators (fun e ↦ s e) {e} := fun e ↦ by
    rw [mem_supportedOperators_iff]
    refine ⟨fun x y hxy ↦ diagonal_apply_ne _ fun h ↦ hxy.elim fun e' he ↦ he.2 (by rw [h]),
      fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
    simp only [hU]
    have hx := h1 e (mem_singleton_self e)
    have hy := h2 e (mem_singleton_self e)
    by_cases hxy : x = y
    · have hxy' : x' = y' := funext fun e' ↦ by
        by_cases he : e' = e
        · subst he
          rw [← hx, ← hy, hxy]
        · exact h4 e' fun h ↦ he (mem_singleton.1 h)
      rw [hxy, hxy', diagonal_apply_eq, diagonal_apply_eq, hy]
    · have hxy' : x' ≠ y' := fun hxy' ↦ hxy (funext fun e' ↦ by
        by_cases he : e' = e
        · subst he
          rw [hx, hy, hxy']
        · exact h3 e' fun h ↦ he (mem_singleton.1 h))
      rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ hxy']
  have hUh : ∀ e, (U e).IsHermitian := fun e ↦ by
    simp only [hU]
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hO'h : ∀ i, (O' i).IsHermitian := fun i ↦ hherm (hPs i)
  have hO'2 : ∀ i, O' i * O' i = O' i := fun i ↦ by
    simp only [hO']
    rw [← compressMatrix_mul_of_conserve j (hcons i), (hPp i).isIdempotentElem.eq]
  have hO'c : ∀ i i', Commute (O' i) (O' i') := fun i i' ↦
    commute_compressMatrix_of_conserve j (hcons i) (hPs i) (hPs i') (hPP i i')
  obtain ⟨hPh, hP2, hPl⟩ := list_prod_projections hO'h hO'2 hO'c (univ : Finset ν).toList
  set PP := ((univ : Finset ν).toList.map O').prod with hPP'
  set H := ∑ e, U e + ∑ k, hT k with hH
  have hUsum : ∑ e, U e = diagonal fun x : Config fun e ↦ s e ↦ ((∑ e, u e (x e) : ℝ) : ℂ) := by
    ext x y
    simp only [Matrix.sum_apply, hU]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy]
  have hHe : H = diagonal (fun x ↦ ((∑ e, u e (j x e) : ℝ) : ℂ)) + compressMatrix j (∑ k, T k) := by
    rw [hH, hUsum, compressMatrix_sum]
    rfl
  have hHh : H.IsHermitian := ((isSelfAdjoint_sum _ fun e _ ↦ (hUh e).isSelfAdjoint).add
    (isSelfAdjoint_sum _ fun k _ ↦ (hherm (hTs k)).isSelfAdjoint)).isHermitian
  have hPcomm : ∀ {X : Matrix (Config fun e ↦ s e) (Config fun e ↦ s e) ℂ},
      (∀ i, Commute (O' i) X) → Commute PP X := fun {X} hX ↦
    Commute.list_prod_left _ _ fun M hM ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
      exact hX i
  have hPT' : ∀ k, Commute PP (hT k) := fun k ↦ hPcomm fun i ↦
    commute_compressMatrix_of_conserve j (hcons i) (hPs i) (hTs k) (hPT i k)
  have hPU : Commute PP (∑ e, U e) := hPcomm fun i ↦ by
    rw [hUsum]
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases hxy : O' i x y = 0
    · rw [hxy, zero_mul, mul_zero]
    · have h1 : ∀ e, u e (x e) = u e (y e) := hPu i (j x) (j y) hxy
      rw [mul_comm]
      simp only [h1]
  have hPH : Commute PP H := hPU.add_right (Commute.sum_right _ _ _ fun k _ ↦ hPT' k)
  -- the vectors
  have hfix : ∀ (f : ConfigL2 𝔼 κ), (∀ i, P i f = f) →
      PP *ᵥ (fun a ↦ f (j a)) = fun a ↦ f (j a) := by
    intro f hf
    have h1 : ∀ L : List ν, (L.map O').prod *ᵥ (fun a ↦ f (j a)) = fun a ↦ f (j a) := fun L ↦ by
      induction L with
      | nil => rw [List.map_nil, List.prod_nil, one_mulVec]
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih]
        simp only [hO']
        rw [compressMatrix_mulVec_of_conserve j (hcons i), hf i]
    exact h1 _
  have hfix' : ∀ g : Config (fun e ↦ s e) → ℂ, PP *ᵥ g = g → ∀ i, P i (finiteL2 j g) =
      finiteL2 j g := by
    intro g hg i
    have h1 : O' i *ᵥ g = g := by
      rw [← hg, mulVec_mulVec, hPl i (mem_toList.2 (mem_univ i))]
    ext x
    by_cases hx : ∃ a, j a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [apply_finiteL2, finiteL2_apply]
      exact congrFun h1 a
    · push Not at hx
      rw [finiteL2_apply_of_notMem j g hx, finiteL2, map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine sum_eq_zero fun a _ ↦ ?_
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
      have h2 : P i (ketL2 (j a)) x = 0 := by
        by_contra hne
        have h3 := hPu i x (j a) hne
        exact hx (fun e ↦ ⟨x e, hs e _ (a e).property _ (h3 e).symm⟩) rfl
      rw [h2, smul_zero]
  have hTsum : IsSelfAdjoint (∑ k, T k) := isSelfAdjoint_sum _ fun k _ ↦ hTs k
  obtain ⟨hZ, hdist⟩ := h.norm_expectation_sub_trace_le (fun x ↦ sum_nonneg fun e _ ↦ hu e _) hTsum
    hβ j hHe hHh hPh hP2 hPH (fun k ↦ hfix (ψ k) (hPψ k))
    (fun g hg ↦ hcomp _ (hfix' g hg)) ht0 ht1 ht
  obtain ⟨σ, d, hσ, hσ0, hPσ, hσd, hnet, hd⟩ := key (univ : Finset ν).toList hinc hS hSc hUmem
    (fun k ↦ compressMatrix_boxConfig_mem (hTS k) s) hΔ hSq hR hRc
    (fun i ↦ compressMatrix_boxConfig_mem (hPR i) s) hRq (fun e ↦ by
      rw [List.countP_eq_length_filter, ← Multiset.coe_card, ← Multiset.filter_coe, coe_toList]
      exact hr e) hD₀ (fun e ↦ by rw [Fintype.card_coe]; exact hsD e) hUh
    (fun k ↦ hherm (hTs k)) (fun k ↦ (norm_compressMatrix_le j _).trans (hTJ k)) hPh hP2 hPH hPT'
    hβ.le hε hε1 hn heven hβn hl hZ
  have hσtr : σ.trace = (σ.trace.re : ℂ) := by
    have h1 := Complex.nonneg_iff.1 hσ.trace_nonneg
    exact Complex.ext rfl (by simp [← h1.2])
  refine ⟨σ.trace⁻¹ • σ, d, ?_, ?_, fun i ↦ ?_, hnet.smul _, hd, fun O x hx ↦ ?_⟩
  · refine hσ.smul ?_
    rw [hσtr, ← Complex.ofReal_inv]
    exact_mod_cast (inv_pos.2 hσ0).le
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀]
    rw [hσtr]
    exact_mod_cast hσ0.ne'
  · rw [Matrix.mul_smul, ← hPσ, ← Matrix.mul_assoc]
    congr 2
    exact hPl i (mem_toList.2 (mem_univ i))
  · set ρ := PP * NormedSpace.exp (-(β • H))
    have h1 := norm_trace_mul_le_l2_opNorm_mul_traceNorm (ρ.trace⁻¹ • ρ - σ.trace⁻¹ • σ)
      (compressMatrix j O)
    rw [Matrix.sub_mul, trace_sub] at h1
    have h2 := h1.trans (mul_le_mul (norm_compressMatrix_le j O) hσd (traceNorm_nonneg _)
      (norm_nonneg O))
    calc _ = ‖(x - (ρ.trace⁻¹ • ρ * compressMatrix j O).trace) +
          ((ρ.trace⁻¹ • ρ * compressMatrix j O).trace -
            (σ.trace⁻¹ • σ * compressMatrix j O).trace)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hdist O hx) h2)
      _ = _ := by ring

end LGT

end
