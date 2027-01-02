/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.LocalTerms
import LGTLean.Net.LocalSchriefferWolff.SecondOrder
import LGTLean.Net.PeriodicKernel

/-!
# The effective Hamiltonian on an eigenspace of the leading term, to second order

Let `Y (λ N + H) Y* = λ N + D̂ + V̂` be the local Schrieffer–Wolff transformation for a sum
`H = Σ_i h_i` of local terms and a self-adjoint `N` with integer spectrum. Let `P` be the projection
onto the eigenspace `N = q` and `R` the inverse of `N - q` on its complement. On this eigenspace the
terms of first and second order of `D̂` are those of the perturbation theory of a degenerate level,
```
P 𝒟(H) P = P H P,    P K₂ P = - λ⁻¹ P H R H P,
```
where `K₂` is the local potential of second order of `D̂`
(`ManyBody.LocalSplitting.IsLevel.proj_mul_totalOn_secondPot_mul_proj`). So
```
‖Y (λ N + H) Y* P - (λ q P + P H P - λ⁻¹ P H R H P)‖
  ≤ |V| (2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J),
```
for every `n ≥ 1` with `λ ≥ n λ₁`: the error is of the third order for each site and grows only as
the number of sites, although the norm of `H` does and the perturbation series of the whole system
need not converge. With `n` a multiple of `log (λ / λ₁)` the first term is of the third order also.

The identity for `K₂` is algebraic. It holds for every solution of `[𝒮(X), N] = 𝒟(X) - X` with
`𝒟 𝒮 = 0`, in every finite region of a finite or infinite system. Of `N` it uses only the
properties of the level in `ManyBody.LocalSplitting.IsLevel`, so that it holds for an unbounded `N`
as well.

This file mentions no gauge theory and belongs in QICLean.

Source of the transformation: arXiv:1509.05386, `thm: mainstatic`, lines 785–811. The statement on
the terms of second order is ours.

## Main definitions

* `ManyBody.LocalSplitting.IsLevel` — a level of the leading term.
* `ManyBody.IsSecondOrderEffectiveHamiltonian` — an effective Hamiltonian with the local potential
  `K` of the second order of `D̂`, which equals `- λ⁻¹ P H R H P` on an eigenspace of `N`.

## Main results

* `ManyBody.CommutatorSolution.isLevel` — among others `P 𝒟(X) P = P X P`.
* `ManyBody.LocalSplitting.IsLevel.proj_mul_totalOn_secondPot_mul_proj`.
* `ManyBody.proj_mul_sum_mul_inv_mul_sum_mul_proj` — only pairs of terms whose supports meet
  contribute to the second order.
* `ManyBody.exists_isSecondOrderEffectiveHamiltonian`.
-/

open Finset NormedSpace LGT LGT.PeriodicAverage

namespace ManyBody

/-- `P (X + Y) R (X + Y) P = P Y R Y P` if `X` commutes with `P` and `P R = R P = 0`. -/
theorem mul_add_mul_mul_add_mul_of_commute {A : Type*} [Ring A] {P R X Y : A} (h : P * R = 0)
    (h' : R * P = 0) (h1 : Commute P X) :
    P * (X + Y) * R * (X + Y) * P = P * Y * R * Y * P := by
  have h2 : P * (X + Y) * R = P * Y * R := by
    rw [mul_add, add_mul, h1.eq, mul_assoc X, h, mul_zero, zero_add]
  rw [h2, mul_add, add_mul, mul_assoc _ X P, ← h1.eq, ← mul_assoc, mul_assoc _ R P, h', mul_zero,
    zero_mul, zero_add]

namespace IsReducedResolvent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {G P R S X Y : A} {z : ℂ}
  (h : IsReducedResolvent P G z R)
  (hS : S * G - G * S = Y - X)
include h hS

/-- A solution `S` of `[S, G] = Y - X` for a `Y` with `P Y P = P X P`. -/
theorem proj_mul_mul_proj_of_lie : P * Y * P = P * X * P := by
  have h1 : P * (S * G - G * S) * P = 0 := by
    rw [mul_sub, sub_mul, ← mul_assoc P G, h.proj_mul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, mul_assoc S, h.mul_proj, mul_smul_comm, mul_smul_comm, ← mul_assoc, sub_self]
  rwa [hS, mul_sub, sub_mul, sub_eq_zero] at h1

theorem proj_mul_mul_compl_of_lie : P * S * (1 - P) = P * (Y - X) * R := by
  symm
  calc P * (Y - X) * R = P * S * (G * R) - P * G * (S * R) := by rw [← hS]; noncomm_ring
    _ = P * S * (1 - P) := by
      rw [h.mul_res, h.proj_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc P S R,
        add_sub_cancel_right]

theorem compl_mul_mul_proj_of_lie : (1 - P) * S * P = R * (X - Y) * P := by
  symm
  calc R * (X - Y) * P = R * G * (S * P) - R * S * (G * P) := by
        rw [← neg_sub Y, ← hS]; noncomm_ring
    _ = (1 - P) * S * P := by
      rw [h.res_mul, h.mul_proj, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc R S P,
        add_sub_cancel_right, mul_assoc]

omit hS in
/-- **The part of the perturbation that commutes with the leading term does not contribute to the
second order**: `P (X + Y) R (X + Y) P = P Y R Y P` if `X` commutes with `G`. -/
theorem second_order_of_commute (hX : Commute G X) :
    P * (X + Y) * R * (X + Y) * P = P * Y * R * Y * P :=
  mul_add_mul_mul_add_mul_of_commute h.proj_mul_res h.res_mul_proj (h.commute_proj hX)

end IsReducedResolvent

open Potential CommutatorSolution

section Algebra

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M lam : ℝ} {q : ℂ} {Z Λ : Finset V} {P R : A}

/-- **A level of the leading term**, for a local splitting `𝒟`, `𝒮` and the regions in `Λ`: a
projection `P` and an operator `R` with `P R = R P = 0`, such that `P` commutes with every `𝒟(X)`
and
```
P 𝒟(X) P = P X P,   P 𝒮(X) (1 - P) = P (𝒟(X) - X) R,   (1 - P) 𝒮(X) P = R (X - 𝒟(X)) P.
```
These are the properties of the projection onto an eigenspace `N = q` of the leading term and of
the inverse of `N - q` on its complement (`ManyBody.CommutatorSolution.isLevel`). They do not
mention `N`, which may be unbounded. -/
structure LocalSplitting.IsLevel (C : LocalSplitting 𝔄 c M) (Λ : Finset V) (P R : A) : Prop where
  /-- `P` is a projection. -/
  isIdempotentElem : IsIdempotentElem P
  /-- `P R = 0`. -/
  proj_mul_res : P * R = 0
  /-- `R P = 0`. -/
  res_mul_proj : R * P = 0
  /-- `𝒟(X)` preserves the level. -/
  commute_diag : ∀ ⦃Z⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z → Commute P (C.diag Z X)
  /-- **On a level the diagonal part is the compression**. -/
  proj_mul_diag_mul_proj : ∀ ⦃Z⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z →
    P * C.diag Z X * P = P * X * P
  /-- `𝒮(X)` from the other levels. -/
  proj_mul_prim_mul : ∀ ⦃Z⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z →
    P * C.prim Z X * (1 - P) = P * (C.diag Z X - X) * R
  /-- `𝒮(X)` to the other levels. -/
  prim_mul_proj_mul : ∀ ⦃Z⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z →
    (1 - P) * C.prim Z X * P = R * (X - C.diag Z X) * P

omit [DecidableEq V] in
/-- An eigenspace of a bounded leading term is a level. -/
theorem CommutatorSolution.isLevel (C : CommutatorSolution 𝔄 N c M)
    (hP : IsReducedResolvent P (N Λ) q R) : C.IsLevel Λ P R where
  isIdempotentElem := hP.isIdempotentElem
  proj_mul_res := hP.proj_mul_res
  res_mul_proj := hP.res_mul_proj
  commute_diag _ hZ _ hX := hP.commute_proj (C.commute_diag hZ hX)
  proj_mul_diag_mul_proj _ hZ _ hX := hP.proj_mul_mul_proj_of_lie (C.lie_prim hZ hX)
  proj_mul_prim_mul _ hZ _ hX := hP.proj_mul_mul_compl_of_lie (C.lie_prim hZ hX)
  prim_mul_proj_mul _ hZ _ hX := hP.compl_mul_mul_proj_of_lie (C.lie_prim hZ hX)

namespace LocalSplitting.IsLevel

variable {C : LocalSplitting 𝔄 c M} (hP : C.IsLevel Λ P R) {H : Finset V → A}
include hP

/-- **The second order of the effective Hamiltonian on a level**:
`P (K₂)_Λ P = - λ⁻¹ P H_Λ R H_Λ P`, for an eigenspace `N = q` with `P` the projection onto the
eigenspace and `R` the inverse of `N_Λ - q` on its complement. -/
theorem proj_mul_totalOn_secondPot_mul_proj
    (hC : ∀ ⦃Z X⦄, X ∈ 𝔄.region Z → C.diag Z (C.prim Z X) = 0)
    (hH : IsLocal 𝔄 H) :
    P * totalOn Λ (C.secondPot lam H) * P =
      -(lam⁻¹ • (P * totalOn Λ H * R * totalOn Λ H * P)) := by
  set D := totalOn Λ (C.diagPot lam H 0) with hD
  set W := totalOn Λ (C.offDiagPot lam H 0) with hW
  set S := totalOn Λ (C.genPot lam H 0) with hS
  have hDl : IsLocal 𝔄 (C.diagPot lam H 0) := fun Z ↦ C.diag_mem (hH Z)
  have hWl : IsLocal 𝔄 (C.offDiagPot lam H 0) := fun Z ↦ sub_mem (hH Z) (C.diag_mem (hH Z))
  have hSl : IsLocal 𝔄 (C.genPot lam H 0) := fun Z ↦ by
    change lam⁻¹ • C.prim Z _ ∈ _
    rw [← Complex.coe_smul]
    exact (𝔄.region Z).smul_mem (C.prim_mem (hWl Z)) _
  have hDW : totalOn Λ H = D + W := by
    rw [hD, hW, totalOn, totalOn, totalOn, ← sum_add_distrib]
    exact sum_congr rfl fun Z _ ↦ (add_sub_cancel _ _).symm
  -- The operators of the generator and of the off-diagonal part.
  have hDP : Commute P D :=
    Commute.sum_right _ _ _ fun Z hZ ↦ hP.commute_diag (mem_powerset.mp hZ) (hH Z)
  have hsum : ∀ (Φ : Finset V → A) (X Y : A), X * totalOn Λ Φ * Y =
      ∑ Z ∈ Λ.powerset, X * Φ Z * Y := fun Φ X Y ↦ by rw [totalOn, mul_sum, sum_mul]
  have hdW : ∀ Z, C.diag Z (C.offDiagPot lam H 0 Z) = 0 := fun Z ↦ by
    change C.diag Z (H Z - C.diag Z (H Z)) = 0
    rw [map_sub, C.diag_diag, sub_self]
  have hPSP : P * S * P = 0 := by
    rw [hS, hsum]
    refine sum_eq_zero fun Z hZ ↦ ?_
    change P * (lam⁻¹ • C.prim Z (C.offDiagPot lam H 0 Z)) * P = 0
    rw [mul_smul_comm, smul_mul_assoc, ← hP.proj_mul_diag_mul_proj (mem_powerset.mp hZ)
      (C.prim_mem (hWl Z)), hC (hWl Z), mul_zero, zero_mul, smul_zero]
  have hPWP : P * W * P = 0 := by
    rw [hW, hsum]
    refine sum_eq_zero fun Z hZ ↦ ?_
    rw [← hP.proj_mul_diag_mul_proj (mem_powerset.mp hZ) (hWl Z), hdW, mul_zero, zero_mul]
  have hPS : P * S = -(lam⁻¹ • (P * W * R)) := by
    have h1 : P * S * (1 - P) = -(lam⁻¹ • (P * W * R)) := by
      rw [hS, hW, hsum, hsum, smul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun Z hZ ↦ ?_
      change P * (lam⁻¹ • C.prim Z (C.offDiagPot lam H 0 Z)) * (1 - P) = _
      rw [mul_smul_comm, smul_mul_assoc, hP.proj_mul_prim_mul (mem_powerset.mp hZ) (hWl Z), hdW,
        zero_sub, mul_neg, neg_mul, smul_neg]
    rwa [mul_sub, mul_one, hPSP, sub_zero] at h1
  have hSP : S * P = lam⁻¹ • (R * W * P) := by
    have h1 : (1 - P) * S * P = lam⁻¹ • (R * W * P) := by
      rw [hS, hW, hsum, hsum, smul_sum]
      refine sum_congr rfl fun Z hZ ↦ ?_
      change (1 - P) * (lam⁻¹ • C.prim Z (C.offDiagPot lam H 0 Z)) * P = _
      rw [mul_smul_comm, smul_mul_assoc, hP.prim_mul_proj_mul (mem_powerset.mp hZ) (hWl Z), hdW,
        sub_zero]
    rwa [sub_mul, one_mul, sub_mul, hPSP, sub_zero] at h1
  -- The operator of the second order.
  have h3 : IsLocal 𝔄 (C.diagPot lam H 0 + (1 / 2 : ℝ) • C.offDiagPot lam H 0) := fun Z ↦ by
    refine add_mem (hDl Z) ?_
    change (1 / 2 : ℝ) • C.offDiagPot lam H 0 Z ∈ _
    rw [← Complex.coe_smul]
    exact (𝔄.region Z).smul_mem (hWl Z) _
  have h1 : P * totalOn Λ (C.secondPot lam H) * P = P * ⁅S, D + (1 / 2 : ℝ) • W⁆ * P := by
    have h2 : ⁅S, D + (1 / 2 : ℝ) • W⁆ = totalOn Λ (adPot (C.genPot lam H 0)
        (C.diagPot lam H 0 + (1 / 2 : ℝ) • C.offDiagPot lam H 0)) := by
      rw [totalOn_adPot hSl h3, hD, hW, totalOn, totalOn, totalOn, totalOn, smul_sum,
        ← sum_add_distrib]
      rfl
    rw [h2, hsum, hsum]
    refine sum_congr rfl fun Z hZ ↦ ?_
    refine hP.proj_mul_diag_mul_proj (mem_powerset.mp hZ) ?_
    exact hSl.adPot h3 Z
  have hR : R * D * P = 0 := by rw [mul_assoc, ← hDP.eq, ← mul_assoc, hP.res_mul_proj, zero_mul]
  have hR' : P * D * R = 0 := by rw [hDP.eq, mul_assoc, hP.proj_mul_res, mul_zero]
  have hA : P * ⁅S, D⁆ * P = 0 := by
    have h2 : P * (S * D) * P = P * S * P * D := by
      simp only [mul_assoc, hDP.eq]
    have h3 : P * (D * S) * P = D * (P * S * P) := by
      rw [← mul_assoc, hDP.eq]
      simp only [mul_assoc]
    rw [Ring.lie_def, mul_sub, sub_mul, h2, h3, hPSP, zero_mul, mul_zero, sub_zero]
  have hB : P * ⁅S, W⁆ * P = -((2 * lam⁻¹) • (P * W * R * W * P)) := by
    have h2 : P * (S * W) * P = -(lam⁻¹ • (P * W * R * W * P)) := by
      rw [← mul_assoc, hPS, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc]
    have h3 : P * (W * S) * P = lam⁻¹ • (P * W * R * W * P) := by
      rw [mul_assoc P, mul_assoc W, hSP, mul_smul_comm, mul_smul_comm]
      simp only [mul_assoc]
    rw [Ring.lie_def, mul_sub, sub_mul, h2, h3, two_mul, add_smul, neg_add, sub_eq_add_neg]
  have hE : P * totalOn Λ H * R * totalOn Λ H * P = P * W * R * W * P := by
    have h2 : P * (D + W) * R = P * W * R := by rw [mul_add, add_mul, hR', zero_add]
    have h4 : P * W * R * D * P = 0 := by
      rw [mul_assoc, mul_assoc, ← mul_assoc R, hR, mul_zero]
    rw [hDW, h2, mul_add, add_mul, h4, zero_add]
  have hL : ⁅S, D + (1 / 2 : ℝ) • W⁆ = ⁅S, D⁆ + ⁅S, (1 / 2 : ℝ) • W⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]
    abel
  rw [h1, hE, hL, mul_add, add_mul, hA, zero_add]
  have h4 : ⁅S, (1 / 2 : ℝ) • W⁆ = (1 / 2 : ℝ) • ⁅S, W⁆ := by
    rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [h4, mul_smul_comm, smul_mul_assoc, hB, smul_neg, smul_smul]
  congr 2
  ring

omit [DecidableEq V] in
/-- **Two operators in disjoint regions do not contribute together to the second order**:
`P X R X' P = - P X' R X P`. -/
theorem proj_mul_inv_mul_proj_of_disjoint
    (hC : ∀ ⦃Z X⦄, X ∈ 𝔄.region Z → C.diag Z (C.prim Z X) = 0)
    {Z' : Finset V} (hZ' : Z' ⊆ Λ)
    (hd : Disjoint Z Z') {X X' : A} (hX : X ∈ 𝔄.region Z) (hX' : X' ∈ 𝔄.region Z') :
    P * X * R * X' * P = -(P * X' * R * X * P) := by
  have hDP : Commute P (C.diag Z' X') := hP.commute_diag hZ' hX'
  have h0 : P * C.prim Z' X' * P = 0 := by
    rw [← hP.proj_mul_diag_mul_proj hZ' (C.prim_mem hX'), hC hX', mul_zero, zero_mul]
  have h1 : C.prim Z' X' * P = R * X' * P := by
    have h := hP.prim_mul_proj_mul hZ' hX'
    rw [sub_mul, one_mul, sub_mul, h0, sub_zero, mul_sub, sub_mul, mul_assoc R (C.diag Z' X'),
      ← hDP.eq, ← mul_assoc, hP.res_mul_proj, zero_mul, sub_zero] at h
    exact h
  have h2 : P * C.prim Z' X' = -(P * X' * R) := by
    have h := hP.proj_mul_prim_mul hZ' hX'
    rw [mul_sub, mul_one, h0, sub_zero, mul_sub, sub_mul, hDP.eq, mul_assoc _ P R, hP.proj_mul_res,
      mul_zero, zero_sub] at h
    exact h
  have h3 : Commute X (C.prim Z' X') := 𝔄.commute_of_disjoint hd hX (C.prim_mem hX')
  calc P * X * R * X' * P = P * X * (C.prim Z' X' * P) := by rw [h1]; simp only [mul_assoc]
    _ = P * C.prim Z' X' * X * P := by
      rw [mul_assoc P, ← mul_assoc X, h3.eq]
      simp only [mul_assoc]
    _ = _ := by rw [h2, neg_mul, neg_mul]

end LocalSplitting.IsLevel

end Algebra

/-! ### A finite family of local terms -/

section Terms

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
  {N : A} {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {κ₀ κ' lam J : ℝ} {n : ℕ}

omit [Fintype V] in
/-- The energy scale of a splitting, from the strength of the terms: `n λ₀ ≤ λ` if `n λ₁ ≤ λ`. -/
theorem LocalSplitting.mul_scale_le_of_terms [Finite V] (C : LocalSplitting 𝔄 (Real.pi / 2))
    (hκ : κ' < κ₀) (hJ0 : 0 ≤ J) (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) : n * C.scale (gather T h) κ₀ κ' ≤ lam :=
  mul_scale_le_of_protectionScale one_pos (by ring) C _ hκ
    (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left
      (energyScale_mono (localNorm_gather_le hJ0 hJ) hκ) (Nat.cast_nonneg _)).trans hlam)
    (.of_finite _ _ _)

omit [Fintype V] in
/-- **The effective Hamiltonian to second order, per site**, for local terms of strength `J`:
`‖D̂ - 𝒟(H) - K₂‖_{κ'} ≤ (5 / 8) n (λ₁ / λ)² J`. -/
theorem LocalSplitting.localNorm_diagPot_sub_secondPot_le_of_terms [Finite V]
    (C : LocalSplitting 𝔄 (Real.pi / 2)) (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hJ0 : 0 ≤ J) (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) :
    localNorm κ' (C.diagPot lam (gather T h) n - (fun Z ↦ C.diag Z (gather T h Z)) -
      C.secondPot lam (gather T h)) ≤ 5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J := by
  set H := gather T h with hHdef
  have hHn : localNorm κ₀ H ≤ J := localNorm_gather_le hJ0 hJ
  have hHf : HasFiniteNorm κ₀ H := .of_finite _ _ _
  have hsl := scale_div_le_protectionScale one_pos (by ring) C H hκ hl hHf
  rw [one_mul] at hsl
  have hsl' : C.scale H κ₀ κ' / lam ≤ energyScale J κ₀ κ' / lam :=
    hsl.trans (div_le_div_of_nonneg_right (energyScale_mono hHn hκ) hl.le)
  have hV : localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 2 * J := by
    linarith [(localNorm_parts_le C κ₀ H hHf).2]
  have hes : 0 ≤ C.scale H κ₀ κ' := C.scale_nonneg hκ
  have h0 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z))
  refine ((C.normLE_diagPot_sub_secondPot_scale hl hκ' hκ hn
    (C.mul_scale_le_of_terms hκ hJ0 hJ hlam) (by region_weight) hHf).localNorm_le
      (mul_nonneg (by positivity) h0)).trans ?_
  calc _ ≤ 5 / 16 * n * (energyScale J κ₀ κ' / lam) ^ 2 * (2 * J) := by gcongr
    _ = _ := by ring

/-- The remainder after `n` steps for local terms of strength `J`: `‖V̂‖ ≤ |V| 2^{-n} · 2 J`. -/
theorem LocalSplitting.norm_total_offDiagPot_le_of_terms (C : LocalSplitting 𝔄 (Real.pi / 2))
    (hl : 0 < lam) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hJ0 : 0 ≤ J) (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) :
    ‖total (C.offDiagPot lam (gather T h) n)‖ ≤ Fintype.card V * ((1 / 2) ^ n * (2 * J)) := by
  have h0 := C.mul_scale_le_of_terms hκ hJ0 hJ hlam
  have h1 := (norm_totalOn_pairPot_le (C := C) (Λ := univ) hl hκ' hκ hn h0
    (.of_finite _ _ _) (gather_empty hT h)).2
  rw [totalOn_univ, card_univ] at h1
  have h3 : localNorm κ₀ (fun Z ↦ gather T h Z - C.diag Z (gather T h Z)) ≤ 2 * J :=
    (localNorm_parts_le C κ₀ (gather T h) (.of_finite _ _ _)).2.trans
      (mul_le_mul_of_nonneg_left (localNorm_gather_le hJ0 hJ) zero_le_two)
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
    (Nat.cast_nonneg _))

/-- The part `D̂` of the effective Hamiltonian on a level, to second order. -/
theorem LocalSplitting.IsLevel.norm_total_diagPot_mul_proj_sub_le
    {C : LocalSplitting 𝔄 (Real.pi / 2)} (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hC0 : ∀ Z X, C.diag Z (C.prim Z X) = 0) (hl : 0 < lam)
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
    (hn : 0 < n) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) {P R : A} (hP : C.IsLevel univ P R)
    (hPs : IsSelfAdjoint P) :
    ‖total (C.diagPot lam (gather T h) n) * P -
      (P * (∑ i, h i) * P - lam⁻¹ • (P * (∑ i, h i) * R * (∑ i, h i) * P))‖ ≤
      Fintype.card V * (5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have hH0 := gather_empty hT h
  have hH : IsLocal 𝔄 (gather T h) := isLocal_gather hh
  have hΦ := C.localNorm_diagPot_sub_secondPot_le_of_terms hl hκ' hκ hn hJ0 hJ hlam
  rw [← total_gather T h]
  generalize gather T h = H at *
  set D := fun Z ↦ C.diag Z (H Z) with hD
  generalize hΦe : C.diagPot lam H n - D - C.secondPot lam H = Φ at hΦ
  have hDP : total (C.diagPot lam H n) * P = P * total (C.diagPot lam H n) * P := by
    have h1 : Commute P (total (C.diagPot lam H n)) := Commute.sum_right _ _ _ fun Z _ ↦ by
      have h2 := hP.commute_diag (subset_univ Z) (C.isLocal_diagPot (lam := lam) hcl hH n Z)
      rwa [C.diag_diagPot] at h2
    rw [h1.eq, mul_assoc, hP.isIdempotentElem.eq]
  have hDt : total (C.diagPot lam H n) = total D + total (C.secondPot lam H) + total Φ := by
    rw [total, total, total, total, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun Z _ ↦ ?_
    rw [← hΦe, Pi.sub_apply, Pi.sub_apply]
    abel
  have hPH : P * total D * P = P * total H * P := by
    rw [total, total]
    simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun Z _ ↦ hP.proj_mul_diag_mul_proj (subset_univ Z) (hH Z)
  have hK2 := hP.proj_mul_totalOn_secondPot_mul_proj (lam := lam) (fun Z X _ ↦ hC0 Z X) hH
  rw [totalOn_univ, totalOn_univ] at hK2
  have hΦ0 : Φ ∅ = 0 := by
    have h1 : C.secondPot lam H ∅ = 0 := by
      change C.diag ∅ (adPot _ _ ∅) = 0
      rw [adPot_empty, map_zero]
    have h2 : D ∅ = 0 := by rw [hD]; simp only [hH0, map_zero]
    rw [← hΦe, Pi.sub_apply, Pi.sub_apply, C.diagPot_empty, hH0, map_zero, h1, h2, sub_zero,
      sub_zero]
  have hΦn : ‖total Φ‖ ≤ Fintype.card V * (5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) :=
    (norm_total_le hΦ0).trans <| mul_le_mul_of_nonneg_left
      ((localNorm_mono hκ' Φ .one (.of_finite _ _ _)).trans hΦ) (Nat.cast_nonneg _)
  have hdiff : total (C.diagPot lam H n) * P -
      (P * total H * P - lam⁻¹ • (P * total H * R * total H * P)) = P * total Φ * P := by
    rw [hDP, hDt, mul_add, mul_add, add_mul, add_mul, hPH, hK2]
    abel
  have hP1 : ‖P‖ ≤ 1 := (⟨hP.isIdempotentElem, hPs⟩ : IsStarProjection P).norm_le
  rw [hdiff]
  refine (norm_mul₃_le.trans ?_).trans hΦn
  calc _ ≤ 1 * ‖total Φ‖ * 1 := by gcongr
    _ = _ := by rw [one_mul, mul_one]

/-- **The effective Hamiltonian on a level, for any local splitting.** Let `𝒟`, `𝒮` be a local
splitting with the constants of an average over a period, `𝒟 𝒮 = 0`, and let `P`, `R` be a level.
With the potentials `D̂`, `V̂` of the iterated transformation for the local terms `h_i`,
`H = Σ_i h_i`, and `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, `n ≥ 1`, `λ ≥ n λ₁`,
```
‖(D̂ + V̂) P - (P H P - λ⁻¹ P H R H P)‖ ≤ |V| (2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J).
```
The leading term does not occur: it may be bounded or unbounded. -/
theorem LocalSplitting.IsLevel.norm_effective_mul_proj_sub_le
    {C : LocalSplitting 𝔄 (Real.pi / 2)} (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hC0 : ∀ Z X, C.diag Z (C.prim Z X) = 0) (hl : 0 < lam)
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
    (hn : 0 < n) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) {P R : A} (hP : C.IsLevel univ P R)
    (hPs : IsSelfAdjoint P) :
    ‖(total (C.diagPot lam (gather T h) n) + total (C.offDiagPot lam (gather T h) n)) * P -
      (P * (∑ i, h i) * P - lam⁻¹ • (P * (∑ i, h i) * R * (∑ i, h i) * P))‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * J) +
        5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have h1 := hP.norm_total_diagPot_mul_proj_sub_le hcl hC0 hl hh hT hκ' hκ hn hJ0 hJ hlam hPs
  have hP1 : ‖P‖ ≤ 1 := (⟨hP.isIdempotentElem, hPs⟩ : IsStarProjection P).norm_le
  have h2 : ‖total (C.offDiagPot lam (gather T h) n) * P‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * J)) :=
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP1)).trans
      (C.norm_total_offDiagPot_le_of_terms hl hT hκ' hκ hn hJ0 hJ hlam)
  rw [add_mul, add_sub_right_comm, mul_add, add_comm (_ * ((1 / 2) ^ n * _))]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **An effective Hamiltonian with its second order**: an effective Hamiltonian
`Y (λ N + H) Y* = λ N + D̂ + V̂`, `H = Σ_i h_i`, and a local potential `K` with the properties
below, where `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. The projection onto an eigenspace `N = q` and the
inverse of `N - q` on its complement are the `P` and `R` of
`ManyBody.IsReducedResolvent P N q R`. -/
structure IsSecondOrderEffectiveHamiltonian (𝔄 : LocalNet ℂ V A) (N : A) (T : ι → Finset V)
    (h : ι → A) (lam κ₀ κ' J : ℝ) (n : ℕ) (Y : A) (D' V' K : Finset V → A) : Prop
    extends IsEffectiveHamiltonian 𝔄 N T h lam κ₀ κ' J n Y D' V' where
  /-- `K_Z` is localized in `Z`. -/
  isLocal_second : IsLocal 𝔄.closure K
  /-- `[N, K_Z] = 0`. -/
  commute_second : ∀ Z, Commute N (K Z)
  /-- `D̂` is the average of the terms over the period of `N` plus `K`, up to
  `(5 / 8) n (λ₁ / λ)² J` per site. -/
  localNorm_diag_sub_second_le : localNorm κ' (D' - (gather T fun i ↦ average N (h i)) - K) ≤
    5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J
  /-- On the eigenspace `N = q` the operator of `K` is `- λ⁻¹ P H R H P`. -/
  proj_mul_total_mul_proj : ∀ {q : ℂ} {P R : A}, IsReducedResolvent P N q R →
    P * total K * P = -(lam⁻¹ • (P * (∑ i, h i) * R * (∑ i, h i) * P))
  /-- On the eigenspace `N = q` the Hamiltonian is unitarily equivalent to
  `λ q + P H P - λ⁻¹ P H R H P`, up to `2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J` per site. -/
  norm_conj_mul_proj_sub_le : ∀ {q : ℝ} {P R : A},
    IsReducedResolvent P N q R →
    ‖Y * (lam • N + ∑ i, h i) * star Y * P -
      ((lam * q) • P + P * (∑ i, h i) * P -
        lam⁻¹ • (P * (∑ i, h i) * R * (∑ i, h i) * P))‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * J) +
        5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J)

omit [Fintype V] in
/-- **The second order is a sum over the pairs of terms whose supports meet**: two terms with
disjoint supports contribute zero together. -/
theorem proj_mul_sum_mul_inv_mul_sum_mul_proj (hN : IsSelfAdjoint N)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) {q : ℂ} {P R : A}
    (hP : IsReducedResolvent P N q R) :
    P * (∑ i, h i) * R * (∑ i, h i) * P =
      ∑ p : ι × ι with ¬Disjoint (T p.1) (T p.2), P * h p.1 * R * h p.2 * P := by
  have h1 : P * (∑ i, h i) * R * (∑ i, h i) * P = ∑ p : ι × ι, P * h p.1 * R * h p.2 * P := by
    rw [Fintype.sum_prod_type]
    simp only [mul_sum, sum_mul]
    exact sum_comm
  set X := ∑ p : ι × ι with Disjoint (T p.1) (T p.2), P * h p.1 * R * h p.2 * P with hX
  have h2 : X = -X := by
    rw [hX, ← sum_neg_distrib]
    refine sum_nbij' Prod.swap Prod.swap (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) fun p hp ↦ ?_
    · simpa [disjoint_comm] using hp
    · simpa [disjoint_comm] using hp
    · exact ((periodic hN hper hloc 𝔄.isClosed_closure).isLevel
        (Λ := T p.1 ∪ T p.2) hP).proj_mul_inv_mul_proj_of_disjoint
        (fun Z X _ ↦ average_primitive hN hper X) subset_union_right
        (mem_filter.mp hp).2 (𝔄.region_le_closure _ (hh p.1)) (𝔄.region_le_closure _ (hh p.2))
  have h3 : X = 0 := by
    have h4 : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rw 1 [h2]; exact neg_add_cancel X
    exact (smul_eq_zero_iff_right two_ne_zero).mp h4
  rw [h1, ← sum_filter_add_sum_filter_not univ fun p : ι × ι ↦ Disjoint (T p.1) (T p.2), ← hX,
    h3, zero_add]

variable (hN : IsSelfAdjoint N) (hs : star (gather T h) = gather T h) (hl : 0 < lam)
  (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
  (hh : ∀ i, h i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
  (hn : 0 < n) (hJ0 : 0 ≤ J)
  (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
  (hlam : n * energyScale J κ₀ κ' ≤ lam)
include hN hs hl hper hloc hh hT hκ' hκ hn hJ0 hJ hlam

/-- **The effective Hamiltonian of a finite family of local terms to second order, uniformly in the
size of the system.** Under the hypotheses of `ManyBody.exists_isEffectiveHamiltonian` the effective
Hamiltonian has the second order `- λ⁻¹ P H R H P` on every eigenspace of `N`, with an error
`(5 / 8) n (λ₁ / λ)² J` in the norm per site. -/
theorem exists_isSecondOrderEffectiveHamiltonian :
    ∃ Y D' V' K, IsSecondOrderEffectiveHamiltonian 𝔄 N T h lam κ₀ κ' J n Y D' V' K := by
  set H := gather T h with hHdef
  have hH : IsLocal 𝔄.closure H := isLocal_gather fun i ↦ 𝔄.region_le_closure _ (hh i)
  have hcl := 𝔄.isClosed_closure
  set C := CommutatorSolution.periodic hN hper hloc hcl with hCdef
  have hE := isEffectiveHamiltonian_periodic hN hs hl hper hloc hh hT hκ' hκ hn hJ0 hJ hlam
  have ht : ∑ i, h i = totalOn univ H := by rw [totalOn_univ, total_gather]
  have hav : (gather T fun i ↦ average N (h i)) = fun Z ↦ C.diag Z (H Z) := funext fun Z ↦
    (map_sum (average N) _ _).symm
  have hKl : IsLocal 𝔄.closure (C.secondPot lam H) := fun Z ↦ C.diag_mem <| by
    have h1 : IsLocal 𝔄.closure (C.offDiagPot lam H 0) := fun Z ↦
      sub_mem (hH Z) (C.diag_mem (hH Z))
    refine IsLocal.adPot (fun Z ↦ ?_) (fun Z ↦ add_mem (C.diag_mem (hH Z)) ?_) Z
    · change lam⁻¹ • C.prim Z _ ∈ _
      rw [← Complex.coe_smul]
      exact (𝔄.closure.region Z).smul_mem (C.prim_mem (h1 Z)) _
    · change (1 / 2 : ℝ) • C.offDiagPot lam H 0 Z ∈ _
      rw [← Complex.coe_smul]
      exact (𝔄.closure.region Z).smul_mem (h1 Z) _
  have hK1 : localNorm κ' (C.diagPot lam H n - (gather T fun i ↦ average N (h i)) -
      C.secondPot lam H) ≤ 5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J := by
    rw [hav]
    exact C.localNorm_diagPot_sub_secondPot_le_of_terms hl hκ' hκ hn hJ0 hJ hlam
  have hK2 : ∀ {q : ℂ} {P R : A}, IsReducedResolvent P N q R →
      P * total (C.secondPot lam H) * P =
        -(lam⁻¹ • (P * (∑ i, h i) * R * (∑ i, h i) * P)) := fun hP ↦ by
    rw [ht, ← totalOn_univ]
    exact (C.isLevel (Λ := univ) hP).proj_mul_totalOn_secondPot_mul_proj
      (fun Z X _ ↦ average_primitive hN hper X) hH
  refine ⟨_, _, _, C.secondPot lam H, ⟨hE, hKl, fun Z ↦ ?_, hK1, hK2, fun {q P R} hP ↦ ?_⟩⟩
  · exact commute_average_self _ hper
  · have hPs : IsSelfAdjoint P := hP.isSelfAdjoint_proj hN <|
      by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    refine Eq.trans_le (congrArg _ ?_) ((C.isLevel (Λ := univ) hP).norm_effective_mul_proj_sub_le
      hcl (fun Z X ↦ average_primitive hN hper X) hl (fun i ↦ 𝔄.region_le_closure _ (hh i)) hT hκ'
      hκ hn hJ0 hJ hlam hPs)
    rw [hE.conj_eq, add_assoc, add_mul, smul_mul_assoc, hP.mul_proj, Complex.coe_smul, smul_smul]
    abel

omit hs hT hκ' hκ hn hJ0 hJ hlam hl hh in
/-- **The effective Hamiltonian on an eigenspace of `N` for a Hamiltonian `H₀ + Σ_j W_j` with
`[N, H₀] = 0`**, `H₀ = Σ_i h_i`: up to `2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J` per site it is
`λ q + H₀ + P W P - λ⁻¹ Σ_{j, k} P W_j R W_k P` with the sum over the pairs of terms whose supports
meet. -/
theorem IsSecondOrderEffectiveHamiltonian.norm_conj_mul_proj_sub_le_of_commute {ι' : Type*}
    [Fintype ι'] {T' : ι' → Finset V} {W : ι' → A} {Y : A} {D' V' K : Finset V → A}
    (H : IsSecondOrderEffectiveHamiltonian 𝔄 N (Sum.elim T T') (Sum.elim h W) lam κ₀ κ' J n
      Y D' V' K)
    (hW : ∀ j, W j ∈ 𝔄.region (T' j)) (hc : Commute N (∑ i, h i)) {q : ℝ} {P R : A}
    (hP : IsReducedResolvent P N q R) :
    ‖Y * (lam • N + (∑ i, h i + ∑ j, W j)) * star Y * P -
      ((lam * q) • P + (∑ i, h i) * P + P * (∑ j, W j) * P -
        lam⁻¹ • ∑ p : ι' × ι' with ¬Disjoint (T' p.1) (T' p.2), P * W p.1 * R * W p.2 * P)‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * J) +
        5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have h1 := H.norm_conj_mul_proj_sub_le hP
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h1
  rw [hP.second_order_of_commute hc, proj_mul_sum_mul_inv_mul_sum_mul_proj hN hper hloc hW hP,
    mul_add P, add_mul (P * _), (hP.commute_proj hc).eq, mul_assoc _ P P,
    hP.isIdempotentElem.eq, ← add_assoc ((lam * q) • P)] at h1
  exact h1

end Terms

end ManyBody
