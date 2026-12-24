/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.FourthOrder
import LGTLean.Net.LocalSchriefferWolff.KernelSecondOrder

/-!
# The fourth order on an eigenspace of the leading term

Let `λ N + F + H` be a sum of local terms on a finite set of sites, where `N` has integer spectrum,
`F` commutes with `N`, and
```
H = D + a + b,    [N, D] = 0,    [N, a] = a,    [N, b] = - b,
```
so that `a` creates one excitation and `b` removes one. Let `P` be a projection onto states without
excitations: `N P = P N = q P`, `b P = 0`, `P a = 0`, `[P, D] = 0`. On this subspace the orders two
to four of the effective Hamiltonian for `D + a + b` are
```
- λ⁻¹ b a + λ⁻² (b D a - (D b a + b a D) / 2) + λ⁻³ ([b, D] [a, D] + b a b a - b b a a / 2)
```
(`ManyBody.ladderFourth`, `ManyBody.CommutatorSolution.proj_mul_totalOn_fourthPot_mul_proj`). If
the terms of `F` have the strength `J₀` at a site and those of `H` the strength `J₁`, and
`J = J₀ + J₁`, then
```
‖Y (λ N + F + H) Y* P - (λ q + F + D + ladderFourth) P‖
  ≤ |V| (2^{-n} · 2 J + (1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀)
```
for `n ≥ 2` and `λ ≥ n λ₁` (`ManyBody.IsFourthOrderEffectiveHamiltonian`). Terms `F` of the size of
the fourth order therefore enter unchanged, up to the sixth order. The bound is per site and
uniform in the size of the system.

The products `b a` in the formula are over the whole system, but the operator is a sum of local
terms: it is the compression of the operator of the potential `K`, whose terms are commutators.

This file mentions no gauge theory and belongs in QICLean.

Source of the transformation: arXiv:1509.05386, lines 777–813 and 950–1050. The statement on the
fourth order is ours.

## Main definitions

* `ManyBody.HasCharge N k X` — `[N, X] = k X`.
* `ManyBody.ladderFourth lam D a b` — the operator displayed above.
* `ManyBody.IsFourthOrderEffectiveHamiltonian` — an effective Hamiltonian with its fourth order.

## Main results

* `ManyBody.proj_mul_ladder_mul_proj` — the identity in an algebra.
* `ManyBody.CommutatorSolution.proj_mul_totalOn_fourthPot_mul_proj` — the local potential on the
  subspace.
* `ManyBody.exists_isFourthOrderEffectiveHamiltonian` — the theorem.
-/

open NormedSpace Finset

namespace ManyBody

open LGT

/-! ### Operators that change the charge by a number -/

section Charge

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The operator `X` changes the value of `N` by `k`: `[N, X] = k X`. -/
def HasCharge (N : A) (k : ℂ) (X : A) : Prop :=
  ⁅N, X⁆ = k • X

namespace HasCharge

variable {N X Y : A} {k l q : ℂ}

theorem of_commute (h : Commute N X) : HasCharge N 0 X := by
  rw [HasCharge, zero_smul, Ring.lie_def, h.eq, sub_self]

theorem commute (h : HasCharge N 0 X) : Commute N X := by
  rw [HasCharge, zero_smul, Ring.lie_def, sub_eq_zero] at h
  exact h

protected theorem mul (hX : HasCharge N k X) (hY : HasCharge N l Y) :
    HasCharge N (k + l) (X * Y) := by
  rw [HasCharge, Ring.lie_def] at *
  calc N * (X * Y) - X * Y * N = (N * X - X * N) * Y + X * (N * Y - Y * N) := by noncomm_ring
    _ = _ := by rw [hX, hY, smul_mul_assoc, mul_smul_comm, add_smul]

protected theorem sub (hX : HasCharge N k X) (hY : HasCharge N k Y) : HasCharge N k (X - Y) := by
  rw [HasCharge, Ring.lie_def] at *
  rw [smul_sub, ← hX, ← hY]
  noncomm_ring

protected theorem smul (hX : HasCharge N k X) (z : ℂ) : HasCharge N k (z • X) := by
  rw [HasCharge, Ring.lie_def] at *
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hX, smul_comm]

protected theorem lie (hX : HasCharge N k X) (hY : HasCharge N l Y) :
    HasCharge N (k + l) ⁅X, Y⁆ := by
  rw [Ring.lie_def]
  exact (hX.mul hY).sub (add_comm l k ▸ hY.mul hX)

/-- An operator that changes the charge has no matrix elements within an eigenspace. -/
theorem proj_mul_proj_eq_zero {P : A} (hX : HasCharge N k X) (hk : k ≠ 0) (h1 : N * P = q • P)
    (h2 : P * N = q • P) : P * X * P = 0 := by
  have h3 : k • (P * X * P) = 0 := by
    calc k • (P * X * P) = P * (N * X - X * N) * P := by
          rw [← Ring.lie_def, hX, mul_smul_comm, smul_mul_assoc]
      _ = P * N * X * P - P * X * (N * P) := by noncomm_ring
      _ = 0 := by rw [h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, sub_self]
  exact (smul_eq_zero_iff_right hk).mp h3

end HasCharge

/-- **The orders two to four** of the effective Hamiltonian for `λ N + D + a + b` on the states
without excitations, where `a` creates one excitation and `b` removes one. -/
noncomputable def ladderFourth (lam : ℝ) (D a b : A) : A :=
  -((lam : ℂ)⁻¹ • (b * a)) +
    ((lam : ℂ)⁻¹ ^ 2) • (b * D * a - (1 / 2 : ℂ) • (D * b * a + b * a * D)) +
    ((lam : ℂ)⁻¹ ^ 3) • (⁅b, D⁆ * ⁅a, D⁆ + b * a * b * a - (1 / 2 : ℂ) • (b * b * a * a))

variable {N P D a b : A} {q : ℂ}

section Bracket

variable (X Y Z : A) (z : ℂ)

omit [Algebra ℂ A] in
private theorem ring_sub_lie : ⁅X - Y, Z⁆ = ⁅X, Z⁆ - ⁅Y, Z⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

omit [Algebra ℂ A] in
private theorem ring_lie_sub : ⁅Z, X - Y⁆ = ⁅Z, X⁆ - ⁅Z, Y⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

private theorem ring_smul_lie : ⁅z • X, Y⁆ = z • ⁅X, Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem ring_lie_smul : ⁅X, z • Y⁆ = z • ⁅X, Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem ring_lie_two : ⁅X - Y, X + Y⁆ = (2 : ℂ) • ⁅X, Y⁆ := by
  rw [two_smul]
  simp only [Ring.lie_def]
  noncomm_ring

end Bracket

section Identity

variable (h1 : N * P = q • P) (h2 : P * N = q • P) (hD : Commute N D) (hDP : Commute P D)
  (ha : HasCharge N 1 a) (hb : HasCharge N (-1) b) (hbP : b * P = 0) (hPa : P * a = 0)

include hbP hPa

private theorem second_v : P * ⁅a - b, a + b⁆ * P = (2 : ℂ) • -(P * (b * a) * P) := by
  have hr : ∀ X : A, X * b * P = 0 := fun X ↦ by rw [mul_assoc, hbP, mul_zero]
  rw [two_smul]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, hPa, hr, zero_mul]
  abel

include hDP

private theorem third_d : P * ⁅a - b, ⁅a - b, D⁆⁆ * P =
    (2 : ℂ) • (P * (b * D * a) * P - (1 / 2 : ℂ) • (P * (D * b * a + b * a * D) * P)) := by
  have hr : ∀ X : A, X * b * P = 0 := fun X ↦ by rw [mul_assoc, hbP, mul_zero]
  have hr' : ∀ X : A, X * P * a = 0 := fun X ↦ by rw [mul_assoc, hPa, mul_zero]
  have hd : ∀ X : A, X * D * P = X * P * D := fun X ↦ by rw [mul_assoc, ← hDP.eq, mul_assoc]
  rw [smul_sub, smul_smul, mul_one_div_cancel two_ne_zero, one_smul, two_smul]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, hPa, hr, hDP.eq, hr',
    hd, zero_mul]
  abel

private theorem fourth_w : P * ⁅⁅a, D⁆ + ⁅b, D⁆, ⁅a, D⁆ - ⁅b, D⁆⁆ * P =
    (2 : ℂ) • (P * (⁅b, D⁆ * ⁅a, D⁆) * P) := by
  have h3 : P * ⁅a, D⁆ = 0 := by
    rw [Ring.lie_def, mul_sub, ← mul_assoc, ← mul_assoc, hPa, hDP.eq, mul_assoc D, hPa, zero_mul,
      mul_zero, sub_zero]
  have h4 : ⁅b, D⁆ * P = 0 := by
    rw [Ring.lie_def, sub_mul, mul_assoc, mul_assoc, hbP, ← hDP.eq, ← mul_assoc, hbP, zero_mul,
      mul_zero, sub_zero]
  generalize ⁅a, D⁆ = a' at *
  generalize ⁅b, D⁆ = b' at *
  have hr : ∀ X : A, X * b' * P = 0 := fun X ↦ by rw [mul_assoc, h4, mul_zero]
  rw [two_smul]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, h3, hr, zero_mul]
  abel

include h1 h2 ha hb

omit hDP in
private theorem fourth_v : P * ⁅a - b, ⁅a - b, ⁅a - b, a + b⁆⁆⁆ * P =
    (8 : ℂ) • (P * (b * a * b * a) * P - (1 / 2 : ℂ) • (P * (b * b * a * a) * P)) := by
  have hr : ∀ X : A, X * b * P = 0 := fun X ↦ by rw [mul_assoc, hbP, mul_zero]
  have hz1 : P * b * a * a * a * P = 0 := by
    simpa only [mul_assoc] using ((hb.mul (ha.mul (ha.mul ha))).proj_mul_proj_eq_zero
      (by norm_num) h1 h2)
  have hz2 : P * b * b * b * a * P = 0 := by
    simpa only [mul_assoc] using ((hb.mul (hb.mul (hb.mul ha))).proj_mul_proj_eq_zero
      (by norm_num) h1 h2)
  have h8 : (8 : ℂ) • (P * (b * a * b * a) * P - (1 / 2 : ℂ) • (P * (b * b * a * a) * P)) =
      (8 : ℕ) • (P * (b * a * b * a) * P) - (4 : ℕ) • (P * (b * b * a * a) * P) := by
    rw [smul_sub, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  rw [h8]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, hPa, hr, hz1, hz2,
    zero_mul]
  abel

include hD

/-- **The orders two to four on the states without excitations**, as an identity in an algebra: the
left side is the compression of `[S, V] / 2 + [S, D] + ad_S² (D / 2 + V / 3) + ad_S³ (D / 6 + V / 8)
+ [λ⁻¹ 𝒮(V'), V'] / 2` with `V = a + b`, `S = λ⁻¹ (a - b)` and `V' = λ⁻¹ [a - b, D]`. -/
theorem proj_mul_ladder_mul_proj (lam : ℝ) {S : A} (hS : S = (lam : ℂ)⁻¹ • (a - b)) :
    P * (⁅S, D⁆ + (1 / 2 : ℂ) • ⁅S, a + b⁆ +
        ((1 / 2 : ℂ) • ⁅S, ⁅S, D⁆⁆ + (1 / 3 : ℂ) • ⁅S, ⁅S, a + b⁆⁆) +
        ((1 / 6 : ℂ) • ⁅S, ⁅S, ⁅S, D⁆⁆⁆ + (1 / 8 : ℂ) • ⁅S, ⁅S, ⁅S, a + b⁆⁆⁆) +
        (1 / 2 : ℂ) • ⁅((lam : ℂ)⁻¹ ^ 2) • (⁅a, D⁆ + ⁅b, D⁆), (lam : ℂ)⁻¹ • (⁅a, D⁆ - ⁅b, D⁆)⁆) *
      P = P * ladderFourth lam D a b * P := by
  have hD0 := HasCharge.of_commute hD
  have hz : ∀ {k : ℂ} {X : A}, HasCharge N k X → k ≠ 0 → P * X * P = 0 := fun h hk ↦
    h.proj_mul_proj_eq_zero hk h1 h2
  have e1 : P * ⁅a - b, D⁆ * P = 0 := by
    rw [ring_sub_lie, mul_sub, sub_mul, hz (ha.lie hD0) (by norm_num),
      hz (hb.lie hD0) (by norm_num), sub_zero]
  have e2 : P * ⁅a - b, ⁅a - b, a + b⁆⁆ * P = 0 := by
    have h4 := ha.lie hb
    rw [ring_lie_two, ring_lie_smul, ring_sub_lie, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      hz (ha.lie h4) (by norm_num), hz (hb.lie h4) (by norm_num), sub_zero, smul_zero]
  have e3 : P * ⁅a - b, ⁅a - b, ⁅a - b, D⁆⁆⁆ * P = 0 := by
    simp only [ring_sub_lie, ring_lie_sub, mul_sub, sub_mul]
    rw [hz (ha.lie (ha.lie (ha.lie hD0))) (by norm_num),
      hz (ha.lie (ha.lie (hb.lie hD0))) (by norm_num),
      hz (ha.lie (hb.lie (ha.lie hD0))) (by norm_num),
      hz (ha.lie (hb.lie (hb.lie hD0))) (by norm_num),
      hz (hb.lie (ha.lie (ha.lie hD0))) (by norm_num),
      hz (hb.lie (ha.lie (hb.lie hD0))) (by norm_num),
      hz (hb.lie (hb.lie (ha.lie hD0))) (by norm_num),
      hz (hb.lie (hb.lie (hb.lie hD0))) (by norm_num)]
    simp
  have e4 := second_v hbP hPa
  have e5 := fourth_v h1 h2 ha hb hbP hPa
  have e6 := third_d hDP hbP hPa
  have e7 := fourth_w hDP hbP hPa
  subst hS
  have hs : ∀ (z : ℂ) (X : A), P * (z • X) * P = z • (P * X * P) := fun z X ↦ by
    rw [mul_smul_comm, smul_mul_assoc]
  have ht : ∀ X Y : A, P * (X + Y) * P = P * X * P + P * Y * P := fun X Y ↦ by
    rw [mul_add, add_mul]
  have hu : ∀ X Y : A, P * (X - Y) * P = P * X * P - P * Y * P := fun X Y ↦ by
    rw [mul_sub, sub_mul]
  simp only [ladderFourth, ring_smul_lie, ring_lie_smul, ht, hu, hs, e1, e2, e3, e4, e5, e6, e7,
    mul_neg, neg_mul]
  module

end Identity

end Charge

/-! ### The local potential of the fourth order -/

open Potential CommutatorSolution PeriodicAverage

section Kernel

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M lam : ℝ} {q : ℂ} {Λ : Finset V}

namespace LocalBlockSplitting

variable (C : LocalBlockSplitting 𝔄 N c M)

omit [DecidableEq V] in
/-- `P 𝒟(X) P = P X P` for every `P` within an eigenspace of `N`. -/
theorem proj_mul_diag_mul_proj' {P X : A} (h1 : N Λ * P = q • P) (h2 : P * N Λ = q • P)
    (hX : X ∈ 𝔄.region Λ) : P * C.diag Λ X * P = P * X * P := by
  have h3 : P * (C.prim Λ X * N Λ - N Λ * C.prim Λ X) * P = 0 := by
    calc _ = P * C.prim Λ X * (N Λ * P) - P * N Λ * C.prim Λ X * P := by noncomm_ring
      _ = 0 := by
        rw [h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, sub_self]
  rwa [← Ring.lie_def, C.lie_prim (Finset.Subset.refl Λ) hX, mul_sub, sub_mul, sub_eq_zero] at h3

variable {C} (hC : C.IsReduced)
include hC

omit [DecidableEq V] in
/-- `𝒟` is the identity on the operators that commute with `N`. -/
theorem diag_of_commute {X : A} (hX : X ∈ 𝔄.region Λ) (h : Commute (N Λ) X) : C.diag Λ X = X := by
  have h1 : ⁅N Λ, X⁆ = 0 := by rw [Ring.lie_def, h.eq, sub_self]
  have h2 := hC.prim_lie hX (by rw [h1]; exact zero_mem _)
  rw [h1, map_zero] at h2
  exact (sub_eq_zero.mp h2.symm).symm

end LocalBlockSplitting

namespace CommutatorSolution

variable {C : CommutatorSolution 𝔄 N c M} (hC : C.IsReduced)
include hC

omit [DecidableEq V] in
/-- `𝒟(X) = 0` if `[N, X] = k X` with `k ≠ 0`. -/
theorem diag_of_hasCharge {k : ℂ} (hk : k ≠ 0) {X : A} (hX : X ∈ 𝔄.region Λ)
    (h : HasCharge (N Λ) k X) : C.diag Λ X = 0 := by
  have h0 : ⁅N Λ, X⁆ ∈ 𝔄.region Λ := h ▸ (𝔄.region Λ).smul_mem hX k
  have h3 := diag_lie hC hX h0
  rw [h, map_smul] at h3
  exact (smul_eq_zero_iff_right hk).mp h3

omit [DecidableEq V] in
/-- `𝒮(X) = X / k` if `[N, X] = k X` with `k ≠ 0`. -/
theorem prim_of_hasCharge {k : ℂ} (hk : k ≠ 0) {X : A} (hX : X ∈ 𝔄.region Λ)
    (h : HasCharge (N Λ) k X) : C.prim Λ X = k⁻¹ • X := by
  have h0 : ⁅N Λ, X⁆ ∈ 𝔄.region Λ := h ▸ (𝔄.region Λ).smul_mem hX k
  have h1 := hC.prim_lie hX h0
  rw [diag_of_hasCharge hC hk hX h, sub_zero, h, map_smul] at h1
  rw [eq_inv_smul_iff₀ hk, h1]

/-- **The fourth-order potential on the states without excitations**: if the operators of the two
potentials in the region are `D₀` and `a + b`, where `a` creates one excitation and `b` removes one,
the operator of `F(D, V)` is `ManyBody.ladderFourth` between the states of `P`. -/
theorem proj_mul_totalOn_fourthPot_mul_proj {D Ψ : Finset V → A} (hD : IsLocal 𝔄 D)
    (hΨ : IsLocal 𝔄 Ψ) {D₀ a b P : A} (hD₀ : totalOn Λ D = D₀) (hab : totalOn Λ Ψ = a + b)
    (hDN : Commute (N Λ) D₀) (ham : a ∈ 𝔄.region Λ) (hbm : b ∈ 𝔄.region Λ)
    (ha : HasCharge (N Λ) 1 a) (hb : HasCharge (N Λ) (-1) b)
    (h1 : N Λ * P = q • P) (h2 : P * N Λ = q • P) (hDP : Commute P D₀) (hbP : b * P = 0)
    (hPa : P * a = 0) :
    P * totalOn Λ (C.fourthPot lam D Ψ) * P = P * ladderFourth lam D₀ a b * P := by
  have hD0 := HasCharge.of_commute hDN
  have htot : ∀ {Φ : Finset V → A}, IsLocal 𝔄 Φ → totalOn Λ Φ ∈ 𝔄.region Λ := fun h ↦
    sum_mem fun Z hZ ↦ 𝔄.mem_region_of_subset (mem_powerset.mp hZ) (h Z)
  have hlie : ∀ {X Y : A}, X ∈ 𝔄.region Λ → Y ∈ 𝔄.region Λ → ⁅X, Y⁆ ∈ 𝔄.region Λ := fun h h' ↦ by
    rw [Ring.lie_def]
    exact sub_mem (mul_mem h h') (mul_mem h' h)
  have hDm : D₀ ∈ 𝔄.region Λ := hD₀ ▸ htot hD
  -- The generators.
  have hgen : ∀ {Φ : Finset V → A} {x y : A}, IsLocal 𝔄 Φ → x ∈ 𝔄.region Λ → y ∈ 𝔄.region Λ →
      HasCharge (N Λ) 1 x → HasCharge (N Λ) (-1) y → ∀ z : ℂ, totalOn Λ Φ = z • (x + y) →
      totalOn Λ (C.gen lam Φ) = ((lam : ℂ)⁻¹ * z) • (x - y) := by
    intro Φ x y hΦ hxm hym hx hy z h
    have h3 : totalOn Λ (C.gen lam Φ) = (lam : ℂ)⁻¹ • C.prim Λ (totalOn Λ Φ) := by
      rw [prim_totalOn hC hΦ, totalOn, totalOn, smul_sum]
      refine sum_congr rfl fun Z _ ↦ ?_
      rw [← Complex.ofReal_inv, Complex.coe_smul]
      rfl
    rw [h3, h, map_smul, map_add, prim_of_hasCharge hC one_ne_zero hxm hx,
      prim_of_hasCharge hC (neg_ne_zero.mpr one_ne_zero) hym hy, mul_smul]
    module
  set S := totalOn Λ (C.gen lam Ψ) with hS
  have hSe : S = (lam : ℂ)⁻¹ • (a - b) := by
    simpa using hgen hΨ ham hbm ha hb 1 (by rw [hab, one_smul])
  have hSl : IsLocal 𝔄 (C.gen lam Ψ) := C.isLocal_gen hΨ
  -- The terms of the first step.
  have hre : ∀ (r : ℝ) (Φ : Finset V → A), totalOn Λ (r • Φ) = (r : ℂ) • totalOn Λ Φ := fun r Φ ↦ by
    simp only [totalOn, Pi.smul_apply, smul_sum, Complex.coe_smul]
  have htl := C.isLocal_truncTerms (lam := lam) hD hΨ
  have ht : ∀ k, totalOn Λ (C.truncTerms lam D Ψ k) = ∑ m ∈ Ico 1 k,
      ((((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (fun Y ↦ ⁅S, Y⁆)^[m] D₀ +
        ((LocalSplitting.gapCoeff m : ℝ) : ℂ) • (fun Y ↦ ⁅S, Y⁆)^[m] (a + b)) := fun k ↦ by
    have h3 : ∀ Φ : ℕ → Finset V → A, totalOn Λ (∑ m ∈ Ico 1 k, Φ m) =
        ∑ m ∈ Ico 1 k, totalOn Λ (Φ m) := fun Φ ↦ by
      simp only [totalOn, Finset.sum_apply]
      exact sum_comm
    rw [LocalSplitting.truncTerms, h3]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [totalOn_add, hre, hre, totalOn_iterate_adPot hSl hD, totalOn_iterate_adPot hSl hΨ, hD₀, hab]
  have hc : LocalSplitting.gapCoeff 1 = 1 / 2 ∧ LocalSplitting.gapCoeff 2 = 1 / 3 ∧
      LocalSplitting.gapCoeff 3 = 1 / 8 := by
    norm_num [LocalSplitting.gapCoeff, Nat.factorial]
  have ht4 : totalOn Λ (C.truncTerms lam D Ψ 4) = ⁅S, D₀⁆ + (1 / 2 : ℂ) • ⁅S, a + b⁆ +
      ((1 / 2 : ℂ) • ⁅S, ⁅S, D₀⁆⁆ + (1 / 3 : ℂ) • ⁅S, ⁅S, a + b⁆⁆) +
      ((1 / 6 : ℂ) • ⁅S, ⁅S, ⁅S, D₀⁆⁆⁆ + (1 / 8 : ℂ) • ⁅S, ⁅S, ⁅S, a + b⁆⁆⁆) := by
    rw [ht, sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num),
      sum_Ico_succ_top (by norm_num), Ico_self, sum_empty, zero_add, hc.1, hc.2.1, hc.2.2]
    norm_num [Nat.factorial]
  -- The off-diagonal part after the first step.
  have hmidl := C.isLocal_middlePot (lam := lam) hD hΨ
  have hmid : totalOn Λ (C.middlePot lam D Ψ) = (lam : ℂ)⁻¹ • (⁅a, D₀⁆ + -⁅b, D₀⁆) := by
    have h3 : totalOn Λ (C.middlePot lam D Ψ) = totalOn Λ (C.truncTerms lam D Ψ 2) -
        C.diag Λ (totalOn Λ (C.truncTerms lam D Ψ 2)) := by
      rw [diag_totalOn hC (htl 2), totalOn, totalOn, totalOn, ← sum_sub_distrib]
      rfl
    have h4 : totalOn Λ (C.truncTerms lam D Ψ 2) =
        (lam : ℂ)⁻¹ • (⁅a, D₀⁆ - ⁅b, D₀⁆ + ⁅a, b⁆) := by
      rw [ht, sum_Ico_succ_top (by norm_num), Ico_self, sum_empty, zero_add, hc.1]
      simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, inv_one, Complex.ofReal_one,
        one_smul]
      rw [hSe, ring_smul_lie, ring_smul_lie, ring_lie_two, ring_sub_lie]
      push_cast
      module
    have h5 : C.diag Λ ⁅a, b⁆ = ⁅a, b⁆ := LocalBlockSplitting.diag_of_commute hC (hlie ham hbm)
      (HasCharge.commute (by simpa using ha.lie hb))
    rw [h3, h4, map_smul, map_add, map_sub, h5, diag_of_hasCharge hC
      (by norm_num) (hlie ham hDm) (ha.lie hD0), diag_of_hasCharge hC
      (by norm_num) (hlie hbm hDm) (hb.lie hD0)]
    module
  have hgm : totalOn Λ (C.gen lam (C.middlePot lam D Ψ)) =
      ((lam : ℂ)⁻¹ ^ 2) • (⁅a, D₀⁆ + ⁅b, D₀⁆) := by
    rw [hgen hmidl (hlie ham hDm) (neg_mem (hlie hbm hDm)) (by simpa using ha.lie hD0) ?_ _ hmid,
      sub_neg_eq_add, sq]
    have h3 := (hb.lie hD0).smul (-1)
    simpa using h3
  have hall := C.isLocal_truncTerms_add (lam := lam) hD hΨ
  have h3 : totalOn Λ (C.fourthPot lam D Ψ) = C.diag Λ (totalOn Λ (C.truncTerms lam D Ψ 4 +
      (1 / 2 : ℝ) • adPot (C.gen lam (C.middlePot lam D Ψ)) (C.middlePot lam D Ψ))) :=
    (diag_totalOn hC hall).symm
  rw [h3, C.proj_mul_diag_mul_proj' h1 h2 (htot hall), totalOn_add, ht4, hre,
    totalOn_adPot (C.isLocal_gen hmidl) hmidl, hgm, hmid, ← sub_eq_add_neg,
    ← proj_mul_ladder_mul_proj h1 h2 hDN hDP ha hb hbP hPa lam hSe]
  push_cast
  rfl

end CommutatorSolution

omit [DecidableEq V] in
/-- The components `D`, `a`, `b` of an element `D + a + b` of `𝔄(Λ)` that change the charge by `0`,
`1` and `- 1` belong to `𝔄(Λ)`. -/
theorem IsLocallyGenerated.mem_region_of_hasCharge {N D a b : A} (hloc : IsLocallyGenerated 𝔄 N)
    (hD : Commute N D) (ha : HasCharge N 1 a) (hb : HasCharge N (-1) b)
    (h : D + a + b ∈ 𝔄.region Λ) :
    D ∈ 𝔄.region Λ ∧ a ∈ 𝔄.region Λ ∧ b ∈ 𝔄.region Λ := by
  obtain ⟨M, hM, hMN⟩ := hloc Λ
  have hlie : ∀ {X : A}, X ∈ 𝔄.region Λ → ⁅N, X⁆ ∈ 𝔄.region Λ := fun hX ↦ by
    have h3 := (hMN _ hX).eq
    rw [mul_sub, sub_mul, sub_eq_sub_iff_sub_eq_sub] at h3
    rw [Ring.lie_def, ← neg_sub, h3]
    exact neg_mem (sub_mem (mul_mem hX hM) (mul_mem hM hX))
  have hD0 := HasCharge.of_commute hD
  have hl1 : ⁅N, D + a + b⁆ = a - b := by
    calc ⁅N, D + a + b⁆ = ⁅N, D⁆ + ⁅N, a⁆ + ⁅N, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
      _ = a - b := by rw [hD0, ha, hb]; module
  have hl2 : ⁅N, a - b⁆ = a + b := by rw [ring_lie_sub, ha, hb]; module
  have hm1 := hlie h
  rw [hl1] at hm1
  have hm2 := hlie hm1
  rw [hl2] at hm2
  have ham : a ∈ 𝔄.region Λ := by
    have h3 := (𝔄.region Λ).smul_mem (add_mem hm2 hm1) (1 / 2 : ℂ)
    rwa [show (1 / 2 : ℂ) • (a + b + (a - b)) = a by module] at h3
  refine ⟨?_, ham, ?_⟩
  · have h3 := sub_mem h hm2
    rwa [add_assoc, add_sub_cancel_right] at h3
  · have h3 := sub_mem hm2 ham
    rwa [add_sub_cancel_left] at h3

end Kernel

/-! ### Two families of local terms -/

section Terms

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
  {N : A} {ι ι' : Type*} [Fintype ι] [Fintype ι'] {T : ι → Finset V} {T' : ι' → Finset V}
  {f : ι → A} {h : ι' → A} {κ₀ κ' lam J₀ J₁ : ℝ} {n : ℕ}

/-- **An effective Hamiltonian with its fourth order** for `λ N + Σ_i f_i + Σ_j h_j`, where the
`f_i` commute with `N`: an effective Hamiltonian `λ N + D̂ + V̂` for all the terms, and a local
potential `K` with the properties below. Here `J₀` and `J₁` are the strengths of the two families at
a site and `λ₁ = 60 π e^{-κ'} (J₀ + J₁) / (κ₀ - κ')`. -/
structure IsFourthOrderEffectiveHamiltonian (𝔄 : LocalNet ℂ V A) (N : A) (T : ι → Finset V)
    (T' : ι' → Finset V) (f : ι → A) (h : ι' → A) (lam κ₀ κ' J₀ J₁ : ℝ) (n : ℕ) (Y : A)
    (D' V' K : Finset V → A) : Prop
    extends IsEffectiveHamiltonian 𝔄 N (Sum.elim T T') (Sum.elim f h) lam κ₀ κ' (J₀ + J₁) n
      Y D' V' where
  /-- `K_Z` is localized in `Z`. -/
  isLocal_fourth : IsLocal 𝔄.closure K
  /-- `[N, K_Z] = 0`. -/
  commute_fourth : ∀ Z, Commute N (K Z)
  /-- `D̂` is the average of the terms over the period of `N` plus `K`, up to
  `(1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀` per site. -/
  localNorm_diag_sub_fourth_le :
    localNorm κ' (D' - (gather T f + gather T' fun j ↦ average N (h j)) - K) ≤
      1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
        1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀
  /-- If `Σ_j h_j = D + a + b`, where `D` commutes with `N`, `a` creates one excitation and `b`
  removes one, the operator of `K` between states without excitations is
  `ManyBody.ladderFourth lam D a b`. -/
  proj_mul_total_mul_proj : ∀ {q : ℂ} {D a b P : A}, ∑ j, h j = D + a + b → Commute N D →
    HasCharge N 1 a → HasCharge N (-1) b → N * P = q • P → P * N = q • P → Commute P D →
    b * P = 0 → P * a = 0 → P * total K * P = P * ladderFourth lam D a b * P
  /-- **On the states without excitations** the Hamiltonian is unitarily equivalent to
  `λ q + Σ_i f_i + D + ladderFourth lam D a b`, up to
  `2^{-n} · 2 (J₀ + J₁) + (1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀` per site. The projection
  `P` need not be the one onto an eigenspace of `N`: it commutes with what commutes with `N` and
  with every symmetry of the terms, for example with the total number of particles. -/
  norm_conj_mul_proj_sub_le : ∀ {q : ℝ} {D a b P : A}, ∑ j, h j = D + a + b → Commute N D →
    HasCharge N 1 a → HasCharge N (-1) b → IsStarProjection P → N * P = (q : ℂ) • P →
    Commute P D → Commute P (∑ i, f i) →
    (∀ X, Commute N X → (∀ g, Commute g N → (∀ i, Commute g (f i)) → (∀ j, Commute g (h j)) →
      Commute g X) → Commute P X) → b * P = 0 → P * a = 0 →
    ‖Y * (lam • N + (∑ i, f i + ∑ j, h j)) * star Y * P -
      ((lam * q) • P + (∑ i, f i) * P + D * P + P * ladderFourth lam D a b * P)‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀))

/-- The two rates of the commutators from `κ₀` to the midpoint of `κ₀` and `κ'` and from there to
`κ'`, for the constant `c = π / 2` of the averages over a period. -/
private theorem stepRate_midpoint_mul_le {J κ₁ κ₂ : ℝ} (hl : 0 < lam) (hκ : κ' < κ₀) (hJ : 0 ≤ J)
    (h1 : κ₁ - κ₂ = (κ₀ - κ') / 2) (h2 : κ' ≤ κ₂) :
    1 * LocalSplitting.stepRate (Real.pi / 2) lam κ₁ κ₂ * (3 * J) ≤
      energyScale J κ₀ κ' / lam / 5 := by
  have h3 := sub_pos.mpr hκ
  have h4 := Real.pi_pos
  calc _ = 4 * (Real.pi / 2) * Real.exp (-κ₂) / (lam * ((κ₀ - κ') / 2)) * (3 * J) := by
        rw [LocalSplitting.stepRate, h1, one_mul]
    _ ≤ 4 * (Real.pi / 2) * Real.exp (-κ') / (lam * ((κ₀ - κ') / 2)) * (3 * J) := by gcongr
    _ = _ := by
        rw [energyScale]
        field_simp
        ring

variable (hN : IsSelfAdjoint N) (hs : star (gather (Sum.elim T T') (Sum.elim f h)) =
    gather (Sum.elim T T') (Sum.elim f h)) (hl : 0 < lam)
  (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
  (hf : ∀ i, f i ∈ 𝔄.region (T i)) (hh : ∀ j, h j ∈ 𝔄.region (T' j))
  (hfN : ∀ i, Commute N (f i)) (hT : ∀ i, (T i).Nonempty) (hT' : ∀ j, (T' j).Nonempty)
  (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀) (hJ₁ : 0 ≤ J₁)
  (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
  (hhJ : ∀ x, ∑ j with x ∈ T' j, Real.exp (κ₀ * #(T' j)) * ‖h j‖ ≤ J₁)
  (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam)
include hN hs hl hper hloc hf hh hfN hT hT' hκ' hκ hn hJ₀ hJ₁ hfJ hhJ hlam

/-- **The effective Hamiltonian of a finite family of local terms to fourth order, uniformly in the
size of the system**: for `n ≥ 2` and `λ ≥ n λ₁` there is an effective Hamiltonian of order `n` with
its fourth order. -/
theorem exists_isFourthOrderEffectiveHamiltonian :
    ∃ Y D' V' K, IsFourthOrderEffectiveHamiltonian 𝔄 N T T' f h lam κ₀ κ' J₀ J₁ n Y D' V' K := by
  set J := J₀ + J₁ with hJdef
  have hJ0 : 0 ≤ J := add_nonneg hJ₀ hJ₁
  have hn0 : 0 < n := two_pos.trans_le hn
  set F := gather T f with hFdef
  set G := gather T' h with hGdef
  set H := gather (Sum.elim T T') (Sum.elim f h) with hHdef
  have hFG : H = F + G := gather_sumElim T T' f h
  have hFl : IsLocal 𝔄.closure F := isLocal_gather fun i ↦ 𝔄.region_le_closure _ (hf i)
  have hGl : IsLocal 𝔄.closure G := isLocal_gather fun j ↦ 𝔄.region_le_closure _ (hh j)
  have hHl : IsLocal 𝔄.closure H := hFG ▸ hFl.add hGl
  have hcl := 𝔄.isClosed_closure
  set C := CommutatorSolution.periodic hN hper hloc hcl with hCdef
  have hC : C.IsReduced := isReduced_periodic hN hper hloc hcl
  have hJs : ∀ x, ∑ i with x ∈ Sum.elim T T' i,
      Real.exp (κ₀ * #(Sum.elim T T' i)) * ‖Sum.elim f h i‖ ≤ J := fun x ↦ by
    refine le_trans (le_of_eq ?_) (add_le_add (hfJ x) (hhJ x))
    rw [sum_filter, sum_filter, sum_filter, Fintype.sum_sum_type]
    congr!
  have hTs : ∀ i, (Sum.elim T T' i).Nonempty := by
    rintro (i | j)
    exacts [hT i, hT' j]
  have hE := isEffectiveHamiltonian_periodic hN hs hl hper hloc (Sum.rec hf hh) hTs hκ' hκ hn0 hJ0
    hJs hlam
  have hHn : localNorm κ₀ H ≤ J := localNorm_gather_le hJ0 hJs
  have hHf : HasFiniteNorm κ₀ H := .of_finite _ _ _
  have hsl := scale_div_le_protectionScale one_pos (by ring) C.toLocalSplitting H hκ hl hHf
  rw [one_mul] at hsl
  have hP : protectionScale H κ₀ κ' ≤ energyScale J κ₀ κ' := energyScale_mono hHn hκ
  have hsl' : C.scale H κ₀ κ' / lam ≤ energyScale J κ₀ κ' / lam :=
    hsl.trans (div_le_div_of_nonneg_right hP hl.le)
  have hlam' : n * C.scale H κ₀ κ' ≤ lam :=
    mul_scale_le_of_protectionScale one_pos (by ring) C.toLocalSplitting H hκ
      (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)).trans hlam) hHf
  have hes : 0 ≤ C.scale H κ₀ κ' / lam := div_nonneg (C.scale_nonneg hκ) hl.le
  have hH0 : H ∅ = 0 := gather_empty hTs _
  have hx1 : energyScale J κ₀ κ' / lam ≤ 1 := by
    rw [div_le_one hl]
    refine le_trans (le_mul_of_one_le_left ?_ (by exact_mod_cast hn0)) hlam
    exact (div_nonneg_iff.mp (hes.trans hsl')).elim And.left fun h ↦ absurd h.2 hl.not_ge
  -- The parts of the two potentials.
  have hFd : ∀ Z, C.diag Z (F Z) = F Z := fun Z ↦
    LocalBlockSplitting.diag_of_commute hC (hFl Z) (Commute.sum_right _ _ _ fun i _ ↦ hfN i)
  set D₁ : Finset V → A := fun Z ↦ C.diag Z (G Z) with hD₁
  set Ψ : Finset V → A := fun Z ↦ G Z - C.diag Z (G Z) with hΨ
  have hD₁l : IsLocal 𝔄.closure D₁ := fun Z ↦ C.diag_mem (hGl Z)
  have hΨl : IsLocal 𝔄.closure Ψ := fun Z ↦ sub_mem (hGl Z) (C.diag_mem (hGl Z))
  have hHD : (fun Z ↦ C.diag Z (H Z)) = D₁ + F := by
    funext Z
    rw [hFG, Pi.add_apply, map_add, hFd, add_comm]
    rfl
  have hHΨ : (fun Z ↦ H Z - C.diag Z (H Z)) = Ψ := by
    funext Z
    simp only [hFG, hΨ, Pi.add_apply, map_add, hFd]
    abel
  have hFn : NormLE κ₀ F J₀ := normLE_gather .one fun x ↦ by simpa using hfJ x
  have hGn : NormLE κ₀ G J₁ := normLE_gather .one fun x ↦ by simpa using hhJ x
  have hDn : NormLE κ₀ D₁ J₁ := (hGn.of_norm_le_mul zero_le_one .one fun Z ↦
    C.norm_diag_le Z (G Z)).mono (one_mul _).le
  have hΨn : NormLE κ₀ Ψ (2 * J₁) := (C.normLE_sub_diag hGn .one).mono (by rw [mul_one])
  have hav : (F + gather T' fun j ↦ average N (h j)) = D₁ + F := by
    rw [add_comm]
    congr 1
    exact funext fun Z ↦ (map_sum (average N) _ _).symm
  set K := C.fourthPot lam D₁ Ψ with hK
  -- The error.
  have hΦ : NormLE κ' (C.diagPot lam H n - (F + gather T' fun j ↦ average N (h j)) - K)
      (1 / 10 * n ^ 2 * (energyScale J κ₀ κ' / lam) ^ 4 * J₁ +
        1 / 10 * (energyScale J κ₀ κ' / lam) ^ 2 * J₀) := by
    have h1 := normLE_diagPot_sub_fourthPot hC hcl hHl hl hκ' hκ hn hlam' .one hHf
    rw [hHD, hHΨ] at h1
    have h2 := normLE_fourthPot_add_sub hC (κ₁ := κ' + (κ₀ - κ') / 2) (E := 3 * J)
      (x := energyScale J κ₀ κ' / lam) hl hκ' (by linarith) (by linarith) hΨl hFl hFd hDn hFn hΨn
      .one (by rw [hJdef]; linarith) hx1
      (stepRate_midpoint_mul_le hl hκ hJ0 (by ring) (by linarith))
      (stepRate_midpoint_mul_le hl hκ hJ0 (by ring) le_rfl)
    rw [hav]
    have h3 := h1.add h2 .one
    rw [show C.diagPot lam H n - (D₁ + F) - C.fourthPot lam (D₁ + F) Ψ +
      (C.fourthPot lam (D₁ + F) Ψ - C.fourthPot lam D₁ Ψ) = C.diagPot lam H n - (D₁ + F) - K by
        rw [hK]; abel] at h3
    refine h3.mono (add_le_add_left ?_ _)
    have h4 : localNorm κ₀ Ψ ≤ 2 * J₁ := hΨn.localNorm_le (by positivity)
    have h5 := localNorm_nonneg κ₀ Ψ
    calc _ ≤ 1 / 20 * n ^ 2 * (energyScale J κ₀ κ' / lam) ^ 4 * (2 * J₁) := by gcongr
      _ = _ := by ring
  have hKl : IsLocal 𝔄.closure K := C.isLocal_fourthPot hD₁l hΨl
  have hKt : ∀ {q : ℂ} {D a b P : A}, ∑ j, h j = D + a + b → Commute N D → HasCharge N 1 a →
      HasCharge N (-1) b → N * P = q • P → P * N = q • P → Commute P D → b * P = 0 → P * a = 0 →
      P * total K * P = P * ladderFourth lam D a b * P := by
    intro q D a b P hab hDN ha hb h1 h2 hDP hbP hPa
    have hGt : total G = D + a + b := by rw [hGdef, total_gather, hab]
    obtain ⟨hDm, ham, hbm⟩ := hloc.mem_region_of_hasCharge hDN ha hb (Λ := univ) <| by
      rw [← hGt, ← totalOn_univ]
      exact sum_mem fun Z _ ↦ 𝔄.closure.mem_region_of_subset (subset_univ Z) (hGl Z)
    have hdG : totalOn univ D₁ = D := by
      rw [← diag_totalOn hC hGl, totalOn_univ, hGt, map_add, map_add,
        LocalBlockSplitting.diag_of_commute hC hDm hDN, diag_of_hasCharge hC one_ne_zero ham ha,
        diag_of_hasCharge hC (neg_ne_zero.mpr one_ne_zero) hbm hb, add_zero, add_zero]
    have hdΨ : totalOn univ Ψ = a + b := by
      have h3 : totalOn univ Ψ = totalOn univ G - totalOn univ D₁ := by
        rw [totalOn, totalOn, totalOn, ← sum_sub_distrib]
      rw [h3, hdG, totalOn_univ, hGt]
      abel
    rw [← totalOn_univ]
    exact proj_mul_totalOn_fourthPot_mul_proj hC hD₁l hΨl hdG hdΨ hDN ham hbm ha hb h1 h2
      hDP hbP hPa
  refine ⟨_, _, _, K, ⟨hE, hKl, fun Z ↦ ?_, hΦ.localNorm_le (by positivity), hKt,
    fun {q D a b P} hab hDN ha hb hPs hP hDP hPf hPc hbP hPa ↦ ?_⟩⟩
  · exact commute_average_self _ hper
  · have h2 : P * N = (q : ℂ) • P := by
      have h3 := congrArg star hP
      rwa [star_mul, star_smul, hPs.isSelfAdjoint.star_eq, hN.star_eq, Complex.star_def,
        Complex.conj_ofReal] at h3
    have hK2 := hKt hab hDN ha hb hP h2 hDP hbP hPa
    set Y := C.rotationOn lam H univ n with hY
    set Φ := C.diagPot lam H n - (F + gather T' fun j ↦ average N (h j)) - K with hΦdef
    have hDtP : total (C.diagPot lam H n) * P = P * total (C.diagPot lam H n) * P := by
      have h1 : Commute P (total (C.diagPot lam H n)) :=
        Commute.sum_right _ _ _ fun Z _ ↦ hPc _ (hE.commute_diag Z) fun g hg hgf hgh ↦
          ((hE.commute g hg (Sum.rec hgf hgh)).2 Z).1
      rw [h1.eq, mul_assoc,
        hPs.isIdempotentElem.eq]
    have hDt : total (C.diagPot lam H n) = ∑ i, f i + total D₁ + total K + total Φ := by
      rw [← total_gather T f, total, total, total, total, total, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun Z _ ↦ ?_
      rw [hΦdef, hav, Pi.sub_apply, Pi.sub_apply, Pi.add_apply]
      abel
    have hz : ∀ {k : ℂ} {X : A}, HasCharge N k X → k ≠ 0 → P * X * P = 0 := fun h hk ↦
      h.proj_mul_proj_eq_zero hk hP h2
    have hPD : P * total D₁ * P = D * P := by
      have h3 : P * total D₁ * P = P * total G * P := by
        simp only [total, mul_sum, sum_mul]
        exact sum_congr rfl fun Z _ ↦ C.proj_mul_diag_mul_proj' hP h2 (hGl Z)
      rw [h3, hGdef, total_gather, hab, mul_add, mul_add, add_mul, add_mul, hz ha one_ne_zero,
        hz hb (neg_ne_zero.mpr one_ne_zero), add_zero, add_zero, hDP.eq, mul_assoc,
        hPs.isIdempotentElem.eq]
    have hPfP : P * (∑ i, f i) * P = (∑ i, f i) * P := by
      rw [hPf.eq, mul_assoc, hPs.isIdempotentElem.eq]
    have hΦ0 : Φ ∅ = 0 := by
      have h1 : K ∅ = 0 := by
        rw [hK, LocalSplitting.fourthPot]
        have h3 : ∀ m ∈ Ico 1 4, ∀ X, (adPot (C.gen lam Ψ))^[m] X ∅ = 0 := fun m hm X ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ico.mp hm).1
          rw [Function.iterate_succ_apply', adPot_empty]
        rw [Pi.add_apply, Pi.smul_apply, adPot_empty, smul_zero, add_zero,
          LocalSplitting.truncTerms, Finset.sum_apply, sum_eq_zero, map_zero]
        intro m hm
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h3 m hm, h3 m hm, smul_zero, smul_zero,
          add_zero]
      have h3 : D₁ ∅ = 0 := by
        change C.diag ∅ (gather T' h ∅) = 0
        rw [gather_empty hT', map_zero]
      rw [hΦdef, hav, Pi.sub_apply, Pi.sub_apply, C.diagPot_empty, hH0, map_zero, h1,
        Pi.add_apply, h3, hFdef, gather_empty hT, sub_zero, add_zero, sub_zero]
    have hΦn : ‖total Φ‖ ≤ Fintype.card V *
        (1 / 10 * n ^ 2 * (energyScale J κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale J κ₀ κ' / lam) ^ 2 * J₀) := by
      refine (norm_total_le hΦ0).trans ?_
      gcongr
      exact (localNorm_mono hκ' Φ .one (.of_finite _ _ _)).trans (hΦ.localNorm_le (by positivity))
    have hVn : ‖total (C.offDiagPot lam H n)‖ ≤ Fintype.card V * ((1 / 2) ^ n * (2 * J)) := by
      have h1 := (norm_totalOn_pairPot_le (Λ := univ) hl hκ' hκ hn0 hlam' hHf hH0).2
      rw [totalOn_univ, card_univ] at h1
      refine h1.trans ?_
      gcongr
      linarith [(localNorm_parts_le C.toLocalSplitting κ₀ H hHf).2]
    have hdiff : Y * (lam • N + (∑ i, f i + ∑ j, h j)) * star Y * P -
        ((lam * q) • P + (∑ i, f i) * P + D * P + P * ladderFourth lam D a b * P) =
        P * total Φ * P + total (C.offDiagPot lam H n) * P := by
      have h3 := hE.conj_eq
      rw [Fintype.sum_sum_type] at h3
      simp only [Sum.elim_inl, Sum.elim_inr] at h3
      rw [h3, add_mul, add_mul, hDtP, hDt, mul_add, mul_add, mul_add, add_mul, add_mul, add_mul,
        hPD, hPfP, hK2, smul_mul_assoc, hP, Complex.coe_smul, smul_smul]
      abel
    rw [hdiff, mul_add, add_comm (_ * ((1 / 2 : ℝ) ^ n * _) : ℝ)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine le_trans ?_ hΦn
      calc _ ≤ ‖P‖ * ‖total Φ‖ * ‖P‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ 1 * ‖total Φ‖ * 1 := by gcongr <;> exact hPs.norm_le
        _ = _ := by rw [one_mul, mul_one]
    · refine le_trans ?_ hVn
      calc _ ≤ ‖total (C.offDiagPot lam H n)‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hPs.norm_le

end Terms

end ManyBody
