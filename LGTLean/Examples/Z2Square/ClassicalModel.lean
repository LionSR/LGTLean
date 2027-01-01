/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTwoTimes
import LGTLean.Examples.Z2Square.SecondField
import LGTLean.Net.CubicCells

/-!
# The toric code in two fields as a classical model in three dimensions

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e` on the space of all states of the links
of the `L × L` torus. With the time step `Δ` the partition function and the mean of `Z_e` are those
of the classical gauge theory with matter fields in unitary gauge on a torus with a third direction
for the time. The spins are on the links; those on the links in time come from the gauge
transformations in `e^{Δ J A_v} = cosh (Δ J) (1 + tanh (Δ J) A_v)`. The couplings `t` of the
products of spins are

* plaquettes in space `tanh (Δ b)`, plaquettes in time `e^{-2Δκ}` (`LGT.Z2.plaqCoupling`),
* links in space `tanh (Δ s)`, links in time `e^{-2ΔJ}` (`LGT.Z2.linkCoupling`).

* `LGT.Z2.trace_step_pow` — the trace with `n + 1` steps is a sum over the spins of this model.
* `LGT.Z2.tendsto_stepMean` — the limit of small time steps of the mean of one link is the mean
  `LGT.Z2.linkMean` of `Z_e` in the state `e^{-T H}`, for integer times `T`.
* `LGT.Z2.exists_twoFieldOrder_of_boxDecay` — for all `a < l |β|`: **if** the mean of a link in the
  middle of a box changes by at most `C e^{-c R}` between free and fixed links at the boundary
  (`LGT.Z2.HasBoxDecay`, a hypothesis that is **not proved here**, see `TwoFieldOrder.lean`), the
  toric code in two fields has four exponentially close levels and a uniform gap.

The direction `2` of `LGTLean/Net/CubicCells.lean` is the time, the directions `0` and `1` are those
of the links `(v, false)` and `(v, true)`.
-/

open Finset Matrix Filter
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising LGT.CubicCells LGT.SpinClusters

variable {L : ℕ} [NeZero L]

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

local notation "𝒢" => ZMod L × ZMod L → ℤˣ

/-! ### One step -/

/-- The flips of the links as matrices. -/
def flipMatrix : 𝒞 →* Matrix 𝒞 𝒞 ℝ where
  toFun c := .of fun g g' ↦ if g' = g * c then 1 else 0
  map_one' := by
    ext g g'
    rw [of_apply, mul_one, Matrix.one_apply]
    simp only [eq_comm]
  map_mul' c c' := by
    ext g g'
    rw [Matrix.mul_apply]
    simp only [of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_assoc]

theorem flipMatrix_apply (c g g' : 𝒞) : flipMatrix c g g' = if g' = g * c then 1 else 0 := rfl

/-- The diagonal part of `-H`. -/
def diagonalPart (b s : ℝ) (g : 𝒞) : ℝ :=
  b * ∑ v, sgnR (plaquetteSign g v) + s * ∑ e, sgnR (g e)

/-- The part of `-H` that flips links. -/
def flipPart (κ J : ℝ) : Matrix 𝒞 𝒞 ℝ :=
  κ • ∑ e, flipMatrix (Pi.mulSingle e (-1)) + J • ∑ v, gaugeMatrix (Pi.mulSingle v (-1))

theorem chargedMatrix_add_eq (κ b J s : ℝ) :
    chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e =
      diagonal (diagonalPart b s) + flipPart κ J -
        (κ * Fintype.card ((ZMod L × ZMod L) × Bool)) • (1 : Matrix 𝒞 𝒞 ℝ) := by
  have h1 : configMatrix (L := L) κ b = κ • ∑ e, flipMatrix (Pi.mulSingle e (-1)) +
      diagonal (fun g ↦ b * ∑ v, sgnR (plaquetteSign g v)) -
        (κ * Fintype.card ((ZMod L × ZMod L) × Bool)) • (1 : Matrix 𝒞 𝒞 ℝ) := by
    ext g g'
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sum_apply, configMatrix, of_apply, diagonal_apply, Matrix.one_apply]
    simp only [flipMatrix_apply, smul_eq_mul, mul_sum, mul_ite, mul_one, mul_zero]
    by_cases h : g = g'
    · simp only [h, ite_true, sgnR]
      ring
    · simp only [h, Ne.symm h, ite_false]
      ring
  have h2 : s • ∑ e, linkZMatrix (L := L) e = diagonal fun g ↦ s * ∑ e, sgnR (g e) := by
    ext g g'
    rw [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply]
    simp only [linkZMatrix, diagonal_apply]
    split_ifs
    · rfl
    · simp
  have h3 : (diagonal (diagonalPart b s) : Matrix 𝒞 𝒞 ℝ) =
      diagonal (fun g ↦ b * ∑ v, sgnR (plaquetteSign g v)) +
        diagonal fun g ↦ s * ∑ e, sgnR (g e) := by
    rw [diagonal_add]
    rfl
  rw [chargedMatrix, h1, h2, h3, flipPart]
  abel

/-- The coupling of a sign in an exponential. -/
theorem exp_mul_sgnR (x : ℝ) (u : ℤˣ) :
    Real.exp (x * sgnR u) = Real.cosh x * (1 + Real.tanh x * sgnR u) := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h1 : Real.cosh x * (1 + Real.tanh x * sgnR u) = Real.cosh x + Real.sinh x * sgnR u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [h1]
  rcases sgnR_eq u with h | h
  · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
  · rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- The constant of one step. -/
def stepConstant (L : ℕ) [NeZero L] (κ b J s : ℝ) : ℝ :=
  Real.cosh b ^ Fintype.card (ZMod L × ZMod L) *
    Real.cosh s ^ Fintype.card ((ZMod L × ZMod L) × Bool) *
      ((Real.exp J / 2) ^ Fintype.card (ZMod L × ZMod L) *
        (Real.exp κ / 2) ^ Fintype.card ((ZMod L × ZMod L) × Bool))

/-- The weight of one step: `g`, `g'` the configurations before and after, `k` the signs on the
links in time. -/
def stepWeight (κ b J s : ℝ) (g g' : 𝒞) (k : 𝒢) : ℝ :=
  (∏ v, (1 + Real.tanh b * sgnR (plaquetteSign g v))) * (∏ e, (1 + Real.tanh s * sgnR (g e))) *
    ((∏ v, (1 + Real.exp (-(2 * J)) * sgnR (k v))) *
      ∏ e, (1 + Real.exp (-(2 * κ)) * sgnR (gaugeAct (Λ := squareTorus L) k g e * g' e)))

theorem exp_diagonalPart (b s : ℝ) (g : 𝒞) : Real.exp (diagonalPart b s g) =
    Real.cosh b ^ Fintype.card (ZMod L × ZMod L) *
      Real.cosh s ^ Fintype.card ((ZMod L × ZMod L) × Bool) *
        ((∏ v, (1 + Real.tanh b * sgnR (plaquetteSign g v))) *
          ∏ e, (1 + Real.tanh s * sgnR (g e))) := by
  rw [diagonalPart, Real.exp_add, mul_sum, mul_sum, Real.exp_sum, Real.exp_sum]
  simp only [exp_mul_sgnR, prod_mul_distrib, prod_const, card_univ]
  ring

theorem exp_flipPart_apply (κ J : ℝ) (g g' : 𝒞) : NormedSpace.exp (flipPart κ J) g g' =
    ((Real.exp J / 2) ^ Fintype.card (ZMod L × ZMod L) *
      (Real.exp κ / 2) ^ Fintype.card ((ZMod L × ZMod L) × Bool)) *
        ∑ k : 𝒢, (∏ v, (1 + Real.exp (-(2 * J)) * sgnR (k v))) *
          ∏ e, (1 + Real.exp (-(2 * κ)) * sgnR (gaugeAct (Λ := squareTorus L) k g e * g' e)) := by
  have hcomm : ∀ (c : 𝒞) (k : 𝒢), Commute (gaugeMatrix k) (flipMatrix c) := fun c k ↦ by
    ext g g'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [gaugeMatrix_apply, flipMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
    rw [gaugeAct_mul]
  have h1 : NormedSpace.exp (flipPart (L := L) κ J) =
      NormedSpace.exp (J • ∑ v, gaugeMatrix (L := L) (Pi.mulSingle v (-1))) *
        NormedSpace.exp (κ • ∑ e, flipMatrix (L := L) (Pi.mulSingle e (-1))) := by
    rw [flipPart, add_comm, Matrix.exp_add_of_commute]
    exact ((Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun e _ ↦
      hcomm _ _).smul_left _).smul_right _
  rw [h1, exp_sum_flip_eq, exp_sum_flip_eq, Matrix.sum_mul, Matrix.sum_apply, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
  simp only [gaugeMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  set y := gaugeAct (Λ := squareTorus L) k g with hy
  have h2 : (∑ c : 𝒞, (∏ e, if c e = 1 then Real.cosh κ else Real.sinh κ) • flipMatrix c) y g' =
      ∏ e, if (y * g') e = 1 then Real.cosh κ else Real.sinh κ := by
    rw [Matrix.sum_apply, sum_eq_single (y * g')]
    · rw [Matrix.smul_apply, flipMatrix_apply, ← mul_assoc, mul_self_config, one_mul,
        ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro c _ hc
      rw [Matrix.smul_apply, flipMatrix_apply, ite_eq_right fun h ↦ hc ?_, smul_zero]
      rw [h, ← mul_assoc, mul_self_config, one_mul]
    · exact fun h ↦ (h (mem_univ _)).elim
  rw [h2, smul_eq_mul]
  simp only [ite_cosh_sinh, prod_mul_distrib, prod_const, card_univ, Pi.mul_apply]
  simp only [sgnR]
  ring

/-- **The kernel of one step.** -/
theorem step_apply (κ b J s : ℝ) (g g' : 𝒞) :
    (NormedSpace.exp (diagonal (diagonalPart b s)) * NormedSpace.exp (flipPart κ J) :
      Matrix 𝒞 𝒞 ℝ) g g' =
      stepConstant L κ b J s * ∑ k, stepWeight κ b J s g g' k := by
  have h1 : NormedSpace.exp (diagonal (diagonalPart b s) : Matrix 𝒞 𝒞 ℝ) =
      diagonal fun g ↦ Real.exp (diagonalPart b s g) := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext g
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h1, diagonal_mul, exp_flipPart_apply, exp_diagonalPart, stepConstant]
  simp only [stepWeight, ← mul_sum]
  ring

/-! ### The three-dimensional torus -/

/-- The sides of the torus in space and time. -/
def timeSides (L n : ℕ) : Fin 3 → ℕ
  | 0 => L
  | 1 => L
  | 2 => n + 1

variable {n : ℕ}

/-- The vertex `v` at the time `z`. -/
def atTime (v : ZMod L × ZMod L) (z : Fin (n + 1)) : TorusVertex (timeSides L n)
  | 0 => v.1
  | 1 => v.2
  | 2 => z

/-- Vertices in space and time. -/
def timeEquiv (L n : ℕ) : Fin (n + 1) × (ZMod L × ZMod L) ≃ TorusVertex (timeSides L n) where
  toFun q := atTime q.2 q.1
  invFun x := (x 2, (x 0, x 1))
  left_inv _ := rfl
  right_inv x := by
    funext j
    fin_cases j <;> rfl

instance instNeZeroTimeSides (j : Fin 3) : NeZero (timeSides L n j) := by
  fin_cases j
  · exact inferInstanceAs (NeZero L)
  · exact inferInstanceAs (NeZero L)
  · exact inferInstanceAs (NeZero (n + 1))

/-- The configuration of the links in space at the time `z`. -/
def spacePart (σ : TorusLink (timeSides L n) → ℤˣ) (z : Fin (n + 1)) : 𝒞 :=
  fun e ↦ σ (atTime e.1 z, if e.2 then 1 else 0)

/-- The signs on the links in time after the time `z`. -/
def timePart (σ : TorusLink (timeSides L n) → ℤˣ) (z : Fin (n + 1)) : 𝒢 :=
  fun v ↦ σ (atTime v z, 2)

/-- The spins as a path of configurations and of signs. -/
def pathEquiv (L n : ℕ) [NeZero L] : (TorusLink (timeSides L n) → ℤˣ) ≃
    (Fin (n + 1) → (ZMod L × ZMod L) × Bool → ℤˣ) × (Fin (n + 1) → ZMod L × ZMod L → ℤˣ) where
  toFun σ := (spacePart σ, timePart σ)
  invFun q := fun l ↦ match l with
    | (x, 0) => q.1 (x 2) ((x 0, x 1), false)
    | (x, 1) => q.1 (x 2) ((x 0, x 1), true)
    | (x, 2) => q.2 (x 2) (x 0, x 1)
  left_inv σ := by
    have h : ∀ x : TorusVertex (timeSides L n), atTime (x 0, x 1) (x 2) = x :=
      (timeEquiv L n).apply_symm_apply
    funext ⟨x, i⟩
    fin_cases i
    · exact congrArg (fun y ↦ σ (y, 0)) (h x)
    · exact congrArg (fun y ↦ σ (y, 1)) (h x)
    · exact congrArg (fun y ↦ σ (y, 2)) (h x)
  right_inv q := by
    refine Prod.ext ?_ rfl
    funext z ⟨v, d⟩
    cases d <;> rfl

/-- The couplings of the plaquettes, by the normal direction. -/
def plaqCoupling (κ b : ℝ) : Fin 3 → ℝ
  | 0 => Real.exp (-(2 * κ))
  | 1 => Real.exp (-(2 * κ))
  | 2 => Real.tanh b

/-- The couplings of the single links, by the direction. -/
def linkCoupling (J s : ℝ) : Fin 3 → ℝ
  | 0 => Real.tanh s
  | 1 => Real.tanh s
  | 2 => Real.exp (-(2 * J))

theorem torusShift_zero (v : ZMod L × ZMod L) (z : Fin (n + 1)) :
    torusShift (atTime v z) 0 = atTime (v.1 + 1, v.2) z := by
  funext j
  fin_cases j <;> rfl

theorem torusShift_one (v : ZMod L × ZMod L) (z : Fin (n + 1)) :
    torusShift (atTime v z) 1 = atTime (v.1, v.2 + 1) z := by
  funext j
  fin_cases j <;> rfl

theorem torusShift_two (v : ZMod L × ZMod L) (z : Fin (n + 1)) :
    torusShift (atTime v z) 2 = atTime v (z + 1) := by
  funext j
  fin_cases j <;> rfl

/-- The product of the spins of a plaquette. -/
theorem spin_plaquette {N : Fin 3 → ℕ} (hN : ∀ j, 1 < N j) (x : TorusVertex N) (k : Fin 3)
    (σ : TorusLink N → ℤˣ) : spin (torusSet N (.inl (x, k))) σ =
      sgnR (σ (x, k + 1)) * sgnR (σ (torusShift x (k + 1), k + 2)) *
        sgnR (σ (torusShift x (k + 2), k + 1)) * sgnR (σ (x, k + 2)) := by
  have hk := (fin_ne k).2.2
  have hs : ∀ i, torusShift x i ≠ x := fun i h ↦ by
    have h1 := congrFun h i
    rw [torusShift, Function.update_self, add_eq_left] at h1
    have : Fact (1 < N i) := ⟨hN i⟩
    exact one_ne_zero h1
  rw [torusSet, spin, prod_insert, prod_insert, prod_insert, prod_singleton]
  · simp only [sgnR]
    ring
  · simp only [mem_singleton, Prod.mk.injEq, not_and]
    exact fun _ ↦ hk
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun _ ↦ hk.symm, fun h ↦ (hs _ h).elim⟩
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun _ ↦ hk, fun h ↦ (hs _ h.symm).elim, fun _ ↦ hk⟩

theorem one_lt_timeSides (hL : 1 < L) (hn : 0 < n) (j : Fin 3) : 1 < timeSides L n j := by
  fin_cases j
  · exact hL
  · exact hL
  · exact Nat.succ_lt_succ hn

/-- **The weight of the classical model** is the product of the weights of the steps. -/
theorem coupledWeight_eq_prod_step (hL : 1 < L) (hn : 0 < n) (κ b J s : ℝ)
    (σ : TorusLink (timeSides L n) → ℤˣ) :
    coupledWeight (torusSet (timeSides L n))
      (cellCoupling (plaqCoupling κ b) (linkCoupling J s)) σ =
        ∏ z, stepWeight κ b J s (spacePart σ z) (spacePart σ (z + 1)) (timePart σ z) := by
  have hN := one_lt_timeSides (n := n) hL hn
  have p2 : ∀ v z, spin (torusSet (timeSides L n) (.inl (atTime v z, 2))) σ =
      sgnR (plaquetteSign (spacePart σ z) v) := fun v z ↦ by
    rw [spin_plaquette hN]
    change sgnR (σ (atTime v z, 0)) * sgnR (σ (torusShift (atTime v z) 0, 1)) *
      sgnR (σ (torusShift (atTime v z) 1, 0)) * sgnR (σ (atTime v z, 1)) = _
    rw [torusShift_zero, torusShift_one, plaquetteSign, sgnR_mul, sgnR_mul, sgnR_mul]
    rfl
  have p0 : ∀ v z, spin (torusSet (timeSides L n) (.inl (atTime v z, 0))) σ =
      sgnR (gaugeAct (Λ := squareTorus L) (timePart σ z) (spacePart σ z) (v, true) *
        spacePart σ (z + 1) (v, true)) := fun v z ↦ by
    rw [spin_plaquette hN]
    change sgnR (σ (atTime v z, 1)) * sgnR (σ (torusShift (atTime v z) 1, 2)) *
      sgnR (σ (torusShift (atTime v z) 2, 1)) * sgnR (σ (atTime v z, 2)) = _
    rw [torusShift_one, torusShift_two, gaugeAct, sgnR_mul, sgnR_mul, sgnR_mul,
      Int.units_inv_eq_self]
    change _ = sgnR (σ (atTime v z, 2)) * sgnR (σ (atTime v z, 1)) *
      sgnR (σ (atTime (v.1, v.2 + 1) z, 2)) * sgnR (σ (atTime v (z + 1), 1))
    ring
  have p1 : ∀ v z, spin (torusSet (timeSides L n) (.inl (atTime v z, 1))) σ =
      sgnR (gaugeAct (Λ := squareTorus L) (timePart σ z) (spacePart σ z) (v, false) *
        spacePart σ (z + 1) (v, false)) := fun v z ↦ by
    rw [spin_plaquette hN]
    change sgnR (σ (atTime v z, 2)) * sgnR (σ (torusShift (atTime v z) 2, 0)) *
      sgnR (σ (torusShift (atTime v z) 0, 2)) * sgnR (σ (atTime v z, 0)) = _
    rw [torusShift_zero, torusShift_two, gaugeAct, sgnR_mul, sgnR_mul, sgnR_mul,
      Int.units_inv_eq_self]
    change _ = sgnR (σ (atTime v z, 2)) * sgnR (σ (atTime v z, 0)) *
      sgnR (σ (atTime (v.1 + 1, v.2) z, 2)) * sgnR (σ (atTime v (z + 1), 0))
    ring
  have l : ∀ v z i, spin (torusSet (timeSides L n) (.inr (atTime v z, i))) σ =
      sgnR (σ (atTime v z, i)) := fun v z i ↦ by
    rw [torusSet, spin, prod_singleton]
    rfl
  rw [coupledWeight, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
    ← Equiv.prod_comp (timeEquiv L n), ← Equiv.prod_comp (timeEquiv L n), Fintype.prod_prod_type,
    Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun z _ ↦ ?_
  have he : ∀ f : (ZMod L × ZMod L) × Bool → ℝ, ∏ e, f e = ∏ v, f (v, true) * f (v, false) :=
    fun f ↦ by rw [Fintype.prod_prod_type]; simp only [Fintype.prod_bool]
  rw [stepWeight, he, he, ← prod_mul_distrib,
    ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  simp only [Fin.prod_univ_three]
  change (1 + Real.exp (-(2 * κ)) * spin (torusSet (timeSides L n) (.inl (atTime v z, 0))) σ) *
      (1 + Real.exp (-(2 * κ)) * spin (torusSet (timeSides L n) (.inl (atTime v z, 1))) σ) *
        (1 + Real.tanh b * spin (torusSet (timeSides L n) (.inl (atTime v z, 2))) σ) *
    ((1 + Real.tanh s * spin (torusSet (timeSides L n) (.inr (atTime v z, 0))) σ) *
      (1 + Real.tanh s * spin (torusSet (timeSides L n) (.inr (atTime v z, 1))) σ) *
        (1 + Real.exp (-(2 * J)) * spin (torusSet (timeSides L n) (.inr (atTime v z, 2))) σ)) = _
  rw [p0, p1, p2, l, l, l]
  change _ = (1 + Real.tanh b * sgnR (plaquetteSign (spacePart σ z) v)) *
    ((1 + Real.tanh s * sgnR (σ (atTime v z, 1))) * (1 + Real.tanh s * sgnR (σ (atTime v z, 0)))) *
      ((1 + Real.exp (-(2 * J)) * sgnR (σ (atTime v z, 2))) * _)
  ring

/-- **The trace with `n + 1` steps** as a sum over the spins of the three-dimensional torus. -/
theorem trace_step_pow (hL : 1 < L) (hn : 0 < n) (κ b J s : ℝ) (Ψ : 𝒞 → ℝ) :
    (diagonal Ψ * (NormedSpace.exp (diagonal (diagonalPart b s)) *
      NormedSpace.exp (flipPart κ J)) ^ (n + 1)).trace = stepConstant L κ b J s ^ (n + 1) *
        ∑ σ, Ψ (spacePart σ 0) * coupledWeight (torusSet (timeSides L n))
          (cellCoupling (plaqCoupling κ b) (linkCoupling J s)) σ := by
  set T : Matrix 𝒞 𝒞 ℝ := NormedSpace.exp (diagonal (diagonalPart b s)) *
    NormedSpace.exp (flipPart κ J) with hT
  have h0 : (diagonal Ψ * T ^ (n + 1)).trace =
      ∑ u : Fin (n + 1) → 𝒞, Ψ (u 0) * ∏ i, T (u i) (u (i + 1)) := by
    have h1 := trace_two_times Ψ (fun _ ↦ 1) T zero_lt_one hn
    have h2 : (diagonal fun _ ↦ 1 : Matrix 𝒞 𝒞 ℝ) = 1 := diagonal_one
    rw [h2, Matrix.mul_one, pow_one, Matrix.mul_assoc, ← pow_succ', Nat.add_sub_cancel] at h1
    simpa only [mul_one] using h1
  have h1 : ∀ g g', T g g' = stepConstant L κ b J s * ∑ k, stepWeight κ b J s g g' k :=
    step_apply κ b J s
  rw [h0]
  simp only [h1]
  rw [← Equiv.sum_comp (pathEquiv L n).symm, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum,
    Fintype.piFinset_univ, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have h2 := (pathEquiv L n).apply_symm_apply (u, k)
  have h3 : spacePart ((pathEquiv L n).symm (u, k)) = u := congrArg Prod.fst h2
  have h4 : timePart ((pathEquiv L n).symm (u, k)) = k := congrArg Prod.snd h2
  rw [coupledWeight_eq_prod_step hL hn, h3, h4]

/-! ### The limit of small time steps -/

/-- Trotter's formula for real matrices. -/
theorem tendsto_trotter_real {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (A B : Matrix Y Y ℝ) :
    Tendsto (fun m : ℕ ↦ (NormedSpace.exp ((1 / ((m : ℝ) + 1)) • A) *
      NormedSpace.exp ((1 / ((m : ℝ) + 1)) • B)) ^ (m + 1)) atTop
        (𝓝 (NormedSpace.exp (A + B))) := by
  set f : Matrix Y Y ℝ →+* Matrix Y Y ℂ := Complex.ofRealHom.mapMatrix with hf
  have hfc : Continuous f := continuous_id.matrix_map Complex.continuous_ofReal
  have hexp : ∀ M, f (NormedSpace.exp M) = NormedSpace.exp (f M) := fun M ↦
    NormedSpace.map_exp f hfc M
  have hsm : ∀ (c : ℝ) M, f (c • M) = (c : ℂ) • f M := fun c M ↦ by
    ext i j
    simp [hf]
  have h1 := IsReflectionPositive.tendsto_trotter (f A) (f B)
  have h2 : Continuous fun M : Matrix Y Y ℂ ↦ M.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  have h3 := (h2.tendsto _).comp h1
  have h4 : ∀ M : Matrix Y Y ℝ, (f M).map Complex.re = M := fun M ↦ by
    ext i j
    simp [hf]
  have h5 : (NormedSpace.exp (f A + f B)).map Complex.re = NormedSpace.exp (A + B) := by
    rw [← map_add, ← hexp, h4]
  refine (h3.mono_right (congrArg 𝓝 h5).le).congr fun m ↦ ?_
  have h6 : (((m + 1 : ℕ) : ℂ))⁻¹ = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rw [one_div]
  change ((NormedSpace.exp ((((m + 1 : ℕ) : ℂ))⁻¹ • f A) *
    NormedSpace.exp ((((m + 1 : ℕ) : ℂ))⁻¹ • f B)) ^ (m + 1)).map Complex.re = _
  rw [h6, ← hsm, ← hsm, ← hexp, ← hexp, ← map_mul, ← map_pow, h4]

/-- The direction of a link in space. -/
def linkDirection (d : Bool) : Fin 3 := if d then 1 else 0

/-- The mean of `Z_e` with `m + 1` steps for a unit of time, at the inverse temperature `T`. -/
def stepMean (κ b J : ℝ) (T m : ℕ) (s : ℝ) (e : (ZMod L × ZMod L) × Bool) : ℝ :=
  coupledMean (torusSet (timeSides L (T * (m + 1) - 1)))
    (cellCoupling (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
      (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
    (spin {(atTime e.1 0, linkDirection e.2)})

theorem stepConstant_pos (κ b J s : ℝ) : 0 < stepConstant L κ b J s := by
  have h1 := Real.cosh_pos b
  have h2 := Real.cosh_pos s
  unfold stepConstant
  positivity

/-- **The mean of `Z_e` as a limit of the classical model** (Trotter). -/
theorem tendsto_stepMean (hL : 1 < L) (κ b J : ℝ) {T : ℕ} (hT : 0 < T) (s : ℝ)
    (e : (ZMod L × ZMod L) × Bool) :
    Tendsto (fun m ↦ stepMean κ b J T m s e) atTop (𝓝 (linkMean κ b J T s e)) := by
  set A : Matrix 𝒞 𝒞 ℝ := diagonal (diagonalPart b s) with hA
  set B : Matrix 𝒞 𝒞 ℝ := flipPart κ J with hB
  set S : ℕ → Matrix 𝒞 𝒞 ℝ := fun m ↦ NormedSpace.exp ((1 / ((m : ℝ) + 1)) • A) *
    NormedSpace.exp ((1 / ((m : ℝ) + 1)) • B) with hS
  have hlim : Tendsto (fun m ↦ S m ^ (T * (m + 1))) atTop
      (𝓝 (NormedSpace.exp ((T : ℝ) • (A + B)))) := by
    have h1 := (tendsto_trotter_real A B).pow T
    have h2 : NormedSpace.exp (A + B) ^ T = NormedSpace.exp ((T : ℝ) • (A + B)) := by
      rw [← Matrix.exp_nsmul, Nat.cast_smul_eq_nsmul]
    rw [h2] at h1
    exact h1.congr fun m ↦ by rw [← pow_mul, mul_comm]
  -- the constant in the exponent cancels
  set c := κ * Fintype.card ((ZMod L × ZMod L) × Bool) with hc
  have hexp : NormedSpace.exp ((T : ℝ) • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) =
      Real.exp (-(T * c)) • NormedSpace.exp ((T : ℝ) • (A + B)) := by
    have h1 : NormedSpace.exp ((-(T * c)) • (1 : Matrix 𝒞 𝒞 ℝ)) = Real.exp (-(T * c)) • 1 := by
      rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [chargedMatrix_add_eq, show (T : ℝ) • (A + B - c • (1 : Matrix 𝒞 𝒞 ℝ)) =
      (T : ℝ) • (A + B) + (-(T * c)) • (1 : Matrix 𝒞 𝒞 ℝ) by module,
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), h1, mul_smul_comm,
      mul_one]
  have hherm : ((T : ℝ) • (A + B)).IsHermitian := by
    have h1 := TraceSpectrum.isHermitian_perturbed (isHermitian_chargedMatrix (L := L) κ b J)
      isHermitian_sum_linkZMatrix s
    have h2 : (c • (1 : Matrix 𝒞 𝒞 ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
    have h3 := h1.add h2
    rw [chargedMatrix_add_eq, sub_add_cancel] at h3
    exact h3.smul (IsSelfAdjoint.all _)
  have hZ : (NormedSpace.exp ((T : ℝ) • (A + B))).trace ≠ 0 := hherm.trace_exp_pos.ne'
  have hmean : linkMean κ b J T s e =
      (linkZMatrix e * NormedSpace.exp ((T : ℝ) • (A + B))).trace /
        (NormedSpace.exp ((T : ℝ) • (A + B))).trace := by
    rw [linkMean, hexp, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [hmean]
  have hc1 : Continuous fun M : Matrix 𝒞 𝒞 ℝ ↦ (linkZMatrix e * M).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  have hc2 : Continuous fun M : Matrix 𝒞 𝒞 ℝ ↦ M.trace := continuous_id.matrix_trace
  refine (((hc1.tendsto _).comp hlim).div ((hc2.tendsto _).comp hlim) hZ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  set n := T * (m + 1) - 1 with hn
  have hTm : 2 ≤ T * (m + 1) := by nlinarith
  have hn1 : n + 1 = T * (m + 1) := by omega
  have hn0 : 0 < n := by omega
  have hSm : S m = NormedSpace.exp (diagonal (diagonalPart (δ * b) (δ * s))) *
      NormedSpace.exp (flipPart (δ * κ) (δ * J)) := by
    have h1 : δ • A = diagonal (diagonalPart (δ * b) (δ * s)) := by
      rw [hA, ← diagonal_smul]
      congr 1
      funext g
      simp only [Pi.smul_apply, diagonalPart, smul_eq_mul]
      ring
    have h2 : δ • B = flipPart (δ * κ) (δ * J) := by
      rw [hB, flipPart, flipPart, smul_add, smul_smul, smul_smul]
    rw [hS]
    dsimp only
    rw [h1, h2]
  have h1 := trace_step_pow (L := L) hL hn0 (δ * κ) (δ * b) (δ * J) (δ * s) fun g ↦ sgnR (g e)
  have h2 := trace_step_pow (L := L) hL hn0 (δ * κ) (δ * b) (δ * J) (δ * s) fun _ ↦ 1
  have h3 : (diagonal fun _ ↦ 1 : Matrix 𝒞 𝒞 ℝ) = 1 := diagonal_one
  rw [h3, Matrix.one_mul] at h2
  simp only [one_mul] at h2
  rw [← hSm] at h1 h2
  have h4 : ∀ σ : TorusLink (timeSides L n) → ℤˣ, sgnR (spacePart σ 0 e) =
      spin {(atTime e.1 0, linkDirection e.2)} σ := fun σ ↦ by
    rw [spin, prod_singleton]
    rfl
  simp only [h4] at h1
  change (linkZMatrix e * S m ^ (T * (m + 1))).trace / (S m ^ (T * (m + 1))).trace = _
  rw [← hn1, h2]
  refine (congrArg (· / _) h1).trans ?_
  rw [mul_div_mul_left _ _ (pow_pos (stepConstant_pos _ _ _ _) _).ne']
  rfl

/-! ### From a box to the torus -/

/-- The sides of the box around a link: `2 R` in space and `2 R` units of time. -/
def boxSides (R m : ℕ) : Fin 3 → ℕ
  | 0 => 2 * R
  | 1 => 2 * R
  | 2 => 2 * R * (m + 1)

/-- The vertex in the middle of the box. -/
def boxCenter (R m : ℕ) : BoxVertex (boxSides R m)
  | 0 => ⟨R, by change R < 2 * R + 1; omega⟩
  | 1 => ⟨R, by change R < 2 * R + 1; omega⟩
  | 2 => ⟨R * (m + 1), by
      change R * (m + 1) < 2 * R * (m + 1) + 1
      nlinarith [Nat.zero_le (R * (m + 1))]⟩

/-- The corner of the box around the vertex `v` at the time `z`. -/
def boxOrigin (R m : ℕ) (v : ZMod L × ZMod L) (z : Fin (n + 1)) : TorusVertex (timeSides L n) :=
  fun j ↦ atTime v z j - ((boxCenter R m j : ℕ) : ZMod _)

/-- The link in space in the middle of the box. -/
def centerLink {R : ℕ} (hR : 0 < R) (m : ℕ) (d : Bool) : BoxLink (boxSides R m) :=
  ⟨(boxCenter R m, linkDirection d), by
    cases d
    · change R < 2 * R
      omega
    · change R < 2 * R
      omega⟩

/-- **The estimate in one box** (Lemmas 10 and 11 of section 4.4 of
`docs/conjectures/z2_phase_diagram.md`): the mean of a link in the middle of a box with the side
`2 R` changes by at most `C e^{-c R}` if the links in the boundary are fixed instead of free, for
infinitely many time steps. This is a hypothesis of the theorems below; it is proved for
small `h` in `LGT.Z2.exists_hasBoxDecay_of_criterion`. -/
def HasBoxDecay (κ b J h : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ (R : ℕ) (hR : 0 < R), R₀ ≤ R → ∀ s ∈ Set.Icc 0 h, ∀ d : Bool,
    ∃ᶠ m : ℕ in atTop,
      coupledMean (boxSet (boxSides R m)) (fixedCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (spin {centerLink hR m d}) -
      coupledMean (boxSet (boxSides R m)) (freeCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (spin {centerLink hR m d}) ≤ C * Real.exp (-(c * R))

theorem plaqCoupling_mem {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (k : Fin 3) :
    0 ≤ plaqCoupling κ b k ∧ plaqCoupling κ b k ≤ 1 := by
  have h1 : Real.exp (-(2 * κ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 ≤ Real.tanh b := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hb) (Real.cosh_pos b).le
  fin_cases k
  exacts [⟨(Real.exp_pos _).le, h1⟩, ⟨(Real.exp_pos _).le, h1⟩, ⟨h2, (Real.tanh_lt_one b).le⟩]

theorem linkCoupling_mem {J s : ℝ} (hJ : 0 ≤ J) (hs : 0 ≤ s) (i : Fin 3) :
    0 ≤ linkCoupling J s i ∧ linkCoupling J s i ≤ 1 := by
  have h1 := plaqCoupling_mem hJ hs
  fin_cases i
  exacts [h1 2, h1 2, h1 0]

/-- The mean with finitely many steps is between the means in a box. -/
theorem stepMean_mem_Icc {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    {R T m : ℕ} (hR : 0 < R) (hRL : 2 * R + 1 ≤ L) (hRT : 2 * R + 1 ≤ T)
    (e : (ZMod L × ZMod L) × Bool) :
    stepMean κ b J T m s e ∈ Set.Icc
      (coupledMean (boxSet (boxSides R m)) (freeCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (spin {centerLink hR m e.2}))
      (coupledMean (boxSet (boxSides R m)) (fixedCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (spin {centerLink hR m e.2})) := by
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hn : ∀ j, boxSides R m j + 1 ≤ timeSides L (T * (m + 1) - 1) j := fun j ↦ by
    fin_cases j
    · exact hRL
    · exact hRL
    · change 2 * R * (m + 1) + 1 ≤ T * (m + 1) - 1 + 1
      have h1 := Nat.mul_le_mul_right (m + 1) hRT
      have h2 : 2 * R * (m + 1) + 1 ≤ (2 * R + 1) * (m + 1) := by
        rw [add_mul, one_mul]
        omega
      omega
  set o : TorusVertex (timeSides L (T * (m + 1) - 1)) :=
    fun j ↦ atTime e.1 0 j - ((boxCenter R m j : ℕ) : ZMod _) with ho
  have h1 := torus_mean_mem_Icc hn o
    (fun k ↦ (plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) k).1)
    (fun k ↦ (plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) k).2)
    (fun i ↦ (linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs) i).1)
    (fun i ↦ (linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs) i).2) (centerLink hR m e.2)
  have h2 : linkPlace hn o (centerLink hR m e.2) = (atTime e.1 0, linkDirection e.2) :=
    Prod.ext (funext fun j ↦ sub_add_cancel _ _) rfl
  rw [h2] at h1
  exact h1

/-- **The estimate in one box implies that the means depend little on the time.** -/
theorem hasTimeStability_of_boxDecay {κ b J h : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hbox : HasBoxDecay κ b J h) : HasTimeStability κ b J h := by
  obtain ⟨C, c, hc, R₀, hbox⟩ := hbox
  refine ⟨|C| * Real.exp c, c / 2, by linarith, 2 * R₀ + 4, fun L _ hL s hs k hk1 _ e ↦ ?_⟩
  set R := (L - 1) / 2 with hR
  have hR0 : 0 < R := by omega
  have hRL : 2 * R + 1 ≤ L := by omega
  have hLR : L ≤ 2 * R + 2 := by omega
  have hkL : L ≤ k * L := Nat.le_mul_of_pos_left L hk1
  have hlim := ((tendsto_stepMean (by omega) κ b J (T := k * L)
    (Nat.mul_pos hk1 (by omega)) s e).sub
    (tendsto_stepMean (by omega) κ b J (T := L) (by omega) s e)).abs
  push_cast at hlim
  refine le_of_tendsto_of_frequently hlim ((hbox R hR0 (by omega) s hs e.2).mono fun m hm ↦ ?_)
  obtain ⟨h1, h2⟩ := stepMean_mem_Icc (m := m) hκ hb hJ hs.1 hR0 hRL (hRL.trans hkL) e
  obtain ⟨h3, h4⟩ := stepMean_mem_Icc (m := m) hκ hb hJ hs.1 hR0 hRL hRL e
  have h5 : C * Real.exp (-(c * R)) ≤ |C| * Real.exp c * Real.exp (-(c / 2 * L)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    have h6 : (L : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hLR
    linarith only [mul_le_mul_of_nonneg_left h6 hc.le]
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3, h4, h5, hm]

/-- **The second field up to the critical point, from the estimate in one box.** `l` is the
critical value of the `ℤ₂` gauge theory. The hypothesis `LGT.Z2.HasBoxDecay` is not proved here;
the theorem without it is `LGT.Z2.exists_uniformTwoFieldOrder`. -/
theorem exists_twoFieldOrder_of_boxDecay : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J h : ℝ, 0 < J → 0 ≤ h → HasBoxDecay a (2 * |β|) J h →
        HasTwoFieldOrder a (2 * |β|) J h) := by
  obtain ⟨l, hl, h⟩ := exists_twoFieldOrder_of_timeStability
  exact ⟨l, hl, fun ha hβ ↦ ⟨(h ha hβ).1, fun h1 J h₂ hJ hh hbox ↦ (h ha hβ).2 h1 J h₂ hJ hh
    (hasTimeStability_of_boxDecay ha.le (by positivity) hJ.le hbox)⟩⟩

end LGT.Z2

end
