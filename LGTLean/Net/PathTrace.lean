/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SurfaceExpansion
import LGTLean.Net.TwistedComparison

/-!
# The trace of a Gibbs operator with a gauge transformation as a sum over paths

For configurations `U : E → G` of a finite group on the links of a finite graph, a real class
function `c` and `N = n + 1` time steps, let

`Z_N(g)[Φ] = tr (Φ (e^{v/N} e^{-(s/N) Σ_e h_e})^N S(g))`

with a function `v` and an observable `Φ` of the configuration. It is a sum over the paths
`u_0, …, u_n` of configurations of `Φ(u_0) Π_i e^{v(u_i)/N}` and a product over the links of weights
`ν_e` of the paths of the links (`LGT.GroupFold.trace_trotter_eq_sum`), which are nonnegative if
`c(g) ≤ 0` for `g ≠ 1`, and invariant under the multiplication of the whole path by a central
element. For `N → ∞` it tends to `tr (Φ e^{-s Σ_e h_e + v} S(g))`
(`LGT.GroupFold.tendsto_trotter_trace`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix Finset Function ManyBody MeasureTheory Filter
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace LGT

/-- **The power of a matrix as a sum over paths.** -/
theorem pow_succ_apply_eq_sum {Y R : Type*} [Fintype Y] [DecidableEq Y] [CommSemiring R]
    (M : Matrix Y Y R) (n : ℕ) (x y : Y) : (M ^ (n + 1)) x y = ∑ u : Fin (n + 1) → Y, if u 0 = x then
      (∏ i : Fin n, M (u i.castSucc) (u i.succ)) * M (u (Fin.last n)) y else 0 := by
  induction n generalizing x with
  | zero =>
    change (M ^ 1) x y = _
    rw [pow_one]
    symm
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y) _ (fun z ↦ if z = x then M z y else 0)
      fun u ↦ by simp [Equiv.funUnique]]
    simp
  | succ n ih =>
    set r : (Fin (n + 1) → Y) → R := fun u ↦
      (∏ i : Fin n, M (u i.castSucc) (u i.succ)) * M (u (Fin.last n)) y with hr
    have h1 : (M ^ (n + 1 + 1)) x y = ∑ u : Fin (n + 1) → Y, M x (u 0) * r u := by
      rw [pow_succ' M (n + 1), Matrix.mul_apply]
      simp only [ih, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_eq_single (u 0) (fun z _ hz ↦ by rw [ite_eq_right hz.symm, mul_zero])
        fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
    rw [h1]
    symm
    calc _ = ∑ p : Y × (Fin (n + 1) → Y), if p.1 = x then M p.1 (p.2 0) * r p.2 else 0 := by
          refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 2) ↦ Y).symm _ _ fun u ↦ ?_
          obtain ⟨⟨a, w⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (n + 2) ↦ Y).surjective u
          rw [Equiv.symm_apply_apply]
          change (if (Fin.cons a w : Fin (n + 2) → Y) 0 = x then
            (∏ i : Fin (n + 1), M ((Fin.cons a w : Fin (n + 2) → Y) i.castSucc)
              ((Fin.cons a w : Fin (n + 2) → Y) i.succ)) *
                M ((Fin.cons a w : Fin (n + 2) → Y) (Fin.last (n + 1))) y else 0) = _
          rw [Fin.cons_zero, Fin.prod_univ_succ, ← Fin.succ_last, Fin.cons_succ]
          simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc,
            mul_assoc, hr]
      _ = _ := by
          rw [Fintype.sum_prod_type, sum_eq_single x (fun z _ hz ↦ by simp [hz])
            fun h ↦ (h (mem_univ _)).elim]
          simp

namespace GroupFold

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype E]
  [DecidableEq E] (src dst : E → V)

/-- **The weight of the path of a link**, between the gauge transformations `x` and `y` of its
ends. -/
def pathWeight (c : G → ℝ) (s : ℝ) (n : ℕ) (x y : G) (ξ : Fin (n + 1) → G) : ℝ :=
  (∏ i : Fin n, ClassHeat.weight c s (ξ i.castSucc * (ξ i.succ)⁻¹)) *
    ClassHeat.weight c s (ξ (Fin.last n) * (x * ξ 0 * y⁻¹)⁻¹)

omit [Fintype E] [DecidableEq E] in
theorem pathWeight_nonneg {c : G → ℝ} (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (x y : G) (ξ : Fin (n + 1) → G) : 0 ≤ pathWeight c s n x y ξ :=
  mul_nonneg (prod_nonneg fun _ _ ↦ ClassHeat.weight_nonneg h hs _)
    (ClassHeat.weight_nonneg h hs _)

/-- The weight is invariant under the multiplication of the path by a central element. -/
theorem pathWeight_central (c : G → ℝ) (s : ℝ) (n : ℕ) (x y : G)
    {z : G} (hz : ∀ g, z * g = g * z) (ξ : Fin (n + 1) → G) :
    pathWeight c s n x y (fun i ↦ z * ξ i) = pathWeight c s n x y ξ := by
  have h1 : ∀ a b : G, z * a * (z * b)⁻¹ = a * b⁻¹ := fun a b ↦ by
    calc z * a * (z * b)⁻¹ = z * (a * b⁻¹) * z⁻¹ := by group
      _ = _ := by rw [hz]; group
  have h2 : x * (z * ξ 0) * y⁻¹ = z * (x * ξ 0 * y⁻¹) := by
    rw [← mul_assoc, ← hz x]
    group
  simp only [pathWeight, h2, h1]

/-- The approximation of the trace with `n + 1` time steps. -/
def trotterTrace (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (n : ℕ) (g : V → G)
    (Φ : (E → G) → ℂ) : ℂ :=
  (diagonal Φ * (NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • diagonal fun U ↦ (v U : ℂ)) *
    NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • energy c s fun _ ↦ 0)) ^ (n + 1) *
      pull (act src dst g)).trace

/-- **The limit of the approximations.** -/
theorem tendsto_trotter_trace (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (g : V → G)
    (Φ : (E → G) → ℂ) : Tendsto (fun n ↦ trotterTrace src dst c s v n g Φ) atTop
      (𝓝 (diagonal Φ * NormedSpace.exp (energy c s v) * pull (act src dst g)).trace) := by
  have h1 : energy c s v = (diagonal fun U ↦ (v U : ℂ)) + energy c s fun _ ↦ 0 := by
    rw [energy, energy, add_comm]
    simp
  have h2 := IsReflectionPositive.tendsto_trotter (diagonal fun U ↦ (v U : ℂ))
    (energy c s fun _ : E → G ↦ 0)
  rw [← h1] at h2
  have h3 : Continuous fun M : Matrix (E → G) (E → G) ℂ ↦
      (diagonal Φ * M * pull (act src dst g)).trace :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
  exact (h3.tendsto _).comp h2

omit [DecidableEq G] [Fintype G] [Fintype E] [DecidableEq E] in
theorem act_eq_iff (g : V → G) (U U' : E → G) :
    act src dst g U = U' ↔ U = fun e ↦ g (src e) * U' e * (g (dst e))⁻¹ := by
  constructor
  · rintro rfl
    funext e
    simp only [act]
    group
  · rintro rfl
    funext e
    simp only [act]
    group

omit src dst in
/-- **The matrix elements of one step.** -/
theorem trotterStep_apply (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (n : ℕ) (U U' : E → G) :
    (NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • diagonal fun U : E → G ↦ (v U : ℂ)) *
      NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • energy c s fun _ : E → G ↦ 0)) U U' =
      ((Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ * v U) *
        ∏ e, ClassHeat.weight c (((n + 1 : ℕ) : ℝ)⁻¹ * s) (U e * (U' e)⁻¹) : ℝ) : ℂ) := by
  set t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with ht
  have htc : ((n + 1 : ℕ) : ℂ)⁻¹ = (t : ℂ) := by rw [ht]; push_cast; rfl
  have h1 : NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • diagonal fun U : E → G ↦ (v U : ℂ)) =
      diagonal fun U ↦ (Real.exp (t * v U) : ℂ) := by
    have h2 : (((n + 1 : ℕ) : ℂ)⁻¹ • diagonal fun U : E → G ↦ (v U : ℂ)) =
        diagonal fun U ↦ ((t * v U : ℝ) : ℂ) := by
      rw [htc, ← diagonal_smul]
      congr 1
      funext U
      simp
    rw [h2, Matrix.exp_diagonal]
    congr 1
    funext U
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have h3 : ((n + 1 : ℕ) : ℂ)⁻¹ • energy c s (fun _ : E → G ↦ 0) =
      energy c (t * s) fun _ ↦ 0 := by
    rw [htc, energy, energy]
    simp only [Complex.ofReal_zero, diagonal_zero, add_zero, smul_neg, smul_smul]
    push_cast
    rfl
  rw [h1, h3, energy_eq_map, exp_map_ofReal, diagonal_mul, Matrix.map_apply,
    exp_realEnergy_zero, ← Complex.ofReal_mul]

/-- **The approximation is a sum over paths.** -/
theorem trotterTrace_eq_sum (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (n : ℕ) (g : V → G)
    (Φ : (E → G) → ℂ) : trotterTrace src dst c s v n g Φ =
      ∑ ω : E → Fin (n + 1) → G, ((∏ e, pathWeight c (((n + 1 : ℕ) : ℝ)⁻¹ * s) n (g (src e))
        (g (dst e)) (ω e) : ℝ) : ℂ) * (Φ (fun e ↦ ω e 0) *
          (Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, v fun e ↦ ω e i) : ℂ)) := by
  set t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with ht
  set M := NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • diagonal fun U : E → G ↦ (v U : ℂ)) *
    NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • energy c s fun _ : E → G ↦ 0) with hM
  have hME : ∀ U U', M U U' =
      ((Real.exp (t * v U) * ∏ e, ClassHeat.weight c (t * s) (U e * (U' e)⁻¹) : ℝ) : ℂ) :=
    fun U U' ↦ trotterStep_apply c s v n U U'
  -- the trace
  set T' : (E → G) → E → G := fun U e ↦ g (src e) * U e * (g (dst e))⁻¹ with hT'
  have h1 : trotterTrace src dst c s v n g Φ =
      ∑ u : Fin (n + 1) → E → G, Φ (u 0) *
        ((∏ i : Fin n, M (u i.castSucc) (u i.succ)) * M (u (Fin.last n)) (T' (u 0))) := by
    rw [trotterTrace, ← hM, trace]
    have h2 : ∀ U, (diagonal Φ * M ^ (n + 1) * pull (act src dst g)).diag U =
        Φ U * (M ^ (n + 1)) U (T' U) := fun U ↦ by
      rw [Matrix.diag_apply, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply,
        sum_eq_single (T' U)]
      · rw [pull, of_apply, ite_eq_left ((act_eq_iff src dst g _ _).2 rfl), mul_one]
      · intro U' _ hU'
        rw [pull, of_apply, ite_eq_right fun h ↦ hU' ((act_eq_iff src dst g _ _).1 h), mul_zero]
      · exact fun h ↦ (h (mem_univ _)).elim
    simp only [h2, pow_succ_apply_eq_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_eq_single (u 0) (fun z _ hz ↦ by rw [ite_eq_right hz.symm, mul_zero])
      fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
  rw [h1]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ G) _ _ fun u ↦ ?_
  change _ = ((∏ e, pathWeight c (t * s) n (g (src e)) (g (dst e)) (fun i ↦ u i e) : ℝ) : ℂ) *
    (Φ (u 0) * (Real.exp (t * ∑ i, v (u i)) : ℂ))
  have h2 : Real.exp (t * ∑ i, v (u i)) =
      (∏ i : Fin n, Real.exp (t * v (u i.castSucc))) * Real.exp (t * v (u (Fin.last n))) := by
    rw [mul_sum, Real.exp_sum, Fin.prod_univ_castSucc]
  have h3 : ∏ e, pathWeight c (t * s) n (g (src e)) (g (dst e)) (fun i ↦ u i e) =
      (∏ i : Fin n, ∏ e, ClassHeat.weight c (t * s) (u i.castSucc e * (u i.succ e)⁻¹)) *
        ∏ e, ClassHeat.weight c (t * s) (u (Fin.last n) e * (T' (u 0) e)⁻¹) := by
    simp only [pathWeight, prod_mul_distrib]
    rw [Finset.prod_comm]
  simp only [hME]
  rw [h2, h3]
  push_cast
  simp only [prod_mul_distrib]
  ring

end GroupFold

end LGT

end
