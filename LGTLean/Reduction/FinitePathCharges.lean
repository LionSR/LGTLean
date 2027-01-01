/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntryDominated
import LGTLean.Net.FiniteKernelOrder
import LGTLean.Net.PathTrace
import LGTLean.Reduction.PathPolymers

/-!
# Two charges after a short time, for a finite group

Let `G` be a finite group and `U : E → G` the configurations on the links of a finite graph. Let
`A = -s Σ_e h_e + Σ_p v_p` with the electric energy `h` of a real class function `c`, `c(g) ≤ 0` for
`g ≠ 1`, and functions `v_p` of the links in `T p`, and let `S(g)` be the gauge transformations.
Let the heat kernel satisfy `||G| p_s - 1| ≤ δ`, let `e^{|v_p|} - 1 ≤ θ`, with small `δ` and `θ`,
and let `φ` and `ψ` be functions on `G`, `|φ|, |ψ| ≤ 1`, that are multiplied by numbers `≠ 1` under
a central element. Then every matrix element of `e^A Σ_g φ(g_x) ψ(g_y) S(g)` is at most
`C e^{-|x-y|}` times that of `e^A Σ_g S(g)`, with an absolute constant `C`
(`LGT.GroupFold.entryDominated_charges`).

*Proof.* As for the compact groups in `LGTLean/Examples/MagneticKernels.lean`, with sums in place of
integrals: the matrix element between `U` and `U'` of the products of the Trotter formula is a sum
over the paths of the links with nonnegative weights, for each `g`. This is a classical model with
the spins `g_v` (`LGTLean/Reduction/PathPolymers.lean`), uniformly in `U`, `U'` and the number of
time steps.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix Finset Function ManyBody MeasureTheory Filter
open scoped Topology Matrix.Norms.Operator ComplexOrder

noncomputable section

namespace LGT

namespace GroupFold

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype E]
  [DecidableEq E]

/-- The weight of a path `ξ` of a link from `a` to `b` with `n + 1` steps of the length `s`. -/
def openPathWeight (c : G → ℝ) (s : ℝ) (n : ℕ) (a b : G) (ξ : Fin (n + 1) → G) : ℝ :=
  (if ξ 0 = a then 1 else 0) *
    ((∏ i : Fin n, ClassHeat.weight c s (ξ i.castSucc * (ξ i.succ)⁻¹)) *
      ClassHeat.weight c s (ξ (Fin.last n) * b⁻¹))

omit [Fintype E] [DecidableEq E] in
theorem openPathWeight_nonneg {c : G → ℝ} (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (a b : G) (ξ : Fin (n + 1) → G) : 0 ≤ openPathWeight c s n a b ξ :=
  mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg
    (prod_nonneg fun _ _ ↦ ClassHeat.weight_nonneg h hs _) (ClassHeat.weight_nonneg h hs _))

/-- **The mass of the paths of a link** is the heat kernel at the total time. -/
theorem sum_openPathWeight (c : G → ℝ) (s : ℝ) (n : ℕ) (a b : G) :
    ∑ ξ, openPathWeight c (((n + 1 : ℕ) : ℝ)⁻¹ * s) n a b ξ = ClassHeat.weight c s (a * b⁻¹) := by
  set t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * s with ht
  have h1 := pow_succ_apply_eq_sum (.of fun x y ↦ (ClassHeat.weight c t (x * y⁻¹) : ℂ) :
    Matrix G G ℂ) n a b
  rw [← ClassHeat.exp_convolutionMatrix, ← Matrix.exp_nsmul] at h1
  have h2 : (n + 1) • -((t : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ)) =
      -((s : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ)) := by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    rw [ht]
    push_cast
    have h3 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  rw [h2, ClassHeat.exp_convolutionMatrix, of_apply] at h1
  apply Complex.ofReal_injective
  rw [h1, Complex.ofReal_sum]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [ClassHeat.exp_convolutionMatrix]
  simp only [openPathWeight, of_apply]
  split_ifs <;> simp

/-- **The matrix elements of the products of the Trotter formula** as sums over paths. -/
theorem trotterPow_apply (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (n : ℕ) (U W : E → G) :
    ((NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • diagonal fun U : E → G ↦ (v U : ℂ)) *
      NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ • energy c s fun _ : E → G ↦ 0)) ^ (n + 1)) U W =
      ((∑ ω : E → Fin (n + 1) → G,
        (∏ e, openPathWeight c (((n + 1 : ℕ) : ℝ)⁻¹ * s) n (U e) (W e) (ω e)) *
          Real.exp (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, v fun e ↦ ω e i) : ℝ) : ℂ) := by
  set t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with ht
  rw [pow_succ_apply_eq_sum, Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ G) _ _ fun u ↦ ?_
  change _ = (((∏ e, openPathWeight c (t * s) n (U e) (W e) fun i ↦ u i e) *
    Real.exp (t * ∑ i, v (u i)) : ℝ) : ℂ)
  have h2 : Real.exp (t * ∑ i, v (u i)) =
      (∏ i : Fin n, Real.exp (t * v (u i.castSucc))) * Real.exp (t * v (u (Fin.last n))) := by
    rw [mul_sum, Real.exp_sum, Fin.prod_univ_castSucc]
  have h3 : ∏ e, openPathWeight c (t * s) n (U e) (W e) (fun i ↦ u i e) =
      (if u 0 = U then 1 else 0) *
      ((∏ i : Fin n, ∏ e, ClassHeat.weight c (t * s) (u i.castSucc e * (u i.succ e)⁻¹)) *
        ∏ e, ClassHeat.weight c (t * s) (u (Fin.last n) e * (W e)⁻¹)) := by
    simp only [openPathWeight, prod_mul_distrib]
    rw [Finset.prod_comm]
    congr 1
    by_cases h : u 0 = U
    · rw [ite_eq_left h]
      exact prod_eq_one fun e _ ↦ ite_eq_left (congrFun h e)
    · rw [ite_eq_right h]
      obtain ⟨e, he⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ e) (ite_eq_right he)
  simp only [trotterStep_apply, ← ht]
  rw [h2, h3]
  split_ifs
  · push_cast
    simp only [prod_mul_distrib]
    ring
  · simp

/-- The matrix elements of `A Σ_g c(g) S(g)`. -/
theorem mul_sum_pull_act_apply [Fintype V] [DecidableEq V] (src dst : E → V)
    (A : Matrix (E → G) (E → G) ℂ) (a : (V → G) → ℂ) (U U' : E → G) :
    (A * ∑ g : V → G, a g • pull (act src dst g)) U U' =
      ∑ g : V → G, a g * A U fun e ↦ g (src e) * U' e * (g (dst e))⁻¹ := by
  rw [Matrix.mul_sum, Matrix.sum_apply]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    sum_eq_single (fun e ↦ g (src e) * U' e * (g (dst e))⁻¹)]
  · rw [pull, of_apply, ite_eq_left ((act_eq_iff src dst g _ _).2 rfl), mul_one]
  · intro W _ hW
    rw [pull, of_apply, ite_eq_right fun h ↦ hW ((act_eq_iff src dst g _ _).1 h), mul_zero]
  · exact fun h ↦ (h (mem_univ _)).elim

variable [Fintype V] [DecidableEq V] {src dst : E → V} {P : Type*} [Fintype P]

set_option maxHeartbeats 370000 in
-- The exponential product is expanded in both matrix and path coordinates.
/-- **Two charges after a short time**, for every number of time steps. -/
theorem norm_sum_trotterPow_le {c : G → ℝ} (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s)
    {δ θ B : ℝ} (hδ : ∀ g, |Fintype.card G * ClassHeat.weight c s g - 1| ≤ δ) (hδ1 : δ ≤ 1)
    (hB : Real.exp B - 1 ≤ θ) (hθ1 : θ ≤ 1) {T : P → Finset E} {v : P → (E → G) → ℝ}
    (hv : ∀ p U U', (∀ e ∈ T p, U e = U' e) → v p U = v p U') (hvB : ∀ p U, |v p U| ≤ B)
    (hB0 : 0 ≤ B) {φ ψ : G → ℂ} (hφ1 : ∀ x, ‖φ x‖ ≤ 1) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {z₀ : G}
    (hz₀ : ∀ u, z₀ * u = u * z₀) {ω ω' : ℂ} (hω : ω ≠ 1) (hω' : ω' ≠ 1)
    (hφz : ∀ x, φ (z₀ * x) = ω * φ x) (hψz : ∀ x, ψ (z₀ * x) = ω' * ψ x)
    (hne : ∀ p, (T p).Nonempty) (hlen : ∀ p, #(T p) ≤ 4) {n₁ n₂ : ℕ}
    (hn₁ : ∀ w, #{p | w ∈ (T p).biUnion fun e ↦ {src e, dst e}} ≤ n₁)
    (hn₂ : ∀ w, #{e | src e = w ∨ dst e = w} ≤ n₂)
    (h₁ : n₁ * (θ * (2 ^ 4 * Real.exp 32)) ≤ 1 / 64) (h₂ : n₂ * (δ * Real.exp 8) ≤ 1 / 64)
    {x y : V} {ℓ : V → ℕ} (hℓy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (src e) ≤ ℓ (dst e) + 1 ∧ ℓ (dst e) ≤ ℓ (src e) + 1)
    (hℓT : ∀ p, IsGapless ℓ ((T p).biUnion fun e ↦ {src e, dst e})) (n : ℕ) (U U' : E → G) :
    ‖∑ g : V → G, φ (g x) * ψ (g y) * ((NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ •
        diagonal fun U : E → G ↦ ((∑ p, v p U : ℝ) : ℂ)) * NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ •
          energy c s fun _ : E → G ↦ 0)) ^ (n + 1)) U
            fun e ↦ g (src e) * U' e * (g (dst e))⁻¹‖ ≤
      32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) *
        (∑ g : V → G, ((NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ •
          diagonal fun U : E → G ↦ ((∑ p, v p U : ℝ) : ℂ)) * NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ •
            energy c s fun _ : E → G ↦ 0)) ^ (n + 1)) U
              fun e ↦ g (src e) * U' e * (g (dst e))⁻¹).re := by
  classical
  let _ : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  set t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  set K : (V → G) → ℝ := fun g ↦ ∑ ω : E → Fin (n + 1) → G,
    (∏ e, openPathWeight c (t * s) n (U e) (g (src e) * U' e * (g (dst e))⁻¹) (ω e)) *
      Real.exp (t * ∑ i, ∑ p, v p fun e ↦ ω e i) with hK
  simp only [trotterPow_apply]
  change ‖∑ g : V → G, φ (g x) * ψ (g y) * (K g : ℂ)‖ ≤ _ * (∑ g : V → G, (K g : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  -- the classical model
  set Ω := Fin (n + 1) → G with hΩ
  set ρ : Measure Ω := ProbabilityTheory.uniformOn Set.univ with hρ
  set μ : Measure G := ProbabilityTheory.uniformOn Set.univ with hμ
  set M : ℝ := (Fintype.card G : ℝ) with hM
  set M' : ℝ := (Fintype.card Ω : ℝ) with hM'
  have hM0 : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have hM'0 : 0 < M' := Nat.cast_pos.2 Fintype.card_pos
  set k : E → G → G → Ω → ℝ := fun e a b ξ ↦
    M' * M * openPathWeight c (t * s) n (U e) (a * U' e * b⁻¹) ξ with hk
  set f : P → (E → Ω) → ℝ := fun p ω ↦ Real.exp (t * ∑ i, v p fun e ↦ ω e i) - 1 with hf
  have hk0 : ∀ e a b ξ, 0 ≤ k e a b ξ := fun e a b ξ ↦ mul_nonneg (by positivity)
    (openPathWeight_nonneg h (by positivity) _ _ _ _)
  have hP : IsPathWeight ρ k f T δ θ :=
    { measurable_link := fun e ↦ .of_discrete
      nonneg := hk0
      bounded := ⟨∑ q : E × G × G × Ω, k q.1 q.2.1 q.2.2.1 q.2.2.2, fun e a b ξ ↦
        single_le_sum (f := fun q : E × G × G × Ω ↦ k q.1 q.2.1 q.2.2.1 q.2.2.2)
          (fun q _ ↦ hk0 _ _ _ _) (mem_univ (e, a, b, ξ))⟩
      mass := fun e a b ↦ by
        have h1 : ∫ ξ, k e a b ξ ∂ρ = M'⁻¹ * ∑ ξ, k e a b ξ := by
          rw [integral_fintype .of_finite, mul_sum]
          exact sum_congr rfl fun ξ _ ↦ by rw [hρ, uniform_real_singleton, smul_eq_mul]
        rw [h1]
        simp only [hk]
        rw [← mul_sum, sum_openPathWeight, mul_assoc, ← mul_assoc M'⁻¹,
          inv_mul_cancel₀ hM'0.ne', one_mul]
        exact hδ _
      measurable_term := fun p ↦ .of_discrete
      local_term := fun p ω ω' h1 ↦ by
        simp only [hf]
        congr 3
        exact sum_congr rfl fun i _ ↦ hv p _ _ fun e he ↦ by rw [h1 e he]
      abs_le := fun p ω ↦ by
        have h1 : |t * ∑ i, v p fun e ↦ ω e i| ≤ B := by
          rw [abs_mul, abs_of_pos ht0]
          calc _ ≤ t * ∑ _i : Fin (n + 1), B := mul_le_mul_of_nonneg_left
                ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hvB p _)) ht0.le
            _ = B := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ht,
                inv_mul_cancel₀ (by positivity), one_mul]
        obtain ⟨h2, h3⟩ := _root_.abs_le.1 h1
        have h4 := Real.exp_le_exp.2 h3
        have h5 := Real.exp_le_exp.2 h2
        have h6 := Real.add_one_le_exp (-B)
        have h7 := Real.add_one_le_exp B
        simp only [hf]
        rw [_root_.abs_le]
        constructor <;> linarith }
  have hzp : MeasurePreserving (z₀ * ·) μ μ := by
    refine ⟨.of_discrete, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply .of_discrete .of_discrete, hμ, ProbabilityTheory.uniformOn_univ,
      ProbabilityTheory.uniformOn_univ]
    rw [← Set.image_mul_left', Measure.count_injective_image (mul_right_injective z₀⁻¹)]
  have hcen : ∀ a w b : G, z₀ * a * w * (z₀ * b)⁻¹ = a * w * b⁻¹ := fun a w b ↦ by
    have h3 : z₀ * a * w * (z₀ * b)⁻¹ = z₀ * (a * w * b⁻¹) * z₀⁻¹ := by group
    rw [h3, hz₀, mul_inv_cancel_right]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 1)
  have hθ0 : 0 ≤ θ := (sub_nonneg.2 (Real.one_le_exp hB0)).trans hB
  have key := hP.norm_integral_charges_le (μ := μ) (src := src) (dst := dst) (φ := φ) (ψ := ψ)
    .of_discrete .of_discrete hφ1 hψ1 hzp (fun e a b ξ ↦ by simp only [hk, hcen]) hω hω' hφz hψz
    hne hlen hδ0 hδ1 hθ0 hθ1 hn₁ hn₂ h₁ h₂ (x := x) hℓ hℓT hℓy le_rfl
  have hW : ∀ g : V → G, LGT.pathWeight ρ src dst k f g = M ^ Fintype.card E * K g := fun g ↦ by
    rw [LGT.pathWeight, hρ, integral_pi_uniform, smul_eq_mul, hK, mul_sum, mul_sum]
    refine sum_congr rfl fun ω _ ↦ ?_
    simp only [hk, hf, add_sub_cancel]
    rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum, sum_comm, ← hM',
      mul_pow, inv_pow]
    field_simp
  have hE : 0 < M ^ Fintype.card E := pow_pos hM0 _
  have hE' : 0 < M⁻¹ ^ Fintype.card V := pow_pos (inv_pos.2 hM0) _
  simp only [hW] at key
  rw [hμ, integral_pi_uniform, integral_pi_uniform, ← mul_sum, smul_eq_mul, ← hM] at key
  have h3 : ∑ g : V → G, φ (g x) * ψ (g y) * ((M ^ Fintype.card E * K g : ℝ) : ℂ) =
      ((M ^ Fintype.card E : ℝ) : ℂ) * ∑ g : V → G, φ (g x) * ψ (g y) * (K g : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    push_cast
    ring
  rw [h3, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le,
    Real.norm_of_nonneg hE'.le] at key
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) hE') hE
  ring

/-- **Two charges after a short time.** Let `c(g) ≤ 0` for `g ≠ 1`, `||G| p_s - 1| ≤ δ` for the heat
kernel, `|v_p| ≤ B`, `e^B - 1 ≤ θ`, with `δ` and `θ` small, and let `φ` and `ψ` be multiplied by
numbers `≠ 1` under a central element. Then `e^{-s Σ h_e + Σ_p v_p} Σ_g φ(g_x) ψ(g_y) S(g)` is
dominated in every entry by `C e^{-ℓ(x)} e^{-s Σ h_e + Σ_p v_p} Σ_g S(g)`. -/
theorem entryDominated_charges {c : G → ℝ} (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s)
    {δ θ B : ℝ} (hδ : ∀ g, |Fintype.card G * ClassHeat.weight c s g - 1| ≤ δ) (hδ1 : δ ≤ 1)
    (hB : Real.exp B - 1 ≤ θ) (hθ1 : θ ≤ 1) {T : P → Finset E} {v : P → (E → G) → ℝ}
    (hv : ∀ p U U', (∀ e ∈ T p, U e = U' e) → v p U = v p U') (hvB : ∀ p U, |v p U| ≤ B)
    (hB0 : 0 ≤ B) {φ ψ : G → ℂ} (hφ1 : ∀ x, ‖φ x‖ ≤ 1) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {z₀ : G}
    (hz₀ : ∀ u, z₀ * u = u * z₀) {ω ω' : ℂ} (hω : ω ≠ 1) (hω' : ω' ≠ 1)
    (hφz : ∀ x, φ (z₀ * x) = ω * φ x) (hψz : ∀ x, ψ (z₀ * x) = ω' * ψ x)
    (hne : ∀ p, (T p).Nonempty) (hlen : ∀ p, #(T p) ≤ 4) {n₁ n₂ : ℕ}
    (hn₁ : ∀ w, #{p | w ∈ (T p).biUnion fun e ↦ {src e, dst e}} ≤ n₁)
    (hn₂ : ∀ w, #{e | src e = w ∨ dst e = w} ≤ n₂)
    (h₁ : n₁ * (θ * (2 ^ 4 * Real.exp 32)) ≤ 1 / 64) (h₂ : n₂ * (δ * Real.exp 8) ≤ 1 / 64)
    {x y : V} {ℓ : V → ℕ} (hℓy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (src e) ≤ ℓ (dst e) + 1 ∧ ℓ (dst e) ≤ ℓ (src e) + 1)
    (hℓT : ∀ p, IsGapless ℓ ((T p).biUnion fun e ↦ {src e, dst e})) :
    EntryDominated (NormedSpace.exp (energy c s fun U ↦ ∑ p, v p U) *
        ∑ g : V → G, (φ (g x) * ψ (g y)) • pull (act src dst g))
      (((32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) : ℝ) : ℂ) •
        (NormedSpace.exp (energy c s fun U ↦ ∑ p, v p U) *
          ∑ g : V → G, (1 : ℂ) • pull (act src dst g))) := by
  intro U U'
  set r : ℝ := 32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) with hr
  rw [Matrix.smul_apply, mul_sum_pull_act_apply, mul_sum_pull_act_apply, smul_eq_mul]
  simp only [one_mul]
  set A := energy c s fun U : E → G ↦ ∑ p, v p U with hA
  have hreal : ∀ W, NormedSpace.exp A U W = ((NormedSpace.exp A U W).re : ℂ) := fun W ↦ by
    rw [hA, energy_eq_map, exp_map_ofReal, Matrix.map_apply, Complex.ofReal_re]
  -- the limit
  have h1 : energy c s (fun U : E → G ↦ ∑ p, v p U) =
      (diagonal fun U ↦ ((∑ p, v p U : ℝ) : ℂ)) + energy c s fun _ ↦ 0 := by
    rw [energy, energy, add_comm]
    simp
  have h2 := IsReflectionPositive.tendsto_trotter
    (diagonal fun U : E → G ↦ ((∑ p, v p U : ℝ) : ℂ)) (energy c s fun _ : E → G ↦ 0)
  rw [← h1, ← hA] at h2
  have h3 : ∀ W, Tendsto (fun n : ℕ ↦ ((NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ •
      diagonal fun U : E → G ↦ ((∑ p, v p U : ℝ) : ℂ)) * NormedSpace.exp (((n + 1 : ℕ) : ℂ)⁻¹ •
        energy c s fun _ : E → G ↦ 0)) ^ (n + 1)) U W) atTop (𝓝 (NormedSpace.exp A U W)) :=
    fun W ↦ ((continuous_id.matrix_elem U W).tendsto _).comp h2
  have h4 : ‖∑ g : V → G, φ (g x) * ψ (g y) *
      NormedSpace.exp A U fun e ↦ g (src e) * U' e * (g (dst e))⁻¹‖ ≤
        r * (∑ g : V → G, NormedSpace.exp A U fun e ↦ g (src e) * U' e * (g (dst e))⁻¹).re :=
    le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun g _ ↦ (h3 _).const_mul _).norm
      (((Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun g _ ↦ h3 _)).const_mul r)
      fun n ↦ norm_sum_trotterPow_le h hs hδ hδ1 hB hθ1 hv hvB hB0 hφ1 hψ1 hz₀ hω hω' hφz hψz hne
        hlen hn₁ hn₂ h₁ h₂ hℓy hℓ hℓT n U U'
  refine (Complex.real_le_real.2 h4).trans (le_of_eq ?_)
  rw [Complex.ofReal_mul]
  congr 1
  rw [Complex.re_sum, Complex.ofReal_sum]
  exact sum_congr rfl fun g _ ↦ (hreal _).symm

end GroupFold

end LGT

end
