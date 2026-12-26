/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingInfrared
import LGTLean.Net.BlockShift

/-!
# Order on the whole torus where the finite criterion fails

The quantum Ising model on `(ℤ/L)²`, `L` even, and its classical approximations with the time step
`1/(m + 1)`. If the finite criterion fails at `(a, β)`, then at `(ρ a, β/ρ)`, `ρ > 1`, the
correlations of **all** pairs of spins at one time are bounded below by one `c > 0`, uniformly in
the size of the torus (`LGT.Ising.exists_torus_order`).

*Proof.* `LGT.GroupElement.exists_box_order` gives this for all pairs at a distance of at most `n`
for every fixed `n`, on large tori. So the mean square of the average `B_x` over an `n × n` square
is at least `c₁ > 0`, uniformly in `n`. By the infrared bound `LGT.Ising.infrared_ground` the
averages over two squares differ by at most `O(n^{-1/2})` in the norm of the ground state, for a
shift by at most `n`, and with doubling of the side for all shifts, uniformly in `L`
(`LGT.Block.seminorm_sub_le`). For large `n` two spins in the two squares are therefore correlated,
and with the inequality of Griffiths any two spins.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter LGT.FieldResponse
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

/-- The elements of the exponential of a real symmetric matrix. -/
theorem Matrix.IsHermitian.exp_smul_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : ℝ) (x y : n) :
    NormedSpace.exp (u • A) x y =
      ∑ i, Real.exp (u * hA.eigenvalues i) * (hA.eigenfunction i x * hA.eigenfunction i y) := by
  set U : (Matrix n n ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary with hU
  have h1 : u • A = U * (diagonal fun i ↦ u * hA.eigenvalues i) * (U⁻¹ : (Matrix n n ℝ)ˣ) := by
    have h2 := hA.spectral_theorem
    have h3 : (diagonal fun i ↦ u * hA.eigenvalues i) = u • diagonal hA.eigenvalues := by
      rw [← diagonal_smul]
      rfl
    rw [h3, mul_smul_comm, smul_mul_assoc]
    congr 1
  have h4 : ∀ i, (U : Matrix n n ℝ) x i = hA.eigenfunction i x := fun i ↦ rfl
  have h5 : ∀ i, ((U⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) i y = hA.eigenfunction i y := fun i ↦ rfl
  rw [h1, Matrix.exp_units_conj, Matrix.exp_diagonal, Matrix.mul_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, h4, h5, Pi.coe_exp, Real.exp_eq_exp_ℝ]
  ring

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l : ℕ} [NeZero l]

/-- The product of the spins at two vertices. -/
def pairSign (p q : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) : ℝ := signR (U p) * signR (U q)

/-- The correlation of two spins in the classical model at one time. -/
def timePair (l N : ℕ) [NeZero l] [NeZero N] (w y : ℝ) (u v : Box (sides l N)) : ℝ :=
  mean (bsrc (sides l N)) (bdst (sides l N)) (dirCoupling (sides l N)
    (spaceTime (Real.tanh y) w)) fun σ ↦ spin {u} σ * spin {v} σ

/-! ### From the classical model to the ground state -/

theorem pathSum_pair (n : ℕ) (w y : ℝ) (p q : Fin 2 → ZMod l)
    (A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    pathSum l n w y 0 (pairSign p q) A / pathSum l n w y 0 (fun _ ↦ 1) A =
      timePair l (n + 1) w y (columnEquiv l (n + 1) (p, 0)) (columnEquiv l (n + 1) (q, 0)) := by
  have h1 : ∀ Φ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, pathSum l n w y 0 Φ A =
      ∑ ω, Φ (fun p ↦ ω p 0) * pathWeight l n w y ω := fun Φ ↦ by
    simp only [pathSum, zero_mul, Real.exp_zero, mul_one]
    exact sum_congr rfl fun ω _ ↦ mul_comm _ _
  rw [h1, h1, timePair, mean, coupledMean]
  congr 1
  · refine Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ ?_
    rw [spin, spin, prod_singleton, prod_singleton]
    rfl
  · refine Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ ?_
    rw [one_mul]
    rfl

/-- The correlation of two spins in the ground state. -/
def groundPair (l : ℕ) [NeZero l] (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂)
    (p q : Fin 2 → ZMod l) : ℝ :=
  ∑ U, pairSign p q U *
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2

/-- The mean of an observable at the time `T`. -/
def thermalPair (l : ℕ) [NeZero l] (a b : ℝ) (T : ℕ) (p q : Fin 2 → ZMod l) : ℝ :=
  fieldTrace l a b 0 T (pairSign p q) (fun _ ↦ 0) / fieldTrace l a b 0 T (fun _ ↦ 1) fun _ ↦ 0

theorem fieldTrace_zero (a b u : ℝ) (Φ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    fieldTrace l a b 0 u Φ (fun _ ↦ 0) =
      ∑ i, Real.exp (u * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i) *
        ∑ U, Φ U * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i U ^ 2 := by
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  rw [fieldTrace, addField, zero_smul, add_zero, trace]
  simp only [Matrix.diag_apply, diagonal_mul, hM.exp_smul_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun U _ ↦ by ring

theorem fieldTrace_one_pos (a b u : ℝ) : 0 < fieldTrace l a b 0 u (fun _ ↦ 1) fun _ ↦ 0 := by
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  rw [fieldTrace, addField, zero_smul, add_zero, diagonal_one, one_mul, hM.trace_exp_smul]
  exact sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

/-- The limit of small time steps. -/
theorem tendsto_timePair (a b : ℝ) {T : ℕ} (hT : 0 < T) (p q : Fin 2 → ZMod l) :
    Tendsto (fun m ↦ timePair l (T * (m + 1) - 1 + 1) (stepTime b m) (a / (m + 1))
      (columnEquiv l _ (p, 0)) (columnEquiv l _ (q, 0))) atTop (𝓝 (thermalPair l a b T p q)) := by
  have h1 := tendsto_stepPath (l := l) a b 0 (pairSign p q) (fun _ ↦ 0) hT
  have h2 := tendsto_stepPath (l := l) a b 0 (fun _ ↦ 1) (fun _ ↦ 0) hT
  refine (h1.div h2 (fieldTrace_one_pos a b T).ne').congr fun m ↦ ?_
  change stepPath l a b 0 (pairSign p q) (fun _ ↦ 0) T m /
    stepPath l a b 0 (fun _ ↦ 1) (fun _ ↦ 0) T m = _
  rw [stepPath, stepPath, zero_div, mul_div_mul_left _ _
    (pow_pos (stepFactor_pos _) _).ne', pathSum_pair]

/-- The limit of a long time. -/
theorem tendsto_thermalPair {a b : ℝ} (hb : 0 < b) {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    (p q : Fin 2 → ZMod l) :
    Tendsto (fun T : ℕ ↦ thermalPair l a b T p q) atTop (𝓝 (groundPair l a b i₀ p q)) := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have hlt := (twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀).1
  have key : ∀ Φ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, Tendsto (fun T : ℕ ↦
      Real.exp (-(T * hM.eigenvalues i₀)) * fieldTrace l a b 0 T Φ fun _ ↦ 0) atTop
        (𝓝 (∑ U, Φ U * hM.eigenfunction i₀ U ^ 2)) := fun Φ ↦ by
    have h1 : ∀ T : ℕ, Real.exp (-(T * hM.eigenvalues i₀)) * fieldTrace l a b 0 T Φ (fun _ ↦ 0) =
        ∑ i, Real.exp (-(T * (hM.eigenvalues i₀ - hM.eigenvalues i))) *
          ∑ U, Φ U * hM.eigenfunction i U ^ 2 := fun T ↦ by
      rw [fieldTrace_zero, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp only [h1]
    have h2 : ∑ U, Φ U * hM.eigenfunction i₀ U ^ 2 = ∑ i, (if i = i₀ then (1 : ℝ) else 0) *
        ∑ U, Φ U * hM.eigenfunction i U ^ 2 := by simp
    rw [h2]
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.mul_const _ ?_
    by_cases hi : i = i₀
    · subst hi
      simp
    · rw [ite_eq_right hi]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hlt i hi)))
  have h1 := key (pairSign p q)
  have h2 := key fun _ ↦ 1
  have h3 : ∑ U, 1 * hM.eigenfunction i₀ U ^ 2 = 1 := by
    have h4 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h4
    exact (sum_congr rfl fun U _ ↦ by ring).trans h4
  rw [h3] at h2
  have h4 := h1.div h2 one_ne_zero
  rw [div_one] at h4
  refine h4.congr fun T ↦ ?_
  rw [Pi.div_apply, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

/-! ### Two spins of two squares -/

theorem timePair_mul_le {N : ℕ} [NeZero N] {w y : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y)
    (u v z : Box (sides l N)) :
    timePair l N w y u v * timePair l N w y v z ≤ timePair l N w y u z := by
  set t := dirCoupling (sides l N) (spaceTime (Real.tanh y) w) with ht
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ (spaceTime_mem hw hw1 hy e.2).1
  have ht1 : ∀ e, t e ≤ 1 := fun e ↦ (spaceTime_mem hw hw1 hy e.2).2.le
  have h1 := sum_mul_sum_le (src := bsrc (sides l N)) (dst := bdst (sides l N)) ht0 ht1
    ((isPositive_spin {u}).mul (isPositive_spin {v}))
      ((isPositive_spin {v}).mul (isPositive_spin {z}))
  have hZ : 0 < ∑ σ, Ising.weight (bsrc (sides l N)) (bdst (sides l N)) t σ :=
    circleSum_pos hw hy
  have h2 : ∀ σ : Box (sides l N) → ℤˣ, spin {u} σ * spin {v} σ * (spin {v} σ * spin {z} σ) =
      spin {u} σ * spin {z} σ := fun σ ↦ by
    have h3 : spin {v} σ * spin {v} σ = 1 := by
      rcases spin_eq {v} σ with h | h <;> rw [h] <;> norm_num
    linear_combination (spin {u} σ * spin {z} σ) * h3
  simp only [h2] at h1
  have h4 : ∀ u v, timePair l N w y u v = (∑ σ, spin {u} σ * spin {v} σ *
      Ising.weight (bsrc (sides l N)) (bdst (sides l N)) t σ) /
        ∑ σ, Ising.weight (bsrc (sides l N)) (bdst (sides l N)) t σ := fun _ _ ↦ rfl
  rw [h4, h4, h4, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have h3 := mul_le_mul_of_nonneg_right h1 hZ.le
  refine h3.trans (le_of_eq ?_)
  ring

/-- A function times the ground state, in the Hilbert space. -/
def groundMap (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂) : (((Fin 2 → ZMod l) → ℤ₂) → ℝ) →ₗ[ℝ]
    EuclideanSpace ℝ ((Fin 2 → ZMod l) → ℤ₂) where
  toFun f := WithLp.toLp 2 fun U ↦ f U *
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U
  map_add' f g := by ext U; simp [add_mul]
  map_smul' c f := by ext U; simp [mul_assoc]

/-- The norm of a function times the ground state. -/
def groundNorm (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂) :
    Seminorm ℝ (((Fin 2 → ZMod l) → ℤ₂) → ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ ((Fin 2 → ZMod l) → ℤ₂))).comp (groundMap a b i₀)

theorem groundNorm_sq (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂)
    (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : groundNorm a b i₀ f ^ 2 = ∑ U, (f U *
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U) ^ 2 := by
  change ‖(WithLp.toLp 2 fun U ↦ f U * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a
    b).eigenfunction i₀ U : EuclideanSpace ℝ ((Fin 2 → ZMod l) → ℤ₂))‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun U _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- **The averages over two squares** are close in the ground state, uniformly in the torus. -/
theorem groundNorm_average_sub_le (hl : Even l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    {n : ℕ} (hn : 0 < n) (hnl : n ≤ l) (x y : Fin 2 → ZMod l) :
    groundNorm a b i₀ (fun U ↦ Block.average n x (fun p ↦ signR (U p)) -
      Block.average n y fun p ↦ signR (U p)) ≤
        12 * Real.sqrt (Real.sqrt (32 * b / a)) / Real.sqrt n := by
  refine Block.seminorm_sub_le (s := fun (U : (Fin 2 → ZMod l) → ℤ₂) p ↦ signR (U p))
    (Real.sqrt_nonneg _) (fun n j hn hnl hj x ν ↦ ?_) hn hnl x y
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F : ((Fin 2 → ZMod l) → ℤ₂) → ℝ := fun U ↦ Block.average n x (fun p ↦ signR (U p)) -
    Block.average n (x + Pi.single ν (j : ZMod l)) fun p ↦ signR (U p) with hF
  have h1 : F = gradSpin (Block.flow n j x ν) := funext fun U ↦
    (Block.average_sub_eq n j x ν fun p ↦ signR (U p)).symm
  have h2 := infrared_ground hl ha hb hi₀ (Block.flow n j x ν)
    (fun p ↦ Block.coefficient n x p - Block.coefficient n (x + Pi.single ν (j : ZMod l)) p)
    fun U ↦ by
      rw [← h1, hF]
      dsimp only
      rw [Block.average_eq, Block.average_eq, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ ↦ by ring
  have h3 := Block.sum_flow_sq_le hn hnl hj x ν
  have h4 := Block.sum_sub_sq_le hn hnl x (x + Pi.single ν (j : ZMod l))
  rw [← h1, ← groundNorm_sq] at h2
  have h5 : (groundNorm a b i₀ F ^ 2) ^ 2 ≤ 32 * b / a / (n : ℝ) ^ 2 := by
    refine h2.trans ?_
    calc _ ≤ 8 * b / a * 1 * (4 / (n : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have h6 : groundNorm a b i₀ F ^ 2 ≤ Real.sqrt (32 * b / a) / n := by
    refine (Real.le_sqrt_of_sq_le h5).trans (le_of_eq ?_)
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn0.le]
  refine (Real.le_sqrt_of_sq_le h6).trans (le_of_eq ?_)
  rw [Real.sqrt_div (Real.sqrt_nonneg _)]

theorem sum_average_mul (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂) (n : ℕ) (x y : Fin 2 → ZMod l) :
    ∑ U, Block.average n x (fun p ↦ signR (U p)) * Block.average n y (fun p ↦ signR (U p)) *
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2 =
        (((n : ℝ) ^ 2)⁻¹) ^ 2 * ∑ q ∈ range n ×ˢ range n, ∑ q' ∈ range n ×ˢ range n,
          groundPair l a b i₀ (Block.shift x q.1 q.2) (Block.shift y q'.1 q'.2) := by
  simp only [groundPair]
  rw [sum_congr rfl fun q _ ↦ sum_comm, sum_comm, mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  simp only [Block.average, ← sum_product' (range n) (range n) (fun i k ↦ signR
    (U (Block.shift x i k))), ← sum_product' (range n) (range n) (fun i k ↦ signR
      (U (Block.shift y i k)))]
  have h1 : ∑ q ∈ range n ×ˢ range n, ∑ q' ∈ range n ×ˢ range n,
      pairSign (Block.shift x q.1 q.2) (Block.shift y q'.1 q'.2) U *
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2 =
      ((∑ q ∈ range n ×ˢ range n, signR (U (Block.shift x q.1 q.2))) *
        ∑ q' ∈ range n ×ˢ range n, signR (U (Block.shift y q'.1 q'.2))) *
          (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2 := by
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sum_mul]
    rfl
  rw [h1]
  ring

/-- **Two correlated spins in any two squares**, if the spins in every square are correlated. -/
theorem exists_pair_of_squares (hl : Even l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    {n : ℕ} (hn : 0 < n) (hnl : n ≤ l) {c : ℝ}
    (hc : 144 * Real.sqrt (32 * b / a) ≤ c * n)
    (hsq : ∀ (x : Fin 2 → ZMod l) (i k i' k' : ℕ), i < n → k < n → i' < n → k' < n →
      c ≤ groundPair l a b i₀ (Block.shift x i k) (Block.shift x i' k')) (x y : Fin 2 → ZMod l) :
    ∃ i k i' k' : ℕ, i < n ∧ k < n ∧ i' < n ∧ k' < n ∧
      c / 2 ≤ groundPair l a b i₀ (Block.shift x i k) (Block.shift y i' k') := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set v := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ with hv
  set B : (Fin 2 → ZMod l) → ((Fin 2 → ZMod l) → ℤ₂) → ℝ :=
    fun x U ↦ Block.average n x fun p ↦ signR (U p) with hB
  have hcard : (((n : ℝ) ^ 2)⁻¹) ^ 2 * (((n * n : ℕ) : ℝ) * (n * n : ℕ)) = 1 := by
    push_cast
    field_simp
  have hself : ∀ x, c ≤ ∑ U, B x U * B x U * v U ^ 2 := fun x ↦ by
    rw [sum_average_mul]
    have h1 : ∑ _q ∈ range n ×ˢ range n, ∑ _q' ∈ range n ×ˢ range n, c ≤
        ∑ q ∈ range n ×ˢ range n, ∑ q' ∈ range n ×ˢ range n,
          groundPair l a b i₀ (Block.shift x q.1 q.2) (Block.shift x q'.1 q'.2) :=
      sum_le_sum fun q hq ↦ sum_le_sum fun q' hq' ↦ by
        obtain ⟨h1, h2⟩ := mem_product.1 hq
        obtain ⟨h3, h4⟩ := mem_product.1 hq'
        exact hsq x _ _ _ _ (mem_range.1 h1) (mem_range.1 h2) (mem_range.1 h3) (mem_range.1 h4)
    rw [sum_const, sum_const, card_product, card_range, nsmul_eq_mul, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (((n : ℝ) ^ 2)⁻¹))
    refine le_trans (le_of_eq ?_) h2
    rw [← mul_assoc ((n * n : ℕ) : ℝ), ← mul_assoc, hcard, one_mul]
  have hdiff : ∑ U, (B x U - B y U) ^ 2 * v U ^ 2 ≤ c := by
    have h1 := groundNorm_average_sub_le hl ha hb hi₀ hn hnl x y
    have h2 := pow_le_pow_left₀ (apply_nonneg _ _) h1 2
    rw [groundNorm_sq, div_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hn0.le] at h2
    refine le_trans (le_of_eq (sum_congr rfl fun U _ ↦ (mul_pow _ _ _).symm)) (h2.trans ?_)
    rw [div_le_iff₀ hn0]
    norm_num
    exact hc
  have hxy : c / 2 ≤ ∑ U, B x U * B y U * v U ^ 2 := by
    have h1 : ∑ U, (B x U - B y U) ^ 2 * v U ^ 2 = ∑ U, B x U * B x U * v U ^ 2 +
        ∑ U, B y U * B y U * v U ^ 2 - 2 * ∑ U, B x U * B y U * v U ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun U _ ↦ by ring
    linarith [hself x, hself y]
  rw [sum_average_mul] at hxy
  by_contra! hno
  have h1 : ∑ q ∈ range n ×ˢ range n, ∑ q' ∈ range n ×ˢ range n,
      groundPair l a b i₀ (Block.shift x q.1 q.2) (Block.shift y q'.1 q'.2) <
        ∑ _q ∈ range n ×ˢ range n, ∑ _q' ∈ range n ×ˢ range n, c / 2 := by
    have hne : (range n ×ˢ range n).Nonempty := ⟨(0, 0), by simp [hn]⟩
    refine sum_lt_sum_of_nonempty hne fun q hq ↦ sum_lt_sum_of_nonempty hne fun q' hq' ↦ ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨h3, h4⟩ := mem_product.1 hq'
    exact hno _ _ _ _ (mem_range.1 h1) (mem_range.1 h2) (mem_range.1 h3) (mem_range.1 h4)
  rw [sum_const, sum_const, card_product, card_range, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (((n : ℝ) ^ 2)⁻¹) ^ 2)
  rw [← mul_assoc ((n * n : ℕ) : ℝ), ← mul_assoc, hcard, one_mul] at h2
  linarith

/-! ### Order on the whole torus -/

/-- **All pairs of spins at one time are correlated**, uniformly in the size of the torus. -/
theorem exists_torus_order {a β ρ : ℝ} (ha : 0 < a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hρ : 1 < ρ) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) [NeZero l], Even l → L₀ ≤ l →
      ∀ᶠ T : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) [NeZero N], N = T * (m + 1) →
        ∀ u v : Box (sides l N), u none = v none →
          c ≤ timePair l N (stepTime (-(2 * (β / ρ))) m) (ρ * a / (m + 1)) u v := by
  obtain ⟨c₀, hc₀, hbox⟩ := exists_box_order ha hβ hno hρ
  have hρ0 : 0 < ρ := by linarith
  set a' := ρ * a with ha'
  set b := -(2 * (β / ρ)) with hbdef
  have ha0 : 0 < a' := by positivity
  have hb : 0 < b := by
    have := div_neg_of_neg_of_pos hβ hρ0
    rw [hbdef]
    linarith
  set c₁ := c₀ ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  -- the side of the squares
  obtain ⟨n, hn⟩ := exists_nat_gt (144 * Real.sqrt (32 * b / a') / c₁)
  have hn1 : 144 * Real.sqrt (32 * b / a') ≤ c₁ * (n + 1 : ℕ) := by
    rw [div_lt_iff₀ hc₁0] at hn
    push_cast
    nlinarith
  obtain ⟨L₀, hL₀⟩ := hbox (n + 1)
  refine ⟨c₀ * (c₁ / 4) * c₀, by positivity, max (L₀ + 1) (n + 1), fun l _ hl hlL ↦ ?_⟩
  have hlL1 : L₀ + 1 ≤ l := (le_max_left _ _).trans hlL
  have hnl : n + 1 ≤ l := (le_max_right _ _).trans hlL
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
  -- spins close to each other, classical
  have hnear : ∀ T : ℕ, L₀ + 1 ≤ T → ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) [NeZero N], N = T * (m + 1) →
      ∀ (z : ZMod N) (x : Fin 2 → ZMod (M + 1)) (i k : ℕ), i ≤ n + 1 → k ≤ n + 1 →
        c₀ ≤ timePair (M + 1) N (stepTime b m) (a' / (m + 1)) (columnEquiv (M + 1) N (x, z))
          (columnEquiv (M + 1) N (Block.shift x i k, z)) := fun T hT ↦ by
    obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    refine (hL₀ M T' (by omega) (by omega)).mono fun m hm N _ hN z x i k hi hk ↦ ?_
    have h1 := hm N hN i k hi hk (columnEquiv (M + 1) N (x, z))
    rw [stepPlane_eq] at h1
    have h2 : columnEquiv (M + 1) N (x, z) +
        (Pi.single (some 0) (i : ZMod (sides (M + 1) N (some 0))) +
          Pi.single (some 1) (k : ZMod (sides (M + 1) N (some 1)))) =
            columnEquiv (M + 1) N (Block.shift x i k, z) := by
      funext μ
      rcases μ with - | μ
      · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none _).symm,
          Pi.single_eq_of_ne (Option.some_ne_none _).symm, add_zero, add_zero]
        rfl
      · fin_cases μ <;> simp [columnEquiv, Block.shift] <;> rfl
    rw [h2] at h1
    exact h1
  have hsymm : ∀ (N : ℕ) [NeZero N] (w y : ℝ) (u v : Box (sides (M + 1) N)),
      timePair (M + 1) N w y u v = timePair (M + 1) N w y v u := fun N _ w y u v ↦ by
    rw [timePair, timePair]
    congr 1
    exact funext fun σ ↦ mul_comm _ _
  -- the bounds for the parameters
  have hpar : ∀ m : ℕ, 0 ≤ stepTime b m ∧ stepTime b m < 1 ∧ 0 ≤ a' / ((m : ℝ) + 1) := fun m ↦
    ⟨(stepTime_pos b m).le, stepTime_lt_one hb m, by positivity⟩
  have hNe : ∀ T m : ℕ, 0 < T → T * (m + 1) - 1 + 1 = T * (m + 1) := fun T m hT ↦ time_eq hT m
  -- the ground state
  have hM := isHermitian_twistedMatrix (l := M + 1) (fun _ ↦ 1) a' b
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hM.eigenvalues
  have hsq : ∀ (x : Fin 2 → ZMod (M + 1)) (i k i' k' : ℕ), i < n + 1 → k < n + 1 → i' < n + 1 →
      k' < n + 1 → c₁ ≤ groundPair (M + 1) a' b i₀ (Block.shift x i k) (Block.shift x i' k') :=
    fun x i k i' k' hi hk hi' hk' ↦ by
      refine ge_of_tendsto (tendsto_thermalPair hb hi₀ _ _) ?_
      filter_upwards [eventually_ge_atTop (L₀ + 1)] with T hT
      refine ge_of_tendsto (tendsto_timePair a' b (by omega : 0 < T) _ _) ?_
      filter_upwards [hnear T hT] with m hm
      obtain ⟨h1, h2, h3⟩ := hpar m
      set z := Block.shift x (min i i') (min k k') with hz
      have hs : ∀ i k i₁ k₁ : ℕ, i₁ ≤ i → k₁ ≤ k →
          Block.shift (Block.shift x i₁ k₁) (i - i₁) (k - k₁) = Block.shift x i k :=
        fun i k i₁ k₁ hi hk ↦ by
          funext μ
          fin_cases μ
          · change x 0 + (i₁ : ZMod (M + 1)) + ((i - i₁ : ℕ) : ZMod (M + 1)) =
              x 0 + (i : ZMod (M + 1))
            rw [Nat.cast_sub hi]
            ring
          · change x 1 + (k₁ : ZMod (M + 1)) + ((k - k₁ : ℕ) : ZMod (M + 1)) =
              x 1 + (k : ZMod (M + 1))
            rw [Nat.cast_sub hk]
            ring
      have h4 := hm _ (hNe T m (by omega)) 0 z (i - min i i') (k - min k k') (by omega) (by omega)
      have h5 := hm _ (hNe T m (by omega)) 0 z (i' - min i i') (k' - min k k')
        (by omega) (by omega)
      rw [hs _ _ _ _ (min_le_left _ _) (min_le_left _ _), hsymm] at h4
      rw [hs _ _ _ _ (min_le_right _ _) (min_le_right _ _)] at h5
      refine le_trans ?_ (timePair_mul_le h1 h2 h3 _ (columnEquiv (M + 1) _ (z, 0)) _)
      rw [hc₁, sq]
      exact mul_le_mul h4 h5 hc₀.le (hc₀.le.trans h4)
  have hfar := exists_pair_of_squares hl ha0 hb hi₀ (Nat.succ_pos n) hnl hn1 hsq
  -- back to the classical model
  have hback : ∀ᶠ T : ℕ in atTop, ∀ p q : Fin 2 → ZMod (M + 1),
      c₁ / 2 ≤ groundPair (M + 1) a' b i₀ p q → c₁ / 4 < thermalPair (M + 1) a' b T p q := by
    refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
    by_cases h : c₁ / 2 ≤ groundPair (M + 1) a' b i₀ p q
    · filter_upwards [(tendsto_thermalPair hb hi₀ p q).eventually_const_lt
        (by linarith : c₁ / 4 < groundPair (M + 1) a' b i₀ p q)] with T hT _ using hT
    · exact .of_forall fun T h' ↦ (h h').elim
  filter_upwards [hback, eventually_ge_atTop (L₀ + 1)] with T hT hT1
  have hT0 : 0 < T := by omega
  have hback' : ∀ᶠ m : ℕ in atTop, ∀ p q : Fin 2 → ZMod (M + 1),
      c₁ / 2 ≤ groundPair (M + 1) a' b i₀ p q → c₁ / 4 < timePair (M + 1) (T * (m + 1) - 1 + 1)
        (stepTime b m) (a' / (m + 1)) (columnEquiv (M + 1) _ (p, 0))
          (columnEquiv (M + 1) _ (q, 0)) := by
    refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
    by_cases h : c₁ / 2 ≤ groundPair (M + 1) a' b i₀ p q
    · filter_upwards [(tendsto_timePair a' b hT0 p q).eventually_const_lt (hT p q h)]
        with m hm _ using hm
    · exact .of_forall fun m h' ↦ (h h').elim
  filter_upwards [hback', hnear T hT1] with m hm1 hm2
  have key : ∀ (N : ℕ) [NeZero N], N = T * (m + 1) - 1 + 1 → ∀ p q : Fin 2 → ZMod (M + 1),
      c₀ * (c₁ / 4) * c₀ ≤ timePair (M + 1) N (stepTime b m) (a' / (m + 1))
        (columnEquiv (M + 1) N (p, 0)) (columnEquiv (M + 1) N (q, 0)) := by
    intro N _ hN p q
    subst hN
    obtain ⟨h1, h2, h3⟩ := hpar m
    obtain ⟨i, k, i', k', hi, hk, hi', hk', h4⟩ := hfar p q
    have h5 := (hm1 _ _ h4).le
    have h6 := hm2 _ (hNe T m hT0) 0 p i k hi.le hk.le
    have h7 := hm2 _ (hNe T m hT0) 0 q i' k' hi'.le hk'.le
    rw [hsymm] at h7
    have h8 := timePair_mul_le h1 h2 h3 (columnEquiv (M + 1) (T * (m + 1) - 1 + 1) (p, 0))
      (columnEquiv (M + 1) (T * (m + 1) - 1 + 1) (Block.shift p i k, 0))
        (columnEquiv (M + 1) (T * (m + 1) - 1 + 1) (Block.shift q i' k', 0))
    have h9 := timePair_mul_le h1 h2 h3 (columnEquiv (M + 1) (T * (m + 1) - 1 + 1) (p, 0))
      (columnEquiv (M + 1) (T * (m + 1) - 1 + 1) (Block.shift q i' k', 0))
        (columnEquiv (M + 1) (T * (m + 1) - 1 + 1) (q, 0))
    have h10 := (mul_le_mul h6 h5 (by positivity) (hc₀.le.trans h6)).trans h8
    exact (mul_le_mul h10 h7 hc₀.le ((by positivity : 0 ≤ c₀ * (c₁ / 4)).trans h10)).trans h9
  intro N _ hN u v huv
  -- translation in time
  have h1 := key N (hN.trans (hNe T m hT0).symm) (fun μ ↦ u (some μ)) fun μ ↦ v (some μ)
  refine h1.trans (le_of_eq ?_)
  have h2 := mean_box_add (M := sides (M + 1) N) (spaceTime (Real.tanh (a' / (m + 1)))
    (stepTime b m)) (columnEquiv (M + 1) N (fun μ ↦ u (some μ), (0 : ZMod N)))
      (columnEquiv (M + 1) N (fun μ ↦ v (some μ), (0 : ZMod N))) 
      (Pi.single none (u none))
  have h3 : ∀ w : Box (sides (M + 1) N), w none = u none →
      columnEquiv (M + 1) N (fun μ ↦ w (some μ), (0 : ZMod N)) + Pi.single none (u none) = w :=
    fun w hw ↦ by
    funext μ
    rcases μ with - | μ
    · rw [Pi.add_apply, Pi.single_eq_same, hw]
      exact zero_add _
    · rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ), add_zero]
      rfl
  rw [h3 u rfl, h3 v huv.symm] at h2
  exact h2.symm

end LGT.Ising

end
