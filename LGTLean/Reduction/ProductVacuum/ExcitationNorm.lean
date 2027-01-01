/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ConfigAlgebra

/-!
# Norms of functions of the excitations of a product vacuum

Let `P_I f` be the part of a function `f` of the configuration on the configurations whose set of
excited sites is exactly `I`, and let `ν` be a seminorm on the functions. This file is about the
norm

`‖f‖ = Σ_I ν(P_I f)`

(`LGT.ProductVacuum.excNorm`). For `ν` the `ℓ^p` norm it is the block norm
`LGT.ProductVacuum.blockNorm`. The perturbation theory of a product vacuum uses only the following
properties of `ν` (`LGT.ProductVacuum.IsExcitationNorm`):

* it bounds the values of a function, and is at most one on the vacuum;
* `ν(a†(T) f) ≤ ν(T) ν(f)` if `T` has one set of excited sites and is central for the exchange
  factor, for fermions a function on the configurations of even parity;
* the division by the energy, on the functions with the set `I` of excited sites, has norm at most
  `1/(Δ |I|)` if every excitation costs at least `Δ`.

The norm need not be monotone in `|f|`. So it can be the trace norm of `f` as a matrix between the
configurations of a set `A` of sites and those of its complement.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.weigh` — multiplication by a function of the set of excited sites.
* `LGT.ProductVacuum.excNorm` — the norm `Σ_I ν(P_I f)`.
* `LGT.ProductVacuum.IsExcitationNorm` — the properties of `ν`.

## Main results

* `LGT.ProductVacuum.IsExcitationNorm.excNorm_creation_le` — `‖a†(T) f‖ ≤ ‖T‖ ‖f‖` for central
  `T` and all `f`.
* `LGT.ProductVacuum.excNorm_conjExp_le`, `LGT.ProductVacuum.excNorm_conjExp_sub_le` — conjugation
  by exponentials.
-/

open ManyBody
open scoped ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Exponentials and seminorms -/

section Exp

/-- A continuous seminorm that an operator `B` increases at most by the factor `b` is increased by
`e^B` at most by the factor `e^b`. -/
theorem seminorm_exp_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {N : Seminorm ℂ V} (hN : Continuous N) {B : V →L[ℂ] V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ f, N (B f) ≤ b * N f) (f : V) : N (NormedSpace.exp B f) ≤ Real.exp b * N f := by
  have hpow : ∀ n : ℕ, N ((B ^ n) f) ≤ b ^ n * N f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih hb)
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ V f)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) b).mul_right (N f)
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine le_of_tendsto_of_tendsto' ((hN.tendsto _).comp h1.tendsto_sum_nat) h2.tendsto_sum_nat
    fun n ↦ ?_
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  change N (((i.factorial : ℂ)⁻¹ • B ^ i) f) ≤ _
  rw [smul_apply, map_smul_eq_mul, norm_inv, Complex.norm_natCast, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpow i) (by positivity)

/-- A seminorm on the functions on a finite set is continuous. -/
theorem continuous_seminorm {Ω : Type*} [Finite Ω] (N : Seminorm ℂ (PiLp 1 fun _ : Ω ↦ ℂ)) :
    Continuous N := by
  classical
  have := Fintype.ofFinite Ω
  set C := ∑ x, N (ket x) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  have h : ∀ f, N f ≤ C * ‖f‖ := fun f ↦ by
    conv_lhs => rw [← sum_smul_ket f]
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
    rw [hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [map_smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f x) (apply_nonneg N _)
  have hL : LipschitzWith C.toNNReal N := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact (abs_sub_map_le_sub N f g).trans (h _)
  exact hL.continuous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {N : Seminorm ℂ V}

/-- If an operator `B` increases a continuous seminorm at most by the factor `b`, then `e^B - 1`
increases it at most by the factor `b e^b`. -/
theorem seminorm_exp_sub_one_le (hN : Continuous N) {B : V →L[ℂ] V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ f, N (B f) ≤ b * N f) (f : V) :
    N (NormedSpace.exp B f - f) ≤ b * Real.exp b * N f := by
  have hpow : ∀ n : ℕ, N ((B ^ n) f) ≤ b ^ n * N f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc _ ≤ b * N ((B ^ n) f) := h _
        _ ≤ b * (b ^ n * N f) := by gcongr
        _ = _ := by ring
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • B ^ n) f) (NormedSpace.exp B f) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL (ContinuousLinearMap.apply ℂ V f)
  have h2 : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ • B ^ (n + 1)) f)
      (NormedSpace.exp B f - f) := by
    have := (hasSum_nat_add_iff' 1).2 h1
    simpa using this
  have h3 : HasSum (fun n : ℕ ↦ b * ((n.factorial : ℝ)⁻¹ • b ^ n) * N f)
      (b * Real.exp b * N f) := by
    have h4 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) b
    rw [← Real.exp_eq_exp_ℝ] at h4
    exact (h4.mul_left b).mul_right (N f)
  refine le_of_tendsto_of_tendsto' ((hN.tendsto _).comp h2) h3 fun s ↦ ?_
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
    (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [smul_apply, map_smul_eq_mul, norm_inv, Complex.norm_natCast]
  calc _ ≤ ((n + 1).factorial : ℝ)⁻¹ * (b ^ (n + 1) * N f) := by gcongr; exact hpow _
    _ ≤ ((n).factorial : ℝ)⁻¹ * (b ^ (n + 1) * N f) := by
        have : 0 ≤ N f := apply_nonneg N f
        gcongr
        exact n.le_succ
    _ = _ := by rw [smul_eq_mul]; ring

end Exp

/-! ### The norm -/

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*}
  [∀ e, DecidableEq (X e)] (ν : Seminorm ℂ (L1 (Config X))) (o : Config X)

omit [DecidableEq E] in
/-- Multiplication by a function of the set of excited sites. -/
def weigh (w : Finset E → ℝ) (f : Config X → ℂ) (x : Config X) : ℂ :=
  (w (excited o x) : ℂ) * f x

omit [DecidableEq E] in
theorem weigh_add (w : Finset E → ℝ) (f g : Config X → ℂ) :
    weigh o w (f + g) = weigh o w f + weigh o w g := by
  funext x
  simp [weigh, mul_add]

omit [DecidableEq E] in
theorem weigh_smul (w : Finset E → ℝ) (c : ℂ) (f : Config X → ℂ) :
    weigh o w (c • f) = c • weigh o w f := by
  funext x
  simp [weigh, mul_left_comm]

omit [DecidableEq E] in
theorem weigh_weigh (w w' : Finset E → ℝ) (f : Config X → ℂ) :
    weigh o w (weigh o w' f) = weigh o (fun I ↦ w I * w' I) f := by
  funext x
  simp [weigh, mul_assoc]

/-- The part of `f` on the configurations with the set `I` of excited sites. -/
def part (I : Finset E) (f : Config X → ℂ) (x : Config X) : ℂ :=
  if excited o x = I then f x else 0

/-- **The norm `Σ_I ν(P_I f)`** of a function of the configuration. -/
def excNorm (f : Config X → ℂ) : ℝ :=
  ∑ I, ν (WithLp.toLp 1 (part o I f))

theorem part_add (I : Finset E) (f g : Config X → ℂ) :
    part o I (f + g) = part o I f + part o I g := by
  funext x
  simp only [part, Pi.add_apply]
  split_ifs <;> simp

theorem part_smul (I : Finset E) (c : ℂ) (f : Config X → ℂ) :
    part o I (c • f) = c • part o I f := by
  funext x
  simp [part]

theorem part_weigh (I : Finset E) (w : Finset E → ℝ) (f : Config X → ℂ) :
    part o I (weigh o w f) = (w I : ℂ) • part o I f := by
  funext x
  simp only [part, weigh, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem sum_part (f : Config X → ℂ) : ∑ I, part o I f = f := by
  funext x
  simp [part]

/-- A function with one set of excited sites is its part. -/
theorem part_eq {f : Config X → ℂ} {I : Finset E} (h : ∀ x, f x ≠ 0 → excited o x = I)
    (J : Finset E) : part o J f = if J = I then f else 0 := by
  funext x
  rw [part]
  by_cases hx : f x = 0
  · split_ifs <;> simp [hx]
  · rw [h x hx]
    by_cases hJ : J = I
    · simp [hJ]
    · simp [hJ, Ne.symm hJ]

/-- The norm as a seminorm on the space of the functions. -/
def excSeminorm : Seminorm ℂ (L1 (Config X)) :=
  Seminorm.of (fun f ↦ excNorm ν o (WithLp.ofLp f))
    (fun f g ↦ by
      rw [excNorm, excNorm, excNorm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun I _ ↦ ?_
      rw [WithLp.ofLp_add, part_add, WithLp.toLp_add]
      exact map_add_le_add ν _ _)
    fun c f ↦ by
      rw [excNorm, excNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [WithLp.ofLp_smul, part_smul, WithLp.toLp_smul]
      exact map_smul_eq_mul ν _ _

theorem excSeminorm_apply (f : L1 (Config X)) : excSeminorm ν o f = excNorm ν o (WithLp.ofLp f) :=
  rfl

theorem excNorm_nonneg (f : Config X → ℂ) : 0 ≤ excNorm ν o f :=
  Finset.sum_nonneg fun _ _ ↦ apply_nonneg ν _

@[simp]
theorem excNorm_zero : excNorm ν o 0 = 0 := map_zero (excSeminorm ν o)

theorem excNorm_smul (c : ℂ) (f : Config X → ℂ) : excNorm ν o (c • f) = ‖c‖ * excNorm ν o f :=
  map_smul_eq_mul (excSeminorm ν o) c (WithLp.toLp 1 f)

theorem excNorm_add_le (f g : Config X → ℂ) :
    excNorm ν o (f + g) ≤ excNorm ν o f + excNorm ν o g :=
  map_add_le_add (excSeminorm ν o) (WithLp.toLp 1 f) (WithLp.toLp 1 g)

theorem excNorm_sum_le {κ : Type*} (s : Finset κ) (f : κ → Config X → ℂ) :
    excNorm ν o (∑ j ∈ s, f j) ≤ ∑ j ∈ s, excNorm ν o (f j) := by
  have h := Finset.le_sum_of_subadditive (excSeminorm ν o) (map_zero _).le (map_add_le_add _) s
    fun j ↦ WithLp.toLp 1 (f j)
  rwa [excSeminorm_apply, WithLp.ofLp_sum] at h

theorem continuous_excNorm [∀ e, Fintype (X e)] : Continuous (excNorm ν o) :=
  (continuous_seminorm (excSeminorm ν o)).comp (PiLp.continuous_toLp 1 _)

/-- A function with one set of excited sites has the norm `ν`. -/
theorem excNorm_eq {f : Config X → ℂ} {I : Finset E} (h : ∀ x, f x ≠ 0 → excited o x = I) :
    excNorm ν o f = ν (WithLp.toLp 1 f) := by
  simp only [excNorm, part_eq o h]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    rw [ite_eq_right hJ, WithLp.toLp_zero, map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem excNorm_weigh {w : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (f : Config X → ℂ) :
    excNorm ν o (weigh o w f) = ∑ I, w I * ν (WithLp.toLp 1 (part o I f)) := by
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [part_weigh, WithLp.toLp_smul, map_smul_eq_mul, Complex.norm_real,
    Real.norm_of_nonneg (hw I)]

theorem sum_excNorm_weigh {κ : Type*} (s : Finset κ) {w : κ → Finset E → ℝ}
    (hw : ∀ j I, 0 ≤ w j I) (f : Config X → ℂ) :
    ∑ j ∈ s, excNorm ν o (weigh o (w j) f) =
      excNorm ν o (weigh o (fun I ↦ ∑ j ∈ s, w j I) f) := by
  rw [excNorm_weigh ν o fun I ↦ Finset.sum_nonneg fun j _ ↦ hw j I]
  simp only [fun j ↦ excNorm_weigh ν o (hw j), Finset.sum_mul]
  exact Finset.sum_comm

theorem excNorm_weigh_add {w w' : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (hw' : ∀ I, 0 ≤ w' I)
    (f : Config X → ℂ) :
    excNorm ν o (weigh o w f) + excNorm ν o (weigh o w' f) =
      excNorm ν o (weigh o (fun I ↦ w I + w' I) f) := by
  rw [excNorm_weigh ν o hw, excNorm_weigh ν o hw',
    excNorm_weigh ν o fun I ↦ add_nonneg (hw I) (hw' I), ← Finset.sum_add_distrib]
  simp only [add_mul]

theorem excNorm_weigh_mul {w : Finset E → ℝ} {c : ℝ} (hc : 0 ≤ c) (f : Config X → ℂ) :
    excNorm ν o (weigh o (fun I ↦ c * w I) f) = c * excNorm ν o (weigh o w f) := by
  have h : weigh o (fun I ↦ c * w I) f = (c : ℂ) • weigh o w f := by
    funext x
    simp [weigh, mul_assoc]
  rw [h, excNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

theorem excNorm_weigh_mono {w w' : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (h : ∀ I, w I ≤ w' I)
    (f : Config X → ℂ) : excNorm ν o (weigh o w f) ≤ excNorm ν o (weigh o w' f) := by
  rw [excNorm_weigh ν o hw, excNorm_weigh ν o fun I ↦ (hw I).trans (h I)]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (h I) (apply_nonneg ν _)

/-- Weights at most one do not increase the norm. -/
theorem excNorm_weigh_le {w : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (h : ∀ I, w I ≤ 1)
    (f : Config X → ℂ) : excNorm ν o (weigh o w f) ≤ excNorm ν o f := by
  refine (excNorm_weigh_mono ν o hw h f).trans (le_of_eq ?_)
  congr 1
  funext x
  simp [weigh]

variable {o} in
/-- The energy of a configuration is at least `Δ` for every excited site. -/
theorem mul_card_excited_le {ε : ∀ e, X e → ℝ} {Δ : ℝ} (h0 : ∀ e, ε e (o e) = 0)
    (hε : ∀ e a, a ≠ o e → Δ ≤ ε e a) (x : Config X) :
    Δ * (excited o x).card ≤ ∑ e, ε e (x e) := by
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e ↦ x e ≠ o e)]
  have h1 : (excited o x).card • Δ ≤ ∑ e ∈ excited o x, ε e (x e) :=
    Finset.card_nsmul_le_sum _ _ _ fun e he ↦ hε e _ ((mem_excited o).mp he)
  have h2 : ∑ e with ¬ x e ≠ o e, ε e (x e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      rw [not_not.mp (Finset.mem_filter.mp he).2, h0]
  rw [h2, add_zero]
  exact h1

/-! ### The properties of the norm -/

variable [∀ e, Fintype (X e)]

variable {o} in
/-- **The properties of a seminorm `ν` on which the perturbation theory of a product vacuum rests**,
for the exchange factor `σ`. -/
structure IsExcitationNorm (σ : ExchangeFactor o) (ν : Seminorm ℂ (L1 (Config X))) : Prop where
  /-- The seminorm bounds the values. -/
  apply_le : ∀ (f : L1 (Config X)) x, ‖f x‖ ≤ ν f
  /-- The vacuum has norm at most one. -/
  ket_le : ν (ket o) ≤ 1
  /-- Creation by a central function with one set of excited sites. -/
  creation_le : ∀ (I : Finset E) (T : Config X → ℂ) (f : L1 (Config X)), σ.IsCentralFun T →
    (∀ x, T x ≠ 0 → excited o x = I) → ν (creation σ T f) ≤ ν (WithLp.toLp 1 T) * ν f
  /-- Division by the energy, if every excitation costs at least `Δ`. -/
  energy_le : ∀ (ε : ∀ e, X e → ℝ) (Δ : ℝ), 0 < Δ → (∀ e, ε e (o e) = 0) →
    (∀ e a, a ≠ o e → Δ ≤ ε e a) → ∀ (I : Finset E) (f : Config X → ℂ), I.Nonempty →
      (∀ x, f x ≠ 0 → excited o x = I) →
        ν (WithLp.toLp 1 fun x ↦ f x / ((∑ e, ε e (x e) : ℝ) : ℂ)) ≤
          (Δ * I.card)⁻¹ * ν (WithLp.toLp 1 f)

variable {ν o} {σ : ExchangeFactor o}

variable (σ) in
theorem creation_apply (T : Config X → ℂ) (f : L1 (Config X)) (z : Config X) :
    creation σ T f z =
      ∑ x, ∑ y, if Apart o x y ∧ join o x y = z then T x * f y * σ.factor x y else 0 := by
  rw [apply_eq_sum]
  simp only [creation_ket, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [create_ket]
  by_cases h : Apart o x y
  · rw [ite_eq_left h, PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases hz : join o x y = z
    · rw [ite_eq_left hz.symm, ite_eq_left ⟨h, hz⟩]
      ring
    · rw [ite_eq_right (Ne.symm hz), ite_eq_right fun h' ↦ hz h'.2, mul_zero, mul_zero, mul_zero]
  · simp [h]

omit [∀ e, Fintype (X e)] in
variable (σ) in
/-- The excited sites of a product of excitations. -/
theorem excited_of_creation_ne_zero [∀ e, Fintype (X e)] {T : Config X → ℂ} {f : L1 (Config X)}
    {I J : Finset E} (hT : ∀ x, T x ≠ 0 → excited o x = I) (hf : ∀ y, f y ≠ 0 → excited o y = J)
    {z : Config X} (hz : creation σ T f z ≠ 0) : excited o z = I ∪ J := by
  rw [creation_apply] at hz
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨⟨h1, rfl⟩, h2⟩ := ite_ne_right_iff.mp hy
  have h3 := left_ne_zero_of_mul h2
  rw [← hT x (left_ne_zero_of_mul h3), ← hf y (right_ne_zero_of_mul h3)]
  ext e
  rw [Finset.mem_union, mem_excited, mem_excited, mem_excited]
  have h4 := h1 e
  grind [join]

/-- `‖a†(T) f‖ ≤ ‖T‖ ‖f‖`, if this holds for the seminorm and the parts of `T`. -/
theorem excNorm_creation_le_of_part {T : Config X → ℂ}
    (h : ∀ I (f : L1 (Config X)), ν (creation σ (part o I T) f) ≤
      ν (WithLp.toLp 1 (part o I T)) * ν f) (f : L1 (Config X)) :
    excNorm ν o (WithLp.ofLp (creation σ T f)) ≤
      excNorm ν o T * excNorm ν o (WithLp.ofLp f) := by
  have h1 : creation σ T f = ∑ I, ∑ J, creation σ (part o I T)
      (WithLp.toLp 1 (part o J (WithLp.ofLp f))) := by
    have h2 : creation σ T = ∑ I, creation σ (part o I T) := by
      conv_lhs => rw [← sum_part o T]
      exact map_sum (AddMonoidHom.mk' (creation σ) (creation_add σ)) _ _
    have h3 : f = ∑ J, WithLp.toLp 1 (part o J (WithLp.ofLp f)) := by
      rw [← WithLp.toLp_sum, sum_part]
    conv_lhs => rw [h2, h3]
    simp only [sum_apply, map_sum]
    rw [Finset.sum_comm]
  have h4 : ∀ (I : Finset E) (g : Config X → ℂ) x, part o I g x ≠ 0 → excited o x = I :=
    fun I g x hx ↦ (ite_ne_right_iff.mp hx).1
  have h5 : excNorm ν o T * excNorm ν o (WithLp.ofLp f) = ∑ I, ∑ J,
      ν (WithLp.toLp 1 (part o I T)) * ν (WithLp.toLp 1 (part o J (WithLp.ofLp f))) := by
    rw [excNorm, excNorm, Finset.sum_mul_sum]
  rw [h1, h5]
  simp only [WithLp.ofLp_sum]
  refine (excNorm_sum_le ν o _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  refine (excNorm_sum_le ν o _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
  rw [excNorm_eq ν o (I := I ∪ J) fun z hz ↦
    excited_of_creation_ne_zero σ (h4 I T) (h4 J (WithLp.ofLp f)) hz]
  exact h I _

omit [∀ e, Fintype (X e)] in
/-- The parts of a central function are central. -/
theorem _root_.LGT.ProductVacuum.ExchangeFactor.IsCentralFun.part {T : Config X → ℂ}
    (hT : σ.IsCentralFun T) (I : Finset E) : σ.IsCentralFun (part o I T) :=
  hT.mono fun _ hx ↦ (ite_ne_right_iff.mp hx).2

/-- **`‖a†(T) f‖ ≤ ‖T‖ ‖f‖`** for central `T`. -/
theorem IsExcitationNorm.excNorm_creation_le (h : IsExcitationNorm σ ν) {T : Config X → ℂ}
    (hT : σ.IsCentralFun T) (f : L1 (Config X)) :
    excNorm ν o (WithLp.ofLp (creation σ T f)) ≤ excNorm ν o T * excNorm ν o (WithLp.ofLp f) :=
  excNorm_creation_le_of_part (fun I f ↦
    h.creation_le I _ f (hT.part I) fun _ hx ↦ (ite_ne_right_iff.mp hx).1) f

/-- **`ν(a†(T) f) ≤ ‖T‖ ν(f)`** for central `T` and all `f`. -/
theorem IsExcitationNorm.seminorm_creation_le (h : IsExcitationNorm σ ν) {T : Config X → ℂ}
    (hT : σ.IsCentralFun T) (f : L1 (Config X)) : ν (creation σ T f) ≤ excNorm ν o T * ν f := by
  have h2 : creation σ T = ∑ I, creation σ (part o I T) := by
    conv_lhs => rw [← sum_part o T]
    exact map_sum (AddMonoidHom.mk' (creation σ) (creation_add σ)) _ _
  rw [h2, sum_apply, excNorm, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans
    (Finset.sum_le_sum fun I _ ↦ ?_)
  exact h.creation_le I _ _ (hT.part I) fun x hx ↦ (ite_ne_right_iff.mp hx).1

theorem IsExcitationNorm.norm_apply_le (h : IsExcitationNorm σ ν) (f : Config X → ℂ)
    (x : Config X) : ‖f x‖ ≤ excNorm ν o f := by
  have h1 := h.apply_le (WithLp.toLp 1 (part o (excited o x) f)) x
  have h2 : part o (excited o x) f x = f x := ite_eq_left rfl
  refine (le_of_eq_of_le (by rw [← h2]) h1).trans ?_
  exact Finset.single_le_sum (f := fun I ↦ ν (WithLp.toLp 1 (part o I f)))
    (fun _ _ ↦ apply_nonneg ν _) (Finset.mem_univ _)

theorem IsExcitationNorm.excNorm_ket_le (h : IsExcitationNorm σ ν) :
    excNorm ν o (WithLp.ofLp (ket o)) ≤ 1 := by
  rw [excNorm_eq ν o (I := excited o o) fun x hx ↦ by
    by_contra h
    exact hx (by rw [ket_apply, ite_eq_right fun h' ↦ h (by rw [h'])])]
  exact h.ket_le

/-! ### Conjugation by exponentials -/

section Conj

variable (ν o) {a b V : L1 (Config X) →L[ℂ] L1 (Config X)} {α β v : ℝ}

/-- `‖e^{-a} V e^a f‖ ≤ v e^{2α} ‖f‖`, for bounds `α` of `a` and `v` of `V`. -/
theorem excNorm_conjExp_le (hα : 0 ≤ α) (hv : 0 ≤ v)
    (ha : ∀ f, excSeminorm ν o (a f) ≤ α * excSeminorm ν o f)
    (hV : ∀ f, excSeminorm ν o (V f) ≤ v * excSeminorm ν o f) (f : L1 (Config X)) :
    excSeminorm ν o (conjExp a V f) ≤ v * Real.exp (2 * α) * excSeminorm ν o f := by
  have hc := continuous_seminorm (excSeminorm ν o)
  have ha' : ∀ f, excSeminorm ν o ((-a) f) ≤ α * excSeminorm ν o f := fun f ↦ by
    rw [neg_apply, map_neg_eq_map]
    exact ha f
  calc _ ≤ Real.exp α * excSeminorm ν o (V (NormedSpace.exp a f)) := seminorm_exp_le hc hα ha' _
    _ ≤ Real.exp α * (v * (Real.exp α * excSeminorm ν o f)) := by
        gcongr
        refine (hV _).trans ?_
        gcongr
        exact seminorm_exp_le hc hα ha f
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-- The change of a conjugation:
`‖(e^{-a-b} V e^{a+b} - e^{-b} V e^b) f‖ ≤ 2 α v e^{2(α+β)} ‖f‖`. -/
theorem excNorm_conjExp_sub_le (hab : Commute a b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hv : 0 ≤ v)
    (ha : ∀ f, excSeminorm ν o (a f) ≤ α * excSeminorm ν o f)
    (hb : ∀ f, excSeminorm ν o (b f) ≤ β * excSeminorm ν o f)
    (hV : ∀ f, excSeminorm ν o (V f) ≤ v * excSeminorm ν o f) (f : L1 (Config X)) :
    excSeminorm ν o ((conjExp (a + b) V - conjExp b V) f) ≤
      2 * α * v * Real.exp (2 * (α + β)) * excSeminorm ν o f := by
  have hc := continuous_seminorm (excSeminorm ν o)
  set N := excSeminorm ν o
  have ha' : ∀ f, N ((-a) f) ≤ α * N f := fun f ↦ by
    rw [neg_apply, map_neg_eq_map]
    exact ha f
  let : NormedAlgebra ℚ (L1 (Config X) →L[ℂ] L1 (Config X)) := NormedAlgebra.restrictScalars ℚ ℂ _
  -- one conjugation
  have key : ∀ g, N ((conjExp a V - V) g) ≤ 2 * α * v * Real.exp (2 * α) * N g := fun g ↦ by
    have h1 : (conjExp a V - V) g = NormedSpace.exp (-a) (V (NormedSpace.exp a g - g)) +
        (NormedSpace.exp (-a) (V g) - V g) := by
      rw [map_sub, map_sub]
      change NormedSpace.exp (-a) (V (NormedSpace.exp a g)) - V g = _
      abel
    have hg : 0 ≤ N g := apply_nonneg N g
    have he : 1 ≤ Real.exp α := Real.one_le_exp hα
    rw [h1]
    refine (map_add_le_add N _ _).trans ?_
    have h2 : N (NormedSpace.exp (-a) (V (NormedSpace.exp a g - g))) ≤
        Real.exp α * (v * (α * Real.exp α * N g)) := by
      refine (seminorm_exp_le hc hα ha' _).trans ?_
      gcongr
      refine (hV _).trans ?_
      gcongr
      exact seminorm_exp_sub_one_le hc hα ha g
    have h3 : N (NormedSpace.exp (-a) (V g) - V g) ≤ α * Real.exp α * (v * N g) := by
      refine (seminorm_exp_sub_one_le hc hα ha' _).trans ?_
      gcongr
      exact hV g
    have h4 : α * Real.exp α * (v * N g) ≤ α * (Real.exp α * Real.exp α) * (v * N g) := by
      gcongr
      exact le_mul_of_one_le_left (Real.exp_pos α).le he
    calc _ ≤ Real.exp α * (v * (α * Real.exp α * N g)) +
          α * (Real.exp α * Real.exp α) * (v * N g) := add_le_add h2 (h3.trans h4)
      _ = _ := by rw [two_mul α, Real.exp_add]; ring
  have h1 : conjExp (a + b) V - conjExp b V = conjExp b (conjExp a V - V) := by
    have h2 : NormedSpace.exp (a + b) = NormedSpace.exp a * NormedSpace.exp b :=
      NormedSpace.exp_add_of_commute hab
    have h3 : NormedSpace.exp (-(a + b)) = NormedSpace.exp (-b) * NormedSpace.exp (-a) := by
      rw [neg_add_rev]
      exact NormedSpace.exp_add_of_commute hab.symm.neg_left.neg_right
    simp only [conjExp, h2, h3, mul_sub, sub_mul, mul_assoc]
  rw [h1]
  refine (excNorm_conjExp_le ν o hβ (by positivity) hb key f).trans (le_of_eq ?_)
  rw [mul_add, Real.exp_add]
  ring

end Conj

end ProductVacuum

end LGT

end
