/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupMagnetic
import LGTLean.Net.PathTrace

/-!
# The area law of the spatial Wilson loops at positive temperature, for a finite gauge group

Let `H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)` be the Hamiltonian of a **finite** gauge group `G` on
a finite lattice, with the link space `ℂ[G]` and the Gauss law, with `h = Σ_g w(g) (1 - Θ_g)`,
`w ≥ 0` a class function, and a real `β` of either sign. Let a central element `z₀` of `G` act in
the unitary representation `D` of dimension `N` by a root of unity of the order `m`. For the Wilson
loop `W_C = tr D(U_C)` of a closed path `C`, as an operator at one time, let `A` be a number such
that every combination of plaquettes with coefficients in `ℤ/m` whose boundary is `C` modulo `m`
has at least `A` plaquettes (`LGT.HasAreaAtLeast`). Then for `0 < q ≤ 1` there is `ε₀ > 0`, which
depends on `q`, `N`, `m` and on the numbers of plaquettes at a link and of links of a plaquette
only, such that

`|⟨W_C⟩_T| ≤ N 2^{|C|} q^A` for `|β| / T ≤ ε₀` and **every** `a / T ≥ 0`,

in the Gibbs state on the gauge-invariant states
(`LGT.GroupElement.exists_norm_thermal_wilsonLoop_le`). So the spatial Wilson loops have an area law
also at the high temperatures at which the static charges are deconfined
(`LGT.GroupElement.exists_magnetic_deconfinement_finite`).

*Proof.* `tr (W_C e^{-H/T} Γ(g))` for a fixed `g` is a limit of sums over paths of configurations.
Without the plaquettes the links are independent, and the weights are nonnegative and invariant
under the multiplication of the whole path of a link by `z₀` (`LGTLean/Net/PathTrace.lean`). The
plaquettes are factors close to one, to which `LGT.IsSurfaceCoupling.norm_integral_mul_surface_le`
applies, uniformly in `g`. No order or disorder of `g` is used.

**Scope.** The magnetic coupling is small compared with the temperature. The statement is on finite
lattices with constants that do not depend on the size. It is an upper bound.
-/

open ManyBody Matrix Finset Function MeasureTheory LGT.YangMills Filter
open scoped TensorProduct Kronecker Topology

noncomputable section

namespace LGT

/-- **The area of a loop modulo `m` is at least `A`**: every combination of plaquettes with
coefficients in `ℤ/m` whose boundary cancels the loop `C` modulo `m` has at least `A` plaquettes. -/
def HasAreaAtLeast {V E P : Type*} [DecidableEq E] [Fintype P] {Λ : Lattice V E}
    (plaq : P → Σ x : V, Λ.Path x x) {x : V} (C : Λ.Path x x) (m : ℕ) (A : ℕ) : Prop :=
  ∀ j : P → ZMod m, (∀ e, (C.flow e : ZMod m) + ∑ p, j p * ((plaq p).2.flow e : ZMod m) = 0) →
    A ≤ #{p | j p ≠ 0}

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ}

/-! ### The charge of a path -/

section Charge

variable {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) {z₀ : G} (hz₀ : D z₀ = ζ • 1)

include hζ hz₀

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] in
/-- **The holonomy after the multiplication of a link by a central element.** -/
theorem map_holonomy_update (U : E → G) (e : E) : ∀ {x y : V} (p : Λ.Path x y),
    D (p.holonomy (update U e (z₀ * U e))) =
      AddChar.zmodChar m hζ (p.flow e : ZMod m) • D (p.holonomy U)
  | _, _, .nil _ => by simp [Lattice.Path.holonomy, Lattice.Path.flow]
  | _, _, .forward e' p => by
    rw [Lattice.Path.holonomy, map_mul, map_holonomy_update U e p, Lattice.Path.holonomy, map_mul,
      Lattice.Path.flow, Pi.add_apply, Int.cast_add, AddChar.map_add_eq_mul]
    by_cases h : e' = e
    · subst h
      rw [update_self, map_mul, hz₀, Pi.single_eq_same, Int.cast_one]
      have h1 : AddChar.zmodChar m hζ (1 : ZMod m) = ζ := by
        have := AddChar.zmodChar_apply' hζ 1
        simpa using this
      rw [h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · rw [update_of_ne h, Pi.single_eq_of_ne (Ne.symm h), Int.cast_zero, AddChar.map_zero_eq_one,
        one_mul, Matrix.mul_smul]
  | _, _, .backward e' p => by
    rw [Lattice.Path.holonomy, map_mul, map_holonomy_update U e p, Lattice.Path.holonomy, map_mul,
      Lattice.Path.flow, Pi.add_apply, Int.cast_add, AddChar.map_add_eq_mul]
    by_cases h : e' = e
    · subst h
      have h1 : AddChar.zmodChar m hζ (1 : ZMod m) = ζ := by
        have := AddChar.zmodChar_apply' hζ 1
        simpa using this
      have h2 : AddChar.zmodChar m hζ (-1 : ZMod m) * ζ = 1 := by
        calc _ = AddChar.zmodChar m hζ (-1 : ZMod m) * AddChar.zmodChar m hζ (1 : ZMod m) := by
              rw [h1]
          _ = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      have h3 : D z₀⁻¹ = AddChar.zmodChar m hζ (-1 : ZMod m) • 1 := by
        have h4 : D z₀⁻¹ * D z₀ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        rw [hz₀, Matrix.mul_smul, Matrix.mul_one] at h4
        rw [← h4, smul_smul, h2, one_smul]
      rw [update_self, _root_.mul_inv_rev, map_mul, h3, Pi.neg_apply, Pi.single_eq_same,
        Int.cast_neg, Int.cast_one, Matrix.mul_smul (D (U e')⁻¹), Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (AddChar.zmodChar m hζ (-1 : ZMod m))]
    · rw [update_of_ne h, Pi.neg_apply, Pi.single_eq_of_ne (Ne.symm h), neg_zero, Int.cast_zero,
        AddChar.map_zero_eq_one, one_mul, Matrix.mul_smul]

end Charge

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] in
theorem holonomy_congr {U U' : E → G} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, U e = U' e) → p.holonomy U = p.holonomy U'
  | _, _, .nil _, _ => rfl
  | _, _, .forward e p, h => by
    rw [Lattice.Path.holonomy, Lattice.Path.holonomy, h e (by simp [Lattice.Path.links]),
      holonomy_congr p fun e' he' ↦ h e' (by simp [Lattice.Path.links, he'])]
  | _, _, .backward e p, h => by
    rw [Lattice.Path.holonomy, Lattice.Path.holonomy, h e (by simp [Lattice.Path.links]),
      holonomy_congr p fun e' he' ↦ h e' (by simp [Lattice.Path.links, he'])]

/-! ### The factors of the plaquettes -/

section Factor

variable (D) (t : ℝ) (k : ℕ)

/-- The factor of a plaquette on the paths, for the trace rotated by the number `z`. -/
def plaquetteFactor (b : ℝ) {x : V} (p : Λ.Path x x) (z : ℂ) (ω : E → Fin (k + 1) → G) : ℝ :=
  Real.exp (((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i, b * (2 * (z * (D (p.holonomy fun e ↦ ω e i)).trace).re))

variable {D}

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem abs_exponent_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (b : ℝ) {x : V}
    (p : Λ.Path x x) {z : ℂ} (hz : ‖z‖ = 1) (ω : E → Fin (k + 1) → G) :
    |((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i, b * (2 * (z * (D (p.holonomy fun e ↦ ω e i)).trace).re)| ≤
      2 * Fintype.card n * |b| := by
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h1 : ∀ i, |b * (2 * (z * (D (p.holonomy fun e ↦ ω e i)).trace).re)| ≤
      2 * Fintype.card n * |b| := fun i ↦ by
    have h2 : |(z * (D (p.holonomy fun e ↦ ω e i)).trace).re| ≤ Fintype.card n := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hz, one_mul]
      exact norm_trace_le hU _
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg b]
  rw [abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ h1 i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem abs_plaquetteFactor_sub_one_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (b : ℝ) {x : V}
    (p : Λ.Path x x) {z : ℂ} (hz : ‖z‖ = 1) (ω : E → Fin (k + 1) → G) :
    |plaquetteFactor D k b p z ω - 1| ≤ Real.exp (2 * Fintype.card n * |b|) - 1 := by
  have h1 := abs_le.1 (abs_exponent_le k hU b p hz ω)
  set u := ((k + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i, b * (2 * (z * (D (p.holonomy fun e ↦ ω e i)).trace).re) with hu
  set B := 2 * (Fintype.card n : ℝ) * |b| with hB
  have hB0 : 0 ≤ B := by positivity
  change |Real.exp u - 1| ≤ _
  rw [abs_le]
  constructor
  · have h2 : Real.exp (-B) ≤ Real.exp u := Real.exp_le_exp.2 h1.1
    have h3 : 1 ≤ Real.exp B := Real.one_le_exp hB0
    have h4 : Real.exp (-B) * Real.exp B = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-B), sq_nonneg (Real.exp B - 1)]
  · exact sub_le_sub_right (Real.exp_le_exp.2 h1.2) 1

variable {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)

/-- The part of the factor with the charge `a`. -/
def chargedFactor (D : G →* Matrix n n ℂ) (hζ : IsPrimitiveRoot ζ m) (b : ℝ) {x : V}
    (p : Λ.Path x x) (a : ZMod m) (ω : E → Fin (k + 1) → G) : ℂ :=
  (m : ℂ)⁻¹ * ∑ l : ZMod m, AddChar.zmodChar m hζ.pow_eq_one (-(a * l)) *
    ((plaquetteFactor D k b p (AddChar.zmodChar m hζ.pow_eq_one l) ω - 1 : ℝ) : ℂ)

omit [NeZero m] in
theorem norm_zmodChar [NeZero m] (l : ZMod m) : ‖AddChar.zmodChar m hζ.pow_eq_one l‖ = 1 := by
  rw [AddChar.zmodChar_apply, norm_pow, hζ.norm'_eq_one (NeZero.ne m), one_pow]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The sum of the parts is the factor minus one. -/
theorem sum_chargedFactor (b : ℝ) {x : V} (p : Λ.Path x x) (ω : E → Fin (k + 1) → G) :
    (plaquetteFactor D k b p 1 ω : ℂ) = 1 + ∑ a, chargedFactor k D hζ b p a ω := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hprim := AddChar.zmodChar_primitive_of_primitive_root m hζ
  simp only [chargedFactor, ← mul_sum]
  rw [sum_comm]
  have h1 : ∀ l : ZMod m, ∑ a, AddChar.zmodChar m hζ.pow_eq_one (-(a * l)) =
      if l = 0 then (m : ℂ) else 0 := fun l ↦ by
    have h2 := AddChar.sum_mulShift (R := ZMod m) (-l) hprim
    simp only [neg_eq_zero, ZMod.card, mul_neg] at h2
    rw [h2]
    split_ifs <;> simp
  simp only [← sum_mul, h1, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [inv_mul_cancel_left₀ hm, AddChar.map_zero_eq_one]
  push_cast
  ring

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem norm_chargedFactor_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (b : ℝ) {x : V}
    (p : Λ.Path x x) (a : ZMod m) (ω : E → Fin (k + 1) → G) :
    ‖chargedFactor k D hζ b p a ω‖ ≤ Real.exp (2 * Fintype.card n * |b|) - 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  rw [chargedFactor, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦
    Real.exp (2 * Fintype.card n * |b|) - 1) fun l _ ↦ ?_).trans (le_of_eq ?_))
  · rw [norm_mul, norm_zmodChar hζ, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_plaquetteFactor_sub_one_le k hU b p (norm_zmodChar hζ l) ω
  · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] in
/-- **The charge of the parts.** -/
theorem chargedFactor_twist {z₀ : G} (hz₀ : D z₀ = ζ • 1) (b : ℝ) {x : V} (p : Λ.Path x x)
    (a : ZMod m) (e : E) (ω : E → Fin (k + 1) → G) :
    chargedFactor k D hζ b p a (twistAt (fun ξ i ↦ z₀ * ξ i) e ω) =
      AddChar.zmodChar m hζ.pow_eq_one (a * (p.flow e : ZMod m)) *
        chargedFactor k D hζ b p a ω := by
  set ψ := AddChar.zmodChar m hζ.pow_eq_one with hψ
  have h1 : ∀ l : ZMod m, plaquetteFactor D k b p (ψ l) (twistAt (fun ξ i ↦ z₀ * ξ i) e ω) =
      plaquetteFactor D k b p (ψ (l + (p.flow e : ZMod m))) ω := fun l ↦ by
    unfold plaquetteFactor
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    have h2 : (fun e' ↦ twistAt (fun ξ i ↦ z₀ * ξ i) e ω e' i) =
        update (fun e' ↦ ω e' i) e (z₀ * ω e i) := by
      funext e'
      by_cases h : e' = e
      · subst h
        simp [twistAt]
      · simp [twistAt, h]
    rw [h2, map_holonomy_update hζ.pow_eq_one hz₀ (fun e' ↦ ω e' i) e p, trace_smul, smul_eq_mul,
      AddChar.map_add_eq_mul, mul_assoc]
  simp only [chargedFactor, ← hψ, h1]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (p.flow e : ZMod m)) _ _ fun l ↦ ?_
  rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

end Factor

/-! ### The area law for a fixed gauge transformation -/

section Path

variable [MeasurableSpace G] [MeasurableSingletonClass G]

/-- The measure of the paths of a link. -/
def pathMeasure (c : G → ℝ) (s : ℝ) (k : ℕ) (x y : G) : Measure (Fin (k + 1) → G) :=
  Measure.sum fun ξ ↦ ENNReal.ofReal (GroupFold.pathWeight c s k x y ξ) • Measure.dirac ξ

theorem pathMeasure_singleton (c : G → ℝ) (s : ℝ) (k : ℕ) (x y : G) (ξ : Fin (k + 1) → G) :
    pathMeasure c s k x y {ξ} = ENNReal.ofReal (GroupFold.pathWeight c s k x y ξ) := by
  rw [pathMeasure, Measure.sum_apply _ (measurableSet_singleton ξ), tsum_eq_single ξ]
  · simp
  · intro ξ' h
    simp [h]

instance (c : G → ℝ) (s : ℝ) (k : ℕ) (x y : G) : IsFiniteMeasure (pathMeasure c s k x y) := by
  refine ⟨?_⟩
  rw [pathMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  refine ENNReal.sum_lt_top.2 fun ξ _ ↦ ?_
  simp

/-- The multiplication of a path by a central element preserves its measure. -/
theorem measurePreserving_pathMeasure (c : G → ℝ) (s : ℝ) (k : ℕ) (x y : G) {z : G}
    (hz : ∀ g, z * g = g * z) :
    MeasurePreserving (fun ξ (i : Fin (k + 1)) ↦ z * ξ i) (pathMeasure c s k x y)
      (pathMeasure c s k x y) := by
  refine ⟨.of_discrete, Measure.ext_of_singleton fun ξ ↦ ?_⟩
  rw [Measure.map_apply .of_discrete (measurableSet_singleton ξ)]
  have h1 : (fun (ξ : Fin (k + 1) → G) i ↦ z * ξ i) ⁻¹' {ξ} = {fun i ↦ z⁻¹ * ξ i} := by
    ext ξ'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, eq_inv_mul_iff_mul_eq]
  rw [h1, pathMeasure_singleton, pathMeasure_singleton,
    ← GroupFold.pathWeight_central c s k x y hz fun i ↦ z⁻¹ * ξ i]
  simp

/-- The integral over independent paths. -/
theorem integral_pathMeasure {c : G → ℝ} (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s) (k : ℕ)
    (x y : E → G) (Φ : (E → Fin (k + 1) → G) → ℂ) :
    ∫ ω, Φ ω ∂Measure.pi (fun e ↦ pathMeasure c s k (x e) (y e)) =
      ∑ ω, ((∏ e, GroupFold.pathWeight c s k (x e) (y e) (ω e) : ℝ) : ℂ) * Φ ω := by
  rw [integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod,
    Complex.real_smul]
  simp only [pathMeasure_singleton]
  congr 2
  exact prod_congr rfl fun e _ ↦
    ENNReal.toReal_ofReal (GroupFold.pathWeight_nonneg h hs k _ _ _)

omit [Fintype V] [DecidableEq V] [Fintype P] in
/-- **The coupling of the paths by the plaquettes.** -/
theorem isSurfaceCoupling_plaquettes (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {m : ℕ} [NeZero m]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ g, z₀ * g = g * z₀) (hz₀ : D z₀ = ζ • 1)
    (plaq : P → Σ x : V, Λ.Path x x) (c : G → ℝ) (s b : ℝ) (k : ℕ) (x y : E → G) :
    IsSurfaceCoupling (fun e ↦ pathMeasure c s k (x e) (y e)) (fun ξ i ↦ z₀ * ξ i)
      (AddChar.zmodChar m hζ.pow_eq_one) (fun p e ↦ ((plaq p).2.flow e : ZMod m))
      (fun p ↦ (plaq p).2.links) (fun p ↦ plaquetteFactor D k b (plaq p).2 1)
      (fun p ↦ chargedFactor k D hζ b (plaq p).2) (Real.exp (2 * Fintype.card n * |b|) - 1)
      (Real.exp (2 * Fintype.card n * |b|)) where
  preserving e := measurePreserving_pathMeasure c s k _ _ hz
  faithful a ha := by
    rw [AddChar.zmodChar_apply, ← pow_zero ζ] at ha
    exact (ZMod.val_eq_zero a).1 (hζ.pow_inj (ZMod.val_lt a) (NeZero.pos m) ha)
  measurable_F p := .of_discrete
  measurable_f p a := .of_discrete
  boundary p e he := by
    rw [Lattice.Path.flow_eq_zero_of_notMem_links _ he, Int.cast_zero]
  pos p ω := Real.exp_pos _
  one_le p ω := by
    rw [plaquetteFactor, ← Real.exp_add]
    have h1 := (abs_le.1 (abs_exponent_le k hU b (plaq p).2 (z := 1) (by simp) ω)).1
    exact Real.one_le_exp (by linarith)
  bounded := ⟨Real.exp (2 * Fintype.card n * |b|), fun p ω ↦ Real.exp_le_exp.2
    (abs_le.1 (abs_exponent_le k hU b (plaq p).2 (z := 1) (by simp) ω)).2⟩
  eq p ω := sum_chargedFactor k hζ b (plaq p).2 ω
  local_f p a ω ω' h := by
    unfold chargedFactor plaquetteFactor
    have h1 : ∀ i, (plaq p).2.holonomy (fun e ↦ ω e i) = (plaq p).2.holonomy fun e ↦ ω' e i :=
      fun i ↦ holonomy_congr _ fun e he ↦ by rw [h e he]
    simp only [h1]
  charge p a e ω := chargedFactor_twist k hζ hz₀ b (plaq p).2 a e ω
  norm_le p a ω := norm_chargedFactor_le k hζ hU b (plaq p).2 a ω

/-- **The area law with finitely many time steps.** -/
theorem norm_trotterTrace_wilsonLoop_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {m : ℕ}
    [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ g, z₀ * g = g * z₀)
    (hz₀ : D z₀ = ζ • 1) (plaq : P → Σ x : V, Λ.Path x x) {c : G → ℝ}
    (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) (k : ℕ) (g : V → G) {x : V}
    (C : Λ.Path x x) {A : ℕ} (hA : HasAreaAtLeast plaq C m A) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {κ l : ℕ} (hκ : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ κ) (hl : ∀ p, #(plaq p).2.links ≤ l)
    (hcond : (Real.exp (2 * Fintype.card n * |b|) * (1 + m *
      ((Real.exp (2 * Fintype.card n * |b|) - 1) * 2 ^ l / q))) ^ κ ≤ 2) :
    ‖GroupFold.trotterTrace Λ.src Λ.dst c s (fun U ↦ b * plaquetteSum D plaq U) k g
        fun U ↦ (D (C.holonomy U)).trace‖ ≤
      Fintype.card n * (q ^ A * 2 ^ #C.links) *
        (GroupFold.trotterTrace Λ.src Λ.dst c s (fun U ↦ b * plaquetteSum D plaq U) k g
          fun _ ↦ 1).re := by
  classical
  set s' : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹ * s with hs'
  have hs0 : 0 ≤ s' := by positivity
  set F := fun p ↦ plaquetteFactor D k b (plaq p).2 1 with hF
  -- the traces as integrals
  have h1 : ∀ Φ : (E → G) → ℂ, GroupFold.trotterTrace Λ.src Λ.dst c s
      (fun U ↦ b * plaquetteSum D plaq U) k g Φ =
        ∫ ω, Φ (fun e ↦ ω e 0) * ((∏ p ∈ univ, F p ω : ℝ) : ℂ)
          ∂Measure.pi fun e ↦ pathMeasure c s' k (g (Λ.src e)) (g (Λ.dst e)) := fun Φ ↦ by
    rw [GroupFold.trotterTrace_eq_sum, integral_pathMeasure h hs0]
    refine sum_congr rfl fun ω _ ↦ ?_
    congr 3
    rw [hF]
    simp only [plaquetteFactor, one_mul]
    rw [← Real.exp_sum]
    simp only [plaquetteSum, Finset.mul_sum]
    rw [sum_comm]
  have hS := isSurfaceCoupling_plaquettes hU hζ hz hz₀ plaq c s' b k (fun e ↦ g (Λ.src e))
    fun e ↦ g (Λ.dst e)
  have hB : 0 ≤ 2 * (Fintype.card n : ℝ) * |b| := by positivity
  have h2 := hS.norm_integral_mul_surface_le (K := 2) hq0 hq1 one_le_two
    (sub_nonneg.2 (Real.one_le_exp hB)) (Real.one_le_exp hB) hκ hl
    (by rwa [ZMod.card]) _ univ le_rfl C.links C.links subset_rfl (fun _ _ _ _ he ↦ he)
    (fun ω ↦ (D (C.holonomy fun e ↦ ω e 0)).trace) (fun e ↦ (C.flow e : ZMod m)) A
    (Fintype.card n) .of_discrete (fun ω ↦ norm_trace_le hU _)
    (fun e ω ↦ by
      have h3 : (fun e' ↦ twistAt (fun ξ (i : Fin (k + 1)) ↦ z₀ * ξ i) e ω e' 0) =
          update (fun e' ↦ ω e' 0) e (z₀ * ω e 0) := by
        funext e'
        by_cases h : e' = e
        · subst h
          simp [twistAt]
        · simp [twistAt, h]
      rw [h3, map_holonomy_update hζ.pow_eq_one hz₀ (fun e' ↦ ω e' 0) e C, trace_smul,
        smul_eq_mul])
    (fun e he ↦ by rw [Lattice.Path.flow_eq_zero_of_notMem_links _ he, Int.cast_zero]) hA
  rw [h1, h1]
  refine h2.trans (le_of_eq ?_)
  congr 1
  simp only [one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

end Path

/-- **The area law for a fixed gauge transformation**, uniformly in the gauge transformation. -/
theorem norm_trace_wilsonLoop_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {m : ℕ}
    [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ g, z₀ * g = g * z₀)
    (hz₀ : D z₀ = ζ • 1) (plaq : P → Σ x : V, Λ.Path x x) {c : G → ℝ}
    (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) (g : V → G) {x : V}
    (C : Λ.Path x x) {A : ℕ} (hA : HasAreaAtLeast plaq C m A) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {κ l : ℕ} (hκ : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ κ) (hl : ∀ p, #(plaq p).2.links ≤ l)
    (hcond : (Real.exp (2 * Fintype.card n * |b|) * (1 + m *
      ((Real.exp (2 * Fintype.card n * |b|) - 1) * 2 ^ l / q))) ^ κ ≤ 2) :
    ‖(diagonal (fun U ↦ (D (C.holonomy U)).trace) *
        NormedSpace.exp (GroupFold.energy c s fun U ↦ b * plaquetteSum D plaq U) *
          GroupFold.pull (GroupFold.act Λ.src Λ.dst g)).trace‖ ≤
      Fintype.card n * (q ^ A * 2 ^ #C.links) *
        (GroupFold.twisted Λ.src Λ.dst c s (fun U ↦ b * plaquetteSum D plaq U) g).re := by
  let _ : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have h1 := GroupFold.tendsto_trotter_trace Λ.src Λ.dst c s (fun U ↦ b * plaquetteSum D plaq U) g
    fun U ↦ (D (C.holonomy U)).trace
  have h2 := GroupFold.tendsto_trotter_trace Λ.src Λ.dst c s (fun U ↦ b * plaquetteSum D plaq U) g
    fun _ ↦ 1
  rw [diagonal_one, Matrix.one_mul] at h2
  exact le_of_tendsto_of_tendsto' h1.norm
    (((Complex.continuous_re.tendsto _).comp h2).const_mul _) fun k ↦
      norm_trotterTrace_wilsonLoop_le hU hζ hz hz₀ plaq h hs b k g C hA hq0 hq1 hκ hl hcond

/-! ### The Gibbs state on the gauge-invariant states -/

/-- The matrix of a Wilson loop. -/
theorem toMatrix_wilsonLoop {x : V} (C : Λ.Path x x) :
    LinearMap.toMatrix (groupBasis (noMatterBasis V)) (groupBasis (noMatterBasis V))
      ((groupSystem Λ (noMatter V D)).wilsonLoop C) =
        1 ⊗ₖ diagonal fun U ↦ (D (C.holonomy U)).trace := by
  ext q' q
  have h1 : (groupSystem Λ (noMatter V D)).wilsonLoop C (groupBasis (noMatterBasis V) q) =
      (D (C.holonomy q.2)).trace • groupBasis (noMatterBasis V) q := by
    rw [GaugeSystem.wilsonLoop, Matrix.trace, LinearMap.sum_apply, Matrix.trace, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ wilsonLine_groupBasis C i i q
  rw [LinearMap.toMatrix_apply, h1, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_apply]
  by_cases h : q = q'
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

/-- **The area law of the Wilson loops at positive temperature.** Let `0 < q ≤ 1`, and let `N`, `m`,
`κ`, `l` be numbers. There is `ε₀ > 0` such that the following holds for every finite gauge group
`G`, every unitary representation `D` of dimension `N` in which a central element acts by a
primitive root of unity of the order `m`, every finite lattice with at most `κ` plaquettes at a link
and at most `l` links in a plaquette, the Hamiltonian `H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)`,
`h = Σ_g w(g) (1 - Θ_g)`, `w ≥ 0`, and every `β₀` with `β₀ a ≥ 0`, `|β₀ β| ≤ ε₀`: for a closed path
`C` whose area modulo `m` is at least `A`

`|Σ_j e^{-β₀ ω_j} ⟨φ_j, W_C φ_j⟩| ≤ N 2^{|C|} q^A Σ_j e^{-β₀ ω_j}`,

with an orthonormal basis `φ_j` of the gauge-invariant states, of eigenvectors of `H` with the
eigenvalues `ω_j`. There is no condition on the ratio of `a` to the temperature. -/
theorem exists_norm_thermal_wilsonLoop_le (N m κ l : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
      [DecidableEq n] {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      [Fintype P] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {plaq : P → Σ x : V, Λ.Path x x}
      {w : G → ℝ} {z₀ : G} {ζ : ℂ}, Fintype.card n = N → (∀ g, D g ∈ Matrix.unitaryGroup n ℂ) →
      ClassHeat.IsLaplaceWeight w → m ≠ 0 → IsPrimitiveRoot ζ m → z₀ ∈ Subgroup.center G →
      D z₀ = ζ • 1 → (∀ e, #{p | e ∈ (plaq p).2.links} ≤ κ) → (∀ p, #(plaq p).2.links ≤ l) →
      ∀ {a β β₀ : ℝ}, 0 ≤ β₀ * a → |β₀ * β| ≤ ε₀ → ∀ {J : Type*} [Fintype J]
        {φ : J → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} {ω : J → ℝ},
        IsFixedEigenbasis (groupBasis (noMatterBasis V)) (gaugeHom Λ (noMatter V D))
          (ksHamiltonian Λ (noMatter V D) (ClassHeat.laplace w) a β plaq) φ ω →
        ∀ {x : V} (C : Λ.Path x x) {A : ℕ}, HasAreaAtLeast plaq C m A →
          ‖∑ j, (Real.exp (-(β₀ * ω j)) : ℂ) * basisInner (groupBasis (noMatterBasis V)) (φ j)
              ((groupSystem Λ (noMatter V D)).wilsonLoop C (φ j))‖ ≤
            N * 2 ^ #C.links * q ^ A * ∑ j, Real.exp (-(β₀ * ω j)) := by
  -- the constant
  have hcont : Continuous fun b : ℝ ↦ (Real.exp (2 * N * b) * (1 + m *
      ((Real.exp (2 * N * b) - 1) * 2 ^ l / q))) ^ κ := by fun_prop
  have h0 := hcont.tendsto 0
  simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, zero_div, add_zero, mul_one,
    one_pow] at h0
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff.1
    (h0.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro G _ _ _ n _ _ V E P _ _ _ _ _ Λ D plaq w z₀ ζ hN hU hw hm hζ hzc hz₀ hκ hl a β β₀ hs hb J _
    φ ω hφ x C A hA
  have : NeZero m := ⟨hm⟩
  subst hN
  set b : ℝ := -(β₀ * β) with hbdef
  have hb' : |b| ≤ δ / 2 := by rwa [hbdef, abs_neg]
  have hcond := (hδ2 (y := |b|) (by
    rw [Real.dist_eq, sub_zero, abs_abs]
    linarith)).le
  have hz : ∀ g, z₀ * g = g * z₀ := fun g ↦ (Subgroup.mem_center_iff.1 hzc g).symm
  have hM : ∀ (v : V) (g : G) (x y : ℂ), basisInner (noMatterBasis V v)
      (((noMatter V D v).charge g : Module.End ℂ ℂ) x)
      (((noMatter V D v).charge g : Module.End ℂ ℂ) y) = basisInner (noMatterBasis V v) x y :=
    fun _ _ _ _ ↦ rfl
  have hch : ∀ g : V → G, (YangMills.chargeMatrix (noMatterBasis V) (noMatter V D) g).trace = 1 :=
    fun g ↦ by
      rw [YangMills.trace_chargeMatrix]
      refine prod_eq_one fun v _ ↦ ?_
      rw [Fintype.sum_unique]
      change (noMatterBasis V v).repr (noMatterBasis V v _) _ = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  -- the two traces
  have hnum := hφ.sum_exp_inner (basisInner_gaugeHom hM) β₀
    ((groupSystem Λ (noMatter V D)).wilsonLoop C)
  have hden := hφ.sum_exp (basisInner_gaugeHom hM) β₀
  have h1 : ∀ g : V → G, (LinearMap.toMatrix (groupBasis (noMatterBasis V))
      (groupBasis (noMatterBasis V)) ((groupSystem Λ (noMatter V D)).wilsonLoop C) *
        NormedSpace.exp (-((β₀ : ℂ) • LinearMap.toMatrix (groupBasis (noMatterBasis V))
          (groupBasis (noMatterBasis V)) (ksHamiltonian Λ (noMatter V D) (ClassHeat.laplace w) a β
            plaq))) * LinearMap.toMatrix (groupBasis (noMatterBasis V))
              (groupBasis (noMatterBasis V)) (gaugeHom Λ (noMatter V D) g)).trace =
      (diagonal (fun U ↦ (D (C.holonomy U)).trace) * NormedSpace.exp (GroupFold.energy
        (ClassHeat.laplace w) (β₀ * a) fun U ↦ b * plaquetteSum D plaq U) *
          GroupFold.pull (GroupFold.act Λ.src Λ.dst g)).trace := fun g ↦ by
    rw [toMatrix_ksHamiltonian hU, exp_one_kronecker, toMatrix_gauge, toMatrix_wilsonLoop,
      ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, Matrix.one_mul, Matrix.one_mul,
      hch, one_mul, pull_act_eq]
  have h2 : ∀ g : V → G, ∃ r : ℝ, GroupFold.twisted Λ.src Λ.dst (ClassHeat.laplace w) (β₀ * a)
      (fun U ↦ b * plaquetteSum D plaq U) g = r := fun g ↦
    ⟨_, GroupFold.twisted_eq_sum Λ.src Λ.dst (ClassHeat.laplace w) (β₀ * a) _ g⟩
  have h3 : ∀ g : V → G, ((GroupFold.twisted Λ.src Λ.dst (ClassHeat.laplace w) (β₀ * a)
      (fun U ↦ b * plaquetteSum D plaq U) g).re : ℂ) = GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace w) (β₀ * a) (fun U ↦ b * plaquetteSum D plaq U) g := fun g ↦ by
    obtain ⟨r, hr⟩ := h2 g
    rw [hr, Complex.ofReal_re]
  have hcard : (0 : ℝ) < (Fintype.card (V → G) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hden' : ∑ j, Real.exp (-(β₀ * ω j)) = (Fintype.card (V → G) : ℝ)⁻¹ *
      ∑ g, (GroupFold.twisted Λ.src Λ.dst (ClassHeat.laplace w) (β₀ * a)
        (fun U ↦ b * plaquetteSum D plaq U) g).re := by
    simp only [trace_exp_ksHamiltonian hU, hch, one_mul] at hden
    apply Complex.ofReal_injective
    push_cast
    push_cast at hden
    rw [hden]
    congr 1
    exact sum_congr rfl fun g _ ↦ (h3 g).symm
  rw [hnum, hden']
  simp only [h1]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hcard.le
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun g _ ↦ ?_
  refine (norm_trace_wilsonLoop_le hU hζ hz hz₀ plaq (ClassHeat.laplace_nonpos hw) hs b g C hA hq0
    hq1 hκ hl hcond).trans (le_of_eq ?_)
  ring

end GroupElement

end LGT

end
