/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Forest
import LGTLean.Gauge.Lattices.RectangularTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle

/-!
# Circle-valued divergence and continuous changes of flux

On a connected graph the multiplicative divergence maps circle-valued
link fields onto all vertex assignments of product one. The fiber over
one is path connected. To contract a flat field to the identity, first
lift its link angles to real numbers and then correct their divergence
by an integer flow. The same construction realizes any prescribed
zero-sum angular velocity on the vertices.
-/

noncomputable section

open Finset Real

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

/-- The product on outgoing links divided by that on incoming links. -/
def circleDivergence (v : V) : (E → Circle) →* Circle where
  toFun x := Additive.toMul (Λ.divergence (fun e ↦ Additive.ofMul (x e)) v)
  map_one' := congrArg Additive.toMul (Λ.divergence_zero (X := Additive Circle) v)
  map_mul' x y := congrArg Additive.toMul
    (Λ.divergence_add (fun e ↦ Additive.ofMul (x e)) (fun e ↦ Additive.ofMul (y e)) v)

theorem circleDivergence_eq (v : V) (x : E → Circle) :
    Λ.circleDivergence v x =
      (∏ e, if Λ.src e = v then x e else 1) / ∏ e, if Λ.dst e = v then x e else 1 := by
  simp [circleDivergence, divergence, apply_ite Additive.toMul]

theorem continuous_circleDivergence (v : V) : Continuous (Λ.circleDivergence v) := by
  simp_rw [show ⇑(Λ.circleDivergence v) = _ from funext (Λ.circleDivergence_eq v)]
  have hp (u : E → V) :
      Continuous fun x : E → Circle ↦ ∏ e, if u e = v then x e else 1 := by
    refine continuous_finsetProd _ fun e _ ↦ ?_
    by_cases h : u e = v <;> simp only [h, ↓reduceIte] <;> fun_prop
  exact (hp Λ.src).div' (hp Λ.dst)

theorem circleDivergence_exp (v : V) (l : E → ℝ) :
    Λ.circleDivergence v (fun e ↦ Circle.exp (l e)) = Circle.exp (Λ.divergence l v) := by
  have he : Λ.divergence (fun e ↦ Circle.expHom (l e)) v = Circle.expHom (Λ.divergence l v) := by
    simp only [divergence, map_sub, map_sum, apply_ite Circle.expHom, map_zero]
  exact congrArg Additive.toMul he

theorem circleDivergence_mulSingle [DecidableEq E] (v : V) (e : E) (y : Circle) :
    Λ.circleDivergence v (Pi.mulSingle e y) =
      (if Λ.src e = v then y else 1) / (if Λ.dst e = v then y else 1) := by
  rw [circleDivergence_eq,
    prod_eq_single e (fun i _ hi ↦ by rw [Pi.mulSingle_eq_of_ne hi, ite_self]) (by simp),
    prod_eq_single e (fun i _ hi ↦ by rw [Pi.mulSingle_eq_of_ne hi, ite_self]) (by simp),
    Pi.mulSingle_eq_same]

section FiniteSum

variable [Fintype V]

theorem prod_circleDivergence (x : E → Circle) : ∏ v, Λ.circleDivergence v x = 1 := by
  have he := congrArg Additive.toMul
    (Λ.sum_divergence (fun e ↦ Additive.ofMul (x e)))
  rw [toMul_sum] at he
  exact he

theorem sum_arg_circleDivergence (x : E → Circle) :
    ∃ n : ℤ, ∑ v, (Λ.circleDivergence v x : ℂ).arg = n * (2 * π) := by
  apply Circle.exp_eq_one.mp
  change Additive.toMul (Circle.expHom _) = _
  rw [map_sum, toMul_sum]
  simp only [Circle.expHom_apply, Function.comp_apply, Circle.exp_arg]
  exact Λ.prod_circleDivergence x

/-- The ferromagnetic cosine energy of a circle-valued divergence.
For the graph dual to a two-dimensional torus this is the Wilson action. -/
def circleAction : C(E → Circle, ℝ) where
  toFun x := ∑ v, (1 - (Λ.circleDivergence v x : ℂ).re)
  continuous_toFun := continuous_finsetSum _ (fun v _ ↦
    continuous_const.sub (Complex.continuous_re.comp
      (continuous_subtypeVal.comp (Λ.continuous_circleDivergence v))))

theorem circleAction_nonneg (x : E → Circle) : 0 ≤ Λ.circleAction x :=
  sum_nonneg fun _ _ ↦ sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (Circle.norm_coe _).le)

@[simp] theorem circleAction_one : Λ.circleAction 1 = 0 := by simp [circleAction]

/-- Each link has a conditional potential with only a first harmonic.
Loops give zero amplitude. -/
theorem circleAction_harmonic [DecidableEq E] (e : E) (x : E → Circle) :
    ∃ (c : ℝ) (a : ℂ), ∀ y : Circle,
      Λ.circleAction (Function.update x e y) = c - (a * y).re := by
  let u := Function.update x e 1
  have he (y : Circle) : Function.update x e y = u * Pi.mulSingle e y := by
    ext i
    by_cases hi : i = e
    · simp [hi, u]
    · simp [hi, u]
  have h (v : V) : ∃ (c : ℝ) (a : ℂ), ∀ y : Circle,
      1 - (Λ.circleDivergence v (Function.update x e y) : ℂ).re = c - (a * y).re := by
    let z := Λ.circleDivergence v u
    by_cases hs : Λ.src e = v <;> by_cases ht : Λ.dst e = v
    · exact ⟨1 - (z : ℂ).re, 0, fun y ↦ by
        simp [he, circleDivergence_mulSingle, hs, ht, z]⟩
    · exact ⟨1, z, fun y ↦ by simp [he, circleDivergence_mulSingle, hs, ht, z]⟩
    · refine ⟨1, starRingEnd ℂ (z : ℂ), fun y ↦ ?_⟩
      simp [he, circleDivergence_mulSingle, hs, ht, z, Complex.mul_re]
    · exact ⟨1 - (z : ℂ).re, 0, fun y ↦ by
        simp [he, circleDivergence_mulSingle, hs, ht, z]⟩
  choose c a ha using h
  refine ⟨∑ v, c v, ∑ v, a v, fun y ↦ ?_⟩
  change (∑ v, (1 - (Λ.circleDivergence v (Function.update x e y) : ℂ).re)) = _
  simp_rw [ha]
  rw [sum_sub_distrib, sum_mul, Complex.re_sum]

variable {Λ} {r : V}

/-- A charge of total zero is a divergence over any abelian group. -/
theorem exists_flux_of_sum_zero {X : Type*} [AddCommGroup X]
    (p : ∀ v, Λ.Path v r) {q : V → X} (hq : ∑ v, q v = 0) :
    ∃ l : E → X, ∀ v, Λ.divergence l v = q v := by
  classical
  refine ⟨∑ v, fun e ↦ (p v).flow e • q v, fun u ↦ ?_⟩
  simp only [divergence_sum, divergence_zsmul_right, Path.divergence_flow,
    sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  by_cases h : r = u <;> simp [h, hq]

/-- A connected graph realizes any prescribed vertex phases of product one. -/
theorem exists_circleDivergence (p : ∀ v, Λ.Path v r) {q : V → Circle}
    (hq : ∏ v, q v = 1) : ∃ x, ∀ v, Λ.circleDivergence v x = q v := by
  have he : ∑ v, Additive.ofMul (q v) = 0 := by
    apply Additive.toMul.injective
    rw [toMul_sum]
    exact hq
  obtain ⟨l, hl⟩ := exists_flux_of_sum_zero p he
  exact ⟨fun e ↦ Additive.toMul (l e), fun v ↦ congrArg Additive.toMul (hl v)⟩

omit [Fintype V] in
private theorem divergence_scale (Λ : Lattice V E) (t : ℝ) (l : E → ℝ) (v : V) :
    Λ.divergence (fun e ↦ t * l e) v = t * Λ.divergence l v := by
  simp [divergence, mul_sub, mul_sum, mul_ite]

/-- Lift a conservative phase motion. Its angular velocities on the
vertices can be prescribed independently except for their sum. -/
theorem circleDivergence_motion (p : ∀ v, Λ.Path v r) (x : E → Circle) {q : V → ℝ}
    (hq : ∑ v, q v = 0) :
    ∃ u : ℝ → E → Circle, Continuous u ∧ u 0 = x ∧
      ∀ t v, Λ.circleDivergence v (u t) = Λ.circleDivergence v x * Circle.exp (t * q v) := by
  obtain ⟨l, hl⟩ := exists_flux_of_sum_zero p hq
  let u (t : ℝ) := x * fun e ↦ Circle.exp (t * l e)
  have hu : Continuous u := continuous_const.mul (continuous_pi fun i ↦ by fun_prop)
  refine ⟨u, hu, ?_, ?_⟩
  · ext i
    simp [u]
  · intro t v
    unfold u
    rw [map_mul, circleDivergence_exp, divergence_scale, hl]

end FiniteSum

variable [Finite V] {Λ} {r : V}

/-- A field with trivial multiplicative divergence has a real lift
with exactly zero divergence. -/
theorem lift_flat (p : ∀ v, Λ.Path v r) {x : E → Circle}
    (h : ∀ v, Λ.circleDivergence v x = 1) :
    ∃ l : E → ℝ, (∀ v, Λ.divergence l v = 0) ∧ ∀ e, Circle.exp (l e) = x e := by
  let := Fintype.ofFinite V
  let a (e : E) := (x e : ℂ).arg
  have ha (v : V) : ∃ k : ℤ, Λ.divergence a v = k * (2 * π) := by
    apply Circle.exp_eq_one.mp
    rw [← circleDivergence_exp]
    simpa only [a, Circle.exp_arg] using h v
  choose k hk using ha
  have hsum : ∑ v, k v = 0 := by
    have h₀ := sum_divergence (Λ := Λ) a
    simp_rw [hk] at h₀
    rw [← sum_mul, ← Int.cast_sum] at h₀
    exact_mod_cast (mul_eq_zero.mp h₀).resolve_right (by positivity)
  obtain ⟨m, hm⟩ := exists_flux_of_sum_zero p hsum
  refine ⟨a - (fun e ↦ m e • (2 * π)), fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [divergence_sub, divergence_zsmul_right, hm, hk, zsmul_eq_mul, sub_self]
  · rw [Pi.sub_apply, Circle.exp_sub, zsmul_eq_mul,
      Circle.exp_eq_one.mpr ⟨m e, rfl⟩, div_one]
    exact Circle.exp_arg _

/-- In particular there is a continuous flat motion from the identity
to any other field of trivial divergence. -/
theorem flat_motion (p : ∀ v, Λ.Path v r) {x : E → Circle}
    (h : ∀ v, Λ.circleDivergence v x = 1) :
    ∃ u : ℝ → E → Circle, Continuous u ∧ u 0 = 1 ∧ u 1 = x ∧
      ∀ t v, Λ.circleDivergence v (u t) = 1 := by
  obtain ⟨l, hl, he⟩ := lift_flat p h
  refine ⟨fun t e ↦ Circle.exp (t * l e), continuous_pi fun i ↦ by fun_prop, ?_, ?_, ?_⟩
  · ext i
    simp
  · ext i
    simp [he]
  · intro t v
    rw [circleDivergence_exp, divergence_scale, hl, mul_zero, Circle.exp_zero]

end LGT.Lattice

/-! ### Realizations on the dual torus and the cycle -/

namespace LGT

/-- One dual edge per original link. Its source plaquette uses that
link with negative orientation in the original plaquette boundary. -/
def dualTorus (M N : ℕ) : Lattice (ZMod M × ZMod N) ((ZMod M × ZMod N) × Bool) where
  src e := if e.2 then e.1 else (e.1.1, e.1.2 - 1)
  dst e := if e.2 then (e.1.1 - 1, e.1.2) else e.1

variable {M N : ℕ} [NeZero M] [NeZero N]

theorem dualTorus_connected (v : ZMod M × ZMod N) :
    Nonempty ((dualTorus M N).Path v 0) := by
  have up (n : ℕ) : Nonempty ((dualTorus M N).Path (0, n) 0) := by
    induction n with
    | zero => exact ⟨by rw [Nat.cast_zero]; exact .nil 0⟩
    | succ n ih =>
      obtain ⟨p⟩ := ih
      rw [Nat.cast_succ]
      exact ⟨.backward ((0, (n : ZMod N) + 1), false) (by simpa [dualTorus] using p)⟩
  have right (y : ZMod N) (n : ℕ) : Nonempty ((dualTorus M N).Path (n, y) 0) := by
    induction n with
    | zero => simpa using up y.val
    | succ n ih =>
      obtain ⟨p⟩ := ih
      rw [Nat.cast_succ]
      exact ⟨.forward (((n : ZMod M) + 1, y), true) (by simpa [dualTorus] using p)⟩
  simpa using right v.2 v.1.val

theorem dualTorus_divergence (v : ZMod M × ZMod N) (x : (ZMod M × ZMod N) × Bool → Circle) :
    (dualTorus M N).circleDivergence v x = ((rectangularPlaquette v).holonomy x)⁻¹ := by
  rw [Lattice.circleDivergence_eq]
  have hs (u : ZMod M × ZMod N) :
      (dualTorus M N).src (u, false) = v ↔ u = (v.1, v.2 + 1) := by
    simp [dualTorus, Prod.ext_iff, sub_eq_iff_eq_add]
  have ht (u : ZMod M × ZMod N) :
      (dualTorus M N).dst (u, true) = v ↔ u = (v.1 + 1, v.2) := by
    simp [dualTorus, Prod.ext_iff, sub_eq_iff_eq_add]
  simp only [Fintype.prod_prod_type (α₂ := Bool), Fintype.prod_bool, hs, ht, prod_mul_distrib,
    show ∀ u, (dualTorus M N).src (u, true) = u from fun _ ↦ rfl,
    show ∀ u, (dualTorus M N).dst (u, false) = u from fun _ ↦ rfl,
    prod_ite_eq', mem_univ, ite_true, rectangularPlaquette, Lattice.Path.holonomy]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one, one_mul]
  ac_rfl


/-- Oriented cycle, with one spin per edge. -/
def angleCycle (N : ℕ) : Lattice (ZMod N) (ZMod N) where
  src i := i
  dst i := i + 1

theorem angleCycle_connected (i : ZMod N) : Nonempty ((angleCycle N).Path i 0) := by
  have h (n : ℕ) : Nonempty ((angleCycle N).Path n 0) := by
    induction n with
    | zero => exact ⟨by rw [Nat.cast_zero]; exact .nil 0⟩
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ⟨.backward (n : ZMod N) ih.some⟩
  simpa using h i.val

theorem angleCycle_divergence (i : ZMod N) (x : ZMod N → Circle) :
    (angleCycle N).circleDivergence i x = x i / x (i - 1) := by
  simp [Lattice.circleDivergence_eq, angleCycle, ← eq_sub_iff_add_eq]

/-- The standard periodic XY energy, with minimum shifted to zero. -/
theorem angleCycle_action (x : ZMod N → Circle) :
    (angleCycle N).circleAction x = ∑ i, (1 - ((x i / x (i - 1) : Circle) : ℂ).re) := by
  simp only [Lattice.circleAction, ContinuousMap.coe_mk, angleCycle_divergence]

end LGT
