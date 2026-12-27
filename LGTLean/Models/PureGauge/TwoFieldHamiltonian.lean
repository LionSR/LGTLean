/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.ProjectionHamiltonian

/-!
# The gauge theory of a finite group in two fields

Let `G` be a finite group with `q` elements, abelian or not, on a graph with plaquettes `p`. On all
wave functions of the configurations `g` of the links let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

`P_e` the mean over the values of the link `e`, `Q_p` the projection on trivial holonomy, `R_v` the
mean over the gauge transformations at `v`, and `P'_e` the projection on `g_e = 1`. For `J → ∞` and
`h = 0` this is the gauge theory on the gauge-invariant states. In general it is the gauge theory
with a matter field with values in `G` in the unitary gauge: `h` is the coupling of the hops of the
matter and `J` the energy of its fluctuations.

* `LGT.GroupElement.vertexAverage`, `LGT.GroupElement.unitPart`: `R_v` and `P'_e`.
* `LGT.GroupElement.norm_sq_linkAverage_unitPart_le`,
  `LGT.GroupElement.norm_sq_vertexAverage_unitPart_le`: **`‖P_e P'_e f‖² ≤ ‖f‖² / q` and
  `‖R_v P'_e f‖² ≤ ‖f‖² / q`** for a link `e` that is not a loop and has an end `v`. So for a group
  of large order these projections are nearly orthogonal, like `P_e` and `Q_p`
  (`LGT.GroupElement.norm_sq_linkAverage_flatPart_le`).
* `LGT.GroupElement.twoFieldHamiltonian`, `LGT.GroupElement.inner_twoFieldHamiltonian`: the
  operator, and its quadratic form as a sum of the four numbers of excitations.
-/

open scoped InnerProductSpace
open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- The mean over the gauge transformations at a vertex. -/
def vertexAverage (v : V) : EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) where
  toFun f := WithLp.toLp 2 fun g ↦
    (Fintype.card G : ℂ)⁻¹ * ∑ x, f (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g)
  map_add' f f' := by
    ext g
    simp [sum_add_distrib, mul_add]
  map_smul' z f := by
    ext g
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    ring

/-- The part of a wave function on the configurations with the value one at a link. -/
def unitPart (e : E) : EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) where
  toFun f := WithLp.toLp 2 fun g ↦ if g e = 1 then f g else 0
  map_add' f f' := by
    ext g
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' z f := by
    ext g
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem vertexAverage_apply (v : V) (f : EuclideanSpace ℂ (E → G)) (g : E → G) :
    vertexAverage Λ v f g =
      (Fintype.card G : ℂ)⁻¹ * ∑ x, f (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g) := rfl

theorem unitPart_apply (e : E) (f : EuclideanSpace ℂ (E → G)) (g : E → G) :
    unitPart e f g = if g e = 1 then f g else 0 := rfl

/-! ### The projections -/

theorem isSymmetric_unitPart (e : E) : (unitPart (G := G) e).IsSymmetric := fun f f' ↦ by
  simp only [PiLp.inner_apply, unitPart_apply]
  refine sum_congr rfl fun g _ ↦ ?_
  split_ifs <;> simp

theorem unitPart_unitPart (e : E) (f : EuclideanSpace ℂ (E → G)) :
    unitPart e (unitPart e f) = unitPart e f := by
  ext g
  simp only [unitPart_apply]
  split_ifs <;> rfl

theorem gaugeAct_single_mul (v : V) (x y : G) (g : E → G) :
    gaugeAct (Λ := Λ) (Pi.mulSingle v x) (gaugeAct (Λ := Λ) (Pi.mulSingle v y) g) =
      gaugeAct (Λ := Λ) (Pi.mulSingle v (x * y)) g := by
  rw [gaugeAct_gaugeAct, Pi.mulSingle_mul]

/-- The gauge transformations at a vertex as permutations of the configurations. -/
def vertexPerm (v : V) (x : G) : Equiv.Perm (E → G) where
  toFun := gaugeAct (Λ := Λ) (Pi.mulSingle v x)
  invFun := gaugeAct (Λ := Λ) (Pi.mulSingle v x⁻¹)
  left_inv g := by rw [gaugeAct_single_mul, inv_mul_cancel, Pi.mulSingle_one, gaugeAct_one]
  right_inv g := by rw [gaugeAct_single_mul, mul_inv_cancel, Pi.mulSingle_one, gaugeAct_one]

theorem isSymmetric_vertexAverage (v : V) :
    (vertexAverage (G := G) Λ v).IsSymmetric := fun f f' ↦ by
  simp only [PiLp.inner_apply, vertexAverage_apply, RCLike.inner_apply, map_mul, map_inv₀,
    map_natCast, map_sum, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (E → G)))]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ ?_
  refine Fintype.sum_equiv (vertexPerm Λ v x) _ _ fun g ↦ ?_
  have h1 : gaugeAct (Λ := Λ) (Pi.mulSingle v x⁻¹) (vertexPerm Λ v x g) = g :=
    (vertexPerm Λ v x).left_inv g
  rw [Equiv.inv_apply, h1]
  change _ = _ * f' _ * _
  simp only [vertexPerm, Equiv.coe_fn_mk]
  ring

theorem vertexAverage_vertexAverage (v : V) (f : EuclideanSpace ℂ (E → G)) :
    vertexAverage Λ v (vertexAverage Λ v f) = vertexAverage Λ v f := by
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext g
  simp only [vertexAverage_apply, gaugeAct_single_mul, ← mul_sum]
  have h1 : ∀ x : G, ∑ y, f (gaugeAct (Λ := Λ) (Pi.mulSingle v (y * x)) g) =
      ∑ y, f (gaugeAct (Λ := Λ) (Pi.mulSingle v y) g) := fun x ↦
    Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ ↦ rfl
  simp only [h1, sum_const, card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hq]

/-- A mean over permutations of the configurations of a function that is supported on one of the
images for each configuration. -/
theorem norm_sq_mean_le {X : Type*} [Fintype X] [DecidableEq X] (σ : G → Equiv.Perm X)
    (S : X → Prop) [DecidablePred S] (huniq : ∀ g x y, S (σ x g) → S (σ y g) → x = y) (f : X → ℂ) :
    ∑ g, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x, if S (σ x g) then f (σ x g) else 0‖ ^ 2 ≤
      (∑ g, ‖f g‖ ^ 2) / Fintype.card G := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hq' : ‖(Fintype.card G : ℂ)⁻¹‖ = q⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have h1 : ∀ g, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x, if S (σ x g) then f (σ x g) else 0‖ ^ 2 ≤
      q⁻¹ ^ 2 * ∑ x, ‖f (σ x g)‖ ^ 2 := fun g ↦ by
    rw [norm_mul, mul_pow, hq']
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases h2 : ∃ x, S (σ x g)
    · obtain ⟨x, hx⟩ := h2
      rw [sum_eq_single x (fun y _ hne ↦ ite_eq_right fun h3 ↦ hne (huniq g _ _ h3 hx))
        fun h3 ↦ absurd (mem_univ _) h3, ite_eq_left hx]
      exact single_le_sum (f := fun x ↦ ‖f (σ x g)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ x)
    · push Not at h2
      rw [sum_eq_zero fun x _ ↦ ite_eq_right (h2 x), norm_zero]
      simpa using sum_nonneg fun (x : G) _ ↦ sq_nonneg ‖f (σ x g)‖
  refine (sum_le_sum fun g _ ↦ h1 g).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp only [Equiv.sum_comp (σ _) fun g ↦ ‖f g‖ ^ 2, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  rfl

/-- **The mean over a link and the condition `g_e = 1` are nearly orthogonal.** -/
theorem norm_sq_linkAverage_unitPart_le (e : E) (f : EuclideanSpace ℂ (E → G)) :
    ‖linkAverage e (unitPart e f)‖ ^ 2 ≤ ‖f‖ ^ 2 / Fintype.card G := by
  let σ : G → Equiv.Perm (E → G) := fun x ↦
    { toFun g := Function.update g e (x * g e)
      invFun g := Function.update g e (x⁻¹ * g e)
      left_inv g := by simp
      right_inv g := by simp }
  have h1 := norm_sq_mean_le σ (fun g ↦ g e = 1) (fun g x y hx hy ↦ by
    simpa [σ] using hx.trans hy.symm) f
  rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
  refine le_of_eq_of_le (sum_congr rfl fun g _ ↦ ?_) h1
  rw [linkAverage_apply]
  congr 3
  exact (Fintype.sum_equiv (Equiv.mulRight (g e)) _ _ fun x ↦ rfl).symm

/-- **The mean over the gauge transformations at an end of a link and the condition `g_e = 1` are
nearly orthogonal.** -/
theorem norm_sq_vertexAverage_unitPart_le {v : V} {e : E} (hne : Λ.src e ≠ Λ.dst e)
    (hv : v = Λ.src e ∨ v = Λ.dst e) (f : EuclideanSpace ℂ (E → G)) :
    ‖vertexAverage Λ v (unitPart e f)‖ ^ 2 ≤ ‖f‖ ^ 2 / Fintype.card G := by
  have h1 := norm_sq_mean_le (vertexPerm Λ v) (fun g ↦ g e = 1) (fun g x y hx hy ↦ by
    have h := hx.trans hy.symm
    simp only [vertexPerm, Equiv.coe_fn_mk, gaugeAct] at h
    rcases hv with rfl | rfl
    · simpa [Pi.mulSingle_eq_of_ne hne.symm] using h
    · simpa [Pi.mulSingle_eq_of_ne hne] using h) f
  rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
  exact h1

/-! ### The operator -/

/-- The number of the charges, `Σ_v (1 - R_v)`, as a quadratic form. -/
def chargeForm (f : EuclideanSpace ℂ (E → G)) : ℝ := ∑ v, (‖f‖ ^ 2 - ‖vertexAverage Λ v f‖ ^ 2)

/-- The number of the links with a value other than one, `Σ_e (1 - P'_e)`, as a quadratic form. -/
def fieldForm (f : EuclideanSpace ℂ (E → G)) : ℝ := ∑ e, (‖f‖ ^ 2 - ‖unitPart e f‖ ^ 2)

/-- **The Hamiltonian in two fields**,
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`. -/
def twoFieldHamiltonian (a b J h : ℝ) :
    EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) :=
  waveHamiltonian Λ plaq a b + ((J : ℂ) • ∑ v, (LinearMap.id - vertexAverage Λ v) +
    (h : ℂ) • ∑ e, (LinearMap.id - unitPart e))

theorem chargeForm_mem (f : EuclideanSpace ℂ (E → G)) :
    0 ≤ chargeForm Λ f ∧ chargeForm Λ f ≤ Fintype.card V * ‖f‖ ^ 2 := by
  refine ⟨sum_nonneg fun _ _ ↦ sub_nonneg.2 (norm_sq_projection_le (isSymmetric_vertexAverage Λ _)
    (vertexAverage_vertexAverage Λ _) f), (sum_le_sum fun e _ ↦ sub_le_self _ (sq_nonneg _)).trans
      ?_⟩
  simp

theorem fieldForm_mem (f : EuclideanSpace ℂ (E → G)) :
    0 ≤ fieldForm f ∧ fieldForm f ≤ Fintype.card E * ‖f‖ ^ 2 := by
  refine ⟨sum_nonneg fun _ _ ↦ sub_nonneg.2 (norm_sq_projection_le (isSymmetric_unitPart _)
    (unitPart_unitPart _) f), (sum_le_sum fun e _ ↦ sub_le_self _ (sq_nonneg _)).trans ?_⟩
  simp

theorem isSymmetric_twoFieldHamiltonian (a b J h : ℝ) :
    (twoFieldHamiltonian (G := G) Λ plaq a b J h).IsSymmetric :=
  (isSymmetric_waveHamiltonian Λ plaq a b).add
    (((LinearMap.isSymmetric_sum _ fun _ _ ↦ LinearMap.IsSymmetric.id.sub
      (isSymmetric_vertexAverage Λ _)).smul (Complex.conj_ofReal J)).add
        ((LinearMap.isSymmetric_sum _ fun _ _ ↦ LinearMap.IsSymmetric.id.sub
          (isSymmetric_unitPart _)).smul (Complex.conj_ofReal h)))

/-- **The energy** is the sum of the four numbers of excitations with their couplings. -/
theorem inner_twoFieldHamiltonian (a b J h : ℝ) (f : EuclideanSpace ℂ (E → G)) :
    ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ =
      ((a * fluxForm f + b * vortexForm Λ plaq f + (J * chargeForm Λ f + h * fieldForm f) : ℝ) :
        ℂ) := by
  have h0 : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : ∀ v, ⟪f, vertexAverage Λ v f⟫_ℂ = ((‖vertexAverage Λ v f‖ ^ 2 : ℝ) : ℂ) := fun v ↦
    inner_projection_self (isSymmetric_vertexAverage Λ v) (vertexAverage_vertexAverage Λ v) f
  have h2 : ∀ e, ⟪f, unitPart e f⟫_ℂ = ((‖unitPart e f‖ ^ 2 : ℝ) : ℂ) := fun e ↦
    inner_projection_self (isSymmetric_unitPart e) (unitPart_unitPart e) f
  rw [twoFieldHamiltonian, LinearMap.add_apply, inner_add_right, inner_waveHamiltonian]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.id_apply, inner_add_right, inner_smul_right, inner_sum,
    inner_sub_right, h0, h1, h2, chargeForm, fieldForm]
  push_cast
  rfl

end LGT.GroupElement

end
