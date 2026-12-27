/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianChargedTraces
import LGTLean.Examples.Z2Square.ClassicalModel
import LGTLean.Net.TorusGroupClusters

/-!
# The gauge theory of a finite abelian group in two fields as random clusters in space and time

`G` is a finite abelian group with `q` elements, on the links of the `L × L` torus.

* `LGT.AbelianFields.fieldMatrix a b J s`: the matrix of
  `a Σ_e P_e + b Σ_p Q_p + J Σ_v R_v + s Σ_e P'_e`, `P'_e` the multiplication with `1{g_e = 1}`.
* `LGT.AbelianFields.stepMatrix`: one time step `t`, the product of the factors
  `1 + t b Q_p`, `1 + t s P'_e`, `1 + t J R_v` and `1 + t a P_e`.
* `LGT.AbelianFields.prod_cellFactor`: the product of the weights `1 - p_c + p_c 1{σ ∈ Q_c}` over
  the plaquettes and links `c` of the three-dimensional torus is, up to a constant, the weight of a
  path of configurations and gauge transformations.
* `LGT.AbelianFields.tendsto_openProb`: **the mean of `P'_e` in the state `e^{k X}`, `X` the matrix
  above and `s > 0`, is the limit of `P(ℓ open) / p_ℓ`**, `ℓ` the link `e` at the time zero, for the
  random clusters of `LGTLean/Net/TorusGroupClusters.lean`.
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement PottsTrace Z2

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The matrices -/

variable (G) in
/-- The matrix of `P'_e`, the multiplication with `1{g_e = 1}`. -/
def linkUnit (e : TorusLink L L) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  diagonal fun g ↦ if g e = 1 then 1 else 0

variable (G L) in
/-- **The matrix of `a Σ_e P_e + b Σ_p Q_p + J Σ_v R_v + s Σ_e P'_e`.** -/
def fieldMatrix (a b J s : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  chargedMatrix G L a b J + s • ∑ e, linkUnit G e

theorem isHermitian_sum_linkUnit : (∑ e, linkUnit (L := L) G e).IsHermitian :=
  isSelfAdjoint_sum _ fun _ _ ↦ isHermitian_diagonal _

theorem isHermitian_fieldMatrix (a b J s : ℝ) : (fieldMatrix G L a b J s).IsHermitian :=
  TraceSpectrum.isHermitian_perturbed (isHermitian_chargedMatrix a b J) isHermitian_sum_linkUnit s

/-- The diagonal factors of one step. -/
def stepDiagonal (b s : ℝ) (g : TorusLink L L → G) : ℝ :=
  (∏ v, (1 + b * if flux (torusPlaquettes L L) g v = 1 then 1 else 0)) *
    ∏ e, (1 + s * if g e = 1 then 1 else 0)

variable (G L) in
/-- **One step in time.** -/
def stepMatrix (a b J s : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  diagonal (stepDiagonal b s) * (chargeKernel G L J * siteKernel (TorusLink L L) G a)

theorem stepMatrix_apply (a b J s : ℝ) (g g' : TorusLink L L → G) :
    stepMatrix G L a b J s g g' = ∑ k, stepDiagonal b s g *
      (siteKernel (ZMod L × ZMod L) G J 1 k *
        siteKernel (TorusLink L L) G a (gaugeAct (Λ := rectangularTorus L L) k g) g') := by
  rw [stepMatrix, diagonal_mul, chargeKernel, Matrix.sum_mul, Matrix.sum_apply, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [gaugeMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem stepDiagonal_zero : stepDiagonal (G := G) (L := L) 0 0 = fun _ ↦ 1 := by
  funext g
  simp [stepDiagonal]

theorem stepMatrix_zero : stepMatrix G L 0 0 0 0 = 1 := by
  rw [stepMatrix, chargeKernel_zero, siteKernel_zero, Matrix.mul_one, Matrix.mul_one,
    stepDiagonal_zero, diagonal_one]

/-- **The derivative of a step** is the matrix of the Hamiltonian, up to the sign. -/
theorem hasDerivAt_stepMatrix' (a b J s : ℝ) :
    HasDerivAt (fun t ↦ stepMatrix G L (t * a) (t * b) (t * J) (t * s))
      (fieldMatrix G L a b J s) 0 := by
  have hd : HasDerivAt (fun t ↦ (diagonal (stepDiagonal (G := G) (L := L) (t * b) (t * s)) :
      Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ))
        (diagonal fun g ↦ b * (∑ v, if flux (torusPlaquettes L L) g v = 1 then 1 else 0) +
          s * ∑ e, if g e = 1 then 1 else 0) 0 := by
    refine hasDerivAt_matrix fun g g' ↦ ?_
    simp only [diagonal_apply]
    split_ifs with h
    · have key : ∀ {ι : Type _} [Fintype ι] (c : ℝ) (x : ι → ℝ),
          HasDerivAt (fun t : ℝ ↦ ∏ i, (1 + t * c * x i)) (c * ∑ i, x i) 0 := fun c x ↦ by
        classical
        have h1 := HasDerivAt.fun_finsetProd (u := univ) (x := (0 : ℝ))
          (f := fun i (t : ℝ) ↦ 1 + t * c * x i) (f' := fun i ↦ c * x i) fun i _ ↦ by
            have := (((hasDerivAt_id (0 : ℝ)).mul_const c).mul_const (x i)).const_add 1
            simpa using this
        simpa [mul_sum] using h1
      have h1 := (key b fun v ↦ if flux (torusPlaquettes L L) g v = 1 then 1 else 0).mul
        (key s fun e ↦ if g e = 1 then 1 else 0)
      exact h1.congr_deriv (by simp)
    · exact hasDerivAt_const _ _
  have h1 := hd.fun_mul ((hasDerivAt_chargeKernel (G := G) (L := L) J).fun_mul
    (hasDerivAt_siteKernel (TorusLink L L) G a))
  simp only [zero_mul, chargeKernel_zero, siteKernel_zero, stepDiagonal_zero, diagonal_one,
    Matrix.mul_one, Matrix.one_mul] at h1
  refine h1.congr_deriv ?_
  have h3 : (∑ e, linkUnit (L := L) G e) =
      diagonal fun g ↦ ∑ e, if g e = 1 then (1 : ℝ) else 0 := by
    ext g g'
    simp only [linkUnit, Matrix.sum_apply, diagonal_apply]
    split_ifs <;> simp
  rw [fieldMatrix, chargedMatrix, groupMatrix, h3]
  ext g g'
  simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

/-! ### The torus in space and time -/

variable {n : ℕ}

local notation "𝓛" => CubicCells.TorusLink (timeSides L n)

/-- The configuration of the links in space at the time `z`. -/
def spacePart' (σ : 𝓛 → Additive G) (z : Fin (n + 1)) : TorusLink L L → G :=
  fun e ↦ (σ (atTime e.1 z, if e.2 then 1 else 0)).toMul

/-- The gauge transformation after the time `z`: the inverse of the links in time. -/
def timePart' (σ : 𝓛 → Additive G) (z : Fin (n + 1)) : ZMod L × ZMod L → G :=
  fun v ↦ (σ (atTime v z, 2)).toMul⁻¹

variable (G L n) in
/-- Configurations in space and time as paths. -/
def groupPathEquiv : (𝓛 → Additive G) ≃
    (Fin (n + 1) → TorusLink L L → G) × (Fin (n + 1) → ZMod L × ZMod L → G) where
  toFun σ := (spacePart' σ, timePart' σ)
  invFun q := fun l ↦ match l with
    | (x, 0) => .ofMul (q.1 (x 2) ((x 0, x 1), false))
    | (x, 1) => .ofMul (q.1 (x 2) ((x 0, x 1), true))
    | (x, 2) => .ofMul (q.2 (x 2) (x 0, x 1))⁻¹
  left_inv σ := by
    have h : ∀ x : CubicCells.TorusVertex (timeSides L n), atTime (x 0, x 1) (x 2) = x :=
      (timeEquiv L n).apply_symm_apply
    funext ⟨x, i⟩
    fin_cases i
    · exact congrArg (fun y ↦ σ (y, 0)) (h x)
    · exact congrArg (fun y ↦ σ (y, 1)) (h x)
    · refine (congrArg Additive.ofMul (inv_inv _)).trans ?_
      exact congrArg (fun y ↦ σ (y, 2)) (h x)
  right_inv q := by
    refine Prod.ext ?_ ?_
    · funext z ⟨v, d⟩
      cases d <;> rfl
    · funext z v
      exact inv_inv _

/-- The weight of a plaquette or a link in space and time, for the couplings of one step. -/
def cellFactor (q a b J s : ℝ) (I : ℝ) :
    (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛 → ℝ
  | .inl p => if p.2 = 2 then 1 + b * I else I + a / q
  | .inr l => if l.2 = 2 then I + J / q else 1 + s * I

/-- A product over the plaquettes and links, by the time and the place. -/
theorem prod_cells_eq {R : Type*} [CommMonoid R]
    (h : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛 → R) :
    ∏ c, h c = ∏ z : Fin (n + 1), ∏ v : ZMod L × ZMod L,
      (∏ i, h (.inl (atTime v z, i))) * ∏ i, h (.inr (atTime v z, i)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
    ← Equiv.prod_comp (timeEquiv L n), ← Equiv.prod_comp (timeEquiv L n), Fintype.prod_prod_type,
    Fintype.prod_prod_type, ← prod_mul_distrib]
  exact prod_congr rfl fun z _ ↦ prod_mul_distrib.symm

open scoped Classical in
/-- **The product over the plaquettes and links of one step.** -/
theorem prod_step_cellFactor (a b J s : ℝ) (σ : 𝓛 → Additive G) (z : Fin (n + 1)) :
    (∏ v : ZMod L × ZMod L, (∏ i, cellFactor (L := L) (n := n) (Fintype.card G) a b J s
      (if σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, i)) then 1 else 0)
        (.inl (atTime v z, i))) * ∏ i, cellFactor (L := L) (n := n) (Fintype.card G) a b J s
          (if σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, i)) then 1 else 0)
            (.inr (atTime v z, i))) =
        stepDiagonal b s (spacePart' σ z) * (siteKernel (ZMod L × ZMod L) G J 1
          (timePart' σ z) * siteKernel (TorusLink L L) G a
            (gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z))
              (spacePart' σ (z + 1))) := by
  have p2 : ∀ v, σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, 2)) ↔
      flux (torusPlaquettes L L) (spacePart' σ z) v = 1 := fun v ↦ by
    change (σ (atTime v z, 0) - σ (CubicCells.torusShift (atTime v z) 1, 0)) +
      (σ (CubicCells.torusShift (atTime v z) 0, 1) - σ (atTime v z, 1)) = 0 ↔ _
    rw [torusShift_zero, torusShift_one, flux_torus]
    change (σ (atTime v z, 0)).toMul / (σ (atTime (v.1, v.2 + 1) z, 0)).toMul *
      ((σ (atTime (v.1 + 1, v.2) z, 1)).toMul / (σ (atTime v z, 1)).toMul) = 1 ↔
        (σ (atTime v z, 0)).toMul * (σ (atTime (v.1 + 1, v.2) z, 1)).toMul *
          (σ (atTime (v.1, v.2 + 1) z, 0)).toMul⁻¹ * (σ (atTime v z, 1)).toMul⁻¹ = 1
    refine Eq.congr_left ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have htime : ∀ x y h h' : G, x / y * (h' / h) = 1 ↔ h⁻¹ * x * h'⁻¹⁻¹ = y := fun x y h h' ↦ by
    rw [inv_inv, div_mul_div_comm, div_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul, mul_comm h y]
  have p0 : ∀ v, σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, 0)) ↔
      gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z) (v, true) =
        spacePart' σ (z + 1) (v, true) := fun v ↦ by
    change (σ (atTime v z, 1) - σ (CubicCells.torusShift (atTime v z) 2, 1)) +
      (σ (CubicCells.torusShift (atTime v z) 1, 2) - σ (atTime v z, 2)) = 0 ↔ _
    rw [torusShift_one, torusShift_two]
    exact htime _ _ _ _
  have p1 : ∀ v, σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, 1)) ↔
      gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z) (v, false) =
        spacePart' σ (z + 1) (v, false) := fun v ↦ by
    change (σ (atTime v z, 2) - σ (CubicCells.torusShift (atTime v z) 0, 2)) +
      (σ (CubicCells.torusShift (atTime v z) 2, 0) - σ (atTime v z, 0)) = 0 ↔ _
    rw [torusShift_zero, torusShift_two, ← neg_eq_zero, neg_add, neg_sub, neg_sub, add_comm]
    exact htime _ _ _ _
  have l2 : ∀ v, σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, 2)) ↔
      (1 : ZMod L × ZMod L → G) v = timePart' σ z v := fun v ↦ by
    rw [Pi.one_apply, eq_comm]
    exact (inv_eq_one (a := (σ (atTime v z, 2)).toMul)).symm
  have l1 : ∀ v, σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, 1)) ↔
      spacePart' σ z (v, true) = 1 := fun v ↦ Iff.rfl
  have l0 : ∀ v, σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, 0)) ↔
      spacePart' σ z (v, false) = 1 := fun v ↦ Iff.rfl
  have he : ∀ f : TorusLink L L → ℝ, ∏ e, f e = ∏ v, f (v, true) * f (v, false) :=
    fun f ↦ by rw [Fintype.prod_prod_type]; simp only [Fintype.prod_bool]
  simp only [stepDiagonal, siteKernel, of_apply]
  rw [he, he, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  simp only [Fin.prod_univ_three]
  change (((if σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, 0)) then 1 else 0) +
        a / (Fintype.card G : ℝ)) *
      ((if σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, 1)) then 1 else 0) +
        a / (Fintype.card G : ℝ)) *
      (1 + b * if σ ∈ CubicCells.torusConstraint (Additive G) (.inl (atTime v z, 2)) then 1
        else 0)) *
    ((1 + s * if σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, 0)) then 1
        else 0) *
      (1 + s * if σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, 1)) then 1
        else 0) *
      ((if σ ∈ CubicCells.torusConstraint (Additive G) (.inr (atTime v z, 2)) then 1 else 0) +
        J / (Fintype.card G : ℝ))) = _
  simp only [p0, p1, p2, l0, l1, l2]
  ring

open scoped Classical in
/-- **The product over the plaquettes and links** as a product over the steps. -/
theorem prod_cellFactor (a b J s : ℝ) (σ : 𝓛 → Additive G) :
    ∏ c, cellFactor (L := L) (n := n) (Fintype.card G) a b J s
      (if σ ∈ CubicCells.torusConstraint (Additive G) c then 1 else 0) c =
        ∏ z, stepDiagonal b s (spacePart' σ z) * (siteKernel (ZMod L × ZMod L) G J 1
          (timePart' σ z) * siteKernel (TorusLink L L) G a
            (gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z))
              (spacePart' σ (z + 1))) := by
  rw [prod_cells_eq]
  exact prod_congr rfl fun z _ ↦ prod_step_cellFactor a b J s σ z

/-! ### Traces as partition functions of random clusters -/

/-- **The probabilities of the open elements on the torus**, with `r` steps in a unit of time. -/
def torusProb (q a b J s r : ℝ) : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛 → ℝ
  | .inl p => if p.2 = 2 then b / (b + r) else q / (q + a / r)
  | .inr l => if l.2 = 2 then q / (q + J / r) else s / (s + r)

/-- The constants between the weights of the clusters and those of the steps. -/
def cellConst (q a b J s r : ℝ) : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛 → ℝ
  | .inl p => if p.2 = 2 then r / (b + r) else q / (q + a / r)
  | .inr l => if l.2 = 2 then q / (q + J / r) else r / (s + r)

theorem cellConst_pos {q a b J s r : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hs : 0 ≤ s) (hr : 0 < r) (c : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛) :
    0 < cellConst q a b J s r c := by
  rcases c with p | l <;> simp only [cellConst] <;> split_ifs <;> positivity

theorem weight_eq_cellFactor {q a b J s r : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hs : 0 ≤ s) (hr : 0 < r) (P : Prop) [Decidable P]
    (c : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛) :
    (if P then torusProb q a b J s r c else 0) + (1 - torusProb q a b J s r c) =
      cellConst q a b J s r c * cellFactor q (a / r) (b / r) (J / r) (s / r)
        (if P then 1 else 0) c := by
  have h1 : q + a / r ≠ 0 := by positivity
  have h2 : q + J / r ≠ 0 := by positivity
  have h3 : b + r ≠ 0 := by positivity
  have h4 : s + r ≠ 0 := by positivity
  rcases c with p | l <;> simp only [torusProb, cellConst, cellFactor] <;>
    split_ifs <;> field_simp <;> ring

/-- The link `e` at the time zero. -/
def timeZeroLink (n : ℕ) (e : TorusLink L L) : CubicCells.TorusLink (timeSides L n) :=
  (atTime e.1 0, if e.2 then 1 else 0)

open scoped Classical in
/-- **The traces of the powers of a step** as sums over the configurations in space and time. -/
theorem trace_stepMatrix_pow {a b J s r : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 ≤ s)
    (hr : 0 < r) (φ : (TorusLink L L → G) → ℝ) :
    (∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J s r c) *
      (diagonal φ * stepMatrix G L (a / r) (b / r) (J / r) (s / r) ^ (n + 1)).trace =
        ∑ σ : 𝓛 → Additive G, φ (spacePart' σ 0) *
          ∏ c, ((if σ ∈ CubicCells.torusConstraint (Additive G) c then
            torusProb (Fintype.card G) a b J s r c else 0) +
              (1 - torusProb (Fintype.card G) a b J s r c)) := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ σ : 𝓛 → Additive G, ∏ c, ((if σ ∈ CubicCells.torusConstraint (Additive G) c then
      torusProb (Fintype.card G) a b J s r c else 0) +
        (1 - torusProb (Fintype.card G) a b J s r c)) =
      (∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J s r c) *
        ∏ z, stepDiagonal (b / r) (s / r) (spacePart' σ z) *
          (siteKernel (ZMod L × ZMod L) G (J / r) 1 (timePart' σ z) *
            siteKernel (TorusLink L L) G (a / r)
              (gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z))
                (spacePart' σ (z + 1))) := fun σ ↦ by
    rw [← prod_cellFactor, ← prod_mul_distrib]
    exact prod_congr rfl fun c _ ↦ weight_eq_cellFactor hq ha hb hJ hs hr _ c
  simp only [h1]
  have h2 : (diagonal φ * stepMatrix G L (a / r) (b / r) (J / r) (s / r) ^ (n + 1)).trace =
      ∑ g : Fin (n + 1) → TorusLink L L → G, φ (g 0) *
        ∏ i, stepMatrix G L (a / r) (b / r) (J / r) (s / r) (g i) (g (i + 1)) :=
    trace_diagonal_mul_pow φ _
  rw [h2, ← Equiv.sum_comp (groupPathEquiv G L n).symm, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [stepMatrix_apply]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h3 := (groupPathEquiv G L n).apply_symm_apply (g, k)
  have h4 : spacePart' ((groupPathEquiv G L n).symm (g, k)) = g := congrArg Prod.fst h3
  have h5 : timePart' ((groupPathEquiv G L n).symm (g, k)) = k := congrArg Prod.snd h3
  rw [h4, h5]
  ring

theorem torusProb_mem {q a b J s r : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hs : 0 ≤ s) (hr : 0 < r) (c : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛) :
    0 ≤ torusProb q a b J s r c ∧ torusProb q a b J s r c ≤ 1 := by
  have h1 : ∀ {x y : ℝ}, 0 ≤ x → 0 < y → 0 ≤ x / (x + y) ∧ x / (x + y) ≤ 1 := fun hx hy ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  rcases c with p | l <;> simp only [torusProb] <;> split_ifs
  exacts [h1 hb.le hr, h1 hq.le (by positivity), h1 hq.le (by positivity), h1 hs hr]

open scoped Classical in
/-- **The mean of `P'_e` for finitely many steps** is a probability for the random clusters. -/
theorem trace_ratio_eq {a b J s r : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 < s)
    (hr : 0 < r) (e : TorusLink L L) :
    (linkUnit G e * stepMatrix G L (a / r) (b / r) (J / r) (s / r) ^ (n + 1)).trace /
      (stepMatrix G L (a / r) (b / r) (J / r) (s / r) ^ (n + 1)).trace =
    FactorClusters.openProb (CubicCells.torusFactor (timeSides L n) (Additive G))
      (torusProb (Fintype.card G) a b J s r) (.inr (timeZeroLink n e)) / (s / (s + r)) := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set p : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛 → ℝ :=
    torusProb (Fintype.card G) a b J s r with hp
  have h1 := trace_stepMatrix_pow (n := n) (L := L) ha hb hJ hs.le hr
    fun g : TorusLink L L → G ↦ if g e = 1 then 1 else 0
  have h2 := trace_stepMatrix_pow (n := n) (L := L) ha hb hJ hs.le hr
    fun _ : TorusLink L L → G ↦ (1 : ℝ)
  rw [diagonal_one, Matrix.one_mul] at h2
  simp only [one_mul] at h2
  have hC : (∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J s r c) ≠ 0 :=
    prod_ne_zero_iff.2 fun c _ ↦ (cellConst_pos hq ha hb hJ hs.le hr c).ne'
  have hl : p (.inr (timeZeroLink n e)) = s / (s + r) := by
    have : (if e.2 = true then (1 : Fin 3) else 0) ≠ 2 := by split_ifs <;> decide
    exact ite_eq_right this
  have hl0 : s / (s + r) ≠ 0 := by positivity
  have h3 := GroupClusters.sum_prod_eq (Q := CubicCells.torusConstraint (N := timeSides L n)
    (Additive G)) (p := p)
  have h4 := GroupClusters.mul_sum_prod_eq (Q := CubicCells.torusConstraint (N := timeSides L n)
    (Additive G)) (p := p) (.inr (timeZeroLink n e))
  have h5 : ∀ σ : 𝓛 → Additive G,
      σ ∈ CubicCells.torusConstraint (Additive G) (.inr (timeZeroLink n e)) ↔
        spacePart' σ 0 e = 1 := fun σ ↦ Iff.rfl
  simp only [h5] at h4
  rw [hl] at h4
  rw [← mul_div_mul_left _ _ hC, linkUnit, h1, h2, h3, FactorClusters.openProb,
    FactorClusters.mean]
  change _ = (∑ O, (if Sum.inr (timeZeroLink n e) ∈ O then (1 : ℝ) else 0) *
    FactorClusters.weight (GroupClusters.countFactor
      (CubicCells.torusConstraint (Additive G))) p O) / (∑ O, FactorClusters.weight
      (GroupClusters.countFactor (CubicCells.torusConstraint (Additive G))) p O) / _
  rw [← h4, mul_div_assoc, mul_div_cancel_left₀ _ hl0]

/-! ### Small time steps -/

variable (G L) in
/-- The mean of `P'_e` in the state `e^{u X}`. -/
def unitMean (a b J u s : ℝ) (e : TorusLink L L) : ℝ :=
  (linkUnit G e * NormedSpace.exp (u • fieldMatrix G L a b J s)).trace /
    (NormedSpace.exp (u • fieldMatrix G L a b J s)).trace

/-- **The mean of `P'_e` as a limit of the random clusters.** -/
theorem tendsto_openProb {a b J s : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 < s) {T : ℕ}
    (hT : 0 < T) (e : TorusLink L L) :
    Tendsto (fun m : ℕ ↦ FactorClusters.openProb
      (CubicCells.torusFactor (timeSides L (T * (m + 1) - 1)) (Additive G))
        (torusProb (Fintype.card G) a b J s ((m : ℝ) + 1))
          (.inr (timeZeroLink (T * (m + 1) - 1) e)) /
          (s / (s + ((m : ℝ) + 1)))) atTop (𝓝 (unitMean G L a b J T s e)) := by
  have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix G L (t * a) (t * b) (t * J) (t * s))
    (by simp only [zero_mul, stepMatrix_zero]) (hasDerivAt_stepMatrix' a b J s) T
  have hc1 : Continuous fun M : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ ↦
      (linkUnit G e * M).trace := (continuous_const.matrix_mul continuous_id).matrix_trace
  have hc2 : Continuous fun M : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ ↦ M.trace :=
    continuous_id.matrix_trace
  have hZ : (NormedSpace.exp ((T : ℝ) • fieldMatrix G L a b J s)).trace ≠ 0 :=
    ((isHermitian_fieldMatrix (G := G) (L := L) a b J s).smul
      (IsSelfAdjoint.all (T : ℝ))).trace_exp_pos.ne'
  refine (((hc1.tendsto _).comp h1).div ((hc2.tendsto _).comp h1) hZ).congr fun m ↦ ?_
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : T * (m + 1) - 1 + 1 = T * (m + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hT m.succ_pos)
  rw [← trace_ratio_eq ha hb hJ hs hr e, hn]
  simp only [inv_mul_eq_div]
  rfl

end LGT.AbelianFields

end
