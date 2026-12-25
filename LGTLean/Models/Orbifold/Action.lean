/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkOrbit

/-!
# The orbifold lattice action and the Wilson action

The Euclidean actions of arXiv:2506.00755v4 on a finite spacetime lattice: the orbifold action
`eq:4d_lattice-action` with the mass and linear terms `eq:deltaS_orbifold`, in which the spatial
links are complex matrices, and the Wilson action of Section 3.1, with the constants of the source.
Temporal links are unitary in both.

* `LGT.Orbifold.orbifoldAction_smul`: in the units `Z = √c Y`, `c = a^(d-2) / (2 g²)`, the mass
  terms are `m² A ∑ (‖Y Yᴴ - 1‖² + κ |det Y - 1|²)`.
* `LGT.Orbifold.restAction_unitary`: on unitary links the remaining terms are the Wilson action up
  to a constant.

The Euclidean formulation enters LGTLean only through this directory; the modules do not depend on
the Hamiltonian layers.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Orbifold

/-- A finite periodic spacetime lattice: a set `Λ` of sites with a shift `n ↦ n + ĵ` for every
spatial direction `j : D` and a shift `n ↦ n + t̂` in the time direction. -/
structure SpacetimeLattice (Λ D : Type*) where
  /-- The shift by one site in a spatial direction. -/
  space : D → Equiv.Perm Λ
  /-- The shift by one site in the time direction. -/
  time : Equiv.Perm Λ

/-- The periodic lattice with `ℓ` sites in each of `d` spatial directions and `T` sites in the time
direction. -/
def torusLattice (d ℓ T : ℕ) : SpacetimeLattice ((Fin d → ZMod ℓ) × ZMod T) (Fin d) where
  space j := Equiv.addRight (Pi.single j 1, 0)
  time := Equiv.addRight (0, 1)

/-- The spatial and temporal lattice spacings `a`, `a_t`, the coupling `g_d` and the coefficient `γ`
of the linear term. -/
structure Couplings where
  /-- The spatial lattice spacing. -/
  a : ℝ
  /-- The temporal lattice spacing. -/
  aₜ : ℝ
  /-- The coupling constant `g_d`. -/
  g : ℝ
  /-- The coefficient of the linear term. -/
  γ : ℝ
  a_pos : 0 < a
  aₜ_pos : 0 < aₜ
  g_pos : 0 < g

variable {n Λ D : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [Fintype D] [LinearOrder D]
  (Γ : SpacetimeLattice Λ D) (P : Couplings)

/-- The squared scale `c = a^(d-2) / (2 g²)` of a link, `eq:Z-W-U`. -/
def Couplings.scale (D : Type*) [Fintype D] (P : Couplings) : ℝ :=
  P.a ^ ((Fintype.card D : ℤ) - 2) / (2 * P.g ^ 2)

omit [LinearOrder D] in
theorem Couplings.scale_pos : 0 < P.scale D :=
  div_pos (zpow_pos P.a_pos _) (by have := P.g_pos; positivity)

/-- The orbifold action `eq:4d_lattice-action` without `ΔS`. -/
def kineticAction (Z : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) : ℝ :=
  ∑ x, (1 / P.aₜ * ∑ j, ‖U x * Z (Γ.time x, j) - Z (x, j) * U (Γ.space j x)‖ ^ 2 +
    P.g ^ 2 * P.aₜ / (2 * P.a ^ Fintype.card D) *
      ‖∑ j, (Z (x, j) * (Z (x, j))ᴴ -
        (Z ((Γ.space j).symm x, j))ᴴ * Z ((Γ.space j).symm x, j))‖ ^ 2 +
    2 * P.g ^ 2 * P.aₜ / P.a ^ Fintype.card D *
      ∑ j, ∑ k with j < k, ‖Z (x, j) * Z (Γ.space j x, k) - Z (x, k) * Z (Γ.space k x, j)‖ ^ 2)

/-- The linear term of `eq:deltaS_orbifold`. -/
def linearAction (Z : Λ × D → Matrix n n ℂ) : ℝ :=
  -(P.aₜ * P.γ * ∑ l, (trace (Z l * (Z l)ᴴ)).re)

/-- The mass terms of `eq:deltaS_orbifold`, with `m2 = m²` and `mU2 = m²_U(1)`. -/
def massAction (m2 mU2 : ℝ) (Z : Λ × D → Matrix n n ℂ) : ℝ :=
  m2 * P.g ^ 2 * P.aₜ * P.a ^ (2 - (Fintype.card D : ℤ)) / 2 *
      ∑ l, ‖Z l * (Z l)ᴴ - (P.scale D : ℂ) • (1 : Matrix n n ℂ)‖ ^ 2 +
    mU2 * P.aₜ * P.a ^ ((Fintype.card D : ℤ) - 2) / (2 * P.g ^ 2) *
      ∑ l, ‖((P.scale D ^ (-(Fintype.card n : ℝ) / 2) : ℝ) : ℂ) * (Z l).det - 1‖ ^ 2

/-- The orbifold lattice action, `eq:4d_lattice-action` with `eq:deltaS_orbifold`. -/
def orbifoldAction (m2 mU2 : ℝ) (Z : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) : ℝ :=
  kineticAction Γ P Z U + (massAction P m2 mU2 Z + linearAction P Z)

/-- The Wilson action of arXiv:2506.00755v4, Section 3.1. -/
def wilsonAction (V : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) : ℝ :=
  ∑ x, (-(1 / P.aₜ * P.scale D) * ∑ j,
      (trace (U x * V (Γ.time x, j) * (U (Γ.space j x))ᴴ * (V (x, j))ᴴ +
        (U x)ᴴ * V (x, j) * U (Γ.space j x) * (V (Γ.time x, j))ᴴ)).re -
    P.aₜ * P.a ^ ((Fintype.card D : ℤ) - 4) / (2 * P.g ^ 2) * ∑ j, ∑ k with j < k,
      (trace (V (x, j) * V (Γ.space j x, k) * (V (Γ.space k x, j))ᴴ * (V (x, k))ᴴ +
        V (x, k) * V (Γ.space k x, j) * (V (Γ.space j x, k))ᴴ * (V (x, j))ᴴ)).re)

/-! ### The mass terms in units of the scale -/

/-- The coefficient `A = a_t a^(d-2) / (8 g²)` of `m²` in units of the scale. -/
def Couplings.massCoeff (D : Type*) [Fintype D] (P : Couplings) : ℝ := P.aₜ * P.scale D / 4

omit [LinearOrder D] in
theorem Couplings.massCoeff_pos : 0 < P.massCoeff D :=
  div_pos (mul_pos P.aₜ_pos P.scale_pos) (by norm_num)

omit [LinearOrder D] in
/-- With `Z = √c Y` and `m²_U(1) = (κ / 4) m²` the mass terms are a multiple of the sum of the
potentials of the links. -/
theorem massAction_smul (κ m2 : ℝ) (Y : Λ × D → Matrix n n ℂ) :
    massAction P m2 (κ / 4 * m2) (√(P.scale D) • Y) =
      m2 * P.massCoeff D * Laplace.sumPotential (Λ × D) (linkPotential κ) Y := by
  have hc : 0 < P.scale D := P.scale_pos
  set c := P.scale D with hcdef
  have ha := P.a_pos
  have hg := P.g_pos
  have hsq : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have hsm : ∀ l, (√c • Y) l = ((√c : ℝ) : ℂ) • Y l := fun l ↦ rfl
  have h1 : ∀ l, ‖(√c • Y) l * ((√c • Y) l)ᴴ - (c : ℂ) • (1 : Matrix n n ℂ)‖ ^ 2 =
      c ^ 2 * ‖defect (Y l)‖ ^ 2 := by
    intro l
    have : (√c • Y) l * ((√c • Y) l)ᴴ - (c : ℂ) • (1 : Matrix n n ℂ) =
        (c : ℂ) • defect (Y l) := by
      rw [hsm, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_ofReal, hsq, defect, smul_sub]
    rw [this, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ∀ l, ((c ^ (-(Fintype.card n : ℝ) / 2) : ℝ) : ℂ) * ((√c • Y) l).det = (Y l).det := by
    intro l
    rw [hsm, det_smul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have : c ^ (-(Fintype.card n : ℝ) / 2) * √c ^ Fintype.card n = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
      ring_nf
      exact Real.rpow_zero c
    rw [this, Complex.ofReal_one, one_mul]
  have h3 : P.a ^ (2 - (Fintype.card D : ℤ)) = (2 * P.g ^ 2 * c)⁻¹ := by
    have : P.a ^ ((Fintype.card D : ℤ) - 2) = 2 * P.g ^ 2 * c := by
      rw [hcdef, Couplings.scale]; field_simp
    rw [← this, ← _root_.zpow_neg]; ring_nf
  have h4 : P.a ^ ((Fintype.card D : ℤ) - 2) = 2 * P.g ^ 2 * c := by
    rw [hcdef, Couplings.scale]; field_simp
  rw [massAction, ← hcdef]
  simp only [h1, h2]
  rw [h3, h4, Laplace.sumPotential, Couplings.massCoeff, ← hcdef]
  simp only [linkPotential, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-! ### The remaining terms on unitary links -/

/-- The terms of the orbifold action without the masses. -/
def restAction (Z : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) : ℝ :=
  kineticAction Γ P Z U + linearAction P Z

theorem orbifoldAction_smul (κ m2 : ℝ) (Y : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) :
    orbifoldAction Γ P m2 (κ / 4 * m2) (√(P.scale D) • Y) U =
      restAction Γ P (√(P.scale D) • Y) U +
        m2 * P.massCoeff D * Laplace.sumPotential (Λ × D) (linkPotential κ) Y := by
  rw [orbifoldAction, massAction_smul, restAction]; ring

/-- The distance of two unitary matrices is a trace. -/
theorem norm_sub_sq_unitary {A B : Matrix n n ℂ} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    ‖A - B‖ ^ 2 = 2 * Fintype.card n - (trace (A * Bᴴ + B * Aᴴ)).re := by
  rw [← inn_self, inn, trace_mul_comm, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hA, hB]
  simp only [trace_sub, trace_add, trace_one, Complex.sub_re, Complex.add_re, Complex.natCast_re]
  ring

/-- The constant by which the two actions differ on unitary links. -/
def actionConstant (n Λ D : Type*) [Fintype n] [Fintype Λ] [Fintype D] [LinearOrder D]
    (P : Couplings) : ℝ :=
  ∑ _x : Λ, (1 / P.aₜ * P.scale D * ∑ _j : D, 2 * (Fintype.card n : ℝ) +
    P.aₜ * P.a ^ ((Fintype.card D : ℤ) - 4) / (2 * P.g ^ 2) *
      ∑ j : D, ∑ _k with j < _k, 2 * (Fintype.card n : ℝ)) -
  P.aₜ * P.γ * ∑ _l : Λ × D, P.scale D * Fintype.card n

omit [Fintype D] [LinearOrder D] in
theorem mul_unitary {A B : Matrix n n ℂ} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    A * B * (A * B)ᴴ = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

/-- **The remaining terms on unitary links are the Wilson action** up to a constant:
arXiv:2506.00755v4, Section 3.3. The determinants of the links play no role. -/
theorem restAction_unitary {V : Λ × D → Matrix n n ℂ} {U : Λ → Matrix n n ℂ}
    (hV : ∀ l, V l * (V l)ᴴ = 1) (hU : ∀ x, U x * (U x)ᴴ = 1) :
    restAction Γ P (√(P.scale D) • V) U = wilsonAction Γ P V U + actionConstant n Λ D P := by
  have hc : 0 < P.scale D := P.scale_pos
  have ha := P.a_pos
  have hg := P.g_pos
  have hV' : ∀ l, (V l)ᴴ * V l = 1 := fun l ↦ mul_eq_one_comm.1 (hV l)
  have hc2 : 2 * P.g ^ 2 * P.aₜ / P.a ^ Fintype.card D * P.scale D ^ 2 =
      P.aₜ * P.a ^ ((Fintype.card D : ℤ) - 4) / (2 * P.g ^ 2) := by
    rw [Couplings.scale, zpow_sub₀ ha.ne', zpow_sub₀ ha.ne', zpow_natCast]
    norm_cast
    field_simp
  set c := P.scale D with hcdef
  have hs2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hsm : ∀ l, (√c • V) l = √c • V l := fun l ↦ rfl
  have hct : ∀ l, (√c • V l)ᴴ = √c • (V l)ᴴ := fun l ↦ by
    rw [conjTranspose_smul, star_trivial]
  have hn : ∀ (r : ℝ) (A : Matrix n n ℂ), ‖r • A‖ ^ 2 = r ^ 2 * ‖A‖ ^ 2 := fun r A ↦ by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have t1 : ∀ x j, ‖U x * (√c • V) (Γ.time x, j) - (√c • V) (x, j) * U (Γ.space j x)‖ ^ 2 =
      c * (2 * Fintype.card n -
        (trace (U x * V (Γ.time x, j) * (U (Γ.space j x))ᴴ * (V (x, j))ᴴ +
          (U x)ᴴ * V (x, j) * U (Γ.space j x) * (V (Γ.time x, j))ᴴ)).re) := by
    intro x j
    rw [hsm, hsm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hn, hs2,
      norm_sub_sq_unitary (mul_unitary (hU _) (hV _)) (mul_unitary (hV _) (hU _))]
    congr 3
    rw [trace_add, trace_add]
    congr 1
    · rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    · rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have t2 : ∀ x, ∑ j, ((√c • V) (x, j) * ((√c • V) (x, j))ᴴ -
      ((√c • V) ((Γ.space j).symm x, j))ᴴ * (√c • V) ((Γ.space j).symm x, j)) = 0 := by
    intro x
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hsm, hsm, hct, hct, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hV, hV', sub_self]
  have t3 : ∀ x j k, ‖(√c • V) (x, j) * (√c • V) (Γ.space j x, k) -
      (√c • V) (x, k) * (√c • V) (Γ.space k x, j)‖ ^ 2 =
      c ^ 2 * (2 * Fintype.card n -
        (trace (V (x, j) * V (Γ.space j x, k) * (V (Γ.space k x, j))ᴴ * (V (x, k))ᴴ +
          V (x, k) * V (Γ.space k x, j) * (V (Γ.space j x, k))ᴴ * (V (x, j))ᴴ)).re) := by
    intro x j k
    rw [hsm, hsm, hsm, hsm]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← smul_sub, ← smul_sub, hn, hn, hs2,
      norm_sub_sq_unitary (mul_unitary (hV _) (hV _)) (mul_unitary (hV _) (hV _)),
      conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    ring
  have t4 : ∀ l, (trace ((√c • V) l * ((√c • V) l)ᴴ)).re = c * Fintype.card n := by
    intro l
    rw [hsm, hct, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV, trace_smul, trace_one,
      Real.mul_self_sqrt hc.le, Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re]
  rw [restAction, kineticAction, linearAction, wilsonAction, actionConstant, ← hcdef]
  simp only [t1, t2, t3, t4, norm_zero]
  rw [← add_sub_assoc, ← Finset.sum_add_distrib, sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← hc2]
  ring

/-! ### Bounds and smoothness -/

theorem kineticAction_nonneg (Z : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) :
    0 ≤ kineticAction Γ P Z U := by
  have ha := P.a_pos
  have hg := P.g_pos
  have hat := P.aₜ_pos
  unfold kineticAction
  positivity

theorem re_trace_mul_conjTranspose (A : Matrix n n ℂ) : (trace (A * Aᴴ)).re = ‖A‖ ^ 2 := by
  have h := frobenius_norm_sq_eq_trace A
  rw [← h]
  norm_cast

/-- The action without the masses is bounded below by a multiple of `∑ ‖Z_l‖²`. -/
theorem neg_restAction_le (Z : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) :
    -restAction Γ P Z U ≤ P.aₜ * |P.γ| * ∑ l, ‖Z l‖ ^ 2 := by
  have h1 := kineticAction_nonneg Γ P Z U
  have h0 : ∑ l, (trace (Z l * (Z l)ᴴ)).re = ∑ l, ‖Z l‖ ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ re_trace_mul_conjTranspose (Z l)
  have h2 : 0 ≤ ∑ l, ‖Z l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : P.aₜ * P.γ * ∑ l, ‖Z l‖ ^ 2 ≤ P.aₜ * |P.γ| * ∑ l, ‖Z l‖ ^ 2 := by
    have := P.aₜ_pos
    gcongr
    exact le_abs_self _
  rw [restAction, linearAction, h0]
  linarith

theorem contDiff_restAction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {z : F → Λ × D → Matrix n n ℂ} {u : F → Λ → Matrix n n ℂ}
    (hz : ContDiff ℝ m z) (hu : ContDiff ℝ m u) :
    ContDiff ℝ m fun x ↦ restAction Γ P (z x) (u x) := by
  have hz' : ∀ l, ContDiff ℝ m fun x ↦ z x l := fun l ↦ contDiff_pi.1 hz l
  have hu' : ∀ l, ContDiff ℝ m fun x ↦ u x l := fun l ↦ contDiff_pi.1 hu l
  unfold restAction kineticAction linearAction
  refine (ContDiff.sum fun x _ ↦ ((contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)).add
    (contDiff_const.mul ?_)).add (contDiff_const.mul (ContDiff.sum fun j _ ↦
      ContDiff.sum fun k _ ↦ ?_))).add
    (contDiff_const.mul (ContDiff.sum fun l _ ↦ ?_)).neg
  · exact contDiff_norm_sq_matrix (((hu' _).mul (hz' _)).sub ((hz' _).mul (hu' _)))
  · exact contDiff_norm_sq_matrix (ContDiff.sum fun j _ ↦
      ((hz' _).mul (contDiff_conjTranspose (hz' _))).sub
        ((contDiff_conjTranspose (hz' _)).mul (hz' _)))
  · exact contDiff_norm_sq_matrix (((hz' _).mul (hz' _)).sub ((hz' _).mul (hz' _)))
  · exact contDiff_reTrace ((hz' _).mul (contDiff_conjTranspose (hz' _)))

end LGT.Orbifold
