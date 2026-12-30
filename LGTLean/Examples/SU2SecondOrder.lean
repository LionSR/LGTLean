/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SpecialUnitarySecondOrder
import LGTLean.Gauge.Baryon

/-!
# The second order of the hopping term for `SU(2)`: baryons hop

For `SU(N)`, `N ≥ 3`, the second order of the hopping term on the states of a link without flux is
diagonal in the numbers of fermions (`LGT.GaugeSystem.corner_hopTerm_mul_hopTerm`). For `N = 2` this
fails, since `∫ U_{ab} U_{cd} = ε_{ac} ε_{bd} / 2` is not zero: two fermions can hop together. With
the operators `B†_x = ψ†_{x 0} ψ†_{x 1}` and `B_x = ψ_{x 0} ψ_{x 1}` of a pair of the two colours, a
baryon (`LGT.GaugeSystem.baryonCreation`, `LGT.GaugeSystem.baryonAnnihilation`),

`P T_e² P = P ((|t|²/2) (n_x (2 - n_y) + n_y (2 - n_x)) - 2 t² B†_x B_y - 2 t̄² B†_y B_x)`

(`LGT.GaugeSystem.corner_hopTerm_mul_hopTerm_two`). The projection onto the constant functions of a
link of `SU(2)` has the moments that are used (`LGT.isFluxFreeTwo_constProj`).

On the states with an even number `0` or `2` of fermions at each end the operators `B†_x`, `-B_x`,
`(n_x - 1)/2` are the operators of a spin `1/2`, and for real `t` the right-hand side is
`t² (1 - 4 S^z_x S^z_y + 4 S^x_x S^x_y + 4 S^y_x S^y_y)`. This is the exchange term of a Heisenberg
antiferromagnet after a rotation of the spins of one sublattice, with the sign `-1/E₁` of the
second order. This last remark is not formalized.

The statements are the library's own.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

section Link

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {A : Type*} [Ring A]
  [Algebra ℂ A]

/-- The coefficient `ε_{ac} ε_{bd} / 2`. -/
def epsilonHalf (a b c d : Fin 2) : ℂ :=
  if a ≠ c ∧ b ≠ d then (if a = b then 2⁻¹ else -2⁻¹) else 0

/-- **The projection onto the state without flux for two colours**: the first two moments of the
link variable of `SU(2)`. -/
structure GaugeLink.IsFluxFreeTwo (L : GaugeLink D A) (p : A) : Prop where
  mul_self : p * p = p
  U_U : ∀ a b c d, p * (L.U a b * L.U c d) * p = epsilonHalf a b c d • p
  Urev_Urev : ∀ a b c d, p * (L.Urev a b * L.Urev c d) * p = epsilonHalf a b c d • p
  U_Urev : ∀ a b c d, p * (L.U a b * L.Urev c d) * p =
    if a = d ∧ b = c then (2 : ℂ)⁻¹ • p else 0
  Urev_U : ∀ a b c d, p * (L.Urev a b * L.U c d) * p =
    if a = d ∧ b = c then (2 : ℂ)⁻¹ • p else 0

end Link

namespace GaugeSystem

variable {G : Type*} [Group G] {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  {AL : E → Type*} {AM : V → Type*} {M : Type*} [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) {τ : ∀ v, AM v} [LinearOrder V] [Fintype V]
  {e : E} {p : AL e}

/-- The product of the operators of two colours. -/
theorem colourProduct_fin_two {A : Type*} [Ring A] (f : Fin 2 → A) :
    colourProduct f = f 0 * f 1 := by
  have h : ∀ i, (Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl i = Fin.cast (by simp) i :=
    fun i ↦ (congrFun (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin 2))) rfl
      (f := Fin.cast (by simp)) (fun _ ↦ Finset.mem_univ _) (Fin.cast_strictMono _)) i).symm
  simp only [colourProduct, h]
  simp
  rfl

variable (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hJ hc

/-- Two hops in the same direction between the states without flux move a baryon. -/
theorem corner_hop_mul_hop_two {x y : V} (hxy : x ≠ y) {w : Matrix (Fin 2) (Fin 2) (AL e)}
    (h : ∀ a b c d, p * (w a b * w c d) * p = epsilonHalf a b c d • p) :
    S.linkEmb e p * (S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y *
        S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y) * S.linkEmb e p =
      (-2 : ℂ) • (S.linkEmb e p * (S.baryonCreation τ x * S.baryonAnnihilation τ y)) := by
  rw [corner_dressedHop_mul]
  simp only [h, map_smul, smul_mul_assoc, Fin.sum_univ_two, epsilonHalf]
  have h1 : ∀ a b, S.jwAnnihilation τ y b * S.jwCreation τ x a =
      -(S.jwCreation τ x a * S.jwAnnihilation τ y b) := fun a b ↦ by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [S.jwAnnihilation_jwCreation hJ hc, ite_eq_right fun h ↦ hxy h.1.symm]
  have h2 : S.jwCreation τ x 1 * S.jwCreation τ x 0 =
      -(S.jwCreation τ x 0 * S.jwCreation τ x 1) :=
    eq_neg_of_add_eq_zero_left (S.jwCreation_anticomm hJ hc x x 1 0)
  have h3 : S.jwAnnihilation τ y 0 * S.jwAnnihilation τ y 1 =
      -(S.jwAnnihilation τ y 1 * S.jwAnnihilation τ y 0) :=
    eq_neg_of_add_eq_zero_left (S.jwAnnihilation_anticomm hJ hc y y 0 1)
  have h4 : ∀ a b c d, S.jwCreation τ x a * S.jwAnnihilation τ y b *
      (S.jwCreation τ x c * S.jwAnnihilation τ y d) =
        -((S.jwCreation τ x a * S.jwCreation τ x c) *
          (S.jwAnnihilation τ y b * S.jwAnnihilation τ y d)) := fun a b c d ↦ by
    rw [mul_assoc, ← mul_assoc (S.jwAnnihilation τ y b), h1]
    noncomm_ring
  have h5 : S.jwAnnihilation τ y 1 * S.jwAnnihilation τ y 0 =
      -(S.jwAnnihilation τ y 0 * S.jwAnnihilation τ y 1) := by rw [h3, neg_neg]
  simp only [h4, h2, h5, baryonCreation, baryonAnnihilation, colourProduct_fin_two]
  simp
  module

/-- **The second order of the hopping term for two colours**: next to the diagonal term of
`LGT.GaugeSystem.corner_hopTerm_mul_hopTerm` a baryon hops along the link. -/
theorem corner_hopTerm_mul_hopTerm_two (hp : (S.link e).IsFluxFreeTwo p)
    (he : Λ.src e ≠ Λ.dst e) (t : E → ℂ) :
    S.linkEmb e p * (S.hopTerm τ t e * S.hopTerm τ t e) * S.linkEmb e p =
      S.linkEmb e p * (((‖t e‖ ^ 2 / 2 : ℝ) : ℂ) •
        (S.matterEmb (Λ.src e) (S.matter (Λ.src e)).number *
            ((2 : ℂ) • 1 - S.matterEmb (Λ.dst e) (S.matter (Λ.dst e)).number) +
          S.matterEmb (Λ.dst e) (S.matter (Λ.dst e)).number *
            ((2 : ℂ) • 1 - S.matterEmb (Λ.src e) (S.matter (Λ.src e)).number)) +
        (-2 * t e ^ 2) • (S.baryonCreation τ (Λ.src e) * S.baryonAnnihilation τ (Λ.dst e)) +
        (-2 * star (t e) ^ 2) •
          (S.baryonCreation τ (Λ.dst e) * S.baryonAnnihilation τ (Λ.src e))) := by
  have h1 := S.corner_hop_mul_reverse hJ hc he (p := p) (w := (S.link e).U) (w' := (S.link e).Urev)
    (by simpa using hp.U_Urev)
  have h2 := S.corner_hop_mul_reverse hJ hc he.symm (p := p) (w := (S.link e).Urev)
    (w' := (S.link e).U) (by simpa using hp.Urev_U)
  have h3 := S.corner_hop_mul_hop_two hJ hc he hp.U_U
  have h4 := S.corner_hop_mul_hop_two hJ hc he.symm hp.Urev_Urev
  have h5 : ((‖t e‖ ^ 2 / 2 : ℝ) : ℂ) = t e * star (t e) * (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rw [div_eq_mul_inv]
  rw [hopTerm_eq_dressedHop, h5]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h1 h2
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  module

end GaugeSystem

/-! ### The moments of the link variable of `SU(2)` -/

open RepFunctions

variable (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

local notation "𝐃" => specialUnitaryHom (Fin 2)

local notation "𝐄" => RepFunctions.integral μ (continuous_specialUnitaryHom (n := Fin 2))

/-- The matrix `U†` of `SU(2)` in terms of `U`: `(U†)_{ab} = ± U_{b' a'}` with the other colours
`a'`, `b'`. -/
theorem coeffInv_two (a b : Fin 2) : coeffInv 𝐃 a b =
    (if a = b then 1 else -1 : ℂ) • coeff 𝐃 (1 - b) (1 - a) := by
  refine RepFunctions.ext fun g ↦ ?_
  change (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val a b = (if a = b then 1 else -1 : ℂ) *
    g.val (1 - b) (1 - a)
  have h1 : (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val = g.val.adjugate := by
    have h2 : g.val * g.val.adjugate = 1 := by
      rw [mul_adjugate, (mem_specialUnitaryGroup_iff.1 g.property).2, one_smul]
    have h3 : (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val * g.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel g)
    calc _ = (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val * (g.val * g.val.adjugate) := by
          rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  rw [h1, adjugate_fin_two]
  fin_cases a <;> fin_cases b <;> simp

/-- **The projection onto the state without flux for `SU(2)`.** -/
theorem isFluxFreeTwo_constProj :
    (gaugeLink 𝐃).IsFluxFreeTwo (constProj μ (continuous_specialUnitaryHom (n := Fin 2))) := by
  have hU : ∀ a b, linkU 𝐃 a b = Algebra.lmul ℂ (Space 𝐃) (coeff 𝐃 a b) := fun _ _ ↦ rfl
  have hV : ∀ a b, linkUrev 𝐃 a b = Algebra.lmul ℂ (Space 𝐃) (coeffInv 𝐃 a b) := fun _ _ ↦ rfl
  have h0 : ∀ a b c d : Fin 2, 𝐄 (coeff 𝐃 a b * coeffInv 𝐃 c d) =
      if a = d ∧ b = c then (2 : ℂ)⁻¹ else 0 := fun a b c d ↦ by
    simpa using integral_coeff_mul_coeffInv μ le_rfl a b c d
  have h1 : ∀ a b, coeff 𝐃 a b = (if a = b then 1 else -1 : ℂ) • coeffInv 𝐃 (1 - b) (1 - a) :=
    fun a b ↦ by
      rw [coeffInv_two, smul_smul]
      fin_cases a <;> fin_cases b <;> simp
  refine ⟨constProj_mul_self μ _, fun a b c d ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_,
    fun a b c d ↦ ?_⟩ <;>
    simp only [gaugeLink_U, gaugeLink_Urev, hU, hV, ← map_mul] <;>
    rw [constProj_mul_lmul_mul_constProj]
  · rw [h1 c d, mul_smul_comm, map_smul, h0]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [epsilonHalf]
  · rw [coeffInv_two a b, smul_mul_assoc, map_smul, h0]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [epsilonHalf]
  · rw [h0, ite_smul, zero_smul]
  · rw [mul_comm, h0, ite_smul, zero_smul]
    simp only [and_comm, eq_comm]

end LGT

end
