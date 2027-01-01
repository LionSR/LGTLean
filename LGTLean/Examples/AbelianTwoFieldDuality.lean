/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianLocalOrder
import LGTLean.Examples.AbelianPlane.Gap
import LGTLean.Examples.Z2Square.TwoFieldDuality
import LGTLean.Net.ClusterCardinality

/-!
# The exchange of the two fields, for every finite abelian gauge group

`H(a, b, J, h) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all
functions of the configurations of the links of the `L × L` torus, for a finite abelian group `G`
with `q > 1` elements (`LGT.AbelianFields.twoFieldOperator`), and `Ĝ` the group of its characters.

* `LGT.AbelianFields.fourier`: the Fourier transform on every link, with the map from the links to
  the links of the dual lattice that cross them and the inverse for the links in the second
  direction. It is unitary (`LGT.AbelianFields.dot_fourier`).
* `LGT.AbelianFields.fourier_twoFieldOperator`: **the duality** `F H_G(a, b, J, h) =
  H_Ĝ(h, J, b, a) F`, for every `L` and all real couplings. The mean over a link becomes the
  condition of a trivial character, and the gauge transformations at a vertex the condition of a
  trivial flux through a dual plaquette.
* `LGT.AbelianFields.exists_orderedLevels_dual`, `LGT.AbelianFields.exists_twoFieldOrder_axes`:
  **so the topological order near the axis `h = 0` gives that near the axis `a = 0`**: with the
  critical ratio `λ` of the group, for all `b, J > 0` and `0 < h' < λ J` there is `a₀ > 0` such
  that for all `0 < h ≤ h'` and `0 ≤ a ≤ a₀` there are `q²` levels, a gap, and local operators act
  as multiples of the identity.

The bounds `a' < λ b` and `h' < λ J` have the same number `λ`, since the random clusters of the dual
Potts models depend on the number of elements of the group only
(`LGT.SpaceTime.HasDecay.congr_card`). That there is no order above `λ` is proved at `h = 0` on the
gauge-invariant states only, and not on the axis `a = 0`.

For `ℤ₂` the duality is `LGT.Z2.twoFieldHamiltonian_dualEquiv`, with references there. Near `a = 0`
the charges move and the fluxes do not.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement
open Z2 (crossingLink shiftedVertex)

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The pairing -/

/-- The orientation: the inverse for the links in the second direction. -/
def orient {A : Type*} [Group A] (e : TorusLink L L) (x : A) : A := if e.2 then x⁻¹ else x

theorem orient_mul {A : Type*} [CommGroup A] (e : TorusLink L L) (x y : A) :
    orient e (x * y) = orient e x * orient e y := by
  unfold orient
  split_ifs
  exacts [mul_inv x y, rfl]

theorem orient_eq_one {A : Type*} [Group A] {e : TorusLink L L} {x : A} :
    orient e x = 1 ↔ x = 1 := by
  unfold orient
  split_ifs
  exacts [inv_eq_one, Iff.rfl]

theorem orient_orient {A : Type*} [Group A] (e : TorusLink L L) (x : A) :
    orient e (orient e x) = x := by
  unfold orient
  split_ifs
  exacts [inv_inv x, rfl]

theorem chr_inv (χ : Dual G) (x : G) : chr χ⁻¹ x = chr χ x⁻¹ := by
  have h1 : chr χ⁻¹ x * chr χ x = 1 := by rw [← mul_chr, inv_mul_cancel, one_chr]
  have h2 : chr χ x⁻¹ * chr χ x = 1 := by rw [← chr_mul, inv_mul_cancel, chr_one]
  exact mul_right_cancel₀ (chr_ne_zero χ x) (h1.trans h2.symm)

theorem chr_orient (e : TorusLink L L) (χ : Dual G) (x : G) :
    chr (orient e χ) x = chr χ (orient e x) := by
  unfold orient
  split_ifs
  exacts [chr_inv χ x, rfl]

/-- **The pairing** of the configurations of the characters on the dual lattice with those of the
group. -/
def pairing (χ : TorusLink L L → Dual G) (g : TorusLink L L → G) : ℂ :=
  ∏ e, chr (χ (crossingLink L e)) (orient e (g e))

theorem pairing_mul (χ : TorusLink L L → Dual G) (g g' : TorusLink L L → G) :
    pairing χ (g * g') = pairing χ g * pairing χ g' := by
  simp only [pairing, Pi.mul_apply, orient_mul, chr_mul, prod_mul_distrib]

theorem mul_pairing (χ χ' : TorusLink L L → Dual G) (g : TorusLink L L → G) :
    pairing (χ * χ') g = pairing χ g * pairing χ' g := by
  simp only [pairing, Pi.mul_apply, mul_chr, prod_mul_distrib]

theorem norm_pairing (χ : TorusLink L L → Dual G) (g : TorusLink L L → G) : ‖pairing χ g‖ = 1 := by
  rw [pairing, norm_prod]
  exact prod_eq_one fun e _ ↦ norm_chr _ _

theorem pairing_single (χ : TorusLink L L → Dual G) (e : TorusLink L L) (x : G) :
    pairing χ (Pi.mulSingle e x) = chr (χ (crossingLink L e)) (orient e x) := by
  rw [pairing, prod_eq_single e (fun e' _ he ↦ by
    rw [Pi.mulSingle_eq_of_ne he, orient_eq_one.2 rfl, chr_one]) fun h ↦ (h (mem_univ e)).elim,
    Pi.mulSingle_eq_same]

theorem single_pairing (e : TorusLink L L) (ρ : Dual G) (g : TorusLink L L → G) :
    pairing (Pi.mulSingle (crossingLink L e) ρ) g = chr ρ (orient e (g e)) := by
  rw [pairing, prod_eq_single e (fun e' _ he ↦ by
    rw [Pi.mulSingle_eq_of_ne ((crossingLink L).injective.ne he), one_chr])
      fun h ↦ (h (mem_univ e)).elim, Pi.mulSingle_eq_same]

/-- A gauge transformation at one vertex, link by link. -/
theorem gaugeAct_single {A : Type*} [CommGroup A] (v : ZMod L × ZMod L) (k : A) :
    gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1 =
      Pi.mulSingle (v, false) k * Pi.mulSingle (v, true) k *
        (Pi.mulSingle ((v.1 - 1, v.2), false) k⁻¹ * Pi.mulSingle ((v.1, v.2 - 1), true) k⁻¹) := by
  funext ⟨w, i⟩
  have h1 : (w.1 + 1, w.2) = v ↔ w = (v.1 - 1, v.2) := by
    rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
  have h2 : (w.1, w.2 + 1) = v ↔ w = (v.1, v.2 - 1) := by
    rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
  have h3 : ∀ (P : Prop) [Decidable P], (if P then k else 1)⁻¹ = if P then k⁻¹ else 1 :=
    fun P _ ↦ by split_ifs <;> simp
  cases i
  · change (Pi.mulSingle v k : ZMod L × ZMod L → A) w * 1 *
      ((Pi.mulSingle v k : ZMod L × ZMod L → A) (w.1 + 1, w.2))⁻¹ = _
    simp [Pi.mulSingle_apply, h1, h3]
  · change (Pi.mulSingle v k : ZMod L × ZMod L → A) w * 1 *
      ((Pi.mulSingle v k : ZMod L × ZMod L → A) (w.1, w.2 + 1))⁻¹ = _
    simp [Pi.mulSingle_apply, h2, h3]

theorem flux_eq {A : Type*} [CommGroup A] (g : TorusLink L L → A) (v : ZMod L × ZMod L) :
    flux (torusPlaquettes L L) g v = g (v, false) * g ((v.1 + 1, v.2), true) *
      (g ((v.1, v.2 + 1), false))⁻¹ * (g (v, true))⁻¹ :=
  holonomy_squarePlaquette g v

/-- **A gauge transformation of the group is a flux of the characters.** -/
theorem pairing_gaugeAct (χ : TorusLink L L → Dual G) (v : ZMod L × ZMod L) (k : G) :
    pairing χ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1) =
      chr (flux (torusPlaquettes L L) χ (shiftedVertex L v)) k := by
  obtain ⟨x, y⟩ := v
  rw [gaugeAct_single, flux_eq]
  simp only [pairing_mul, pairing_single, mul_chr, chr_inv]
  simp only [orient, crossingLink, shiftedVertex, Equiv.coe_fn_mk, Equiv.subRight_apply,
    Prod.mk_sub_mk, sub_add_cancel, inv_inv, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- **A gauge transformation of the characters is a flux of the group.** -/
theorem gaugeAct_pairing (p : ZMod L × ZMod L) (ρ : Dual G) (g : TorusLink L L → G) :
    pairing (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle p ρ) 1) g =
      chr ρ (flux (torusPlaquettes L L) g p)⁻¹ := by
  obtain ⟨x, y⟩ := p
  have h1 : (((x, y), false) : TorusLink L L) = crossingLink L ((x + 1, y), true) := by
    simp [crossingLink]
  have h2 : (((x, y), true) : TorusLink L L) = crossingLink L ((x, y + 1), false) := by
    simp [crossingLink]
  have h3 : (((x - 1, y), false) : TorusLink L L) = crossingLink L ((x, y), true) := by
    simp [crossingLink]
  have h4 : (((x, y - 1), true) : TorusLink L L) = crossingLink L ((x, y), false) := by
    simp [crossingLink]
  rw [gaugeAct_single]
  dsimp only
  rw [h1, h2, h3, h4, flux_eq]
  simp only [mul_pairing, single_pairing, chr_inv, orient, mul_inv, inv_inv, chr_mul,
    Bool.false_eq_true, ite_true, ite_false]
  ac_rfl

/-! ### The Fourier transform -/

variable (G L) in
/-- The normalization. -/
def fourierConst : ℝ := (√((Fintype.card G : ℝ) ^ Fintype.card (TorusLink L L)))⁻¹

theorem fourierConst_sq : fourierConst G L ^ 2 * (Fintype.card G : ℝ) ^
    Fintype.card (TorusLink L L) = 1 := by
  have h1 : (0 : ℝ) < (Fintype.card G : ℝ) ^ Fintype.card (TorusLink L L) :=
    pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  rw [fourierConst, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- **The Fourier transform on the links**, with the map to the dual lattice. -/
def fourier : ((TorusLink L L → G) → ℂ) →ₗ[ℂ] ((TorusLink L L → Dual G) → ℂ) where
  toFun ψ χ := fourierConst G L * ∑ g, pairing χ g * ψ g
  map_add' ψ ψ' := by
    funext χ
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext χ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun g _ ↦ by ring

theorem fourier_apply (ψ : (TorusLink L L → G) → ℂ) (χ : TorusLink L L → Dual G) :
    fourier ψ χ = fourierConst G L * ∑ g, pairing χ g * ψ g := rfl

/-- A translation becomes a multiplication. -/
theorem fourier_translate (ψ : (TorusLink L L → G) → ℂ) (u : TorusLink L L → G)
    (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ ψ (g * u)) χ = pairing χ u⁻¹ * fourier ψ χ := by
  rw [fourier_apply, fourier_apply, mul_left_comm]
  congr 1
  rw [mul_sum, ← Equiv.sum_comp (Equiv.mulRight u) fun g ↦ pairing χ u⁻¹ * (pairing χ g * ψ g)]
  refine sum_congr rfl fun g _ ↦ ?_
  change _ = pairing χ u⁻¹ * (pairing χ (g * u) * ψ (g * u))
  rw [← mul_assoc, ← pairing_mul, mul_comm g u, inv_mul_cancel_left]

/-- A multiplication becomes a translation. -/
theorem fourier_multiply (ψ : (TorusLink L L → G) → ℂ) (ω χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ pairing ω g * ψ g) χ = fourier ψ (χ * ω) := by
  simp only [fourier_apply, mul_pairing, mul_assoc]

theorem conj_pairing (χ : TorusLink L L → Dual G) (g : TorusLink L L → G) :
    (starRingEnd ℂ) (pairing χ g) = pairing χ g⁻¹ := by
  have h1 : pairing χ g⁻¹ * pairing χ g = 1 := by
    rw [← pairing_mul, inv_mul_cancel, pairing]
    exact prod_eq_one fun e _ ↦ by rw [Pi.one_apply, orient_eq_one.2 rfl, chr_one]
  have h2 : (starRingEnd ℂ) (pairing χ g) * pairing χ g = 1 := by
    rw [Complex.conj_mul', norm_pairing]
    simp
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)

theorem sum_pairing (g : TorusLink L L → G) : ∑ χ : TorusLink L L → Dual G, pairing χ g =
    if g = 1 then (Fintype.card G : ℂ) ^ Fintype.card (TorusLink L L) else 0 := by
  have h1 : ∑ χ : TorusLink L L → Dual G, pairing χ g =
      ∑ χ : TorusLink L L → Dual G, ∏ e, chr (χ e) (orient e (g e)) :=
    Fintype.sum_equiv ((crossingLink L).symm.arrowCongr (Equiv.refl (Dual G))) _ _ fun χ ↦ by
      simp [pairing, Equiv.arrowCongr]
  rw [h1, ← Fintype.prod_sum fun e (χ : Dual G) ↦ chr χ (orient e (g e)),
    Fintype.prod_congr _ _ fun e ↦ sum_dual_chr (orient e (g e))]
  split_ifs with h
  · subst h
    exact (prod_congr rfl fun e _ ↦ ite_eq_left (orient_eq_one.2 rfl)).trans
      ((prod_const _).trans (by rw [card_univ]))
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ e) (ite_eq_right fun h2 ↦ he (orient_eq_one.1 h2))

/-- **The Fourier transform is unitary.** -/
theorem dot_fourier (ψ ψ' : (TorusLink L L → G) → ℂ) : dot (fourier ψ) (fourier ψ') = dot ψ ψ' := by
  set c : ℂ := (fourierConst G L : ℂ) with hc
  have hc2 : c * c * (Fintype.card G : ℂ) ^ Fintype.card (TorusLink L L) = 1 := by
    rw [hc, ← sq]
    exact_mod_cast fourierConst_sq (G := G) (L := L)
  have h1 : ∀ χ : TorusLink L L → Dual G, (starRingEnd ℂ) (fourier ψ χ) * fourier ψ' χ =
      ∑ g, ∑ g', c * c * ((starRingEnd ℂ) (ψ g) * ψ' g') * pairing χ (g⁻¹ * g') := fun χ ↦ by
    rw [fourier_apply, fourier_apply, map_mul, Complex.conj_ofReal, map_sum, mul_mul_mul_comm,
      sum_mul_sum, mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun g' _ ↦ ?_
    rw [map_mul, conj_pairing, pairing_mul]
    ring
  rw [dot, sum_congr rfl fun χ _ ↦ h1 χ, sum_comm, dot]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_pairing, inv_mul_eq_one]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  linear_combination (starRingEnd ℂ) (ψ g) * ψ' g * hc2

/-! ### The duality of the Hamiltonians -/

theorem card_dual_eq : (Fintype.card (Dual G) : ℂ) = Fintype.card G := by
  rw [AddChar.card_eq, Fintype.card_additive]

theorem fourier_mean (F : G → (TorusLink L L → G) → ℂ) (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, F k g) χ =
      (Fintype.card G : ℂ)⁻¹ * ∑ k, fourier (F k) χ := by
  have h1 : (fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, F k g) =
      (Fintype.card G : ℂ)⁻¹ • ∑ k, F k := funext fun g ↦ by
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [h1, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

theorem fourier_mean' (F : Dual G → (TorusLink L L → G) → ℂ) (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, F k g) χ =
      (Fintype.card G : ℂ)⁻¹ * ∑ k, fourier (F k) χ := by
  have h1 : (fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, F k g) =
      (Fintype.card G : ℂ)⁻¹ • ∑ k, F k := funext fun g ↦ by
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [h1, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

theorem mean_chr (ρ : Dual G) : (Fintype.card G : ℂ)⁻¹ * ∑ k, chr ρ k = if ρ = 1 then 1 else 0 := by
  have h1 : ∑ k, chr ρ k = if ρ = 1 then (Fintype.card G : ℂ) else 0 := by
    have h2 := AddChar.sum_eq_ite ρ
    rw [Fintype.card_additive] at h2
    exact ((Equiv.sum_comp Additive.ofMul fun a ↦ ρ a).trans h2).trans (if_congr Iff.rfl rfl rfl)
  rw [h1]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · rw [mul_zero]

theorem mean_dual_chr (x : G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ ρ : Dual G, chr ρ x = if x = 1 then 1 else 0 := by
  rw [sum_dual_chr]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · rw [mul_zero]

/-- The mean over a link becomes the condition of a trivial character. -/
theorem fourier_linkMean (ψ : (TorusLink L L → G) → ℂ) (e : TorusLink L L)
    (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ x, ψ (Function.update g e x)) χ =
      if χ (crossingLink L e) = 1 then fourier ψ χ else 0 := by
  have h1 : (fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ x, ψ (Function.update g e x)) =
      fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ x, ψ (g * Pi.mulSingle e (orient e x)⁻¹) := by
    funext g
    congr 1
    have h2 : ∀ x, g * Pi.mulSingle e x = Function.update g e (g e * x) := fun x ↦ by
      funext e'
      by_cases he : e' = e
      · subst he; simp
      · simp [he]
    simp only [h2]
    refine (Function.Bijective.sum_comp (e := fun x ↦ g e * (orient e x)⁻¹) ?_ fun x ↦
      ψ (Function.update g e x)).symm
    refine (Finite.injective_iff_bijective).1 fun x y h ↦ ?_
    have h3 := inv_injective (mul_left_cancel h)
    rw [← orient_orient e x, h3, orient_orient]
  rw [h1, fourier_mean]
  simp only [fourier_translate, ← Pi.mulSingle_inv, inv_inv, pairing_single, orient_orient,
    ← sum_mul]
  rw [← mul_assoc, mean_chr, ite_mul, one_mul, zero_mul]

/-- The condition of a trivial link becomes the mean over a character. -/
theorem fourier_linkUnit (ψ : (TorusLink L L → G) → ℂ) (e : TorusLink L L)
    (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ if g e = 1 then ψ g else 0) χ = (Fintype.card G : ℂ)⁻¹ *
      ∑ ρ, fourier ψ (Function.update χ (crossingLink L e) ρ) := by
  have h1 : (fun g : TorusLink L L → G ↦ if g e = 1 then ψ g else 0) = fun g ↦
      (Fintype.card G : ℂ)⁻¹ * ∑ ρ, pairing (Pi.mulSingle (crossingLink L e) ρ) g * ψ g := by
    funext g
    simp only [single_pairing, ← sum_mul]
    rw [← mul_assoc, mean_dual_chr, ite_mul, one_mul, zero_mul]
    exact if_congr orient_eq_one.symm rfl rfl
  rw [h1, fourier_mean']
  simp only [fourier_multiply]
  apply congrArg (fun w : ℂ ↦ (Fintype.card G : ℂ)⁻¹ * w)
  have h2 : ∀ ρ, χ * Pi.mulSingle (crossingLink L e) ρ =
      Function.update χ (crossingLink L e) (χ (crossingLink L e) * ρ) := fun ρ ↦ by
    funext e'
    by_cases he : e' = crossingLink L e
    · subst he; simp
    · simp [he]
  simp only [h2]
  exact Fintype.sum_equiv (Equiv.mulLeft (χ (crossingLink L e))) _ _ fun _ ↦ rfl

/-- The mean over the gauge transformations becomes the condition of a trivial flux. -/
theorem fourier_gaugeMean (ψ : (TorusLink L L → G) → ℂ) (v : ZMod L × ZMod L)
    (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ (Fintype.card G : ℂ)⁻¹ *
      ∑ x, ψ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g)) χ =
        if flux (torusPlaquettes L L) χ (shiftedVertex L v) = 1 then fourier ψ χ else 0 := by
  have h1 : (fun g : TorusLink L L → G ↦ (Fintype.card G : ℂ)⁻¹ *
      ∑ x, ψ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g)) = fun g ↦
        (Fintype.card G : ℂ)⁻¹ *
          ∑ x, ψ (g * gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) 1) := by
    funext g
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [gaugeAct_eq_mul _ g, mul_comm]
  rw [h1, fourier_mean]
  have h2 : ∀ x : G, pairing χ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) 1)⁻¹ =
      chr (flux (torusPlaquettes L L) χ (shiftedVertex L v))⁻¹ x := fun x ↦ by
    have h3 : (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) (1 : TorusLink L L → G))⁻¹ =
        gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x⁻¹) 1 := by
      rw [gaugeAct_single, gaugeAct_single]
      simp only [mul_inv, Pi.mulSingle_inv]
    rw [h3, pairing_gaugeAct, chr_inv]
  simp only [fourier_translate, h2, ← sum_mul]
  rw [← mul_assoc, mean_chr, ite_mul, one_mul, zero_mul]
  exact if_congr inv_eq_one rfl rfl

/-- The condition of a trivial flux becomes the mean over the gauge transformations. -/
theorem fourier_flat (ψ : (TorusLink L L → G) → ℂ) (p : ZMod L × ZMod L)
    (χ : TorusLink L L → Dual G) :
    fourier (fun g ↦ if flux (torusPlaquettes L L) g p = 1 then ψ g else 0) χ =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ ρ, fourier ψ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle p ρ) χ) := by
  have h1 : (fun g : TorusLink L L → G ↦ if flux (torusPlaquettes L L) g p = 1 then ψ g else 0) =
      fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ ρ,
        pairing (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle p ρ) 1) g * ψ g := by
    funext g
    simp only [gaugeAct_pairing, ← sum_mul]
    rw [← mul_assoc, mean_dual_chr, ite_mul, one_mul, zero_mul]
    exact if_congr inv_eq_one.symm rfl rfl
  rw [h1, fourier_mean']
  simp only [fourier_multiply]
  apply congrArg (fun w : ℂ ↦ (Fintype.card G : ℂ)⁻¹ * w)
  refine sum_congr rfl fun ρ _ ↦ ?_
  rw [gaugeAct_eq_mul _ χ, mul_comm]

/-- **The duality**: the Fourier transform on the links exchanges the couplings `(a, b)` with
`(h, J)`, the group with the group of its characters, and the lattice with the dual one. -/
theorem fourier_twoFieldOperator (a b J h : ℝ) (ψ : (TorusLink L L → G) → ℂ) :
    fourier (twoFieldOperator G L a b J h ψ) =
      twoFieldOperator (Dual G) L h J b a (fourier ψ) := by
  have h0 : twoFieldOperator G L a b J h ψ =
      (a : ℂ) • ∑ e, (ψ - fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ x, ψ (Function.update g e x)) +
      (b : ℂ) • ∑ p, (ψ - fun g ↦ if flux (torusPlaquettes L L) g p = 1 then ψ g else 0) +
      (J : ℂ) • ∑ v, (ψ - fun g ↦ (Fintype.card G : ℂ)⁻¹ *
        ∑ x, ψ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g)) +
      (h : ℂ) • ∑ e, (ψ - fun g ↦ if g e = 1 then ψ g else 0) := by
    funext g
    simp only [twoFieldOperator, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply,
      smul_eq_mul]
  rw [h0]
  funext χ
  simp only [map_add, map_smul, map_sum, map_sub, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    Pi.sub_apply, smul_eq_mul, fourier_linkMean, fourier_linkUnit, fourier_gaugeMean, fourier_flat]
  rw [twoFieldOperator, card_dual_eq,
    ← Equiv.sum_comp (crossingLink L) fun e ↦ fourier ψ χ - (Fintype.card G : ℂ)⁻¹ *
      ∑ x, fourier ψ (Function.update χ e x),
    ← Equiv.sum_comp (crossingLink L) fun e ↦ fourier ψ χ - if χ e = 1 then fourier ψ χ else 0,
    ← Equiv.sum_comp (shiftedVertex L) fun p ↦ fourier ψ χ -
      if flux (torusPlaquettes L L) χ p = 1 then fourier ψ χ else 0]
  ring

/-! ### The transformation of the levels -/

variable (G L) in
/-- The Fourier transform as an equivalence. -/
def fourierEquiv : ((TorusLink L L → G) → ℂ) ≃ₗ[ℂ] ((TorusLink L L → Dual G) → ℂ) :=
  LinearMap.linearEquivOfInjective fourier
    ((injective_iff_map_eq_zero _).2 fun ψ h ↦ dot_self_eq_zero (by
      rw [← dot_fourier, h]
      simp [dot]))
    (by
      have h1 : Fintype.card (Dual G) = Fintype.card G := by
        rw [AddChar.card_eq, Fintype.card_additive]
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fun, Fintype.card_fun, h1])

theorem fourierEquiv_apply (ψ : (TorusLink L L → G) → ℂ) : fourierEquiv G L ψ = fourier ψ := rfl

/-- An element of the group as a character of the characters. -/
def evalChar (x : G) : Dual (Dual G) where
  toFun χ := chr χ.toMul x
  map_zero_eq_one' := one_chr x
  map_add_eq_mul' χ χ' := mul_chr χ.toMul χ'.toMul x

theorem chr_evalChar (x : G) (χ : Dual G) : chr (evalChar x) χ = chr χ x := rfl

theorem evalChar_one : evalChar (1 : G) = 1 := by
  refine DFunLike.ext _ _ fun χ ↦ ?_
  exact chr_one χ.toMul

/-- The characters of the transformed operator. -/
def dualChar (f : TorusLink L L → G) (e : TorusLink L L) : Dual (Dual G) :=
  evalChar (orient ((crossingLink L).symm e) (f ((crossingLink L).symm e))⁻¹)

/-- The translation of the transformed operator. -/
def dualShift (u : TorusLink L L → Dual G) (e : TorusLink L L) : Dual G :=
  orient ((crossingLink L).symm e) (u ((crossingLink L).symm e))

/-- **A product of characters and a translation** becomes one, up to a phase. -/
theorem fourier_linkShift (u : TorusLink L L → Dual G) (f : TorusLink L L → G)
    (ψ : (TorusLink L L → G) → ℂ) : fourier (AbelianPotts.linkShift u f ψ) =
      pairing (dualShift u) f⁻¹ •
        AbelianPotts.linkShift (dualChar f) (dualShift u) (fourier ψ) := by
  have h1 : AbelianPotts.linkShift u f ψ = fun g ↦ pairing (dualShift u) g * ψ (g * f) := by
    funext g
    rw [AbelianPotts.linkShift, pairing]
    congr 1
    refine prod_congr rfl fun e _ ↦ ?_
    rw [dualShift, Equiv.symm_apply_apply, chr_orient, orient_orient]
  funext χ
  rw [h1, fourier_multiply (fun g ↦ ψ (g * f)), fourier_translate, mul_pairing, Pi.smul_apply,
    smul_eq_mul, AbelianPotts.linkShift, mul_comm (pairing χ _), mul_assoc]
  congr 2
  rw [pairing]
  refine Eq.trans ?_ (Equiv.prod_comp (crossingLink L) fun e ↦ chr (dualChar f e) (χ e))
  refine prod_congr rfl fun e _ ↦ ?_
  rw [dualChar, Equiv.symm_apply_apply, chr_evalChar, Pi.inv_apply]

theorem isNearLink_crossing {v : ZMod L × ZMod L} (hL : 200 ≤ L) {e : TorusLink L L}
    (h : IsInSquare v ((crossingLink L).symm e)) :
    IsNearLink (v.1 - 1 + ((L / 10 - 2 : ℕ) : ZMod L), v.2 - 1 + ((L / 10 - 2 : ℕ) : ZMod L))
      (L / 10 - 2) e := by
  obtain ⟨e, rfl⟩ := (crossingLink L).surjective e
  rw [Equiv.symm_apply_apply] at h
  obtain ⟨x, y, hx, hy, he⟩ := h
  obtain ⟨w, d⟩ := e
  dsimp only at he
  subst he
  cases d
  · refine ⟨x + 1, y, by omega, by omega, ?_⟩
    change (v.1 + (x : ZMod L), v.2 + (y : ZMod L) - 1) = _
    rw [add_sub_cancel_right, add_sub_cancel_right]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring
  · refine ⟨x, y + 1, by omega, by omega, ?_⟩
    change (v.1 + (x : ZMod L) - 1, v.2 + (y : ZMod L)) = _
    rw [add_sub_cancel_right, add_sub_cancel_right]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring

/-- The multiple of the identity as which `X(u, f)` acts in the levels near the other axis. -/
def dualMean (a b J h : ℝ) (u : TorusLink L L → Dual G) (f : TorusLink L L → G) : ℂ :=
  pairing (dualShift u) f⁻¹ * twoPoint h J b a (insMatrix (dualChar f) (dualShift u)) 1

/-- **The levels and the products of characters and translations near the other axis**, for decaying
clusters of the Potts model with `|G|` colours. -/
theorem exists_shiftLevels_dual {h' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual (Dual G)) 2 h' J κ) (hh' : 0 < h') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ a₀ c : ℝ, 0 < a₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ h ∈ Set.Ioc 0 h', ∀ a ∈ Set.Icc 0 a₀,
        ∃ (E₀ : ℝ) (E : Fin (Fintype.card G ^ 2) → ℝ)
          (ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ),
          (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) ∧
          AreLowLevels G L a b J h 1 c c E₀ E ψ ∧
          ∀ (v : ZMod L × ZMod L) (u : TorusLink L L → Dual G) (f : TorusLink L L → G),
            (∀ e, u e ≠ 1 → IsInSquare v e) → (∀ e, f e ≠ 1 → IsInSquare v e) → ∀ i j,
              ‖dot (ψ i) (AbelianPotts.linkShift u f (ψ j)) -
                if i = j then dualMean a b J h u f else 0‖ ≤ Real.exp (-(c * L)) := by
  obtain ⟨a₀, c, ha₀, hc, L₀, hlev⟩ := exists_shiftLevels_near H hh' hJ hb hκ
  refine ⟨a₀, c, ha₀, hc, max L₀ 200, fun L _ hL h hh a ha ↦ ?_⟩
  obtain ⟨E₀, E, ψ, h0, ⟨h1, h2, h3⟩, h4⟩ := hlev L ((le_max_left _ _).trans hL) h hh a ha
  have hL2 : 200 ≤ L := (le_max_right _ _).trans hL
  have hcard : Fintype.card G ^ 2 = Fintype.card (Dual G) ^ 2 := by
    rw [AddChar.card_eq, Fintype.card_additive]
  let σ := finCongr hcard
  set D := fourierEquiv G L with hD
  have hDψ : ∀ i, fourier (D.symm (ψ i)) = ψ i := fun i ↦ D.apply_symm_apply _
  have hop : ∀ f, D (twoFieldOperator G L a b J h f) = twoFieldOperator (Dual G) L h J b a (D f) :=
    fourier_twoFieldOperator a b J h
  refine ⟨E₀, fun i ↦ E (σ i), fun i ↦ D.symm (ψ (σ i)), fun i j ↦ ?_, ⟨?_, fun i ↦ ⟨?_, ?_⟩,
    fun φ hφ μ hμ ↦ ?_⟩, fun v u f hu hf i j ↦ ?_⟩
  · rw [← dot_fourier, hDψ, hDψ, h0]
    exact if_congr σ.injective.eq_iff rfl rfl
  · exact (h1.comp σ σ.injective).map' D.symm.toLinearMap D.symm.ker
  · refine D.injective ?_
    rw [hop, map_smul, D.apply_symm_apply, (h2 _).1]
  · exact (h2 _).2
  · obtain ⟨x, h5, h6⟩ := h3 (D φ) (fun h ↦ hφ (D.map_eq_zero_iff.1 h)) μ (by
      rw [← hop, hμ, map_smul])
    refine ⟨x, h5, h6.imp_left fun h7 ↦ ?_⟩
    have h8 := Submodule.mem_map_of_mem (f := D.symm.toLinearMap) h7
    rw [Submodule.map_span, ← Set.range_comp] at h8
    have h9 : Set.range (fun i ↦ D.symm (ψ (σ i))) = Set.range (D.symm.toLinearMap ∘ ψ) :=
      σ.surjective.range_comp fun i ↦ D.symm (ψ i)
    rw [h9]
    have h10 : D.symm.toLinearMap (D φ) = φ := D.symm_apply_apply φ
    rwa [h10] at h8
  · have hu' : ∀ e, dualShift u e ≠ 1 → IsNearLink _ (L / 10 - 2) e := fun e he ↦
      isNearLink_crossing hL2 (hu _ fun h5 ↦ he (by rw [dualShift, h5, orient_eq_one.2 rfl]))
    have hf' : ∀ e, dualChar f e ≠ 1 → IsNearLink _ (L / 10 - 2) e := fun e he ↦
      isNearLink_crossing hL2 (hf _ fun h5 ↦ he (by
        rw [dualChar, h5, inv_one, orient_eq_one.2 rfl, evalChar_one]))
    have h5 := h4 _ (dualChar f) (dualShift u) hf' hu' (σ i) (σ j)
    rw [← dot_fourier, fourier_linkShift, hDψ, hDψ, dot_smul_right]
    have h6 : (if i = j then dualMean a b J h u f else 0) =
        pairing (dualShift u) f⁻¹ * if σ i = σ j then
          twoPoint h J b a (insMatrix (dualChar f) (dualShift u)) 1 else 0 := by
      simp only [σ.injective.eq_iff, mul_ite, mul_zero, dualMean]
    rw [h6, ← mul_sub, norm_mul, norm_pairing, one_mul]
    exact h5

/-- **The levels, the gap and the local operators near the other axis**, for decaying clusters of
the Potts model with `|G|` colours. -/
theorem exists_orderedLevels_dual {h' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual (Dual G)) 2 h' J κ) (hh' : 0 < h') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ a₀ c : ℝ, 0 < a₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ h ∈ Set.Ioc 0 h', ∀ a ∈ Set.Icc 0 a₀, HasOrderedLevels G L a b J h 1 c c := by
  obtain ⟨a₀, c, ha₀, hc, L₀, hlev⟩ := exists_shiftLevels_dual H hh' hb hJ hκ
  refine ⟨a₀, c, ha₀, hc, L₀, fun L _ hL h hh a ha ↦ ?_⟩
  obtain ⟨E₀, E, ψ, h0, h1, h2⟩ := hlev L hL h hh a ha
  exact ⟨E₀, E, ψ, h0, h1, fun v R A hR hA ↦ exists_norm_localOperator_sub_le (h2 v) hR hA⟩

variable (G) in
/-- **Topological order near both axes, for all `a < λ b` and all `h < λ J`, for every finite
abelian gauge group with more than one element.** There is a number `λ > 0`, the critical ratio of
the topological order at `h = 0`, such that for all `b, J > 0`:

* for every `0 < a' < λ b` there is `h₀ > 0` such that for `0 < a ≤ a'`, `0 ≤ h ≤ h₀` and all large
  `L` there are `q²` levels with exponentially close energies, a uniform gap, and local operators
  act in the levels as multiples of the identity (`LGT.AbelianFields.HasOrderedLevels`);
* for every `0 < h' < λ J` there is `a₀ > 0` such that the same holds for `0 < h ≤ h'` and
  `0 ≤ a ≤ a₀`. -/
theorem exists_twoFieldOrder_axes [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧
    (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ b J : ℝ, 0 < b → 0 < J →
      (∀ a' : ℝ, 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
          ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasOrderedLevels G L a b J h C c g) ∧
      ∀ h' : ℝ, 0 < h' → h' < lam * J → ∃ a₀ C c g : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
          ∀ h ∈ Set.Ioc 0 h', ∀ a ∈ Set.Icc 0 a₀, HasOrderedLevels G L a b J h C c g := by
  obtain ⟨lam, hlam, H⟩ := exists_criticalRatio_scaled G
  have key : ∀ {r x y : ℝ}, 0 < r → x ∈ Set.Icc 0 (y / r) → r * x ∈ Set.Icc 0 y :=
    fun {r x y} hr hx ↦ ⟨mul_nonneg hr.le hx.1, by rw [mul_comm]; exact (le_div_iff₀ hr).1 hx.2⟩
  refine ⟨lam, hlam, fun a b ha hb ↦ (H b hb).1 a ha, fun b J hb hJ ↦
    ⟨fun a' ha' hlt ↦ ?_, fun h' hh' hlt ↦ ?_⟩⟩
  · obtain ⟨r, κ, hr, hκ, h1⟩ := (H b hb).2 a' ha' hlt
    obtain ⟨h₀, c, hh₀, hc, L₀, hlev⟩ := exists_orderedLevels (J := r * J) h1 (by positivity)
      (by positivity) (by positivity) hκ
    obtain ⟨L₁, hL₁⟩ := exists_mul_exp_lt (C := 1 / r) (g := c / r) hc (by positivity)
    exact ⟨h₀ / r, 1 / r, c, c / r, by positivity, by positivity, hc, by positivity, max L₀ L₁,
      fun L _ hL ↦ ⟨hL₁ L ((le_max_right _ _).trans hL), fun a ha h hh ↦
        .of_mul hr (hlev L ((le_max_left _ _).trans hL) (r * a)
          ⟨mul_pos hr ha.1, mul_le_mul_of_nonneg_left ha.2 hr.le⟩ (r * h) (key hr hh))⟩⟩
  · obtain ⟨r, κ, hr, hκ, h1⟩ := (H J hJ).2 h' hh' hlt
    have h2 : SpaceTime.HasDecay (Dual (Dual G)) 2 (r * h') (r * J) κ := h1.congr_card (by
      rw [AddChar.card_eq (α := Additive (Dual G)), Fintype.card_additive])
    obtain ⟨a₀, c, ha₀, hc, L₀, hlev⟩ := exists_orderedLevels_dual (b := r * b) h2 (by positivity)
      (by positivity) (by positivity) hκ
    obtain ⟨L₁, hL₁⟩ := exists_mul_exp_lt (C := 1 / r) (g := c / r) hc (by positivity)
    exact ⟨a₀ / r, 1 / r, c, c / r, by positivity, by positivity, hc, by positivity, max L₀ L₁,
      fun L _ hL ↦ ⟨hL₁ L ((le_max_right _ _).trans hL), fun h hh a ha ↦
        .of_mul hr (hlev L ((le_max_left _ _).trans hL) (r * h)
          ⟨mul_pos hr hh.1, mul_le_mul_of_nonneg_left hh.2 hr.le⟩ (r * a) (key hr ha))⟩⟩

end LGT.AbelianFields

end
