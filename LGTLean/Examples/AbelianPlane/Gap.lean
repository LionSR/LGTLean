/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPlane.Potential
import LGTLean.Examples.AbelianTopologicalOrder
import LGTLean.Net.InvariantRayleigh
import LGTLean.Net.NearlyOrthogonal

/-!
# The gap of the gauge theory of a finite abelian group with an energy of the charges

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`, `a, b, J ≥ 0`, on all wave functions of
the `L × L` torus, for a finite abelian group. On the gauge-invariant ones the last term vanishes.
**A charge costs at least the energy `J`** (`LGT.AbelianPotts.gap_chargedHamiltonian`): if the
gauge-invariant energies are at least `E`, and those below `B` belong to the gauge-invariant states
`ψ_k`, then `⟨f, H f⟩ ≥ min(B, E + J) ⟨f, f⟩` for all `f` orthogonal to the `ψ_k`.

*Proof.* `R_v` commutes with `H`. So a lowest eigenvector `f` orthogonal to the `ψ_k` is gauge
invariant, or `f - R_v f` is an eigenvector with a charge at some `v`. The first two terms of `H`
are a constant minus an operator with nonnegative matrix elements that commutes with the gauge
transformations, so their lowest energy on all wave functions is that on the gauge-invariant ones
(`ManyBody.re_sum_le_sum_orbitMean`).
-/

open Finset ManyBody
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The Hamiltonian as a symmetric operator -/

theorem onPlane_add (f f' : (TorusLink L L → G) → ℂ) :
    onPlane (f + f') = onPlane f + onPlane f' := finiteL2_add _ _ _

theorem onPlane_smul (c : ℂ) (f : (TorusLink L L → G) → ℂ) :
    onPlane (c • f) = c • onPlane f := finiteL2_smul _ _ _

theorem onPlane_injective : Function.Injective (onPlane (G := G) (L := L)) := fun f f' h ↦ by
  funext g
  have h1 := congrArg (fun F : ConfigL2 𝔼 G ↦ F (placeValues (planeLink L) g)) h
  simpa only [onPlane, finiteL2_apply] using h1

theorem inner_onPlane (f f' : (TorusLink L L → G) → ℂ) : ⟪onPlane f, onPlane f'⟫_ℂ = dot f f' := by
  rw [onPlane, inner_finiteL2_left, dot]
  exact sum_congr rfl fun g _ ↦ congrArg (star (f g) * ·) (finiteL2_apply _ _ g)

variable (G L) in
/-- The Hamiltonian as a linear map. -/
def chargedLinear (a b J : ℝ) :
    ((TorusLink L L → G) → ℂ) →ₗ[ℂ] ((TorusLink L L → G) → ℂ) where
  toFun f := chargedHamiltonian a b J f
  map_add' f f' := onPlane_injective <| by
    rw [← totalOn_torusPotential, onPlane_add, map_add, totalOn_torusPotential,
      totalOn_torusPotential, onPlane_add]
  map_smul' c f := onPlane_injective <| by
    rw [← totalOn_torusPotential, onPlane_smul, map_smul, totalOn_torusPotential, onPlane_smul,
      RingHom.id_apply]

theorem dot_chargedHamiltonian (a b J : ℝ) (f f' : (TorusLink L L → G) → ℂ) :
    dot (chargedHamiltonian a b J f) f' = dot f (chargedHamiltonian a b J f') := by
  have h1 := (isFiniteRange_shiftPotential (G := G) (Z2.isNearShift_torusShift L) a b J).star_eq
  have h2 : star (Potential.totalOn (Z2.torusWindow L) (torusPotential G L a b J)) =
      Potential.totalOn (Z2.torusWindow L) (torusPotential G L a b J) := by
    rw [Potential.totalOn, star_sum]
    exact sum_congr rfl fun Z _ ↦ congrFun h1 Z
  rw [← inner_onPlane, ← inner_onPlane, ← totalOn_torusPotential, ← totalOn_torusPotential,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h2]

/-! ### The means over the gauge transformations at a vertex -/

/-- The gauge transformations as translations. -/
theorem chargedHamiltonian_gaugeAct (a b J : ℂ) (f : (TorusLink L L → G) → ℂ)
    (k : ZMod L × ZMod L → G) (g : TorusLink L L → G) :
    chargedHamiltonian a b J (fun g ↦ f (gaugeAct (Λ := rectangularTorus L L) k g)) g =
      chargedHamiltonian a b J f (gaugeAct (Λ := rectangularTorus L L) k g) := by
  have h1 : (fun g ↦ f (gaugeAct (Λ := rectangularTorus L L) k g)) =
      fun g ↦ f (gaugeAct (Λ := rectangularTorus L L) k 1 * g) :=
    funext fun g ↦ by rw [gaugeAct_eq_mul]
  have h2 : gaugeHamiltonian a b (fun g ↦ f (gaugeAct (Λ := rectangularTorus L L) k g)) g =
      gaugeHamiltonian a b f (gaugeAct (Λ := rectangularTorus L L) k g) := by
    rw [h1, gaugeHamiltonian_translate a b f (flux_gaugeAct_one k), ← gaugeAct_eq_mul]
  rw [chargedHamiltonian, chargedHamiltonian, h2]
  simp only [vertexMean, gaugeAct_gaugeAct, mul_comm k]

theorem vertexMean_eq (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ) :
    vertexMean v f = (Fintype.card G : ℂ)⁻¹ • ∑ k, fun g ↦
      f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g) := by
  funext g
  simp only [vertexMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

theorem chargedHamiltonian_vertexMean (a b J : ℝ) (v : ZMod L × ZMod L)
    (f : (TorusLink L L → G) → ℂ) : chargedHamiltonian a b J (vertexMean v f) =
      vertexMean v (chargedHamiltonian a b J f) := by
  change chargedLinear G L a b J _ = _
  rw [vertexMean_eq, vertexMean_eq, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ funext fun g ↦ ?_
  exact chargedHamiltonian_gaugeAct (a : ℂ) b J f _ g

theorem vertexMean_gaugeAct (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ) (k : G)
    (g : TorusLink L L → G) :
    vertexMean v f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g) =
      vertexMean v f g := by
  simp only [vertexMean, gaugeAct_gaugeAct, ← Pi.mulSingle_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun _ ↦ rfl

theorem vertexMean_vertexMean (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ) :
    vertexMean v (vertexMean v f) = vertexMean v f := by
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext g
  rw [vertexMean, sum_congr rfl fun k _ ↦ vertexMean_gaugeAct v f k g, sum_const, card_univ,
    nsmul_eq_mul, inv_mul_cancel_left₀ hq]

/-- The states without charges are gauge invariant. -/
theorem mem_gaugeInvariant_of_vertexMean {f : (TorusLink L L → G) → ℂ}
    (h : ∀ v, vertexMean v f = f) : f ∈ gaugeInvariant G L L := by
  have h1 : ∀ v k g, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g) = f g :=
    fun v k g ↦ by
      have h2 := vertexMean_gaugeAct v f k g
      rwa [h v] at h2
  intro k g
  have h3 : ∀ s : Finset (ZMod L × ZMod L), ∀ g,
      f (gaugeAct (Λ := rectangularTorus L L) (∏ v ∈ s, Pi.mulSingle v (k v)) g) = f g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g
      rw [prod_empty, gaugeAct_eq_mul]
      congr 1
      funext e
      simp [gaugeAct]
    | insert v s hv ih =>
      intro g
      rw [prod_insert hv, ← gaugeAct_gaugeAct, h1, ih]
  have h4 := h3 univ g
  rwa [Finset.univ_prod_mulSingle] at h4

theorem vertexMean_of_mem_gaugeInvariant {f : (TorusLink L L → G) → ℂ}
    (h : f ∈ gaugeInvariant G L L) (v : ZMod L × ZMod L) : vertexMean v f = f := by
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext g
  rw [vertexMean, sum_congr rfl fun k _ ↦ h _ g, sum_const, card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hq]

theorem chargedHamiltonian_of_mem_gaugeInvariant (a b J : ℂ) {f : (TorusLink L L → G) → ℂ}
    (h : f ∈ gaugeInvariant G L L) : chargedHamiltonian a b J f = gaugeHamiltonian a b f := by
  funext g
  simp only [chargedHamiltonian, vertexMean_of_mem_gaugeInvariant h, sub_self, sum_const_zero,
    mul_zero, add_zero]

/-- The mean is an orthogonal projection. -/
theorem dot_vertexMean (v : ZMod L × ZMod L) (f f' : (TorusLink L L → G) → ℂ) :
    dot (vertexMean v f) f' = dot f (vertexMean v f') := by
  have h1 : ∀ k : G, ∑ g, (starRingEnd ℂ)
      (f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g)) * f' g =
        ∑ g, (starRingEnd ℂ) (f g) *
          f' (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k⁻¹) g) := fun k ↦ by
    refine Fintype.sum_equiv
      (Equiv.mulLeft (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1)) _ _ fun g ↦ ?_
    change _ = (starRingEnd ℂ) (f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1 * g)) *
      f' (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k⁻¹)
        (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1 * g))
    rw [← gaugeAct_eq_mul, gaugeAct_gaugeAct, ← Pi.mulSingle_mul,
      inv_mul_cancel, Pi.mulSingle_one, gaugeAct_eq_mul 1 g]
    congr 2
    funext e
    simp [gaugeAct]
  simp only [dot, vertexMean, map_mul, map_sum, map_inv₀, Complex.conj_natCast, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (t := (univ : Finset G))]
  have h2 := Fintype.sum_equiv (Equiv.inv G) (fun k : G ↦ (Fintype.card G : ℂ)⁻¹ *
    ∑ g, (starRingEnd ℂ) (f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g)) * f' g)
    (fun k ↦ (Fintype.card G : ℂ)⁻¹ * ∑ g, (starRingEnd ℂ) (f g) *
      f' (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g)) fun k ↦ by
        rw [h1]
        rfl
  simp only [mul_sum] at h2
  refine Eq.trans (sum_congr rfl fun k _ ↦ sum_congr rfl fun g _ ↦ ?_)
    (h2.trans (sum_congr rfl fun k _ ↦ sum_congr rfl fun g _ ↦ ?_)) <;> ring

theorem dot_sub_right (f f' f'' : (TorusLink L L → G) → ℂ) :
    dot f (f' - f'') = dot f f' - dot f f'' := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem dot_self_eq (f : (TorusLink L L → G) → ℂ) : dot f f = ((∑ g, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
  rw [dot]
  push_cast
  exact sum_congr rfl fun g _ ↦ Complex.conj_mul' _

theorem dot_sub_vertexMean_nonneg (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ) :
    0 ≤ (dot f (f - vertexMean v f)).re := by
  have h1 : dot f (f - vertexMean v f) =
      dot (f - vertexMean v f) (f - vertexMean v f) := by
    have h2 : dot (vertexMean v f) (f - vertexMean v f) = 0 := by
      rw [dot_vertexMean, vertexMean_eq v (f - _), ← vertexMean_eq]
      have h3 : vertexMean v (f - vertexMean v f) = 0 := by
        have h4 : vertexMean v (f - vertexMean v f) =
            vertexMean v f - vertexMean v (vertexMean v f) := by
          funext g
          simp only [vertexMean, Pi.sub_apply, sum_sub_distrib, mul_sub]
        rw [h4, vertexMean_vertexMean, sub_self]
      rw [h3]
      simp [dot]
    have h5 : dot (f - vertexMean v f) (f - vertexMean v f) =
        dot f (f - vertexMean v f) - dot (vertexMean v f) (f - vertexMean v f) := by
      simp only [dot, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
    rw [h5, h2, sub_zero]
  rw [h1, dot_self_eq, Complex.ofReal_re]
  positivity

/-! ### The lowest energy on all wave functions -/

/-- The coefficients of the part of the Hamiltonian with nonnegative matrix elements. -/
def hopCoeff (a b : ℝ) : (TorusLink L L × G) ⊕ (ZMod L × ZMod L) → (TorusLink L L → G) → ℝ
  | .inl _, _ => a * (Fintype.card G : ℝ)⁻¹
  | .inr p, g => if flux (torusPlaquettes L L) g p = 1 then b else 0

/-- The changes of the configurations. -/
def hopMap : (TorusLink L L × G) ⊕ (ZMod L × ZMod L) → (TorusLink L L → G) → TorusLink L L → G
  | .inl (e, k), g => g * Pi.mulSingle e k
  | .inr _, g => g

theorem gaugeHamiltonian_eq_sub (a b : ℝ) (f : (TorusLink L L → G) → ℂ) (g : TorusLink L L → G) :
    gaugeHamiltonian a b f g =
      ((a * Fintype.card (TorusLink L L) + b * Fintype.card (ZMod L × ZMod L) : ℝ) : ℂ) * f g -
        ∑ i, (hopCoeff a b i g : ℂ) * f (hopMap i g) := by
  have h1 : ∀ (e : TorusLink L L), ∑ h, f (Function.update g e h) =
      ∑ k, f (g * Pi.mulSingle e k) := fun e ↦ by
    refine (Fintype.sum_equiv (Equiv.mulLeft (g e)) _ _ fun k ↦
      congrArg f (funext fun e' ↦ ?_)).symm
    by_cases he : e' = e
    · subst he; simp
    · simp [he]
  have h2 : ∀ p, (b : ℂ) * (if flux (torusPlaquettes L L) g p = 1 then f g else 0) =
      ((if flux (torusPlaquettes L L) g p = 1 then b else 0 : ℝ) : ℂ) * f g := fun p ↦ by
    split_ifs <;> simp
  have h3 : ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ h, f (Function.update g e h)) =
      Fintype.card (TorusLink L L) * f g -
        (Fintype.card G : ℂ)⁻¹ * ∑ e, ∑ k, f (g * Pi.mulSingle e k) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    simp only [h1]
  have h4 : (b : ℂ) * ∑ p, (f g - if flux (torusPlaquettes L L) g p = 1 then f g else 0) =
      b * (Fintype.card (ZMod L × ZMod L) * f g) -
        ∑ p, ((if flux (torusPlaquettes L L) g p = 1 then b else 0 : ℝ) : ℂ) * f g := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub, mul_sum]
    simp only [h2]
  have h5 : ∑ i : TorusLink L L × G, f (g * Pi.mulSingle i.1 i.2) =
      ∑ e, ∑ k, f (g * Pi.mulSingle e k) := Fintype.sum_prod_type _
  rw [gaugeHamiltonian, h3, h4, Fintype.sum_sum_type]
  simp only [hopCoeff, hopMap, ← mul_sum, h5]
  push_cast
  ring

/-- **The mean over translations by flat configurations lowers the energy**: for the root `F` of the
mean of `|f(w_k ·)|²`, where the `w_k` have no flux, `⟨F, H F⟩ ≤ ⟨f, H f⟩`, and the norms agree. -/
theorem dot_orbitMean_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {K : Type*} [Fintype K] [Nonempty K]
    (w : K → TorusLink L L → G) (hw : ∀ k, flux (torusPlaquettes L L) (w k) = 1)
    (f : (TorusLink L L → G) → ℂ) :
    (dot (fun g ↦ (orbitMean (fun k g ↦ w k * g) f g : ℂ)) (gaugeHamiltonian a b fun g ↦
      (orbitMean (fun k g ↦ w k * g) f g : ℂ))).re ≤ (dot f (gaugeHamiltonian a b f)).re ∧
        ∑ g, ‖(orbitMean (fun k g ↦ w k * g) f g : ℂ)‖ ^ 2 = ∑ g, ‖f g‖ ^ 2 := by
  set act : K → (TorusLink L L → G) → TorusLink L L → G := fun k g ↦ w k * g with hact
  have hbij : ∀ k, Function.Bijective (act k) := fun k ↦ (Equiv.mulLeft (w k)).bijective
  have hform : ∀ f : (TorusLink L L → G) → ℂ, (dot f (gaugeHamiltonian a b f)).re =
      (a * Fintype.card (TorusLink L L) + b * Fintype.card (ZMod L × ZMod L)) *
        ∑ g, ‖f g‖ ^ 2 -
        (∑ g, (starRingEnd ℂ) (f g) * ∑ i, (hopCoeff a b i g : ℂ) * f (hopMap i g)).re :=
    fun f ↦ by
      have h1 : dot f (gaugeHamiltonian a b f) =
          ((a * Fintype.card (TorusLink L L) + b * Fintype.card (ZMod L × ZMod L) : ℝ) : ℂ) *
            dot f f - ∑ g, (starRingEnd ℂ) (f g) *
              ∑ i, (hopCoeff a b i g : ℂ) * f (hopMap i g) := by
        rw [dot, dot, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun g _ ↦ ?_
        rw [gaugeHamiltonian_eq_sub]
        ring
      rw [h1, dot_self_eq, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have h2 := re_sum_le_sum_orbitMean f hbij (c := hopCoeff a b) (σ := hopMap)
    (fun i g ↦ by
      rcases i with ⟨e, k⟩ | p
      · exact mul_nonneg ha (by positivity)
      · change 0 ≤ if _ then b else 0
        split_ifs
        exacts [hb, le_rfl])
    (fun k i g ↦ by
      rcases i with ⟨e, k'⟩ | p
      · rfl
      · simp only [hopCoeff, hact]
        rw [map_mul, hw, one_mul])
    (fun k i g ↦ by
      rcases i with ⟨e, k'⟩ | p
      · exact mul_assoc _ _ _
      · rfl)
  set F : (TorusLink L L → G) → ℂ := fun g ↦ (orbitMean act f g : ℂ) with hF
  have hFsq : ∑ g, ‖F g‖ ^ 2 = ∑ g, ‖f g‖ ^ 2 := by
    rw [← sum_orbitMean_sq f hbij]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [hF, Complex.norm_real, Real.norm_of_nonneg (orbitMean_nonneg f g)]
  have hFsum : (∑ g, (starRingEnd ℂ) (F g) * ∑ i, (hopCoeff a b i g : ℂ) * F (hopMap i g)).re =
      ∑ g, orbitMean act f g * ∑ i, hopCoeff a b i g * orbitMean act f (hopMap i g) := by
    rw [← Complex.ofReal_re (∑ g, orbitMean act f g * _)]
    congr 1
    push_cast
    exact sum_congr rfl fun g _ ↦ by rw [hF, Complex.conj_ofReal]
  refine ⟨?_, hFsq⟩
  rw [hform, hform, hFsq, hFsum]
  linarith

/-- **The lowest energy without the charge term is that of the gauge-invariant states.** -/
theorem lowest_gaugeHamiltonian {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {E : ℝ}
    (hE : ∀ f ∈ gaugeInvariant G L L,
      E * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (gaugeHamiltonian a b f)).re) (f : (TorusLink L L → G) → ℂ) :
    E * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (gaugeHamiltonian a b f)).re := by
  set act : (ZMod L × ZMod L → G) → (TorusLink L L → G) → TorusLink L L → G :=
    fun k g ↦ gaugeAct (Λ := rectangularTorus L L) k 1 * g with hact
  have hinv : (fun g ↦ (orbitMean act f g : ℂ)) ∈ gaugeInvariant G L L := fun k g ↦ by
    have h3 : orbitMean act f (gaugeAct (Λ := rectangularTorus L L) k g) = orbitMean act f g := by
      rw [gaugeAct_eq_mul k g]
      refine orbitMean_act (act := act) f (k := k) (m := Equiv.mulRight k) (fun j x ↦ ?_) g
      change gaugeAct (Λ := rectangularTorus L L) j 1 *
        (gaugeAct (Λ := rectangularTorus L L) k 1 * x) =
          gaugeAct (Λ := rectangularTorus L L) (j * k) 1 * x
      rw [← gaugeAct_eq_mul k x, ← gaugeAct_eq_mul j, ← gaugeAct_eq_mul (j * k),
        gaugeAct_gaugeAct]
    exact congrArg (fun x : ℝ ↦ (x : ℂ)) h3
  obtain ⟨h1, h2⟩ := dot_orbitMean_le ha hb
    (fun k : ZMod L × ZMod L → G ↦ gaugeAct (Λ := rectangularTorus L L) k 1)
    (fun k ↦ flux_gaugeAct_one k) f
  have h3 := hE _ hinv
  rw [h2] at h3
  exact h3.trans h1

/-! ### The gap -/

theorem dot_smul_right (z : ℂ) (f f' : (TorusLink L L → G) → ℂ) :
    dot f (z • f') = z * dot f f' := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun g _ ↦ by ring

/-- A function orthogonal to a family is orthogonal to its linear combinations. -/
theorem dot_eq_zero_of_mem_span {ι : Type*} {ψ : ι → (TorusLink L L → G) → ℂ}
    {f f' : (TorusLink L L → G) → ℂ} (h : ∀ k, dot (ψ k) f = 0)
    (hf' : f' ∈ Submodule.span ℂ (Set.range ψ)) : dot f' f = 0 := by
  induction hf' using Submodule.span_induction with
  | mem f' hf => obtain ⟨k, rfl⟩ := hf; exact h k
  | zero => simp [dot]
  | add f₁ f₂ _ _ h₁ h₂ =>
    have h3 : dot (f₁ + f₂) f = dot f₁ f + dot f₂ f := by
      simp only [dot, Pi.add_apply, map_add, add_mul, sum_add_distrib]
    rw [h3, h₁, h₂, add_zero]
  | smul z f' _ h' =>
    have h3 : dot (z • f') f = (starRingEnd ℂ) z * dot f' f := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
    rw [h3, h', mul_zero]

theorem sum_sq_pos {f : (TorusLink L L → G) → ℂ} (hf : f ≠ 0) : 0 < ∑ g, ‖f g‖ ^ 2 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hf
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨g, mem_univ g, pow_pos (norm_pos_iff.2 hg) 2⟩

/-- **The minimum of the quadratic form** on the wave functions with a property that is preserved
by the Hamiltonian is an eigenvalue. -/
theorem exists_lowest_chargedHamiltonian (a b J : ℝ) (W : Submodule ℂ ((TorusLink L L → G) → ℂ))
    (hW : ∀ f ∈ W, chargedHamiltonian a b J f ∈ W) (hW0 : W ≠ ⊥) : ∃ (E₀ : ℝ), ∃ f ∈ W, f ≠ 0 ∧
      chargedHamiltonian a b J f = (E₀ : ℂ) • f ∧
      ∀ f ∈ W, E₀ * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (chargedHamiltonian a b J f)).re := by
  set i := WithLp.linearEquiv 2 ℂ ((TorusLink L L → G) → ℂ) with hi
  have hdot : ∀ x y : EuclideanSpace ℂ (TorusLink L L → G), ⟪x, y⟫_ℂ = dot (i x) (i y) :=
    fun x y ↦ by
    rw [PiLp.inner_apply, dot]
    exact sum_congr rfl fun g _ ↦ mul_comm _ _
  set T : EuclideanSpace ℂ (TorusLink L L → G) →ₗ[ℂ] EuclideanSpace ℂ (TorusLink L L → G) :=
    i.symm.toLinearMap ∘ₗ chargedLinear G L a b J ∘ₗ i.toLinearMap with hT
  have hTi : ∀ x, i (T x) = chargedHamiltonian a b J (i x) := fun x ↦ i.apply_symm_apply _
  have hsymm : T.IsSymmetric := fun x y ↦ by
    rw [hdot, hdot, hTi, hTi, dot_chargedHamiltonian]
  have hW0' : W.comap i.toLinearMap ≠ ⊥ := fun h ↦ hW0 (by
    rw [Submodule.eq_bot_iff] at h ⊢
    intro f hf
    have h1 := h (i.symm f) (by simpa using hf)
    simpa using h1)
  obtain ⟨E₀, x, hxW, hx0, hx, hmin⟩ := exists_lowest hsymm (W := W.comap i.toLinearMap)
    (fun x hx ↦ by
      change i (T x) ∈ W
      rw [hTi]
      exact hW _ hx) hW0'
  refine ⟨E₀, i x, hxW, fun h ↦ hx0 (i.map_eq_zero_iff.1 h), ?_, fun f hf ↦ ?_⟩
  · rw [← hTi, hx, map_smul]
  · have h1 := hmin (i.symm f) (by simpa using hf)
    rw [hdot, hTi, LinearEquiv.apply_symm_apply, EuclideanSpace.norm_sq_eq] at h1
    exact h1

/-- **A charge costs at least the energy `J`.** See the module docstring. -/
theorem gap_chargedHamiltonian {a b J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {E B : ℝ}
    (hE : ∀ f ∈ gaugeInvariant G L L, f ≠ 0 → ∀ e : ℝ, gaugeHamiltonian a b f = (e : ℂ) • f → E ≤ e)
    {ι : Type*} {ψ : ι → (TorusLink L L → G) → ℂ} {ε : ι → ℝ}
    (hψ : ∀ k, ψ k ∈ gaugeInvariant G L L ∧ gaugeHamiltonian a b (ψ k) = (ε k : ℂ) • ψ k)
    (hB : ∀ f ∈ gaugeInvariant G L L, ∀ e : ℝ, gaugeHamiltonian a b f = (e : ℂ) • f → e < B →
      f ∈ Submodule.span ℂ (Set.range ψ))
    {f : (TorusLink L L → G) → ℂ} (hf : ∀ k, dot (ψ k) f = 0) :
    min B (E + J) * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (chargedHamiltonian a b J f)).re := by
  -- the lowest energy on all wave functions
  have hlow : ∀ f : (TorusLink L L → G) → ℂ,
      E * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (gaugeHamiltonian a b f)).re := by
    refine lowest_gaugeHamiltonian ha hb fun f hf ↦ ?_
    by_cases hW0 : gaugeInvariant G L L = ⊥
    · rw [hW0, Submodule.mem_bot] at hf
      subst hf
      simp [dot]
    obtain ⟨E₀, f₀, h1, h2, h3, h4⟩ := exists_lowest_chargedHamiltonian a b J
      (gaugeInvariant G L L) (fun f hf ↦ by
        intro k g
        rw [← chargedHamiltonian_gaugeAct]
        congr 1
        exact funext fun g ↦ hf k g) hW0
    rw [chargedHamiltonian_of_mem_gaugeInvariant _ _ _ h1] at h3
    have h5 := h4 f hf
    rw [chargedHamiltonian_of_mem_gaugeInvariant _ _ _ hf] at h5
    exact (mul_le_mul_of_nonneg_right (hE f₀ h1 h2 E₀ h3)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h5
  have hψJ : ∀ k, chargedHamiltonian a b J (ψ k) = (ε k : ℂ) • ψ k := fun k ↦ by
    rw [chargedHamiltonian_of_mem_gaugeInvariant _ _ _ (hψ k).1, (hψ k).2]
  let W : Submodule ℂ ((TorusLink L L → G) → ℂ) :=
    { carrier := {f | ∀ k, dot (ψ k) f = 0}
      add_mem' := fun {f f'} h h' k ↦ by
        have h1 : dot (ψ k) (f + f') = dot (ψ k) f + dot (ψ k) f' := by
          simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
        rw [h1, h k, h' k, add_zero]
      zero_mem' := fun k ↦ by simp [dot]
      smul_mem' := fun z f h k ↦ by rw [dot_smul_right, h k, mul_zero] }
  by_cases hW0 : W = ⊥
  · have h1 : f = 0 := (Submodule.eq_bot_iff W).1 hW0 f hf
    subst h1
    simp [dot]
  obtain ⟨E₀, f₀, h1, h2, h3, h4⟩ := exists_lowest_chargedHamiltonian a b J W (fun f hf k ↦ by
    have h5 : dot ((ε k : ℂ) • ψ k) f = ε k * dot (ψ k) f := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_sum, mul_assoc]
    rw [← dot_chargedHamiltonian, hψJ, h5, hf k, mul_zero]) hW0
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)) (h4 f hf)
  -- the lowest eigenvector
  by_cases hinv : ∀ v, vertexMean v f₀ = f₀
  · have h5 := mem_gaugeInvariant_of_vertexMean hinv
    rw [chargedHamiltonian_of_mem_gaugeInvariant _ _ _ h5] at h3
    by_contra hcon
    have h6 := hB f₀ h5 E₀ h3 ((not_le.1 hcon).trans_le (min_le_left _ _))
    exact h2 (dot_self_eq_zero (dot_eq_zero_of_mem_span h1 h6))
  · push Not at hinv
    obtain ⟨v, hv⟩ := hinv
    refine (min_le_right _ _).trans ?_
    set z := f₀ - vertexMean v f₀ with hz
    have hz0 : z ≠ 0 := fun h ↦ hv (sub_eq_zero.1 h).symm
    have hzH : chargedHamiltonian a b J z = (E₀ : ℂ) • z := by
      have h5 : chargedHamiltonian a b J z = chargedHamiltonian a b J f₀ -
          chargedHamiltonian a b J (vertexMean v f₀) := map_sub (chargedLinear G L a b J) _ _
      have h6 : vertexMean v ((E₀ : ℂ) • f₀) = (E₀ : ℂ) • vertexMean v f₀ := by
        funext g
        simp only [vertexMean, Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact mul_left_comm _ _ _
      rw [h5, chargedHamiltonian_vertexMean, h3, h6, hz, smul_sub]
    have hzv : vertexMean v z = 0 := by
      have h5 : vertexMean v z = vertexMean v f₀ - vertexMean v (vertexMean v f₀) := by
        funext g
        simp only [vertexMean, hz, Pi.sub_apply, sum_sub_distrib, mul_sub]
      rw [h5, vertexMean_vertexMean, sub_self]
    have h6 : dot z (chargedHamiltonian a b J z) =
        dot z (gaugeHamiltonian a b z) + J * ∑ w, dot z (z - vertexMean w z) := by
      simp only [dot, chargedHamiltonian, mul_add, sum_add_distrib, Pi.sub_apply]
      congr 1
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [← mul_sum]
      ring
    have h7 : ∑ g, ‖z g‖ ^ 2 ≤ (∑ w, dot z (z - vertexMean w z)).re := by
      rw [Complex.re_sum]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun w _ ↦ dot_sub_vertexMean_nonneg w z)
        (mem_univ v))
      rw [hzv, sub_zero, dot_self_eq, Complex.ofReal_re]
    have h8 := hlow z
    have h9 := congrArg Complex.re h6
    rw [hzH, dot_smul_right, dot_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.add_re,
      Complex.re_ofReal_mul] at h9
    refine le_of_mul_le_mul_right ?_ (sum_sq_pos hz0)
    rw [h9, add_mul]
    exact add_le_add h8 (mul_le_mul_of_nonneg_left h7 hJ)

end LGT.AbelianPotts

end
