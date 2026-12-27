/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianStringTension
import LGTLean.Net.BoundedChargeCost
import LGTLean.Net.FewLinkTwists

/-!
# Two static charges in the gauge theory of a finite abelian group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, on the `L × L` torus, for a finite abelian
group `G`, as in `LGTLean/Examples/AbelianTopologicalOrder.lean`. For a character `ρ` and vertices
`x`, `y` the states with the static charges `ρ` at `x` and `ρ⁻¹` at `y` are the wave functions
that change by the factor `ρ(k_x) ρ(k_y)⁻¹` under the gauge transformation `k`
(`LGT.AbelianPotts.chargedStates`).

* `LGT.AbelianPotts.HasLinearPotential`: there are `σ > 0` and `C` such that on all large tori, for
  all `x`, `y` and all `ρ ≠ 1`, every energy of a state with these charges is at least
  `E₀ + σ |x - y| - C`, `E₀` the lowest energy of the gauge-invariant states.
* `LGT.AbelianPotts.HasBoundedPotential`: there is `C` such that on all large tori, for all `x`,
  `y`, `ρ`, there is a state with these charges and an energy of at most `E₀ + C`.
* `LGT.AbelianPotts.hasLinearPotential_of_badDecays`: **the potential is linear if in the dual Potts
  model bad chains of cells decay** (`LGT.SpaceTime.BadDecays`).
* `LGT.AbelianPotts.hasBoundedPotential_of_hasDecay`: **it is bounded if the dual clusters decay**
  (`LGT.SpaceTime.HasDecay`).
* `LGT.AbelianPotts.exists_charged_energy_le`: **on every torus, for all `a, b > 0`, there is a
  state with these charges and an energy of at most `E₀ + 2 a |x - y|`**, so the potential is never
  more than linear.

The distance is the larger one of the numbers of steps in the two directions
(`LGT.AbelianPotts.torusDist`).

*Proof.* Characters `η_e` of the links whose product at every vertex is the charge there turn
gauge-invariant functions into functions with these charges. So the duality map
(`LGT.AbelianPotts.dualMap`) times the phase `Π_e η_e(g_e)` maps the Potts model with the twists
`η` to the states with the charges. The flux of the twists at a square of the dual lattice is the
charge at the vertex inside. The rest is `LGT.SpaceTime.BadDecays.exists_charge_tension` and
`LGT.SpaceTime.HasDecay.exists_charge_bound`.
-/

open Finset Matrix Function

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts SpaceTime

/-! ### Charges and link characters -/

section Boundary

variable {K : Type*} [CommGroup K] {L : ℕ} [NeZero L]

/-- The charge of the characters `η` of the links at a vertex. -/
def boundaryCharge (η : TorusLink L L → K) (v : ZMod L × ZMod L) : K :=
  η (v, false) * η (v, true) / (η ((v.1 - 1, v.2), false) * η ((v.1, v.2 - 1), true))

/-- The charges `ρ` at `x` and `ρ⁻¹` at `y`. -/
def pairCharge (ρ : K) (x y v : ZMod L × ZMod L) : K :=
  (if v = x then ρ else 1) / if v = y then ρ else 1

theorem boundaryCharge_mul (η η' : TorusLink L L → K) (v : ZMod L × ZMod L) :
    boundaryCharge (η * η') v = boundaryCharge η v * boundaryCharge η' v := by
  simp only [boundaryCharge, Pi.mul_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (η (_, false)) (η' _), mul_div_mul_comm]

/-- One link. -/
theorem boundaryCharge_single (ρ : K) (x : ZMod L × ZMod L) (b : Bool) :
    boundaryCharge (Pi.mulSingle (x, b) ρ) = pairCharge ρ x
      (if b then (x.1, x.2 + 1) else (x.1 + 1, x.2)) := by
  funext v
  have h : ∀ e : TorusLink L L, (Pi.mulSingle (x, b) ρ : TorusLink L L → K) e =
      if e = (x, b) then ρ else 1 := fun e ↦ Pi.mulSingle_apply _ _ _
  have h1 : ((v.1 - 1, v.2) = x) ↔ v = (x.1 + 1, x.2) := by
    rw [Prod.ext_iff, Prod.ext_iff, sub_eq_iff_eq_add]
  have h2 : ((v.1, v.2 - 1) = x) ↔ v = (x.1, x.2 + 1) := by
    rw [Prod.ext_iff, Prod.ext_iff, sub_eq_iff_eq_add]
  cases b <;> simp [boundaryCharge, pairCharge, h, h1, h2]

/-- The distance of two vertices: the larger one of the numbers of steps in the two directions. -/
def torusDist (x y : ZMod L × ZMod L) : ℕ :=
  max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs

open scoped Classical in
/-- **A string**: every pair of charges is the boundary of characters of the links that are trivial
except on the links of a path from `x` to `y`. -/
theorem exists_boundaryCharge_card_le (ρ : K) (x y : ZMod L × ZMod L) :
    ∃ η : TorusLink L L → K, boundaryCharge η = pairCharge ρ x y ∧
      (univ.filter fun e ↦ η e ≠ 1).card ≤ 2 * torusDist x y := by
  let P : ZMod L × ZMod L → ZMod L × ZMod L → ℕ → Prop := fun x y n ↦
    ∃ η : TorusLink L L → K, boundaryCharge η = pairCharge ρ x y ∧
      (univ.filter fun e ↦ η e ≠ 1).card ≤ n
  have htrans : ∀ {x y z m n}, P x y m → P y z n → P x z (m + n) := by
    rintro x y z m n ⟨η, h, h1⟩ ⟨η', h', h1'⟩
    refine ⟨η * η', funext fun v ↦ ?_, (card_le_card fun e he ↦ ?_).trans
      ((card_union_le _ _).trans (add_le_add h1 h1'))⟩
    · rw [boundaryCharge_mul, h, h', pairCharge, pairCharge, pairCharge, div_mul_div_cancel]
    · by_contra h2
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h2
      exact (mem_filter.1 he).2 (by rw [Pi.mul_apply, h2.1, h2.2, mul_one])
  have hrefl : ∀ x, P x x 0 := fun x ↦
    ⟨1, funext fun v ↦ by simp [boundaryCharge, pairCharge], by simp⟩
  have hsymm : ∀ {x y n}, P x y n → P y x n := by
    rintro x y n ⟨η, h, h1⟩
    refine ⟨η⁻¹, funext fun v ↦ ?_, by simpa using h1⟩
    have h2 : boundaryCharge η⁻¹ v = (boundaryCharge η v)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← boundaryCharge_mul, inv_mul_cancel]
      simp [boundaryCharge]
    rw [h2, h, pairCharge, pairCharge, inv_div]
  have hlink : ∀ (x : ZMod L × ZMod L) (b : Bool),
      P x (if b then (x.1, x.2 + 1) else (x.1 + 1, x.2)) 1 := fun x b ↦ by
    refine ⟨Pi.mulSingle (x, b) ρ, boundaryCharge_single ρ x b, card_le_one.2 fun e he e' he' ↦ ?_⟩
    have key : ∀ e ∈ univ.filter fun e ↦ (Pi.mulSingle (x, b) ρ : TorusLink L L → K) e ≠ 1,
        e = (x, b) := fun e he ↦ by
      by_contra h
      exact (mem_filter.1 he).2 (Pi.mulSingle_eq_of_ne h _)
    rw [key e he, key e' he']
  have h1 : ∀ (n : ℕ) (x : ZMod L × ZMod L), P x (x.1 + n, x.2) n := fun n x ↦ by
    induction n with
    | zero => simpa using hrefl x
    | succ n ih => simpa [add_assoc] using htrans ih (hlink (x.1 + n, x.2) false)
  have h2 : ∀ (n : ℕ) (x : ZMod L × ZMod L), P x (x.1, x.2 + n) n := fun n x ↦ by
    induction n with
    | zero => simpa using hrefl x
    | succ n ih => simpa [add_assoc] using htrans ih (hlink (x.1, x.2 + n) true)
  -- the shorter way around the circle
  have key : ∀ a b : ZMod L, b = a + (a - b).valMinAbs.natAbs ∨ a = b + (a - b).valMinAbs.natAbs :=
    fun a b ↦ by
      have h3 : ((a - b).valMinAbs : ZMod L) = a - b := ZMod.coe_valMinAbs _
      rcases Int.natAbs_eq (a - b).valMinAbs with h | h
      · right
        rw [h, Int.cast_natCast] at h3
        rw [h3, add_sub_cancel]
      · left
        rw [h, Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg, neg_sub] at h3
        rw [h3, add_sub_cancel]
  have h3 : P x (y.1, x.2) (x.1 - y.1).valMinAbs.natAbs := by
    rcases key x.1 y.1 with h | h
    · have h4 := h1 (x.1 - y.1).valMinAbs.natAbs x
      rwa [← h] at h4
    · have h4 := h1 (x.1 - y.1).valMinAbs.natAbs (y.1, x.2)
      dsimp only at h4
      rw [← h] at h4
      exact hsymm h4
  have h4 : P (y.1, x.2) y (x.2 - y.2).valMinAbs.natAbs := by
    rcases key x.2 y.2 with h | h
    · have h4 := h2 (x.2 - y.2).valMinAbs.natAbs (y.1, x.2)
      dsimp only at h4
      rwa [← h] at h4
    · have h4 := h2 (x.2 - y.2).valMinAbs.natAbs y
      rw [← h] at h4
      exact hsymm h4
  obtain ⟨η, h5, h6⟩ := htrans h3 h4
  refine ⟨η, h5, h6.trans ?_⟩
  rw [torusDist, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- **Every pair of charges is the boundary of characters of the links.** -/
theorem exists_boundaryCharge (ρ : K) (x y : ZMod L × ZMod L) :
    ∃ η : TorusLink L L → K, boundaryCharge η = pairCharge ρ x y :=
  (exists_boundaryCharge_card_le ρ x y).imp fun _ h ↦ h.1

/-- The square of the dual lattice around a vertex. -/
def squareOf (v : ZMod L × ZMod L) : Fin 2 → ZMod L := ![v.1 - 1, v.2 - 1]

/-- The vertex in a square of the dual lattice. -/
def vertexOf (p : Fin 2 → ZMod L) : ZMod L × ZMod L := (p 0 + 1, p 1 + 1)

theorem vertexOf_squareOf (v : ZMod L × ZMod L) : vertexOf (squareOf v) = v := by
  simp [vertexOf, squareOf]

theorem squareOf_vertexOf (p : Fin 2 → ZMod L) : squareOf (vertexOf p) = p := by
  funext i
  fin_cases i <;> simp [vertexOf, squareOf]

/-- **The flux of the twists is the charge.** -/
theorem squareFlux_bondTwists (t : TorusLink L L → K) (p : Fin 2 → ZMod L) :
    squareFlux (bondTwists t) p = (boundaryCharge t (vertexOf p))⁻¹ := by
  have h1 : ∀ v : Fin 2 → ZMod L, bondTwists t (v, 0) = t ((v 0 + 1, v 1), true) := fun _ ↦ rfl
  have h2 : ∀ v : Fin 2 → ZMod L, bondTwists t (v, 1) = (t ((v 0, v 1 + 1), false))⁻¹ :=
    fun _ ↦ rfl
  simp only [squareFlux, h1, h2, boundaryCharge, vertexOf, add_sub_cancel_right]
  have h3 : (p + Pi.single 0 1 : Fin 2 → ZMod L) 0 = p 0 + 1 := by simp
  have h4 : (p + Pi.single 0 1 : Fin 2 → ZMod L) 1 = p 1 := by simp
  have h5 : (p + Pi.single 1 1 : Fin 2 → ZMod L) 0 = p 0 := by simp
  have h6 : (p + Pi.single 1 1 : Fin 2 → ZMod L) 1 = p 1 + 1 := by simp
  rw [h3, h4, h5, h6, inv_div]
  generalize t ((p 0 + 1, p 1), true) = A
  generalize t ((p 0 + 1, p 1 + 1), false) = B
  generalize t ((p 0, p 1 + 1), false) = C
  generalize t ((p 0 + 1, p 1 + 1), true) = D
  rw [div_eq_div_iff_mul_eq_mul]
  calc A * B⁻¹ * (B * D) = A * D := by rw [mul_assoc, inv_mul_cancel_left]
    _ = C * A * (C⁻¹ * D) := by rw [mul_comm C A, mul_assoc, mul_inv_cancel_left]

theorem boundaryCharge_seam (γ : K × K) (v : ZMod L × ZMod L) :
    boundaryCharge (seam γ) v = 1 := by
  simp only [boundaryCharge, seam, Bool.false_eq_true, ite_false, ite_true]
  rw [mul_comm, div_self']

end Boundary

variable {G : Type*} [CommGroup G] {L : ℕ} [NeZero L]

/-! ### The phase of the link characters -/

/-- The product of the characters `η e` of the link variables. -/
def chargePhase (η : TorusLink L L → Dual G) (g : TorusLink L L → G) : ℂ := ∏ e, chr (η e) (g e)

theorem chargePhase_ne_zero (η : TorusLink L L → Dual G) (g : TorusLink L L → G) :
    chargePhase η g ≠ 0 := prod_ne_zero_iff.2 fun _ _ ↦ chr_ne_zero _ _

/-- **The phase has the charges of `η`.** -/
theorem chargePhase_gaugeAct (η : TorusLink L L → Dual G) (k : ZMod L × ZMod L → G)
    (g : TorusLink L L → G) : chargePhase η (gaugeAct (Λ := rectangularTorus L L) k g) =
      (∏ v, chr (boundaryCharge η v) (k v)) * chargePhase η g := by
  have h1 : ∀ e : TorusLink L L, chr (η e) (gaugeAct (Λ := rectangularTorus L L) k g e) =
      chr (η e) (k e.1) * chr (η e) (k ((rectangularTorus L L).dst e))⁻¹ * chr (η e) (g e) :=
    fun e ↦ by
      rw [gaugeAct, chr_mul, chr_mul]
      ring
  have h2 : ∀ F : TorusLink L L → ℂ, ∏ e, F e = (∏ v, F (v, false)) * ∏ v, F (v, true) :=
      fun F ↦ by
    rw [Fintype.prod_prod_type_right, Fintype.prod_bool, mul_comm]
  have h3 : ∏ v : ZMod L × ZMod L, chr (η (v, false)) (k (v.1 + 1, v.2))⁻¹ =
      ∏ v : ZMod L × ZMod L, chr (η ((v.1 - 1, v.2), false)) (k v)⁻¹ :=
    Fintype.prod_equiv ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl _)) _ _ fun v ↦ by
      change _ = chr (η ((v.1 + 1 - 1, v.2), false)) _
      rw [add_sub_cancel_right]
      rfl
  have h4 : ∏ v : ZMod L × ZMod L, chr (η (v, true)) (k (v.1, v.2 + 1))⁻¹ =
      ∏ v : ZMod L × ZMod L, chr (η ((v.1, v.2 - 1), true)) (k v)⁻¹ :=
    Fintype.prod_equiv ((Equiv.refl _).prodCongr (Equiv.addRight (1 : ZMod L))) _ _ fun v ↦ by
      change _ = chr (η ((v.1, v.2 + 1 - 1), true)) _
      rw [add_sub_cancel_right]
      rfl
  have h5 : ∀ v, chr (boundaryCharge η v) (k v) = chr (η (v, false)) (k v) *
      chr (η (v, true)) (k v) * (chr (η ((v.1 - 1, v.2), false)) (k v)⁻¹ *
        chr (η ((v.1, v.2 - 1), true)) (k v)⁻¹) := fun v ↦ by
    rw [boundaryCharge, div_eq_mul_inv, mul_inv, mul_chr, mul_chr, mul_chr, inv_chr, inv_chr]
  simp only [chargePhase, h1, prod_mul_distrib]
  congr 1
  rw [h2, h2 fun e ↦ chr (η e) (k ((rectangularTorus L L).dst e))⁻¹]
  change _ * _ * ((∏ v : ZMod L × ZMod L, chr (η (v, false)) (k (v.1 + 1, v.2))⁻¹) *
    ∏ v : ZMod L × ZMod L, chr (η (v, true)) (k (v.1, v.2 + 1))⁻¹) = _
  rw [h3, h4]
  simp only [h5, prod_mul_distrib]

/-- The phases of the duality map with the characters of the links. -/
theorem chargePhase_mul_phase (η : TorusLink L L → Dual G) (γ : Dual G × Dual G)
    (s : ZMod L × ZMod L → Dual G) (g : TorusLink L L → G) :
    chargePhase η g * phase γ s g = ∏ e, chr (ratio s e * (seam γ e * η e)) (g e) := by
  rw [phase_eq, chargePhase, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [← mul_chr, mul_comm, mul_assoc]

/-! ### The states with charges -/

variable (L) in
/-- **The wave functions with the static charges `ρ` at `x` and `ρ⁻¹` at `y`.** -/
def chargedStates (ρ : Dual G) (x y : ZMod L × ZMod L) : Submodule ℂ ((TorusLink L L → G) → ℂ) where
  carrier := {f | ∀ k g, f (gaugeAct (Λ := rectangularTorus L L) k g) =
    chr ρ (k x) * chr ρ (k y)⁻¹ * f g}
  add_mem' h h' k g := by rw [Pi.add_apply, Pi.add_apply, h, h', mul_add]
  zero_mem' _ _ := (mul_zero _).symm
  smul_mem' c f h k g := by
    rw [Pi.smul_apply, Pi.smul_apply, h, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem prod_chr_pairCharge (ρ : Dual G) (x y : ZMod L × ZMod L) (k : ZMod L × ZMod L → G) :
    ∏ v, chr (pairCharge ρ x y v) (k v) = chr ρ (k x) * chr ρ (k y)⁻¹ := by
  have h1 : ∀ v, chr (pairCharge ρ x y v) (k v) =
      (if v = x then chr ρ (k v) else 1) * if v = y then chr ρ (k v)⁻¹ else 1 := fun v ↦ by
    rw [pairCharge, div_eq_mul_inv, mul_chr]
    split_ifs <;> simp [inv_chr]
  simp only [h1, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- Multiplication with the phase turns gauge-invariant functions into those with the charges. -/
theorem mem_chargedStates_iff {η : TorusLink L L → Dual G} {ρ : Dual G} {x y : ZMod L × ZMod L}
    (hη : boundaryCharge η = pairCharge ρ x y) {f : (TorusLink L L → G) → ℂ} :
    (fun g ↦ chargePhase η g * f g) ∈ chargedStates L ρ x y ↔ f ∈ gaugeInvariant G L L := by
  refine forall₂_congr fun k g ↦ ?_
  have h1 := chargePhase_gaugeAct η k g
  rw [hη, prod_chr_pairCharge] at h1
  dsimp only
  have h2 : chr ρ (k x) * chr ρ (k y)⁻¹ * chargePhase η g ≠ 0 := by
    rw [← h1]; exact chargePhase_ne_zero _ _
  rw [h1, ← mul_assoc]
  exact mul_right_inj' h2

variable [Fintype G] [DecidableEq G]

/-- **The duality map with charges.** -/
def chargedMap (η : TorusLink L L → Dual G) (γ : Dual G × Dual G) :
    ((ZMod L × ZMod L → Dual G) → ℂ) →ₗ[ℂ] ((TorusLink L L → G) → ℂ) where
  toFun φ g := chargePhase η g * dualMap γ φ g
  map_add' φ φ' := by
    funext g
    rw [map_add, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' c φ := by
    funext g
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    rfl

theorem chargedMap_apply (η : TorusLink L L → Dual G) (γ : Dual G × Dual G)
    (φ : (ZMod L × ZMod L → Dual G) → ℂ) (g : TorusLink L L → G) :
    chargedMap η γ φ g = chargePhase η g * dualMap γ φ g := rfl

/-- **The electric term.** -/
theorem chargedMap_linkProj (η : TorusLink L L → Dual G) (γ : Dual G × Dual G) (e : TorusLink L L)
    (φ : (ZMod L × ZMod L → Dual G) → ℂ) (g : TorusLink L L → G) :
    chargedMap η γ (linkProj (seam γ * η) e φ) g =
      (Fintype.card G : ℂ)⁻¹ * ∑ h, chargedMap η γ φ (update g e h) := by
  classical
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : ∀ s h, chargePhase η (update g e h) * phase γ s (update g e h) =
      chargePhase η g * phase γ s g * chr (ratio s e * (seam γ e * η e)) (h * (g e)⁻¹) :=
    fun s h ↦ by
      rw [chargePhase_mul_phase, chargePhase_mul_phase, ← mul_prod_erase univ _ (mem_univ e),
        ← mul_prod_erase univ (fun e ↦ chr (ratio s e * (seam γ e * η e)) (g e)) (mem_univ e),
        update_self, prod_congr rfl fun e' he' ↦ by rw [update_of_ne (ne_of_mem_erase he')],
        chr_mul _ h]
      linear_combination -(chr (ratio s e * (seam γ e * η e)) h *
        ∏ e' ∈ univ.erase e, chr (ratio s e' * (seam γ e' * η e')) (g e')) *
          chr_mul_chr_inv (ratio s e * (seam γ e * η e)) (g e)
  have h1 : ∀ s, ∑ h, chargePhase η (update g e h) * phase γ s (update g e h) =
      if ratio s e * (seam γ * η : TorusLink L L → Dual G) e = 1 then
        (Fintype.card G : ℂ) * (chargePhase η g * phase γ s g) else 0 := fun s ↦ by
    simp only [h0, ← mul_sum]
    rw [show ∑ h, chr (ratio s e * (seam γ e * η e)) (h * (g e)⁻¹) =
      ∑ h, chr (ratio s e * (seam γ e * η e)) h from
        Fintype.sum_equiv (Equiv.mulRight (g e)⁻¹) _ _ fun _ ↦ rfl, sum_chr, Pi.mul_apply]
    split_ifs
    · ring
    · rw [mul_zero]
  simp only [chargedMap_apply, dualMap_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sum]
  have h2 : ∑ h, chargePhase η (update g e h) * (φ s * phase γ s (update g e h)) =
      φ s * ∑ h, chargePhase η (update g e h) * phase γ s (update g e h) := by
    rw [mul_sum]
    exact sum_congr rfl fun h _ ↦ by ring
  rw [h2, h1, linkProj_apply]
  split_ifs
  · field_simp
  · simp

/-- **The duality map with charges intertwines the Hamiltonians.** -/
theorem gaugeHamiltonian_chargedMap (η : TorusLink L L → Dual G) (γ : Dual G × Dual G) (a b : ℂ)
    (φ : (ZMod L × ZMod L → Dual G) → ℂ) : gaugeHamiltonian a b (chargedMap η γ φ) =
      chargedMap η γ (linkHamiltonian (seam γ * η) a b φ) := by
  funext g
  have h1 : linkHamiltonian (seam γ * η) a b φ =
      a • ∑ e, (φ - linkProj (seam γ * η) e φ) + b • ∑ p, (φ - siteMean p φ) := by
    funext s
    rw [linkHamiltonian_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
  have h2 : ∀ p, chargedMap η γ (siteMean p φ) g =
      if flux (torusPlaquettes L L) g p = 1 then chargedMap η γ φ g else 0 := fun p ↦ by
    rw [chargedMap_apply, chargedMap_apply, dualMap_siteMean]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [h1, map_add, map_smul, map_smul, map_sum, map_sum]
  simp only [map_sub, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul,
    chargedMap_linkProj, h2, gaugeHamiltonian]

/-- The parts of a sum in different flux sectors. -/
theorem eq_zero_of_sum_fluxSector {u : Dual G × Dual G → (TorusLink L L → G) → ℂ}
    (hu : ∀ γ, u γ ∈ fluxSector L L γ) (h : ∑ γ, u γ = 0) (γ : Dual G × Dual G) : u γ = 0 := by
  classical
  refine dot_self_eq_zero ?_
  have h1 : dot (u γ) (∑ γ', u γ') = ∑ γ', dot (u γ) (u γ') := by
    simp only [dot, Finset.sum_apply, mul_sum]
    exact sum_comm
  rw [h, sum_eq_single γ (fun γ' _ hγ ↦ dot_eq_zero_of_ne hγ.symm (hu γ) (hu γ'))
    fun h ↦ (h (mem_univ _)).elim] at h1
  rw [← h1]
  simp [dot]

/-- **An eigenvector with charges gives an eigenvalue of a Potts matrix with twists.** -/
theorem exists_eigenvalue_of_charged {η : TorusLink L L → Dual G} {ρ : Dual G}
    {x y : ZMod L × ZMod L} (hη : boundaryCharge η = pairCharge ρ x y) {a b : ℝ}
    {f : (TorusLink L L → G) → ℂ} (hf : f ∈ chargedStates L ρ x y) (hf0 : f ≠ 0) {z : ℂ}
    (hz : gaugeHamiltonian (a : ℂ) (b : ℂ) f = z • f) :
    ∃ (γ : Dual G × Dual G) (i : (Fin 2 → ZMod L) → Dual G), z = (((2 * a + b) * L ^ 2 -
      (isHermitian_linkMatrix (bondTwists (seam γ * η)) a b).eigenvalues i : ℝ) : ℂ) := by
  -- a gauge-invariant function
  set f₀ : (TorusLink L L → G) → ℂ := fun g ↦ (chargePhase η g)⁻¹ * f g with hf₀
  have hff : f = fun g ↦ chargePhase η g * f₀ g := funext fun g ↦ by
    simp only [hf₀, mul_inv_cancel_left₀ (chargePhase_ne_zero η g)]
  have hinv : f₀ ∈ gaugeInvariant G L L := (mem_chargedStates_iff hη).1 (hff ▸ hf)
  choose φ hφ hφf using fun γ ↦ exists_dualMap_eq (sectorPart_mem γ hinv)
  have hsum : f = ∑ γ, chargedMap η γ (φ γ) := by
    funext g
    rw [hff, Finset.sum_apply]
    simp only [chargedMap_apply, hφf, ← mul_sum]
    conv_lhs => rw [← sum_sectorPart f₀, Finset.sum_apply]
  -- the equation in every sector
  have hsec : ∀ γ, linkHamiltonian (seam γ * η) (a : ℂ) (b : ℂ) (φ γ) = z • φ γ := by
    have h1 : ∑ γ, dualMap γ (linkHamiltonian (seam γ * η) (a : ℂ) (b : ℂ) (φ γ) - z • φ γ) =
        0 := by
      funext g
      refine (mul_eq_zero.1 ?_).resolve_left (chargePhase_ne_zero η g)
      have h2 : gaugeHamiltonian (a : ℂ) (b : ℂ) f =
          ∑ γ, gaugeHamiltonian (a : ℂ) (b : ℂ) (chargedMap η γ (φ γ)) := by
        rw [hsum]
        simp only [← gaugeHamiltonianLinear_apply, map_sum]
      rw [hz] at h2
      have h3 := congrFun h2 g
      conv_lhs at h3 => rw [hsum]
      simp only [gaugeHamiltonian_chargedMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        chargedMap_apply] at h3
      rw [Finset.sum_apply, mul_sum]
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        sum_sub_distrib]
      rw [← h3, mul_sum, sub_eq_zero]
      exact sum_congr rfl fun γ _ ↦ by ring
    intro γ
    have h2 := eq_zero_of_sum_fluxSector (fun γ ↦ dualMap_mem_fluxSector γ _) h1 γ
    have h3 := dualMap_injOn γ (Submodule.sub_mem _ (linkHamiltonian_mem_invariant _ _ _ (hφ γ))
      (Submodule.smul_mem _ z (hφ γ))) (Submodule.zero_mem _) (h2.trans (map_zero _).symm)
    exact sub_eq_zero.1 h3
  obtain ⟨γ, hγ⟩ : ∃ γ, φ γ ≠ 0 := by
    by_contra! h
    refine hf0 ?_
    rw [hsum]
    exact sum_eq_zero fun γ _ ↦ by rw [h γ, map_zero]
  refine ⟨γ, ?_⟩
  have h2 : (fun s ↦ φ γ (configEquiv (Dual G) L s)) ≠ 0 := fun h ↦ hγ (funext fun t ↦ by
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
    exact congrFun h s)
  have h3 : (linkMatrix (bondTwists (seam γ * η)) a b).map ((↑) : ℝ → ℂ) *ᵥ
      (fun s ↦ φ γ (configEquiv (Dual G) L s)) =
        ((((2 * a + b) * L ^ 2 : ℝ) : ℂ) - z) • fun s ↦ φ γ (configEquiv (Dual G) L s) := by
    funext s
    rw [linkMatrix_mulVec, hsec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul]
  obtain ⟨i, h4, -⟩ :=
    (isHermitian_linkMatrix (bondTwists (seam γ * η)) a b).eq_eigenvalue_of_complex h2 h3
  refine ⟨i, ?_⟩
  rw [Complex.ofReal_sub, ← h4, sub_sub_cancel]

/-- **The largest eigenvalue of a Potts matrix with twists gives a state with charges.** -/
theorem exists_charged_eigenvector {η : TorusLink L L → Dual G} {ρ : Dual G}
    {x y : ZMod L × ZMod L} (hη : boundaryCharge η = pairCharge ρ x y) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : ∃ i₁,
      (∀ i, (isHermitian_linkMatrix (bondTwists (seam 1 * η)) a b).eigenvalues i ≤
        (isHermitian_linkMatrix (bondTwists (seam 1 * η)) a b).eigenvalues i₁) ∧
      ∃ f ∈ chargedStates L ρ x y, f ≠ 0 ∧ gaugeHamiltonian (a : ℂ) (b : ℂ) f =
        (((2 * a + b) * L ^ 2 -
          (isHermitian_linkMatrix (bondTwists (seam 1 * η)) a b).eigenvalues i₁ : ℝ) : ℂ) • f := by
  set t : TorusLink L L → Dual G := seam 1 * η with ht
  set hM := isHermitian_linkMatrix (bondTwists t) a b
  let π : Dual G →* Equiv.Perm ((Fin 2 → ZMod L) → Dual G) :=
    { toFun := fun k ↦ Equiv.piCongrRight fun _ ↦ Equiv.mulLeft k
      map_one' := by ext s v; simp
      map_mul' := fun k k' ↦ by ext s v; simp [mul_assoc] }
  obtain ⟨w, i₁, hw0, hw, hi₁, hw1⟩ := hM.exists_invariant_top
    (fun U U' h ↦ linkMatrix_nonneg _ hb h) π fun k U U' ↦ linkMatrix_mul _ a b k U U'
  refine ⟨i₁, hi₁, ?_⟩
  set φ : (ZMod L × ZMod L → Dual G) → ℂ := fun t ↦ (w ((configEquiv (Dual G) L).symm t) : ℂ)
    with hφ
  have hφJ : ∀ s, φ (configEquiv (Dual G) L s) = (w s : ℂ) := fun s ↦ by
    simp only [hφ, Equiv.symm_apply_apply]
  have hinv : φ ∈ invariant (Dual G) L L := fun k t ↦ by
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
    have h3 : (fun v ↦ k * configEquiv (Dual G) L s v) =
        configEquiv (Dual G) L fun v ↦ k * s v := rfl
    rw [h3, hφJ, hφJ]
    exact congrArg _ (hw k s)
  have hH : linkHamiltonian t (a : ℂ) (b : ℂ) φ =
      (((2 * a + b) * L ^ 2 - hM.eigenvalues i₁ : ℝ) : ℂ) • φ := by
    funext u
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective u
    have h1 := linkMatrix_mulVec t a b φ s
    have h2 : ((linkMatrix (bondTwists t) a b).map ((↑) : ℝ → ℂ) *ᵥ
        fun s ↦ φ (configEquiv (Dual G) L s)) s = (hM.eigenvalues i₁ : ℂ) * w s := by
      simp only [hφJ]
      have h4 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hw1 s)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h4 ⊢
      push_cast at h4
      exact h4
    rw [h2] at h1
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, sub_mul, hφJ]
    rw [hφJ] at h1
    linear_combination h1
  refine ⟨chargedMap η 1 φ, (mem_chargedStates_iff hη).2 (dualMap_mem_fluxSector 1 φ).1,
    fun h ↦ hw0 ?_, ?_⟩
  · have h1 : φ = 0 := dualMap_injOn 1 hinv (Submodule.zero_mem _) (by
      rw [map_zero]
      funext g
      exact (mul_eq_zero.1 (congrFun h g)).resolve_left (chargePhase_ne_zero η g))
    funext s
    have h2 := congrFun h1 (configEquiv (Dual G) L s)
    rw [hφJ] at h2
    exact Complex.ofReal_eq_zero.1 h2
  · rw [gaugeHamiltonian_chargedMap, ← ht, hH, map_smul]

/-! ### The potential -/

theorem siteDist_squareOf (x y : ZMod L × ZMod L) :
    siteDist (squareOf x) (squareOf y) = torusDist x y := by
  have h : ∀ f : Fin 2 → ℕ, univ.sup f = max (f 0) (f 1) := fun f ↦ by
    simp [Fin.univ_succ]
  rw [siteDist, h, torusDist]
  simp [squareOf]

variable (G) in
/-- `E₀` is the lowest energy of the gauge-invariant states. -/
def IsLowestEnergy (L : ℕ) [NeZero L] (a b E₀ : ℝ) : Prop :=
  (∃ ψ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical, ψ ≠ 0 ∧
    projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b ψ = (E₀ : ℂ) • ψ) ∧
  ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical, ∀ z : ℂ, φ ≠ 0 →
    projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = z • φ → E₀ ≤ z.re

variable (G) in
/-- **A linear potential between two static charges.** See the module docstring. -/
def HasLinearPotential (a b : ℝ) : Prop :=
  ∃ σ C : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ E₀ : ℝ, IsLowestEnergy G L a b E₀ ∧
    ∀ (x y : ZMod L × ZMod L) (ρ : Dual G), ρ ≠ 1 → ∀ (φ : TorusState G L L) (z : ℂ), φ ≠ 0 →
      groupFun G _ _ φ ∈ chargedStates L ρ x y →
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = z • φ →
        E₀ + σ * torusDist x y - C ≤ z.re

variable (G) in
/-- **A bounded potential between two static charges.** See the module docstring. -/
def HasBoundedPotential (a b : ℝ) : Prop :=
  ∃ (C : ℝ) (L₀ : ℕ), ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ E₀ : ℝ, IsLowestEnergy G L a b E₀ ∧
    ∀ (x y : ZMod L × ZMod L) (ρ : Dual G), ∃ (E : ℝ) (φ : TorusState G L L), φ ≠ 0 ∧
      groupFun G _ _ φ ∈ chargedStates L ρ x y ∧
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = (E : ℂ) • φ ∧
        E ≤ E₀ + C

theorem projectionHamiltonian_mul (r a b : ℝ) (φ : TorusState G L L) :
    projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) ((r * a : ℝ) : ℂ)
      ((r * b : ℝ) : ℂ) φ = (r : ℂ) •
        projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ := by
  rw [projectionHamiltonian_eq, projectionHamiltonian_eq]
  push_cast
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]

/-- An eigenvector for a multiple of the Hamiltonian. -/
theorem eigenvector_of_mul {a b r E : ℝ} (hr : 0 < r) {φ : TorusState G L L}
    (h : projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) ((r * a : ℝ) : ℂ)
      ((r * b : ℝ) : ℂ) φ = (E : ℂ) • φ) :
    projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ =
      ((E / r : ℝ) : ℂ) • φ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [projectionHamiltonian_mul] at h
  have h1 := congrArg ((r : ℂ)⁻¹ • ·) h
  simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at h1
  rw [h1]
  congr 1
  push_cast
  field_simp

theorem IsLowestEnergy.of_mul {a b r E₀ : ℝ} (hr : 0 < r)
    (h : IsLowestEnergy G L (r * a) (r * b) E₀) : IsLowestEnergy G L a b (E₀ / r) := by
  obtain ⟨⟨ψ, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨ψ, h1, h2, eigenvector_of_mul hr h3⟩, fun φ hφ z h0 hz ↦ ?_⟩
  have h5 := h4 φ hφ (r * z) h0 (by rw [projectionHamiltonian_mul, hz, smul_smul])
  rw [Complex.re_ofReal_mul] at h5
  rwa [div_le_iff₀ hr, mul_comm]

theorem HasLinearPotential.of_mul {a b r : ℝ} (hr : 0 < r)
    (H : HasLinearPotential G (r * a) (r * b)) : HasLinearPotential G a b := by
  obtain ⟨σ, C, hσ, L₀, h⟩ := H
  refine ⟨σ / r, C / r, by positivity, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, h1, h2⟩ := h L hL
  refine ⟨E₀ / r, h1.of_mul hr, fun x y ρ hρ φ z h0 hφ hz ↦ ?_⟩
  have h3 := h2 x y ρ hρ φ (r * z) h0 hφ (by rw [projectionHamiltonian_mul, hz, smul_smul])
  rw [Complex.re_ofReal_mul] at h3
  have h4 : E₀ / r + σ / r * torusDist x y - C / r = (E₀ + σ * torusDist x y - C) / r := by ring
  rw [h4, div_le_iff₀ hr, mul_comm z.re]
  exact h3

theorem HasBoundedPotential.of_mul {a b r : ℝ} (hr : 0 < r)
    (H : HasBoundedPotential G (r * a) (r * b)) : HasBoundedPotential G a b := by
  obtain ⟨C, L₀, h⟩ := H
  refine ⟨C / r, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, h1, h2⟩ := h L hL
  refine ⟨E₀ / r, h1.of_mul hr, fun x y ρ ↦ ?_⟩
  obtain ⟨E, φ, h3, h4, h5, h6⟩ := h2 x y ρ
  refine ⟨E / r, φ, h3, h4, eigenvector_of_mul hr h5, ?_⟩
  rw [← add_div]
  exact div_le_div_of_nonneg_right h6 hr.le

/-- **The lowest energy without charges.** -/
theorem exists_isLowestEnergy (L : ℕ) [NeZero L] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ i₁, (∀ i, (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i ≤
        (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i₁) ∧
      IsLowestEnergy G L a b ((2 * a + b) * L ^ 2 -
        (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i₁) := by
  obtain ⟨i₁, hi₁, ψ, h1, h2, h3⟩ := exists_lowest_without_flux (G := G) L a hb.le
  refine ⟨i₁, hi₁, ⟨ψ, mem_physical_iff.2 h2.1, h1, h3⟩, fun φ hφ z h0 hz ↦ ?_⟩
  -- a state without charges
  have hη : boundaryCharge (1 : TorusLink L L → Dual G) = pairCharge 1 0 0 := by
    funext v
    simp [boundaryCharge, pairCharge]
  obtain ⟨γ, i, h4⟩ := exists_eigenvalue_of_charged hη (a := a) (b := b)
    (f := groupFun G _ _ φ) (fun k g ↦ by
      rw [one_chr, one_chr, one_mul, one_mul]
      exact mem_physical_iff.1 hφ k g) (fun h ↦ h0 ((LinearEquiv.map_eq_zero_iff _).1 h))
    (z := z) (by rw [← groupFun_projectionHamiltonian, hz, map_smul])
  rw [h4, Complex.ofReal_re]
  linarith [eigenvalue_link_le (bondTwists (seam γ * (1 : TorusLink L L → Dual G))) ha hb hi₁ i]

/-- The twists for a pair of charges. -/
theorem squareFlux_of_pair {η : TorusLink L L → Dual G} {ρ : Dual G} {x y : ZMod L × ZMod L}
    (hη : boundaryCharge η = pairCharge ρ x y) (γ : Dual G × Dual G) (p : Fin 2 → ZMod L) :
    squareFlux (bondTwists (seam γ * η)) p = (pairCharge ρ x y (vertexOf p))⁻¹ := by
  rw [squareFlux_bondTwists, boundaryCharge_mul, boundaryCharge_seam, one_mul, hη]

theorem squareFlux_eq_one {η : TorusLink L L → Dual G} {ρ : Dual G} {x y : ZMod L × ZMod L}
    (hη : boundaryCharge η = pairCharge ρ x y) (γ : Dual G × Dual G) (p : Fin 2 → ZMod L)
    (h1 : p ≠ squareOf x) (h2 : p ≠ squareOf y) : squareFlux (bondTwists (seam γ * η)) p = 1 := by
  have h : ∀ x, p ≠ squareOf x → vertexOf p ≠ x := fun x h h' ↦ h (by rw [← h', squareOf_vertexOf])
  rw [squareFlux_of_pair hη, pairCharge, ite_eq_right (h x h1), ite_eq_right (h y h2), div_one,
    inv_one]

/-- **A linear potential where the bad chains of the dual model decay**, in the unit of time
`s = 1`. -/
theorem hasLinearPotential_of_badDecays_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) :
    HasLinearPotential G a b := by
  set t := Real.log (a / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
  refine HasLinearPotential.of_mul (r := Real.exp (-t)) (Real.exp_pos _) ?_
  have h4 : Real.exp (-t) * a = b * Real.exp t := by
    have h5 : a = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
    rw [h5, Real.exp_neg]
    field_simp
  rw [h4, mul_comm _ b]
  obtain ⟨σ, C, hσ, L₀, h⟩ := H.exists_charge_tension hb hb
  refine ⟨σ, max C 0, hσ, L₀, fun L _ hL ↦ ?_⟩
  have hu0 : 0 < b * Real.exp t := mul_pos hb (Real.exp_pos _)
  have hw0 : 0 < b * Real.exp (-t) := mul_pos hb (Real.exp_pos _)
  obtain ⟨i₁, hi₁, hE⟩ := exists_isLowestEnergy (G := G) L hu0 hw0
  refine ⟨_, hE, fun x y ρ hρ φ z h0 hφ hz ↦ ?_⟩
  obtain ⟨η, hη⟩ := exists_boundaryCharge ρ x y
  obtain ⟨γ, i, h5⟩ := exists_eigenvalue_of_charged hη hφ
    (fun h ↦ h0 ((LinearEquiv.map_eq_zero_iff _).1 h))
    (by rw [← groupFun_projectionHamiltonian, hz, map_smul])
  rw [h5, Complex.ofReal_re]
  by_cases hxy : x = y
  · -- no charges
    subst hxy
    have h6 := eigenvalue_link_le (bondTwists (seam γ * η)) hu0 hw0 hi₁ i
    have h7 : torusDist x x = 0 := by simp [torusDist]
    rw [h7, Nat.cast_zero, mul_zero]
    linarith [le_max_right C 0]
  · have h6 := h L hL (bondTwists (seam γ * η)) (squareOf x) (squareOf y) (by
      rw [squareFlux_of_pair hη, vertexOf_squareOf, pairCharge, ite_eq_left rfl, ite_eq_right hxy,
        div_one]
      exact inv_ne_one.2 hρ) (squareFlux_eq_one hη γ) _ hi₁ i
    rw [siteDist_squareOf] at h6
    linarith [le_max_left C 0]

/-- **A linear potential where the bad chains of the dual model decay.** See the module
docstring. -/
theorem hasLinearPotential_of_badDecays {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b) (Real.log (a / b) / 2)) :
    HasLinearPotential G a b := by
  refine HasLinearPotential.of_mul hs (hasLinearPotential_of_badDecays_one (mul_pos hs ha)
    (mul_pos hs hb) ?_)
  rwa [mul_div_mul_left _ _ hs.ne']

/-- **A state with charges from an eigenvalue with twists.** -/
theorem exists_charged_energy_of_eigenvalue {η : TorusLink L L → Dual G} {ρ : Dual G}
    {x y : ZMod L × ZMod L} (hη : boundaryCharge η = pairCharge ρ x y) (a : ℝ) {b E : ℝ}
    (hb : 0 ≤ b) {j : (Fin 2 → ZMod L) → Dual G}
    (hj : (2 * a + b) * L ^ 2 -
      (isHermitian_linkMatrix (bondTwists (seam 1 * η)) a b).eigenvalues j ≤ E) :
    ∃ (E' : ℝ) (φ : TorusState G L L), φ ≠ 0 ∧ groupFun G _ _ φ ∈ chargedStates L ρ x y ∧
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = (E' : ℂ) • φ ∧
        E' ≤ E := by
  obtain ⟨i₂, hi₂, f, hf, hf0, hfH⟩ := exists_charged_eigenvector hη a hb
  set F := groupFun G (ZMod L × ZMod L) (TorusLink L L) with hF
  refine ⟨(2 * a + b) * L ^ 2 -
    (isHermitian_linkMatrix (bondTwists (seam 1 * η)) a b).eigenvalues i₂, F.symm f,
    fun h ↦ hf0 ?_, ?_, F.injective ?_, ?_⟩
  · exact (LinearEquiv.map_eq_zero_iff F.symm).1 h
  · rwa [hF, LinearEquiv.apply_symm_apply]
  · rw [hF, groupFun_projectionHamiltonian, map_smul, LinearEquiv.apply_symm_apply, hfH]
  · linarith [hi₂ j]

/-- **A bounded potential where the dual clusters decay.** See the module docstring. -/
theorem hasBoundedPotential_of_hasDecay {a b c : ℝ} (H : HasDecay (Dual G) 2 a b c) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : HasBoundedPotential G a b := by
  obtain ⟨C, L₀, h⟩ := H.exists_charge_bound hc ha hb
  refine ⟨C, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨i₁, hi₁, hE⟩ := exists_isLowestEnergy (G := G) L ha hb
  refine ⟨_, hE, fun x y ρ ↦ ?_⟩
  obtain ⟨η, hη⟩ := exists_boundaryCharge ρ x y
  obtain ⟨j, hj⟩ := h L hL (bondTwists (seam 1 * η)) (squareOf x) (squareOf y)
    (squareFlux_eq_one hη 1) i₁
  exact exists_charged_energy_of_eigenvalue hη a hb.le (j := j) (by linarith)

/-- The number of the twisted bonds of the dual lattice is that of the links. -/
theorem card_bondTwists_ne_one {K : Type*} [CommGroup K] [DecidableEq K] (t : TorusLink L L → K) :
    (univ.filter fun e ↦ bondTwists t e ≠ 1).card ≤ (univ.filter fun e ↦ t e ≠ 1).card := by
  refine card_le_card_of_injOn (fun e ↦ if e.2 = 0 then ((e.1 0 + 1, e.1 1), true) else
    ((e.1 0, e.1 1 + 1), false)) (fun e he ↦ ?_) fun e _ e' _ h ↦ ?_
  · have h1 := (mem_filter.1 he).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    unfold bondTwists at h1
    beta_reduce
    split_ifs at h1 ⊢
    · exact h1
    · exact fun h ↦ h1 (by rw [h, inv_one])
  · obtain ⟨v, k⟩ := e
    obtain ⟨v', k'⟩ := e'
    have h2 : ∀ {v v' : Fin 2 → ZMod L}, v 0 = v' 0 → v 1 = v' 1 → v = v' := fun h3 h4 ↦ by
      funext i
      fin_cases i
      exacts [h3, h4]
    fin_cases k <;> fin_cases k' <;> simp at h ⊢
    · exact h2 h.1 h.2
    · exact h2 h.1 h.2

variable (G) in
/-- **The potential grows at most linearly**, for all `a, b > 0`, on every torus and for every
finite abelian group: two static charges at the distance `r` have a state with an energy of at most
`E₀ + 2 a r`. The state of lowest energy with a string of flux along a path from `x` to `y` has a
mean energy that is at most `a` higher for each link of the path. -/
theorem exists_charged_energy_le (L : ℕ) [NeZero L] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ E₀ : ℝ, IsLowestEnergy G L a b E₀ ∧ ∀ (x y : ZMod L × ZMod L) (ρ : Dual G),
      ∃ (E : ℝ) (φ : TorusState G L L), φ ≠ 0 ∧ groupFun G _ _ φ ∈ chargedStates L ρ x y ∧
        projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = (E : ℂ) • φ ∧
          E ≤ E₀ + 2 * a * torusDist x y := by
  classical
  obtain ⟨i₁, hi₁, hE⟩ := exists_isLowestEnergy (G := G) L ha hb
  refine ⟨_, hE, fun x y ρ ↦ ?_⟩
  obtain ⟨η, hη, hcard⟩ := exists_boundaryCharge_card_le ρ x y
  obtain ⟨j, hj⟩ := exists_eigenvalue_ge_of_card (bondTwists (seam 1 * η)) ha.le b i₁
  refine exists_charged_energy_of_eigenvalue hη a hb.le (j := j) ?_
  have h1 : (seam (1 : Dual G × Dual G) : TorusLink L L → Dual G) * η = η := by
    funext e
    simp [seam]
  have h2 : ((univ.filter fun e ↦ bondTwists (seam 1 * η) e ≠ 1).card : ℝ) ≤
      2 * torusDist x y := by
    rw [h1]
    refine le_trans (Nat.cast_le.2 (card_bondTwists_ne_one η)) ?_
    refine le_trans (Nat.cast_le.2 (le_trans (le_of_eq ?_) hcard)) (by push_cast; exact le_rfl)
    congr!
  nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]

/-- **The two kinds of potential exclude each other**, for a nontrivial group. -/
theorem HasBoundedPotential.not_hasLinearPotential [Nontrivial G] {a b : ℝ}
    (H : HasBoundedPotential G a b) : ¬HasLinearPotential G a b := by
  rintro ⟨σ, C, hσ, L₀, h⟩
  obtain ⟨C', L₁, h'⟩ := H
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + C') / σ)
  set L := max (max L₀ L₁) (2 * n + 1) with hL
  have hL1 : 2 * n + 1 ≤ L := le_max_right _ _
  have : NeZero L := ⟨by omega⟩
  obtain ⟨E₀, ⟨⟨ψ, h1, h2, h3⟩, h4⟩, h5⟩ := h L ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨E₁, ⟨-, h4'⟩, h5'⟩ := h' L ((le_max_right _ _).trans (le_max_left _ _))
  have hE : E₁ ≤ E₀ := by simpa using h4' ψ h1 _ h2 h3
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Dual G, ρ ≠ 1 := by
    have h6 : 1 < Fintype.card (Dual G) := by
      rw [card_dual]
      exact Fintype.one_lt_card
    have := Fintype.one_lt_card_iff_nontrivial.1 h6
    exact exists_ne 1
  obtain ⟨E, φ, h6, h7, h8, h9⟩ := h5' ((n : ZMod L), 0) 0 ρ
  have h10 := h5 _ _ ρ hρ φ E h6 h7 h8
  have h11 : n ≤ torusDist ((n : ZMod L), 0) (0 : ZMod L × ZMod L) := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [Prod.fst_zero, sub_zero]
    exact (natAbs_valMinAbs_natCast_le n (by omega)).symm
  have h12 : (n : ℝ) ≤ torusDist ((n : ZMod L), 0) (0 : ZMod L × ZMod L) := Nat.cast_le.2 h11
  rw [Complex.ofReal_re] at h10
  rw [div_lt_iff₀ hσ] at hn
  nlinarith

end LGT.AbelianPotts

end
