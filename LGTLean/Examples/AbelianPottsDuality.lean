/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusTopologicalDegeneracy
import LGTLean.Models.PureGauge.ProjectionHamiltonian
import LGTLean.Net.TwistedPotts

/-!
# The gauge theory of a finite abelian group on the torus and the Potts model with twists

Let `G` be a finite abelian group with the group `Ĝ` of characters (`LGT.AbelianPotts.Dual`), and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`

on the `M × N` torus, `P_e` the projection of a link on zero flux and `Q_p` that on trivial holonomy
(`LGT.GroupElement.projectionHamiltonian`). For `γ ∈ Ĝ × Ĝ` let `H_γ` be the Potts Hamiltonian of
the group `Ĝ` with the twist `γ`, on the functions of spins `s p ∈ Ĝ` at the plaquettes
(`LGT.TwistedPotts.hamiltonian`). The duality map is

`(D_γ φ)(g) = Σ_s φ(s) ∏_p s_p(flux of g at p) · γ₁(w₁(g)) γ₂(w₂(g))`,

`w₁`, `w₂` the holonomies along the row and the column through the origin.

* `LGT.AbelianPotts.duality`: **`H D_γ = D_γ H_γ`; `D_γ` is injective on the functions that are
  invariant under the global group `Ĝ`; and its range is the flux sector `γ`**, that is the
  gauge-invariant states on which the 't Hooft loops along the two directions act by the characters
  `γ` (`LGT.AbelianPotts.fluxSector`).
* `LGT.AbelianPotts.dot_dualMap`: on these functions `D_γ` preserves the scalar product up to the
  constant `|G| ^ (#links + 1)`.
* `LGT.AbelianPotts.sum_sectorPart`, `LGT.AbelianPotts.sectorPart_mem`,
  `LGT.AbelianPotts.dot_eq_zero_of_ne`: the gauge-invariant states are the orthogonal sum of the
  `|G|²` flux sectors.

*Proof.* The phase is a product over the links of the character `(ratio of the two spins at e) ·
(seam of γ at e)` of the value of `e`. The mean over this value is zero unless the character is
trivial, and the mean over `s_p` is zero unless the flux at `p` is. A configuration without flux and
with trivial holonomies is a pure gauge, so a function in the sector `γ` is determined by a function
of the fluxes, and Fourier inversion gives the preimage.

For `ℤ₂` and the ground states of `ℤ_N` at weak coupling the duality is in
`LGTLean/Examples/Z2Square/TorusDuality.lean` and `LGTLean/Reduction/FluxDuality.lean`, in other
forms. It is due to F. J. Wegner; see the references there.
-/

open Finset Function

noncomputable section

namespace LGT

namespace AbelianPotts

open AbelianDuality GroupElement TwistedPotts

/-! ### Characters -/

section Characters

variable (G : Type*) [CommGroup G]

/-- The characters of a finite abelian group. -/
abbrev Dual : Type _ := AddChar (Additive G) ℂ

variable {G}

/-- The value of a character. -/
def chr (χ : Dual G) (a : G) : ℂ := χ (Additive.ofMul a)

/-- The product of the characters `u_e` of the link variables. -/
def linkPhase {L : ℕ} [NeZero L] (u : TorusLink L L → Dual G) (g : TorusLink L L → G) : ℂ :=
  ∏ e, chr (u e) (g e)

theorem chr_mul (χ : Dual G) (a b : G) : chr χ (a * b) = chr χ a * chr χ b :=
  χ.map_add_eq_mul _ _

@[simp] theorem chr_one (χ : Dual G) : chr χ 1 = 1 := χ.map_zero_eq_one

theorem mul_chr (χ χ' : Dual G) (a : G) : chr (χ * χ') a = chr χ a * chr χ' a :=
  mul_apply χ χ' (Additive.ofMul a)

@[simp] theorem one_chr (a : G) : chr (1 : Dual G) a = 1 := one_apply (Additive.ofMul a)

theorem chr_prod (χ : Dual G) {ι : Type*} (s : Finset ι) (f : ι → G) :
    chr χ (∏ i ∈ s, f i) = ∏ i ∈ s, chr χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, chr_mul, ih]

theorem prod_chr (a : G) {ι : Type*} (s : Finset ι) (f : ι → Dual G) :
    chr (∏ i ∈ s, f i) a = ∏ i ∈ s, chr (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, mul_chr, ih]

theorem chr_mul_chr_inv (χ : Dual G) (a : G) : chr χ a * chr χ a⁻¹ = 1 := by
  rw [← chr_mul, mul_inv_cancel, chr_one]

theorem chr_ne_zero (χ : Dual G) (a : G) : chr χ a ≠ 0 := left_ne_zero_of_mul_eq_one
  (chr_mul_chr_inv χ a)

theorem inv_chr (χ : Dual G) (a : G) : chr χ⁻¹ a = chr χ a⁻¹ := by
  refine mul_left_cancel₀ (chr_ne_zero χ a) ?_
  rw [chr_mul_chr_inv, ← mul_chr, mul_inv_cancel, one_chr]

variable [Fintype G]

theorem conj_chr (χ : Dual G) (a : G) : (starRingEnd ℂ) (chr χ a) = chr χ a⁻¹ :=
  (AddChar.map_neg_eq_conj χ (Additive.ofMul a)).symm

theorem card_additive : Fintype.card (Additive G) = Fintype.card G :=
  Fintype.card_congr Additive.toMul

open scoped Classical in
theorem sum_chr (χ : Dual G) : ∑ a, chr χ a = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  have h1 : ∑ a, chr χ a = ∑ a : Additive G, χ a :=
    Fintype.sum_equiv Additive.ofMul _ _ fun _ ↦ rfl
  rw [h1, AddChar.sum_eq_ite, card_additive]
  rfl

open scoped Classical in
theorem sum_dual_chr (a : G) :
    ∑ χ : Dual G, chr χ a = if a = 1 then (Fintype.card G : ℂ) else 0 := by
  have h1 := AddChar.sum_apply_eq_ite (Additive.ofMul a)
  rw [card_additive] at h1
  exact h1

theorem card_dual : Fintype.card (Dual G) = Fintype.card G :=
  AddChar.card_eq.trans card_additive

end Characters

variable {G : Type*} [CommGroup G] {M N : ℕ} [NeZero M] [NeZero N]

/-! ### The phases -/

/-- The product of the characters `s p` of the fluxes, and the characters `γ` of the holonomies of
the row and the column through the origin. -/
def phase (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G) (g : TorusLink M N → G) : ℂ :=
  (∏ p, chr (s p) (flux (torusPlaquettes M N) g p)) *
    (chr γ.1 (rowHolonomy 0 g) * chr γ.2 (columnHolonomy 0 g))

theorem phase_mul (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G)
    (g g' : TorusLink M N → G) : phase γ s (g * g') = phase γ s g * phase γ s g' := by
  simp only [phase, map_mul, Pi.mul_apply, chr_mul, prod_mul_distrib]
  ring

/-- **The phase as a product over the links.** -/
theorem phase_eq (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G) (g : TorusLink M N → G) :
    phase γ s g = ∏ e, chr (ratio s e * seam γ e) (g e) := by
  have h1 : ∏ p, chr (s p) (flux (torusPlaquettes M N) g p) =
      (∏ v, chr (ratio s (v, true)) (g (v, true))) *
        ∏ v, chr (ratio s (v, false)) (g (v, false)) := by
    have h2 : ∏ p : ZMod M × ZMod N, chr (s p) (g ((p.1 + 1, p.2), true)) =
        ∏ v : ZMod M × ZMod N, chr (s (v.1 - 1, v.2)) (g (v, true)) :=
      Fintype.prod_equiv ((Equiv.addRight (1 : ZMod M)).prodCongr (Equiv.refl _)) _ _
        fun p ↦ by
          change _ = chr (s (p.1 + 1 - 1, p.2)) _
          rw [add_sub_cancel_right]
          rfl
    have h3 : ∏ p : ZMod M × ZMod N, chr (s p) (g ((p.1, p.2 + 1), false))⁻¹ =
        ∏ v : ZMod M × ZMod N, chr (s (v.1, v.2 - 1)) (g (v, false))⁻¹ :=
      Fintype.prod_equiv ((Equiv.refl _).prodCongr (Equiv.addRight (1 : ZMod N))) _ _
        fun p ↦ by
          change _ = chr (s (p.1, p.2 + 1 - 1)) _
          rw [add_sub_cancel_right]
          rfl
    simp only [flux_torus, chr_mul, prod_mul_distrib, h2, h3, ratio, ite_true, Bool.false_eq_true,
      ite_false, mul_chr, inv_chr]
    ring
  have h4 : chr γ.1 (rowHolonomy 0 g) =
      ∏ v : ZMod M × ZMod N, chr (seam γ (v, false)) (g (v, false)) := by
    rw [Fintype.prod_prod_type]
    simp only [rowHolonomy, MonoidHom.coe_mk, OneHom.coe_mk, chr_prod, seam, Bool.false_eq_true,
      ite_false]
    refine prod_congr rfl fun x _ ↦ ?_
    rw [prod_eq_single (0 : ZMod N) (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  have h5 : chr γ.2 (columnHolonomy 0 g) =
      ∏ v : ZMod M × ZMod N, chr (seam γ (v, true)) (g (v, true)) := by
    rw [Fintype.prod_prod_type_right]
    simp only [columnHolonomy, MonoidHom.coe_mk, OneHom.coe_mk, chr_prod, seam, ite_true]
    refine prod_congr rfl fun y _ ↦ ?_
    rw [prod_eq_single (0 : ZMod M) (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp
  rw [phase, h1, h4, h5, Fintype.prod_prod_type_right fun e : TorusLink M N ↦
    chr (ratio s e * seam γ e) (g e), Fintype.prod_bool]
  simp only [mul_chr, prod_mul_distrib]
  ring

theorem phase_ne_zero (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G)
    (g : TorusLink M N → G) : phase γ s g ≠ 0 := by
  rw [phase_eq]
  exact prod_ne_zero_iff.2 fun e _ ↦ chr_ne_zero _ _

theorem gaugeAct_eq_mul (k : ZMod M × ZMod N → G) (g : TorusLink M N → G) :
    gaugeAct (Λ := rectangularTorus M N) k g = gaugeAct (Λ := rectangularTorus M N) k 1 * g := by
  funext e
  simp only [gaugeAct, Pi.mul_apply, Pi.one_apply, mul_one]
  exact mul_right_comm _ _ _

theorem flux_gaugeAct_one (k : ZMod M × ZMod N → G) :
    flux (torusPlaquettes M N) (gaugeAct (Λ := rectangularTorus M N) k 1) = 1 := by
  funext p
  rw [flux_apply, holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one, mul_inv_cancel]
  rfl

theorem phase_of_flux_eq_one (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G)
    {g : TorusLink M N → G} (h : flux (torusPlaquettes M N) g = 1) :
    phase γ s g = chr γ.1 (rowHolonomy 0 g) * chr γ.2 (columnHolonomy 0 g) := by
  rw [phase, h]
  simp

/-- The phases are gauge invariant. -/
theorem phase_gaugeAct (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G)
    (k : ZMod M × ZMod N → G) (g : TorusLink M N → G) :
    phase γ s (gaugeAct (Λ := rectangularTorus M N) k g) = phase γ s g := by
  obtain ⟨h1, h2⟩ := holonomy_gaugeAct_one (M := M) (N := N) k 0 0
  rw [gaugeAct_eq_mul, phase_mul, phase_of_flux_eq_one γ s (flux_gaugeAct_one k), h1, h2]
  simp

/-- The 't Hooft loops act on the phases by the characters `γ`. -/
theorem phase_windingLoop_mul (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G) (a b : G)
    (g : TorusLink M N → G) :
    phase γ s (windingLoop 0 0 a b * g) = chr γ.1 a * chr γ.2 b * phase γ s g := by
  rw [phase_mul, phase_of_flux_eq_one γ s (flux_windingLoop 0 0 a b), rowHolonomy_windingLoop,
    columnHolonomy_windingLoop]

variable [Fintype G] [DecidableEq G]

/-! ### The Hamiltonians -/

/-- The Hamiltonian of the gauge theory on the wave functions. -/
def gaugeHamiltonian (a b : ℂ) (f : (TorusLink M N → G) → ℂ) (g : TorusLink M N → G) : ℂ :=
  a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ h, f (update g e h)) +
    b * ∑ p, (f g - if flux (torusPlaquettes M N) g p = 1 then f g else 0)

/-- **The duality map** of the flux sector `γ`. -/
def dualMap (γ : Dual G × Dual G) :
    ((ZMod M × ZMod N → Dual G) → ℂ) →ₗ[ℂ] ((TorusLink M N → G) → ℂ) where
  toFun φ g := ∑ s, φ s * phase γ s g
  map_add' φ φ' := by
    funext g
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c φ := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem dualMap_apply (γ : Dual G × Dual G) (φ : (ZMod M × ZMod N → Dual G) → ℂ)
    (g : TorusLink M N → G) : dualMap γ φ g = ∑ s, φ s * phase γ s g := rfl

theorem phase_update (γ : Dual G × Dual G) (s : ZMod M × ZMod N → Dual G)
    (g : TorusLink M N → G) (e : TorusLink M N) (h : G) :
    phase γ s (update g e h) = phase γ s g * chr (ratio s e * seam γ e) (h * (g e)⁻¹) := by
  have h1 : update g e h = g * Pi.mulSingle e (h * (g e)⁻¹) := by
    funext e'
    by_cases he : e' = e
    · subst he
      simp
    · simp [he]
  rw [h1, phase_mul, phase_eq γ s (Pi.mulSingle _ _)]
  congr 1
  rw [prod_eq_single e (fun e' _ he ↦ by simp [he]) (by simp), Pi.mulSingle_eq_same]

/-- **The electric term.** -/
theorem dualMap_bondProj (γ : Dual G × Dual G) (e : TorusLink M N)
    (φ : (ZMod M × ZMod N → Dual G) → ℂ) (g : TorusLink M N → G) :
    dualMap γ (bondProj γ e φ) g =
      (Fintype.card G : ℂ)⁻¹ * ∑ h, dualMap γ φ (update g e h) := by
  classical
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ s, ∑ h, phase γ s (update g e h) =
      if ratio s e * seam γ e = 1 then (Fintype.card G : ℂ) * phase γ s g else 0 := fun s ↦ by
    simp only [phase_update, ← mul_sum]
    rw [show ∑ h, chr (ratio s e * seam γ e) (h * (g e)⁻¹) = ∑ h, chr (ratio s e * seam γ e) h from
      Fintype.sum_equiv (Equiv.mulRight (g e)⁻¹) _ _ fun _ ↦ rfl, sum_chr]
    split_ifs
    · ring
    · rw [mul_zero]
  simp only [dualMap_apply]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sum, h1, bondProj_apply]
  split_ifs
  · field_simp
  · simp

/-- **The magnetic term.** -/
theorem dualMap_siteMean (γ : Dual G × Dual G) (p : ZMod M × ZMod N)
    (φ : (ZMod M × ZMod N → Dual G) → ℂ) (g : TorusLink M N → G) :
    dualMap γ (siteMean p φ) g =
      if flux (torusPlaquettes M N) g p = 1 then dualMap γ φ g else 0 := by
  classical
  have hq : (Fintype.card (Dual G) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set u := flux (torusPlaquettes M N) g p with hu
  have h1 : ∀ (s : ZMod M × ZMod N → Dual G) (k : Dual G),
      phase γ (update s p k) g = phase γ s g * (chr k u * chr (s p) u⁻¹) := fun s k ↦ by
    have h2 : ∏ p', chr (update s p k p') (flux (torusPlaquettes M N) g p') =
        (∏ p', chr (s p') (flux (torusPlaquettes M N) g p')) * (chr k u * chr (s p) u⁻¹) := by
      rw [← mul_prod_erase univ _ (mem_univ p), ← mul_prod_erase univ
        (fun p' ↦ chr (s p') (flux (torusPlaquettes M N) g p')) (mem_univ p), update_self,
        prod_congr rfl fun p' hp' ↦ by rw [update_of_ne (ne_of_mem_erase hp')]]
      linear_combination -(chr k u * ∏ p' ∈ univ.erase p,
        chr (s p') (flux (torusPlaquettes M N) g p')) * chr_mul_chr_inv (s p) u
    rw [phase, phase, h2]
    ring
  simp only [dualMap_apply, siteMean_apply]
  calc _ = (Fintype.card (Dual G) : ℂ)⁻¹ * ∑ s, ∑ k, φ (update s p k) * phase γ s g := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ by rw [mul_assoc, sum_mul]
    _ = (Fintype.card (Dual G) : ℂ)⁻¹ * ∑ s, ∑ k, φ s * phase γ (update s p k) g := by
        rw [VariableRates.sum_update p fun s s' ↦ φ s' * phase γ s g]
    _ = (Fintype.card (Dual G) : ℂ)⁻¹ * ∑ s, φ s * phase γ s g * chr (s p) u⁻¹ *
          ∑ k, chr k u := by
        congr 1
        refine sum_congr rfl fun s _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [h1]; ring
    _ = _ := by
        rw [sum_dual_chr]
        split_ifs with h
        · rw [h, inv_one, mul_sum, card_dual] at *
          exact sum_congr rfl fun s _ ↦ by
            rw [chr_one]
            field_simp
        · simp

/-- **The duality map intertwines the two Hamiltonians.** -/
theorem gaugeHamiltonian_dualMap (γ : Dual G × Dual G) (a b : ℂ)
    (φ : (ZMod M × ZMod N → Dual G) → ℂ) :
    gaugeHamiltonian a b (dualMap γ φ) = dualMap γ (hamiltonian γ a b φ) := by
  funext g
  have h1 : hamiltonian γ a b φ =
      a • ∑ e, (φ - bondProj γ e φ) + b • ∑ p, (φ - siteMean p φ) := by
    funext s
    rw [hamiltonian_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
  rw [h1, map_add, map_smul, map_smul, map_sum, map_sum]
  simp only [map_sub, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul,
    dualMap_bondProj, dualMap_siteMean, gaugeHamiltonian]

/-! ### The inner products -/

/-- The scalar product of two functions. -/
def dot {ι : Type*} [Fintype ι] (f f' : ι → ℂ) : ℂ := ∑ x, (starRingEnd ℂ) (f x) * f' x

open scoped Classical in
/-- **Orthogonality of the phases.** -/
theorem dot_phase (γ : Dual G × Dual G) (s s' : ZMod M × ZMod N → Dual G) :
    dot (phase γ s) (phase γ s') =
      if ratio s' = ratio s then (Fintype.card G : ℂ) ^ Fintype.card (TorusLink M N) else 0 := by
  have h1 : ∀ g : TorusLink M N → G, (starRingEnd ℂ) (phase γ s g) * phase γ s' g =
      ∏ e, chr (ratio s' e * (ratio s e)⁻¹) (g e) := fun g ↦ by
    rw [phase_eq, phase_eq, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [conj_chr, ← inv_chr, ← mul_chr]
    congr 1
    rw [mul_inv]
    calc _ = ratio s' e * (ratio s e)⁻¹ * ((seam γ e)⁻¹ * seam γ e) := by
          rw [mul_comm (ratio s' e) (ratio s e)⁻¹]
          exact mul_mul_mul_comm _ _ _ _
      _ = _ := by rw [inv_mul_cancel, mul_one]
  have h2 := (prod_univ_sum (fun _ : TorusLink M N ↦ (univ : Finset G))
    fun e a ↦ chr (ratio s' e * (ratio s e)⁻¹) a).symm
  rw [Fintype.piFinset_univ] at h2
  rw [dot, sum_congr rfl fun g _ ↦ h1 g, h2]
  simp only [sum_chr]
  split_ifs with h
  · rw [prod_congr rfl fun e _ ↦ ite_eq_left (by rw [h, mul_inv_cancel]), prod_const, card_univ]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ e) (ite_eq_right fun h3 ↦ he (mul_inv_eq_one.1 h3))

/-- **The duality map preserves the scalar product of the invariant functions**, up to a
constant. -/
theorem dot_dualMap (γ : Dual G × Dual G) (φ : (ZMod M × ZMod N → Dual G) → ℂ)
    {φ' : (ZMod M × ZMod N → Dual G) → ℂ} (h' : φ' ∈ invariant (Dual G) M N) :
    dot (dualMap γ φ) (dualMap γ φ') =
      (Fintype.card G : ℂ) ^ (Fintype.card (TorusLink M N) + 1) * dot φ φ' := by
  classical
  set c := (Fintype.card G : ℂ) ^ Fintype.card (TorusLink M N) with hc
  have h1 : dot (dualMap γ φ) (dualMap γ φ') =
      ∑ s, ∑ s', (starRingEnd ℂ) (φ s) * φ' s' * dot (phase γ s) (phase γ s') := by
    simp only [dot, dualMap_apply, map_sum, map_mul, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun s' _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun g _ ↦ by ring
  have h2 : ∀ s, ∑ s', (starRingEnd ℂ) (φ s) * φ' s' * dot (phase γ s) (phase γ s') =
      c * Fintype.card G * ((starRingEnd ℂ) (φ s) * φ' s) := fun s ↦ by
    have hinj : Injective fun (k : Dual G) v ↦ k * s v := fun k k' h ↦
      mul_right_cancel (congrFun h (0, 0))
    have h3 : (univ.filter fun s' ↦ ratio s' = ratio s) =
        univ.image fun (k : Dual G) v ↦ k * s v := by
      ext s'
      rw [mem_filter, ratio_eq_iff, mem_image]
      exact ⟨fun ⟨_, k, hk⟩ ↦ ⟨k, mem_univ k, hk.symm⟩, fun ⟨k, _, hk⟩ ↦ ⟨mem_univ _, k, hk.symm⟩⟩
    simp only [dot_phase, mul_ite, mul_zero]
    rw [← sum_filter, h3, sum_image fun k _ k' _ h ↦ hinj h]
    simp only [h' _ s]
    rw [sum_const, card_univ, card_dual, nsmul_eq_mul]
    ring
  rw [h1, sum_congr rfl fun s _ ↦ h2 s, ← mul_sum, pow_succ]
  rfl

theorem dot_self_eq_zero {ι : Type*} [Fintype ι] {f : ι → ℂ} (h : dot f f = 0) : f = 0 := by
  have h1 : ∑ x, Complex.normSq (f x) = 0 := by
    have h2 : ((∑ x, Complex.normSq (f x) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum, ← h]
      exact sum_congr rfl fun x _ ↦ Complex.normSq_eq_conj_mul_self
    exact_mod_cast h2
  funext x
  exact Complex.normSq_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun x _ ↦ Complex.normSq_nonneg _).1 h1 x (mem_univ x))

/-- **The duality map is injective** on the invariant functions. -/
theorem dualMap_injOn (γ : Dual G × Dual G) :
    Set.InjOn (dualMap (G := G) (M := M) (N := N) γ) (invariant (Dual G) M N) :=
  fun φ hφ φ' hφ' h ↦ by
    have h1 : φ - φ' ∈ invariant (Dual G) M N := Submodule.sub_mem _ hφ hφ'
    have h2 := dot_dualMap γ (φ - φ') h1
    rw [map_sub, h, sub_self] at h2
    have h3 : dot (φ - φ') (φ - φ') = 0 := by
      have h4 : (Fintype.card G : ℂ) ^ (Fintype.card (TorusLink M N) + 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      refine (mul_eq_zero.1 (h2.symm.trans ?_)).resolve_left h4
      simp [dot]
    exact sub_eq_zero.1 (dot_self_eq_zero h3)

/-! ### The flux sectors -/

omit [Fintype G] [DecidableEq G] in
variable (G M N) in
/-- The gauge-invariant wave functions. -/
def gaugeInvariant : Submodule ℂ ((TorusLink M N → G) → ℂ) where
  carrier := {f | ∀ k g, f (gaugeAct (Λ := rectangularTorus M N) k g) = f g}
  add_mem' h h' k g := by rw [Pi.add_apply, Pi.add_apply, h, h']
  zero_mem' _ _ := rfl
  smul_mem' c f h k g := by rw [Pi.smul_apply, Pi.smul_apply, h]

omit [Fintype G] [DecidableEq G] in
variable (M N) in
/-- **The flux sector `γ`**: the gauge-invariant wave functions on which the 't Hooft loops along
the two directions act by the characters `γ`. -/
def fluxSector (γ : Dual G × Dual G) : Submodule ℂ ((TorusLink M N → G) → ℂ) where
  carrier := {f | f ∈ gaugeInvariant G M N ∧
    ∀ a b g, f (windingLoop 0 0 a b * g) = chr γ.1 a * chr γ.2 b * f g}
  add_mem' h h' := ⟨Submodule.add_mem _ h.1 h'.1, fun a b g ↦ by
    rw [Pi.add_apply, Pi.add_apply, h.2, h'.2, mul_add]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ ↦ (mul_zero _).symm⟩
  smul_mem' c f h := ⟨Submodule.smul_mem _ _ h.1, fun a b g ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, h.2, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

theorem dualMap_mem_fluxSector (γ : Dual G × Dual G) (φ : (ZMod M × ZMod N → Dual G) → ℂ) :
    dualMap γ φ ∈ fluxSector M N γ :=
  ⟨fun k g ↦ by simp only [dualMap_apply, phase_gaugeAct], fun a b g ↦ by
    simp only [dualMap_apply, phase_windingLoop_mul, mul_sum]
    exact sum_congr rfl fun s _ ↦ by ring⟩

omit [Fintype G] [DecidableEq G] in
/-- The trivial phase: only the holonomies around the torus. -/
theorem phase_one (γ : Dual G × Dual G) (g : TorusLink M N → G) : phase γ 1 g =
    chr γ.1 (rowHolonomy 0 g) * chr γ.2 (columnHolonomy 0 g) := by simp [phase]

omit [Fintype G] [DecidableEq G] in
/-- In a flux sector the wave function is determined by the fluxes. -/
theorem fluxSector_eq {γ : Dual G × Dual G} {f : (TorusLink M N → G) → ℂ}
    (hf : f ∈ fluxSector M N γ) {g g' : TorusLink M N → G}
    (h : flux (torusPlaquettes M N) g' = flux (torusPlaquettes M N) g) :
    f g' * phase γ 1 g = f g * phase γ 1 g' := by
  set t : TorusLink M N → G := g' * g⁻¹ with ht
  have htf : flux (torusPlaquettes M N) t = 1 := by rw [ht, map_mul, map_inv, h, mul_inv_cancel]
  set l : TorusLink M N → G := windingLoop 0 0 (rowHolonomy 0 t) (columnHolonomy 0 t) with hl
  obtain ⟨k, hk⟩ := exists_gaugeAct_of_flux_torus (g := l⁻¹ * t)
    (by rw [map_mul, map_inv, htf, hl, flux_windingLoop, inv_one, one_mul])
    (by rw [map_mul, map_inv, hl, rowHolonomy_windingLoop, inv_mul_cancel])
    (by rw [map_mul, map_inv, hl, columnHolonomy_windingLoop, inv_mul_cancel])
  have hg : g' = l * gaugeAct (Λ := rectangularTorus M N) k g := by
    rw [gaugeAct_eq_mul, ← hk, ht]
    group
  have h1 : ∀ f' ∈ fluxSector M N γ, f' g' =
      chr γ.1 (rowHolonomy 0 t) * chr γ.2 (columnHolonomy 0 t) * f' g := fun f' hf' ↦ by
    rw [hg, hl, hf'.2, hf'.1]
  have h2 : phase γ 1 g' = chr γ.1 (rowHolonomy 0 t) * chr γ.2 (columnHolonomy 0 t) *
      phase γ 1 g := by
    rw [hg, hl, phase_windingLoop_mul, phase_gaugeAct]
  rw [h1 f hf, h2]
  ring

/-- **The duality map is onto the flux sector.** -/
theorem exists_dualMap_eq {γ : Dual G × Dual G} {f : (TorusLink M N → G) → ℂ}
    (hf : f ∈ fluxSector M N γ) : ∃ φ ∈ invariant (Dual G) M N, dualMap γ φ = f := by
  classical
  -- the wave function as a function of the fluxes
  have key : ∀ u : ZMod M × ZMod N → G, ∃ z : ℂ, (∏ p, u p ≠ 1 → z = 0) ∧
      ∀ g, flux (torusPlaquettes M N) g = u → f g = z * phase γ 1 g := fun u ↦ by
    by_cases hu : ∏ p, u p = 1
    · obtain ⟨g₀, hg₀⟩ := exists_flux_torus_eq u hu
      refine ⟨f g₀ / phase γ 1 g₀, fun h ↦ absurd hu h, fun g hg ↦ ?_⟩
      have h1 := fluxSector_eq hf (hg.trans hg₀.symm)
      have h2 := phase_ne_zero γ 1 g₀
      field_simp
      exact h1
    · refine ⟨0, fun _ ↦ rfl, fun g hg ↦ absurd ?_ hu⟩
      rw [← hg, prod_flux_torus]
  choose F hF0 hF using key
  set c : ℂ := ((Fintype.card G : ℂ) ^ Fintype.card (ZMod M × ZMod N))⁻¹ with hc
  have hq : (Fintype.card G : ℂ) ^ Fintype.card (ZMod M × ZMod N) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ⟨fun s ↦ c * ∑ u, F u * ∏ p, chr (s p) (u p)⁻¹, fun k s ↦ ?_, funext fun g ↦ ?_⟩
  · -- invariance
    dsimp only
    congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hu : ∏ p, u p = 1
    · congr 1
      simp only [mul_chr, prod_mul_distrib]
      rw [← chr_prod, prod_inv_distrib, hu, inv_one, chr_one, one_mul]
    · rw [hF0 u hu, zero_mul, zero_mul]
  · -- the Fourier inversion
    set u₀ := flux (torusPlaquettes M N) g with hu₀
    have h1 : ∀ s, phase γ s g = (∏ p, chr (s p) (u₀ p)) * phase γ 1 g := fun s ↦ by
      rw [phase_one, phase]
    have h2 : ∀ u : ZMod M × ZMod N → G,
        ∑ s : ZMod M × ZMod N → Dual G, ∏ p, chr (s p) (u₀ p * (u p)⁻¹) =
          if u = u₀ then (Fintype.card G : ℂ) ^ Fintype.card (ZMod M × ZMod N) else 0 := fun u ↦ by
      have h3 := (prod_univ_sum (fun _ : ZMod M × ZMod N ↦ (univ : Finset (Dual G)))
        fun p χ ↦ chr χ (u₀ p * (u p)⁻¹)).symm
      rw [Fintype.piFinset_univ] at h3
      rw [h3]
      simp only [sum_dual_chr]
      split_ifs with h
      · refine (prod_congr rfl fun p _ ↦ (?_ : _ = (Fintype.card G : ℂ))).trans ?_
        · exact ite_eq_left (by rw [h, mul_inv_cancel])
        · rw [prod_const, card_univ]
      · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
        exact prod_eq_zero (mem_univ p) (ite_eq_right fun h4 ↦ hp (mul_inv_eq_one.1 h4).symm)
    rw [dualMap_apply]
    calc _ = c * phase γ 1 g * ∑ s : ZMod M × ZMod N → Dual G, ∑ u, F u *
          ∏ p, chr (s p) (u₀ p * (u p)⁻¹) := by
          rw [mul_sum]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [h1, mul_sum, mul_sum, sum_mul]
          refine sum_congr rfl fun u _ ↦ ?_
          simp only [chr_mul, prod_mul_distrib]
          ring
      _ = c * phase γ 1 g * ∑ u, F u * ∑ s : ZMod M × ZMod N → Dual G,
          ∏ p, chr (s p) (u₀ p * (u p)⁻¹) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ = f g := by
          simp only [h2, mul_ite, mul_zero]
          rw [sum_ite_eq' univ u₀, ite_eq_left (mem_univ _), hF u₀ g rfl, hc]
          field_simp

/-- **The range of the duality map** is the flux sector. -/
theorem map_dualMap_invariant (γ : Dual G × Dual G) :
    (invariant (Dual G) M N).map (dualMap γ) = fluxSector M N γ := by
  ext f
  rw [Submodule.mem_map]
  exact ⟨fun ⟨φ, _, h⟩ ↦ h ▸ dualMap_mem_fluxSector γ φ, exists_dualMap_eq⟩

/-- **Different flux sectors are orthogonal.** -/
theorem dot_eq_zero_of_ne {γ γ' : Dual G × Dual G} (h : γ ≠ γ') {f f' : (TorusLink M N → G) → ℂ}
    (hf : f ∈ fluxSector M N γ) (hf' : f' ∈ fluxSector M N γ') : dot f f' = 0 := by
  have key : ∀ a b : G, dot f f' =
      (starRingEnd ℂ) (chr γ.1 a * chr γ.2 b) * (chr γ'.1 a * chr γ'.2 b) * dot f f' :=
    fun a b ↦ by
      have h1 : dot f f' = ∑ g : TorusLink M N → G,
          (starRingEnd ℂ) (f (windingLoop 0 0 a b * g)) * f' (windingLoop 0 0 a b * g) :=
        (Fintype.sum_equiv (Equiv.mulLeft (windingLoop 0 0 a b)) _ _ fun _ ↦ rfl).symm
      refine h1.trans ?_
      rw [dot, mul_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [hf.2, hf'.2, map_mul]
      ring
  by_contra h0
  have h1 : ∀ a b : G, (starRingEnd ℂ) (chr γ.1 a * chr γ.2 b) * (chr γ'.1 a * chr γ'.2 b) = 1 :=
    fun a b ↦ mul_right_cancel₀ h0 ((key a b).symm.trans (one_mul _).symm)
  have h2 : ∀ χ χ' : Dual G, (∀ a, (starRingEnd ℂ) (chr χ a) * chr χ' a = 1) → χ = χ' :=
    fun χ χ' h ↦ DFunLike.ext _ _ fun a ↦ by
      have h3 := h a.toMul
      rw [conj_chr] at h3
      have h4 := chr_mul_chr_inv χ a.toMul
      calc χ a = chr χ a.toMul * (chr χ (a.toMul)⁻¹ * chr χ' a.toMul) := by rw [h3, mul_one]; rfl
        _ = chr χ' a.toMul := by rw [← mul_assoc, h4, one_mul]
        _ = χ' a := rfl
  exact h (Prod.ext (h2 _ _ fun a ↦ by simpa using h1 a 1) (h2 _ _ fun b ↦ by simpa using h1 1 b))

/-- The part of a wave function in a flux sector. -/
def sectorPart (γ : Dual G × Dual G) (f : (TorusLink M N → G) → ℂ) (g : TorusLink M N → G) : ℂ :=
  ((Fintype.card G : ℂ) ^ 2)⁻¹ *
    ∑ a, ∑ b, chr γ.1 a⁻¹ * chr γ.2 b⁻¹ * f (windingLoop 0 0 a b * g)

omit [NeZero M] [NeZero N] [Fintype G] [DecidableEq G] in
theorem windingLoop_mul (a b a' b' : G) : (windingLoop 0 0 a b * windingLoop 0 0 a' b' :
    TorusLink M N → G) = windingLoop 0 0 (a * a') (b * b') := by
  funext ⟨⟨x, y⟩, t⟩
  cases t <;> simp only [Pi.mul_apply, windingLoop] <;> split_ifs <;> simp

theorem sectorPart_mem (γ : Dual G × Dual G) {f : (TorusLink M N → G) → ℂ}
    (hf : f ∈ gaugeInvariant G M N) : sectorPart γ f ∈ fluxSector M N γ := by
  refine ⟨fun k g ↦ ?_, fun a b g ↦ ?_⟩
  · unfold sectorPart
    congr 1
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [gaugeAct_eq_mul, mul_left_comm, ← gaugeAct_eq_mul, hf]
  · unfold sectorPart
    rw [mul_left_comm]
    congr 1
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun a' ↦ ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun b' ↦ ?_
    simp only [Equiv.coe_mulRight]
    rw [← mul_assoc (windingLoop 0 0 a' b'), windingLoop_mul, mul_inv, mul_inv, chr_mul, chr_mul]
    linear_combination -(chr γ.1 a'⁻¹ * chr γ.2 b'⁻¹ * f (windingLoop 0 0 (a' * a) (b' * b) * g)) *
      (chr_mul_chr_inv γ.1 a * (chr γ.2 b * chr γ.2 b⁻¹) + chr_mul_chr_inv γ.2 b)

/-- **Every wave function is the sum of its parts in the flux sectors.** -/
theorem sum_sectorPart (f : (TorusLink M N → G) → ℂ) :
    ∑ γ : Dual G × Dual G, sectorPart γ f = f := by
  classical
  funext g
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ a b : G, ∑ γ : Dual G × Dual G, chr γ.1 a⁻¹ * chr γ.2 b⁻¹ =
      if a = 1 ∧ b = 1 then (Fintype.card G : ℂ) ^ 2 else 0 := fun a b ↦ by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, sum_dual_chr, inv_eq_one]
    split_ifs with h h' h' <;> simp_all [sq]
  have h2 : (windingLoop 0 0 1 1 : TorusLink M N → G) = 1 := by
    funext ⟨⟨x, y⟩, t⟩
    cases t <;> simp [windingLoop]
  rw [Finset.sum_apply]
  simp only [sectorPart]
  rw [← mul_sum, sum_comm]
  calc _ = ((Fintype.card G : ℂ) ^ 2)⁻¹ * ∑ a, ∑ b,
        (∑ γ : Dual G × Dual G, chr γ.1 a⁻¹ * chr γ.2 b⁻¹) * f (windingLoop 0 0 a b * g) := by
        congr 1
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_comm]
        simp only [sum_mul]
    _ = _ := by
        simp only [h1, ite_mul, zero_mul]
        rw [sum_eq_single 1 (fun a _ ha ↦ by simp [ha]) (by simp),
          sum_eq_single 1 (fun b _ hb ↦ by simp [hb]) (by simp)]
        simp only [and_self, ite_true, h2, one_mul]
        field_simp

/-! ### The gauge theory -/

/-- The states of the gauge theory on the torus. -/
abbrev TorusState (G : Type*) (M N : ℕ) : Type _ :=
  PureState ℂ G (ZMod M × ZMod N) (TorusLink M N)

/-- **The duality map into the states of the gauge theory.** -/
def stateMap (γ : Dual G × Dual G) :
    ((ZMod M × ZMod N → Dual G) → ℂ) →ₗ[ℂ] TorusState G M N :=
  (groupFun G (ZMod M × ZMod N) (TorusLink M N)).symm.toLinearMap ∘ₗ dualMap γ

theorem groupFun_stateMap (γ : Dual G × Dual G) (φ : (ZMod M × ZMod N → Dual G) → ℂ) :
    groupFun G _ _ (stateMap γ φ) = dualMap γ φ :=
  (groupFun G (ZMod M × ZMod N) (TorusLink M N)).apply_symm_apply _

/-- The Hamiltonian `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` on the wave functions. -/
theorem groupFun_projectionHamiltonian (a b : ℂ) (ψ : TorusState G M N) :
    groupFun G _ _ (projectionHamiltonian G (rectangularTorus M N) (torusPlaquettes M N) a b ψ) =
      gaugeHamiltonian a b (groupFun G _ _ ψ) := by
  funext g
  rw [projectionHamiltonian_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    one_apply_eq_self, map_add, map_smul, map_sum, map_sub, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, Pi.sub_apply, smul_eq_mul, groupFun_zeroFluxAt, groupFun_flatProjector,
    gaugeHamiltonian, flux_apply]
  rfl

/-- **The duality.** For a finite abelian group `G` and every pair `γ` of characters, the map
`stateMap γ` from the functions of the dual spins that are invariant under the global group of
characters to the states of the gauge theory intertwines the Potts Hamiltonian with the twist `γ`
and the Hamiltonian `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`; it is injective, and its range are the
states in the flux sector `γ`. -/
theorem duality (γ : Dual G × Dual G) (a b : ℂ) :
    (∀ φ : (ZMod M × ZMod N → Dual G) → ℂ,
      projectionHamiltonian G (rectangularTorus M N) (torusPlaquettes M N) a b (stateMap γ φ) =
        stateMap γ (hamiltonian γ a b φ)) ∧
    Set.InjOn (stateMap (G := G) (M := M) (N := N) γ) (invariant (Dual G) M N) ∧
    (invariant (Dual G) M N).map (stateMap γ) =
      (fluxSector M N γ).comap (groupFun G (ZMod M × ZMod N) (TorusLink M N)).toLinearMap := by
  refine ⟨fun φ ↦ (groupFun G _ _).injective ?_, fun φ hφ φ' hφ' h ↦ ?_, ?_⟩
  · rw [groupFun_projectionHamiltonian, groupFun_stateMap, groupFun_stateMap,
      gaugeHamiltonian_dualMap]
  · refine dualMap_injOn γ hφ hφ' ?_
    rw [← groupFun_stateMap, ← groupFun_stateMap, h]
  · ext ψ
    rw [Submodule.mem_map, Submodule.mem_comap, ← map_dualMap_invariant, Submodule.mem_map]
    refine exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_
    rw [← groupFun_stateMap]
    exact ((groupFun G _ _).injective.eq_iff).symm

/-- The states with a gauge-invariant wave function are the gauge-invariant states. -/
theorem mem_physical_iff {ψ : TorusState G M N} :
    ψ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus M N)).physical ↔
      groupFun G _ _ ψ ∈ gaugeInvariant G M N := by
  rw [GaugeSystem.mem_physical_iff, gauge_invariant_iff]
  exact ⟨fun h k g ↦ h k (fun _ ↦ (), g), fun h k p ↦ h k p.2⟩

end AbelianPotts

end LGT

end
