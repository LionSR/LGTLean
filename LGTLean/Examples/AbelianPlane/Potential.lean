/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPottsDuality
import LGTLean.Examples.Z2Square.PlanePotential
import LGTLean.Net.RegionOperator

/-!
# The gauge theory of a finite abelian group on the infinite plane

On the links `(v, i)`, `v ∈ ℤ²`, of the infinite square lattice, for a finite abelian group `G`, the
Hamiltonian

  `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`

is a potential of finite range. `P_e` is the projection of a link on zero flux, the mean over the
values of the link; `Q_p` that of a plaquette on trivial holonomy; `R_v` that of a vertex on zero
charge, the mean over the gauge transformations at `v`.

As in `LGTLean/Examples/Z2Square/PlanePotential.lean` the terms are written for any successor map of
the coordinates: `x ↦ x + 1` in the plane, and the cyclic shift of a square for the torus. The torus
is cut open and placed on the plane with the vertex `(L/2, L/2)` at the origin
(`LGT.AbelianPotts.planeLink`): the seam of the dual Potts model, at the coordinates `0`, is then
far from the origin.

**Scope restriction (abelian groups):** the terms make sense for every finite group. Here the gauge
transformations at a vertex are translations of the configurations from one side, which is so for
abelian groups only. For `G = ℤ₂` the terms are those of `LGT.Z2.planePotential` up to constants and
factors of two; this is not a statement here, and the two definitions are not yet unified.

* `LGT.AbelianPotts.isFiniteRange_shiftPotential`: the range is finite.
* `LGT.AbelianPotts.totalOn_torusPotential`: the operator of the potential of the torus in the
  square is the Hamiltonian of the torus, with the energy of the charges
  (`LGT.AbelianPotts.chargedHamiltonian`).
* `LGT.AbelianPotts.convergesLocally_torusPotential`: for `L → ∞` the terms in a fixed ball are
  those of the plane.
-/

open Finset Filter ManyBody
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement
open Z2 (linkGrowth IsNearShift centred torusLink torusShift torusWindow torusVertex)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ### The terms for a successor map -/

/-- The links of the plaquette at `v`, if `s` is the successor map of both coordinates. -/
def plaquetteLinks (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : Finset 𝔼 :=
  {(v, false), ((s v.1, v.2), true), ((v.1, s v.2), false), (v, true)}

/-- The links with an end at `v`. -/
def starLinks (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : Finset 𝔼 :=
  {(v, false), (v, true), ((s.symm v.1, v.2), false), ((v.1, s.symm v.2), true)}

/-- The flux of the plaquette at `v`. -/
def shiftFlux (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (x : 𝔼 → G) : G :=
  x (v, false) * x ((s v.1, v.2), true) * (x ((v.1, s v.2), false))⁻¹ * (x (v, true))⁻¹

/-- The gauge transformation `k` at `v`, as a configuration. -/
def starShift (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (k : G) : 𝔼 → G :=
  Pi.mulSingle (v, false) k * Pi.mulSingle (v, true) k *
    (Pi.mulSingle ((s.symm v.1, v.2), false) k⁻¹ * Pi.mulSingle ((v.1, s.symm v.2), true) k⁻¹)

/-- The mean over translations of the configurations. -/
def shiftMean (u : G → 𝔼 → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k, diagShift (fun _ ↦ 1) (u k)

/-- The projection on trivial holonomy. -/
def flatPlane (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if shiftFlux s v x = 1 then 1 else 0) 1

variable (G) in
/-- **The potential of the gauge theory**, if `s` is the successor map of both coordinates. -/
def shiftPotential (s : Equiv.Perm ℤ) (a b J : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  Potential.ofTerms id (fun e ↦ {e}) (fun e ↦ (a : ℂ) • (1 - shiftMean fun k ↦ Pi.mulSingle e k)) +
    Potential.ofTerms Prod.fst (plaquetteLinks s) (fun v ↦ (b : ℂ) • (1 - flatPlane s v)) +
    Potential.ofTerms Prod.fst (starLinks s) fun v ↦ (J : ℂ) • (1 - shiftMean (starShift s v))

variable (G) in
/-- **The gauge theory on the plane**, `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`. -/
def planePotential (a b J : ℝ) : Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  shiftPotential G (Equiv.addRight 1) a b J

/-! ### The range -/

theorem norm_shiftMean_le (u : G → 𝔼 → G) : ‖shiftMean u‖ ≤ 1 := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [shiftMean, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ ↦
    norm_diagShift_le (fun _ ↦ norm_one.le) _).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_one]

theorem star_shiftMean {u : G → 𝔼 → G} (hu : ∀ k, u k⁻¹ = (u k)⁻¹) :
    star (shiftMean u) = shiftMean u := by
  rw [shiftMean, star_smul, star_sum, star_inv₀, star_natCast]
  congr 1
  simp only [star_diagShift_one_left, ← hu]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

theorem shiftMean_mem_region {u : G → 𝔼 → G} {S : Finset 𝔼} (hu : ∀ k, ∀ e ∉ S, u k e = 1) :
    shiftMean u ∈ (configNet 𝔼 G).region S :=
  Subalgebra.smul_mem _ (sum_mem fun k _ ↦ diagShift_mem_region (fun _ ↦ norm_one.le) _
    (fun _ _ _ ↦ rfl) (hu k)) _

theorem norm_flat_le (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (x : 𝔼 → G) :
    ‖(if shiftFlux s v x = 1 then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp

theorem norm_flatPlane_le (s : Equiv.Perm ℤ) (v : ℤ × ℤ) :
    ‖(flatPlane s v : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G)‖ ≤ 1 :=
  norm_diagShift_le (norm_flat_le s v) 1

theorem star_flatPlane (s : Equiv.Perm ℤ) (v : ℤ × ℤ) :
    star (flatPlane s v : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) = flatPlane s v :=
  star_diagShift_one_right (norm_flat_le s v) fun x ↦ by split_ifs <;> simp

theorem flatPlane_mem_region (s : Equiv.Perm ℤ) (v : ℤ × ℤ) :
    (flatPlane s v : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) ∈
      (configNet 𝔼 G).region (plaquetteLinks s v) := by
  refine diagShift_mem_region (norm_flat_le s v) 1 (fun x y h ↦ ?_) fun _ _ ↦ rfl
  have h1 : shiftFlux s v x = shiftFlux s v y := by
    unfold shiftFlux
    rw [h _ (by simp [plaquetteLinks]), h _ (by simp [plaquetteLinks]),
      h _ (by simp [plaquetteLinks]), h _ (by simp [plaquetteLinks])]
  simp only [h1]

theorem starShift_inv (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (k : G) :
    starShift s v k⁻¹ = (starShift s v k)⁻¹ := by
  simp only [starShift, Pi.mulSingle_inv, mul_inv]

theorem starShift_of_notMem (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (k : G) {e : 𝔼}
    (he : e ∉ starLinks s v) : starShift s v k e = 1 := by
  simp only [starLinks, mem_insert, mem_singleton, not_or] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  simp [starShift, h1, h2, h3, h4]

/-- The strength of the terms at a link. -/
def linkStrength (a b J : ℝ) : ℝ := (1 : ℕ) * (|a| * 2) + (3 : ℕ) * (|b| * 2) + (3 : ℕ) * (|J| * 2)

theorem term_properties {T : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G} {S : Finset 𝔼} (h1 : star T = T)
    (h2 : T ∈ (configNet 𝔼 G).region S) (h3 : ‖T‖ ≤ 1) (c : ℝ) :
    star ((c : ℂ) • (1 - T)) = (c : ℂ) • (1 - T) ∧
      (c : ℂ) • (1 - T) ∈ (configNet 𝔼 G).region S ∧ ‖(c : ℂ) • (1 - T)‖ ≤ |c| * 2 := by
  refine ⟨?_, Subalgebra.smul_mem _ (sub_mem (one_mem _) h2) _, ?_⟩
  · rw [star_smul, star_sub, star_one, h1, ← starRingEnd_apply, Complex.conj_ofReal]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    have h4 : ‖(1 : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith

/-- **The potential has a finite range**, with constants that depend on the couplings only. -/
theorem isFiniteRange_shiftPotential {s : Equiv.Perm ℤ} (hs : IsNearShift s) (a b J : ℝ) :
    IsFiniteRange (shiftPotential G s a b J) Z2.linkDistance 2 4 (linkStrength a b J)
      linkGrowth := by
  have hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ Z2.linkDistance x ≤ linkGrowth := fun Λ ↦
    Z2.summable_linkDistance.sum_le_tsum Λ fun _ _ ↦ by positivity
  have ha := fun e : 𝔼 ↦ term_properties (S := {e})
    (star_shiftMean fun k : G ↦ (Pi.mulSingle_inv (f := fun _ : 𝔼 ↦ G) e k))
    (shiftMean_mem_region fun k e' he' ↦ Pi.mulSingle_eq_of_ne (by simpa using he') _)
    (norm_shiftMean_le _) a
  have hb := fun v ↦ term_properties (star_flatPlane (G := G) s v) (flatPlane_mem_region s v)
    (norm_flatPlane_le s v) b
  have hJ := fun v ↦ term_properties (star_shiftMean fun k : G ↦ starShift_inv s v k)
    (shiftMean_mem_region fun k e he ↦ starShift_of_notMem s v k he) (norm_shiftMean_le _) J
  refine ((IsFiniteRange.ofTerms (C := fun e ↦ {e}) (fun e ↦ (ha e).1) (fun e ↦ (ha e).2.1)
    (by positivity) (fun e ↦ (ha e).2.2) (fun e ↦ (card_singleton e).le)
    (fun e x hx ↦ mem_singleton.2 (mem_singleton.1 hx).symm)
    (fun e ↦ (card_singleton e).le.trans (by norm_num)) (fun e x hx y hy ↦ ?_) hK).add
      (IsFiniteRange.ofTerms (C := fun e ↦ {e.1, (s.symm e.1.1, e.1.2), (e.1.1, s.symm e.1.2)})
        (fun v ↦ (hb v).1) (fun v ↦ (hb v).2.1) (by positivity) (fun v ↦ (hb v).2.2)
        (fun e ↦ card_le_three) (fun v x hx ↦ ?_) (fun v ↦ card_le_four)
        (fun v x hx y hy ↦ ?_) hK)).add
      (IsFiniteRange.ofTerms (C := fun e ↦ {e.1, (s e.1.1, e.1.2), (e.1.1, s e.1.2)})
        (fun v ↦ (hJ v).1) (fun v ↦ (hJ v).2.1) (by positivity) (fun v ↦ (hJ v).2.2)
        (fun e ↦ card_le_three) (fun v x hx ↦ ?_) (fun v ↦ card_le_four)
        (fun v x hx y hy ↦ ?_) hK)
  · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    exact Nat.le_add_right _ _
  · simp only [plaquetteLinks, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 := hs v.1
    have h2 := hs v.2
    simp only [plaquetteLinks, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [Z2.linkDistance] <;> omega
  · simp only [starLinks, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 := hs.symm v.1
    have h2 := hs.symm v.2
    simp only [starLinks, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [Z2.linkDistance] <;> omega

/-- The terms near `Z` depend only on the successor map near `Z`. -/
theorem shiftPotential_congr {s s' : Equiv.Perm ℤ} (a b J : ℝ) {Z : Finset 𝔼}
    (hZ : ∀ e ∈ Z, s e.1.1 = s' e.1.1 ∧ s e.1.2 = s' e.1.2 ∧ s.symm e.1.1 = s'.symm e.1.1 ∧
      s.symm e.1.2 = s'.symm e.1.2) :
    shiftPotential G s a b J Z = shiftPotential G s' a b J Z := by
  simp only [shiftPotential, Pi.add_apply]
  rw [Potential.ofTerms_congr (T := plaquetteLinks s) (T' := plaquetteLinks s')
      (f' := fun v ↦ (b : ℂ) • (1 - flatPlane s' v)) fun e he ↦ ?_,
    Potential.ofTerms_congr (T := starLinks s) (T' := starLinks s')
      (f' := fun v ↦ (J : ℂ) • (1 - shiftMean (starShift s' v))) fun e he ↦ ?_]
  · obtain ⟨-, -, h1, h2⟩ := hZ e he
    have h3 : (starShift s e.1 : G → 𝔼 → G) = starShift s' e.1 := by
      funext k
      rw [starShift, starShift, h1, h2]
    exact ⟨by simp only [starLinks, h1, h2], by rw [h3]⟩
  · obtain ⟨h1, h2, -, -⟩ := hZ e he
    have h3 : (shiftFlux s e.1 : (𝔼 → G) → G) = shiftFlux s' e.1 := by
      funext x
      rw [shiftFlux, shiftFlux, h1, h2]
    exact ⟨by simp only [plaquetteLinks, h1, h2], by simp only [flatPlane, h3]⟩

/-! ### The torus on the plane -/

variable (L : ℕ) [NeZero L]

/-- The middle of the torus. -/
def middle : ZMod L × ZMod L := ((L / 2 : ℕ), (L / 2 : ℕ))

/-- **The torus cut open**, with the vertex `(L/2, L/2)` at the origin. -/
def planeLink : TorusLink L L ↪ 𝔼 :=
  (((Equiv.subRight (middle L)).prodCongr (Equiv.refl Bool)).toEmbedding).trans (torusLink L)

/-- The vertices of the torus on the plane. -/
def planeVertex : ZMod L × ZMod L ↪ ℤ × ℤ :=
  (Equiv.subRight (middle L)).toEmbedding.trans (torusVertex L)

theorem planeLink_apply (v : ZMod L × ZMod L) (i : Bool) :
    planeLink L (v, i) = (planeVertex L v, i) := rfl

theorem univ_map_planeLink : univ.map (planeLink L) = torusWindow L := by
  rw [planeLink, ← Finset.map_map, map_univ_equiv, torusWindow]

theorem torusShift_planeVertex_fst (v : ZMod L × ZMod L) :
    (torusShift L (planeVertex L v).1, (planeVertex L v).2) = planeVertex L (v.1 + 1, v.2) := by
  refine Prod.ext ?_ rfl
  refine (Z2.torusShift_centred L _).trans (congrArg (centred L) ?_)
  exact (sub_add_eq_add_sub _ _ _)

theorem torusShift_planeVertex_snd (v : ZMod L × ZMod L) :
    ((planeVertex L v).1, torusShift L (planeVertex L v).2) = planeVertex L (v.1, v.2 + 1) := by
  refine Prod.ext rfl ?_
  refine (Z2.torusShift_centred L _).trans (congrArg (centred L) ?_)
  exact (sub_add_eq_add_sub _ _ _)

theorem torusShift_symm_planeVertex_fst (v : ZMod L × ZMod L) :
    ((torusShift L).symm (planeVertex L v).1, (planeVertex L v).2) =
      planeVertex L (v.1 - 1, v.2) := by
  refine Prod.ext ?_ rfl
  refine (Z2.torusShift_symm_centred L _).trans (congrArg (centred L) ?_)
  exact sub_right_comm _ _ _

theorem torusShift_symm_planeVertex_snd (v : ZMod L × ZMod L) :
    ((planeVertex L v).1, (torusShift L).symm (planeVertex L v).2) =
      planeVertex L (v.1, v.2 - 1) := by
  refine Prod.ext rfl ?_
  refine (Z2.torusShift_symm_centred L _).trans (congrArg (centred L) ?_)
  exact sub_right_comm _ _ _

variable (G) in
/-- **The potential of the torus on the plane.** -/
def torusPotential (a b J : ℝ) : Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  shiftPotential G (torusShift L) a b J

/-! ### The Hamiltonian of the torus -/

variable {L}

/-- The mean over the gauge transformations at a vertex. -/
def vertexMean (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ) (g : TorusLink L L → G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ k, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g)

/-- **The Hamiltonian with the energy of the charges**,
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`, on all wave functions. -/
def chargedHamiltonian (a b J : ℂ) (f : (TorusLink L L → G) → ℂ) (g : TorusLink L L → G) : ℂ :=
  gaugeHamiltonian a b f g + J * ∑ v, (f g - vertexMean v f g)

/-- **A state of the torus as a state of the links of the plane.** -/
def onPlane (f : (TorusLink L L → G) → ℂ) : ConfigL2 𝔼 G := finiteL2 (placeValues (planeLink L)) f

theorem mulSingle_eq_placeValues {E : Type*} [Fintype E] [DecidableEq E] (w : E ↪ 𝔼) (e : E)
    (k : G) : (Pi.mulSingle (w e) k : 𝔼 → G) = placeValues w (Pi.mulSingle e k) := by
  funext x
  by_cases hx : ∃ e', w e' = x
  · obtain ⟨e', rfl⟩ := hx
    rw [placeValues_apply, Pi.mulSingle_apply, Pi.mulSingle_apply]
    simp only [w.injective.eq_iff]
  · push Not at hx
    rw [placeValues_of_notMem w _ hx, Pi.mulSingle_eq_of_ne (hx e).symm]

theorem shiftMean_onPlane {u : G → 𝔼 → G} {u' : G → TorusLink L L → G}
    (hu : ∀ k, u k = placeValues (planeLink L) (u' k)) (f : (TorusLink L L → G) → ℂ) :
    shiftMean u (onPlane f) =
      onPlane fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, f (g * u' k) := by
  rw [shiftMean, _root_.smul_apply, _root_.sum_apply]
  simp only [hu, onPlane, diagShift_finiteL2 _ (fun _ ↦ norm_one.le), one_mul]
  refine lp.ext (funext fun x ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    simp only [finiteL2_apply, smul_eq_mul]
  · push Not at hx
    simp only [finiteL2_apply_of_notMem _ _ hx, sum_const_zero, smul_zero]

theorem shiftFlux_placeValues (v : ZMod L × ZMod L) (g : TorusLink L L → G) :
    shiftFlux (torusShift L) (planeVertex L v) (placeValues (planeLink L) g) =
      flux (torusPlaquettes L L) g v := by
  rw [shiftFlux, torusShift_planeVertex_fst, torusShift_planeVertex_snd, flux_torus]
  simp only [← planeLink_apply, placeValues_apply]

theorem flatPlane_onPlane (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ) :
    flatPlane (torusShift L) (planeVertex L v) (onPlane f) =
      onPlane fun g ↦ if flux (torusPlaquettes L L) g v = 1 then f g else 0 := by
  have h1 : (1 : 𝔼 → G) = placeValues (planeLink L) 1 := by
    funext x
    by_cases hx : ∃ e, planeLink L e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [placeValues_apply]
      rfl
    · push Not at hx
      rw [placeValues_of_notMem _ _ hx]
      rfl
  rw [flatPlane, h1, onPlane, diagShift_finiteL2 _ (norm_flat_le _ _)]
  simp only [shiftFlux_placeValues, mul_one, ite_mul, one_mul, zero_mul]
  rfl

theorem starShift_planeVertex (v : ZMod L × ZMod L) (k : G) :
    starShift (torusShift L) (planeVertex L v) k = placeValues (planeLink L)
      (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1) := by
  rw [starShift, torusShift_symm_planeVertex_fst, torusShift_symm_planeVertex_snd]
  simp only [← planeLink_apply, mulSingle_eq_placeValues, ← placeValues_mul]
  congr 1
  funext ⟨w, i⟩
  have h1 : (w.1 + 1, w.2) = v ↔ w = (v.1 - 1, v.2) := by
    rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
  have h2 : (w.1, w.2 + 1) = v ↔ w = (v.1, v.2 - 1) := by
    rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
  have h3 : ∀ (P : Prop) [Decidable P], (if P then k else 1)⁻¹ = if P then k⁻¹ else 1 :=
    fun P _ ↦ by split_ifs <;> simp
  cases i
  · change _ = (Pi.mulSingle v k : ZMod L × ZMod L → G) w * 1 *
      ((Pi.mulSingle v k : ZMod L × ZMod L → G) (w.1 + 1, w.2))⁻¹
    simp [Pi.mulSingle_apply, h1, h3]
  · change _ = (Pi.mulSingle v k : ZMod L × ZMod L → G) w * 1 *
      ((Pi.mulSingle v k : ZMod L × ZMod L → G) (w.1, w.2 + 1))⁻¹
    simp [Pi.mulSingle_apply, h2, h3]

private theorem mem_vertices_iff {T : ℤ × ℤ → Finset 𝔼}
    (h1 : ∀ v : ZMod L × ZMod L, T (planeVertex L v) ⊆ torusWindow L)
    (h2 : ∀ v, (v, false) ∈ T v) (v : ℤ × ℤ) :
    v ∈ univ.map (planeVertex L) ↔ T v ⊆ torusWindow L ∧ v ∈ (T v).image Prod.fst := by
  constructor
  · intro hv
    obtain ⟨w, -, rfl⟩ := mem_map.1 hv
    exact ⟨h1 w, mem_image.2 ⟨_, h2 _, rfl⟩⟩
  · rintro ⟨h3, -⟩
    have h4 := h3 (h2 v)
    rw [← univ_map_planeLink] at h4
    obtain ⟨e, -, he⟩ := mem_map.1 h4
    exact mem_map.2 ⟨e.1, mem_univ _, congrArg Prod.fst he⟩

theorem planeLink_mem_torusWindow (e : TorusLink L L) : planeLink L e ∈ torusWindow L := by
  rw [← univ_map_planeLink]
  exact mem_map_of_mem _ (mem_univ e)

/-- **The potential of the torus on the plane gives the Hamiltonian of the torus.** -/
theorem totalOn_torusPotential (a b J : ℝ) (f : (TorusLink L L → G) → ℂ) :
    Potential.totalOn (torusWindow L) (torusPotential G L a b J) (onPlane f) =
      onPlane (chargedHamiltonian a b J f) := by
  have hw : ∀ e : 𝔼, e ∈ torusWindow L ↔ ({e} : Finset 𝔼) ⊆ torusWindow L ∧
      e ∈ ({e} : Finset 𝔼).image id := fun e ↦ by simp
  have hp : ∀ v : ZMod L × ZMod L,
      plaquetteLinks (torusShift L) (planeVertex L v) ⊆ torusWindow L := fun v e he ↦ by
    rw [plaquetteLinks, torusShift_planeVertex_fst, torusShift_planeVertex_snd] at he
    simp only [← planeLink_apply, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact planeLink_mem_torusWindow _
  have hs : ∀ v : ZMod L × ZMod L,
      starLinks (torusShift L) (planeVertex L v) ⊆ torusWindow L := fun v e he ↦ by
    rw [starLinks, torusShift_symm_planeVertex_fst, torusShift_symm_planeVertex_snd] at he
    simp only [← planeLink_apply, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact planeLink_mem_torusWindow _
  rw [torusPotential, shiftPotential, Potential.totalOn_add, Potential.totalOn_add,
    Potential.totalOn_ofTerms _ hw,
    Potential.totalOn_ofTerms _ (mem_vertices_iff hp fun v ↦ by simp [plaquetteLinks]),
    Potential.totalOn_ofTerms _ (mem_vertices_iff hs fun v ↦ by simp [starLinks]),
    ← univ_map_planeLink, sum_map, sum_map, sum_map]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, flatPlane_onPlane, shiftMean_onPlane (mulSingle_eq_placeValues _ _),
    shiftMean_onPlane (starShift_planeVertex _)]
  refine lp.ext (funext fun x ↦ ?_)
  simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    simp only [onPlane, finiteL2_apply, chargedHamiltonian, gaugeHamiltonian, vertexMean, mul_sum]
    have h1 : ∀ (e : TorusLink L L) (k : G), g * Pi.mulSingle e k =
        Function.update g e (g e * k) := fun e k ↦ by
      funext e'
      by_cases he : e' = e
      · subst he; simp
      · simp [he]
    have h2 : ∀ (v : ZMod L × ZMod L) (k : G),
        g * gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1 =
          gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) g := fun v k ↦ by
      rw [gaugeAct_eq_mul _ g, mul_comm]
    simp only [h1, h2]
    congr 2
    refine sum_congr rfl fun e _ ↦ ?_
    congr 2
    exact Fintype.sum_equiv (Equiv.mulLeft (g e)) _ _ fun k ↦ rfl
  · push Not at hx
    simp only [onPlane, finiteL2_apply_of_notMem _ _ hx, sub_zero, mul_zero, sum_const_zero,
      add_zero]

/-! ### Larger and larger tori -/

/-- **The tori converge locally to the plane.** -/
theorem convergesLocally_torusPotential (a b J : ℝ) {I : Type*} {l : Filter I} {L : I → ℕ}
    [∀ i, NeZero (L i)] (hL : Tendsto L l atTop) :
    ConvergesLocally l (fun i ↦ torusPotential G (L i) a b J) (fun i ↦ torusWindow (L i))
      (planePotential G a b J) Z2.linkDistance 2 4 (linkStrength a b J) linkGrowth where
  limit := isFiniteRange_shiftPotential Z2.isNearShift_addRight a b J
  finite i := isFiniteRange_shiftPotential (Z2.isNearShift_torusShift (L i)) a b J
  ball_subset R := by
    filter_upwards [hL.eventually_ge_atTop (2 * R + 3)] with i hi e he
    rw [Z2.linkDistance] at he
    exact Z2.mem_torusWindow (L i) (by omega) (by omega)
  eq_of_ball R := by
    filter_upwards [hL.eventually_ge_atTop (2 * R + 3)] with i hi Z hZ
    refine shiftPotential_congr a b J fun e he ↦ ?_
    have h1 := hZ e he
    rw [Z2.linkDistance] at h1
    exact ⟨Z2.torusShift_eq (L i) (by omega), Z2.torusShift_eq (L i) (by omega),
      Z2.torusShift_symm_eq (L i) (by omega), Z2.torusShift_symm_eq (L i) (by omega)⟩

end LGT.AbelianPotts

end
