/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupPlane.TorusStates
import LGTLean.Examples.LargeGroupTwoFields

/-!
# The gauge theory of a finite group in two fields on the infinite plane

For a finite group `G`, abelian or not, the Hamiltonian

  `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on the links of the infinite square lattice is a potential of finite range
(`LGT.GroupPlane.twoFieldPotential`): the potential of
`LGTLean/Examples/GroupPlane/Potential.lean`, with the energy of the charges, `R_v` the mean over
the gauge transformations at `v`, and the second field, `P'_e` the projection on `g_e = 1`.

* `LGT.GroupPlane.chargeMean`, `LGT.GroupPlane.unitPlane`: `R_v` and `P'_e`.
* `LGT.GroupPlane.isFiniteRange_twoFieldPotential`: the range is finite, with constants that are
  the same for all couplings below given bounds.
* `LGT.GroupPlane.totalOn_twoFieldPotential`: the operator of the potential of the torus is the
  Hamiltonian of the torus (`LGT.GroupElement.torusTwoFieldHamiltonian`).

For an abelian group and `h = 0` the potential with charges is also
`LGT.AbelianPotts.shiftPotential`, where the gauge transformations are translations from one side.
That the two agree is not a statement here.
-/

open Finset Filter ManyBody Function
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupPlane

open GroupElement
open Z2 (linkGrowth IsNearShift torusShift torusWindow)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {s : Equiv.Perm ℤ}

/-! ### The gauge transformations at a vertex -/

theorem vertexAct_vertexAct (v : ℤ × ℤ) (k k' : G) (x : 𝔼 → G) :
    vertexAct s v k (vertexAct s v k' x) = vertexAct s v (k * k') x := by
  funext e
  simp only [vertexAct]
  split_ifs <;> group

theorem vertexAct_one (v : ℤ × ℤ) (x : 𝔼 → G) : vertexAct s v 1 x = x := by
  funext e
  simp [vertexAct]

theorem star_vertexOp (v : ℤ × ℤ) (k : G) : star (vertexOp s v k) = vertexOp s v k⁻¹ := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [star_ketL2_apply, vertexOp_apply, vertexOp_apply, ketL2_apply, ketL2_apply]
  have h1 : vertexAct s v k y = x ↔ vertexAct s v k⁻¹ x = y := by
    constructor
    · rintro rfl
      rw [vertexAct_vertexAct, inv_mul_cancel, vertexAct_one]
    · rintro rfl
      rw [vertexAct_vertexAct, mul_inv_cancel, vertexAct_one]
  simp only [h1]
  split_ifs <;> simp

theorem norm_vertexOp_le (v : ℤ × ℤ) (k : G) : ‖vertexOp s v k‖ ≤ 1 := by
  have h1 : star (vertexOp s v k) * vertexOp s v k = 1 := by
    refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
    rw [star_vertexOp, mul_apply_eq_comp, vertexOp_apply, vertexOp_apply, vertexAct_vertexAct,
      mul_inv_cancel, vertexAct_one]
    rfl
  have h2 : ‖vertexOp s v k‖ * ‖vertexOp s v k‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (vertexOp s v k)]

variable (G s) in
/-- The mean over the gauge transformations at a vertex: the projection on no charge. -/
def chargeMean (v : ℤ × ℤ) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k, vertexOp s v k

variable (G) in
/-- The projection on the value one of a link. -/
def unitPlane (e : 𝔼) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if x e = 1 then 1 else 0) 1

theorem star_chargeMean (v : ℤ × ℤ) : star (chargeMean G s v) = chargeMean G s v := by
  rw [chargeMean, star_smul, star_sum, star_inv₀, star_natCast]
  congr 1
  simp only [star_vertexOp]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

theorem norm_chargeMean_le (v : ℤ × ℤ) : ‖chargeMean G s v‖ ≤ 1 := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [chargeMean, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ ↦
    norm_vertexOp_le v k).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_one]

theorem chargeMean_mem_region (v : ℤ × ℤ) :
    chargeMean G s v ∈ (configNet 𝔼 G).region (vertexLinks s v) :=
  Subalgebra.smul_mem _ (sum_mem fun k _ ↦ vertexOp_mem_region v k) _

theorem norm_unit_le (e : 𝔼) (x : 𝔼 → G) : ‖(if x e = 1 then 1 else 0 : ℂ)‖ ≤ 1 := by
  split_ifs <;> simp

theorem norm_unitPlane_le (e : 𝔼) : ‖unitPlane G e‖ ≤ 1 := norm_diagShift_le (norm_unit_le e) 1

theorem star_unitPlane (e : 𝔼) : star (unitPlane G e) = unitPlane G e :=
  star_diagShift_one_right (norm_unit_le e) fun x ↦ by split_ifs <;> simp

theorem unitPlane_mem_region (e : 𝔼) : unitPlane G e ∈ (configNet 𝔼 G).region {e} := by
  refine diagShift_mem_region (norm_unit_le e) 1 (fun x y h ↦ ?_) fun _ _ ↦ rfl
  simp only [h e (mem_singleton_self e)]

/-! ### The potential -/

variable (G) in
/-- The energy of the charges and the second field. -/
def matterPotential (s : Equiv.Perm ℤ) (J h : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  Potential.ofTerms Prod.fst (vertexLinks s) (fun v ↦ (J : ℂ) • (1 - chargeMean G s v)) +
    Potential.ofTerms id (fun e ↦ {e}) (fun e ↦ (h : ℂ) • (1 - unitPlane G e))

variable (G) in
/-- **The potential of the gauge theory in two fields**, if `s` is the successor map of both
coordinates. -/
def twoFieldPotential (s : Equiv.Perm ℤ) (a b J h : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  gaugePotential G s a b + matterPotential G s J h

/-- **The potential has a finite range**, with constants that depend on bounds for the couplings
only. -/
theorem isFiniteRange_twoFieldPotential (hs : IsNearShift s) {a b J h A B C D : ℝ}
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hC : |J| ≤ C) (hD : |h| ≤ D) :
    IsFiniteRange (twoFieldPotential G s a b J h) Z2.linkDistance 2 4
      ((1 : ℕ) * (A * 2) + (3 : ℕ) * (B * 2) + ((3 : ℕ) * (C * 2) + (1 : ℕ) * (D * 2)))
        linkGrowth := by
  have hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ Z2.linkDistance x ≤ linkGrowth := fun Λ ↦
    Z2.summable_linkDistance.sum_le_tsum Λ fun _ _ ↦ by positivity
  have hC0 := (abs_nonneg J).trans hC
  have hD0 := (abs_nonneg h).trans hD
  have hJ := fun v ↦ term_properties (star_chargeMean (G := G) (s := s) v)
    (chargeMean_mem_region v) (norm_chargeMean_le v) J
  have hh := fun e ↦ term_properties (star_unitPlane (G := G) e) (unitPlane_mem_region e)
    (norm_unitPlane_le e) h
  refine (isFiniteRange_gaugePotential hs hA hB).add
    ((IsFiniteRange.ofTerms (C := fun e ↦ {e.1, (s e.1.1, e.1.2), (e.1.1, s e.1.2)})
      (fun v ↦ (hJ v).1) (fun v ↦ (hJ v).2.1) (by positivity)
      (fun v ↦ (hJ v).2.2.trans (by linarith)) (fun e ↦ card_le_three) (fun v x hx ↦ ?_)
      (fun v ↦ card_le_four) (fun v x hx y hy ↦ ?_) hK).add
    (IsFiniteRange.ofTerms (C := fun e ↦ {e}) (fun e ↦ (hh e).1) (fun e ↦ (hh e).2.1)
      (by positivity) (fun e ↦ (hh e).2.2.trans (by linarith)) (fun e ↦ (card_singleton e).le)
      (fun e x hx ↦ mem_singleton.2 (mem_singleton.1 hx).symm)
      (fun e ↦ (card_singleton e).le.trans (by norm_num)) (fun e x hx y hy ↦ ?_) hK))
  · simp only [vertexLinks, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 := hs.symm v.1
    have h2 := hs.symm v.2
    simp only [vertexLinks, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [Z2.linkDistance] <;> omega
  · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    exact Nat.le_add_right _ _

/-- The terms near `Z` depend only on the successor map near `Z`. -/
theorem twoFieldPotential_congr {s' : Equiv.Perm ℤ} (a b J h : ℝ) {Z : Finset 𝔼}
    (hZ : ∀ e ∈ Z, s e.1.1 = s' e.1.1 ∧ s e.1.2 = s' e.1.2 ∧ s.symm e.1.1 = s'.symm e.1.1 ∧
      s.symm e.1.2 = s'.symm e.1.2) :
    twoFieldPotential G s a b J h Z = twoFieldPotential G s' a b J h Z := by
  simp only [twoFieldPotential, matterPotential, Pi.add_apply]
  rw [gaugePotential_congr a b fun e he ↦ ⟨(hZ e he).1, (hZ e he).2.1⟩,
    Potential.ofTerms_congr (T := vertexLinks s) (T' := vertexLinks s')
      (f' := fun v ↦ (J : ℂ) • (1 - chargeMean G s' v)) fun e he ↦ ?_]
  obtain ⟨-, -, h1, h2⟩ := hZ e he
  exact ⟨by simp only [vertexLinks, h1, h2], by
    simp only [chargeMean, vertexOp_congr h1 h2]⟩

/-! ### The torus -/

variable {L : ℕ} [NeZero L]

theorem unitPlane_onPlane (e : (ZMod L × ZMod L) × Bool)
    (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) : unitPlane G (planeLink L e) (onPlane f) =
      onPlane fun g ↦ if g e = 1 then f g else 0 := by
  have h1 : (1 : 𝔼 → G) = placeValues (planeLink L) 1 := by
    funext x
    by_cases hx : ∃ e, planeLink L e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [placeValues_apply]
      rfl
    · push Not at hx
      rw [placeValues_of_notMem _ _ hx]
      rfl
  rw [unitPlane, h1, onPlane, diagShift_finiteL2 _ (norm_unit_le _)]
  simp only [placeValues_apply, mul_one, ite_mul, one_mul, zero_mul]
  rfl

theorem chargeMean_onPlane (v : ZMod L × ZMod L) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    chargeMean G (torusShift L) (planeVertex L v) (onPlane f) = onPlane fun g ↦
      (Fintype.card G : ℂ)⁻¹ * ∑ k, f (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v k) g) := by
  rw [chargeMean, _root_.smul_apply, _root_.sum_apply]
  simp only [vertexOp_onPlane]
  refine lp.ext (funext fun x ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    simp only [onPlane, finiteL2_apply, smul_eq_mul]
  · push Not at hx
    simp only [onPlane, finiteL2_apply_of_notMem _ _ hx, sum_const_zero, smul_zero]

/-- **The potential of the torus on the plane gives the Hamiltonian of the torus.** -/
theorem totalOn_twoFieldPotential (a b J h : ℝ) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    Potential.totalOn (torusWindow L) (twoFieldPotential G (torusShift L) a b J h) (onPlane f) =
      onPlane fun g ↦ torusTwoFieldHamiltonian G L a b J h (WithLp.toLp 2 f) g := by
  have hw : ∀ e : 𝔼, e ∈ torusWindow L ↔ ({e} : Finset 𝔼) ⊆ torusWindow L ∧
      e ∈ ({e} : Finset 𝔼).image id := fun e ↦ by simp
  have hp : ∀ v : ZMod L × ZMod L,
      vertexLinks (torusShift L) (planeVertex L v) ⊆ torusWindow L := fun v e he ↦ by
    rw [vertexLinks, torusShift_symm_planeVertex_fst, torusShift_symm_planeVertex_snd] at he
    simp only [← planeLink_apply, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact planeLink_mem_torusWindow _
  rw [twoFieldPotential, matterPotential, Potential.totalOn_add, Potential.totalOn_add,
    Potential.totalOn_ofTerms _ hw,
    Potential.totalOn_ofTerms _ (mem_vertices_iff hp fun v ↦ by simp [vertexLinks]),
    _root_.add_apply, totalOn_gaugePotential, ← univ_map_planeLink, sum_map, sum_map]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, unitPlane_onPlane, chargeMean_onPlane]
  refine lp.ext (funext fun x ↦ ?_)
  simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    simp only [onPlane, finiteL2_apply]
    simp only [torusTwoFieldHamiltonian, twoFieldHamiltonian, waveHamiltonian,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.sub_apply, linkAverage_apply, flatPart_apply, vertexAverage_apply, unitPart_apply,
      smul_eq_mul, squareTorusPlaquettes, mul_sum]
  · push Not at hx
    simp only [onPlane, finiteL2_apply_of_notMem _ _ hx, sub_zero, mul_zero, sum_const_zero,
      add_zero]

end LGT.GroupPlane

end
