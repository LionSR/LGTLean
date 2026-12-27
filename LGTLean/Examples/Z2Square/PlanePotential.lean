/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConvergentPotentials
import LGTLean.Net.SignFlip
import LGTLean.Net.TermPotential
import LGTLean.Examples.Z2Square.HiggsPhases
import LGTLean.Examples.Z2Square.LocalOperators
import LGTLean.Examples.Z2Square.TrivialPhase
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The toric code in two fields on the infinite plane

On the links `(v, i)`, `v ∈ ℤ²`, of the infinite square lattice the Hamiltonian

  `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`

is a potential of finite range (`LGT.Z2.planePotential`, `LGT.Z2.isFiniteRange_shiftPotential`), and
so defines a dynamics of the quasi-local operators, for all couplings.

The `L × L` torus is cut open and placed on the plane, with the links at the positions
`-L/2 < x ≤ L/2` (`LGT.Z2.torusLink`). The terms across the seam join the two sides of this square.
They are the terms of the same potential with another successor map of the coordinates: `x ↦ x + 1`
in the plane, and the cyclic shift of the square for the torus (`LGT.Z2.torusShift`).

* `LGT.Z2.totalOn_torusPotential_placeState`: the operator of the potential of the torus in the
  square is the Hamiltonian of the torus, `LGT.Z2.twoFieldHamiltonian`.
* `LGT.Z2.convergesLocally_torusPotential`: for `L → ∞` the terms in a fixed ball are those of the
  plane.
-/

open Finset Filter ManyBody
open scoped symmDiff InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

local notation "𝔼" => (ℤ × ℤ) × Bool

/-! ### The terms for a successor map -/

/-- The links of the plaquette at `v`, if `s` is the successor map of both coordinates. -/
def shiftPlaquette (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : Finset 𝔼 :=
  (({(v, false)} ∆ {((s v.1, v.2), true)}) ∆ {((v.1, s v.2), false)}) ∆ {(v, true)}

/-- The links with an end at `v`, if `s` is the successor map of both coordinates. -/
def shiftStar (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : Finset 𝔼 :=
  (({(v, true)} ∆ {(v, false)}) ∆ {((v.1, s.symm v.2), true)}) ∆ {((s.symm v.1, v.2), false)}

/-- **The potential of the toric code in two fields**, if `s` is the successor map of both
coordinates. -/
def shiftPotential (s : Equiv.Perm ℤ) (κ b J h : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ :=
  Potential.ofTerms id (fun e ↦ {e})
      (fun e ↦ (κ : ℂ) • (1 - signFlip ∅ {e}) - (h : ℂ) • signFlip {e} ∅) +
    Potential.ofTerms Prod.fst (shiftPlaquette s)
      (fun v ↦ (-b : ℂ) • signFlip (shiftPlaquette s v) ∅) +
    Potential.ofTerms Prod.fst (shiftStar s) fun v ↦ (-J : ℂ) • signFlip ∅ (shiftStar s v)

/-- **The toric code in two fields on the plane**,
`κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, as a potential. -/
def planePotential (κ b J h : ℝ) : Finset 𝔼 → ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ :=
  shiftPotential (Equiv.addRight 1) κ b J h

/-! ### The range -/

/-- The distance of a link from the origin. -/
def linkDistance (e : 𝔼) : ℕ := e.1.1.natAbs + e.1.2.natAbs

theorem summable_linkDistance : Summable fun e : 𝔼 ↦ (1 / 2 : ℝ) ^ linkDistance e := by
  have h1 : Summable fun n : ℤ ↦ (1 / 2 : ℝ) ^ n.natAbs := by
    have h2 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact summable_int_iff_summable_nat_and_neg.2 ⟨by simpa using h2, by simpa using h2⟩
  have h2 : Summable fun v : ℤ × ℤ ↦ (1 / 2 : ℝ) ^ v.1.natAbs * (1 / 2 : ℝ) ^ v.2.natAbs :=
    h1.mul_of_nonneg h1 (fun _ ↦ by positivity) fun _ ↦ by positivity
  have h3 : Summable fun e : 𝔼 ↦
      ((1 / 2 : ℝ) ^ e.1.1.natAbs * (1 / 2 : ℝ) ^ e.1.2.natAbs) * (fun _ : Bool ↦ (1 : ℝ)) e.2 :=
    h2.mul_of_nonneg (g := fun _ : Bool ↦ (1 : ℝ)) (Summable.of_finite)
      (fun _ ↦ by positivity) fun _ ↦ zero_le_one
  refine h3.congr fun e ↦ ?_
  rw [linkDistance, pow_add, mul_one]

/-- The growth of the balls of links. -/
def linkGrowth : ℝ := ∑' e : 𝔼, (1 / 2 : ℝ) ^ linkDistance e

/-- The successor map changes the distance from the origin by at most one. -/
def IsNearShift (s : Equiv.Perm ℤ) : Prop :=
  ∀ x, (s x).natAbs ≤ x.natAbs + 1 ∧ x.natAbs ≤ (s x).natAbs + 1

theorem IsNearShift.symm {s : Equiv.Perm ℤ} (h : IsNearShift s) : IsNearShift s.symm := fun x ↦ by
  have h1 := h (s.symm x)
  rw [Equiv.apply_symm_apply] at h1
  exact ⟨h1.2, h1.1⟩

theorem isNearShift_addRight : IsNearShift (Equiv.addRight 1) := fun x ↦ by
  change (x + 1).natAbs ≤ _ ∧ _ ≤ (x + 1).natAbs + 1
  omega

theorem mem_shiftPlaquette {s : Equiv.Perm ℤ} {v : ℤ × ℤ} {e : 𝔼} (h : e ∈ shiftPlaquette s v) :
    e = (v, false) ∨ e = ((s v.1, v.2), true) ∨ e = ((v.1, s v.2), false) ∨ e = (v, true) :=
  mem_four h

theorem mem_shiftStar {s : Equiv.Perm ℤ} {v : ℤ × ℤ} {e : 𝔼} (h : e ∈ shiftStar s v) :
    e = (v, true) ∨ e = (v, false) ∨ e = ((v.1, s.symm v.2), true) ∨
      e = ((s.symm v.1, v.2), false) :=
  mem_four h

/-- The strength of the terms at a link. -/
def linkStrength (κ b J h : ℝ) : ℝ := (1 : ℕ) * (|κ| * 2 + |h|) + (3 : ℕ) * |b| + (3 : ℕ) * |J|

/-- **The potential has a finite range**, with constants that depend on the couplings only. -/
theorem isFiniteRange_shiftPotential {s : Equiv.Perm ℤ} (hs : IsNearShift s) (κ b J h : ℝ) :
    IsFiniteRange (shiftPotential s κ b J h) linkDistance 2 4 (linkStrength κ b J h)
      linkGrowth := by
  have hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ linkDistance x ≤ linkGrowth := fun Λ ↦
    summable_linkDistance.sum_le_tsum Λ fun _ _ ↦ by positivity
  have hsmul : ∀ (c : ℝ) (T : ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ), star T = T →
      star ((c : ℂ) • T) = (c : ℂ) • T := fun c T hT ↦ by
    rw [star_smul, hT, ← starRingEnd_apply, Complex.conj_ofReal]
  have hneg : ∀ c : ℝ, (-c : ℂ) = ((-c : ℝ) : ℂ) := fun c ↦ by push_cast; rfl
  have hnorm : ∀ (c : ℝ) (G F : Finset 𝔼), ‖(-c : ℂ) • signFlip G F‖ ≤ |c| := fun c G F ↦ by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_signFlip_le G F)
  refine ((IsFiniteRange.ofTerms (C := fun e ↦ {e}) (fun e ↦ ?_) (fun e ↦ ?_) (by positivity)
    (fun e ↦ ?_) (fun e ↦ ?_) (fun e x hx ↦ ?_) (fun e ↦ ?_) (fun e x hx y hy ↦ ?_) hK).add
      (IsFiniteRange.ofTerms (C := fun e ↦ {e.1, (s.symm e.1.1, e.1.2), (e.1.1, s.symm e.1.2)})
        (fun v ↦ ?_) (fun v ↦ ?_) (abs_nonneg b) (fun v ↦ hnorm b _ _) (fun e ↦ card_le_three)
        (fun v x hx ↦ ?_) (fun v ↦ card_four_le _ _ _ _) (fun v x hx y hy ↦ ?_) hK)).add
      (IsFiniteRange.ofTerms (C := fun e ↦ {e.1, (s e.1.1, e.1.2), (e.1.1, s e.1.2)})
        (fun v ↦ ?_) (fun v ↦ ?_) (abs_nonneg J) (fun v ↦ hnorm J _ _) (fun e ↦ card_le_three)
        (fun v x hx ↦ ?_) (fun v ↦ card_four_le _ _ _ _) (fun v x hx y hy ↦ ?_) hK)
  · rw [star_sub, hsmul, hsmul _ _ (star_signFlip (.inr rfl))]
    rw [star_sub, star_one, star_signFlip (.inl rfl)]
  · have h1 := signFlip_mem_region (∅ : Finset 𝔼) {e}
    have h2 := signFlip_mem_region ({e} : Finset 𝔼) ∅
    rw [empty_union] at h1
    rw [union_empty] at h2
    exact sub_mem (Subalgebra.smul_mem _ (sub_mem (one_mem _) h1) _) (Subalgebra.smul_mem _ h2 _)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      have h1 := norm_signFlip_le (∅ : Finset 𝔼) {e}
      have h2 := norm_signFlip_le (∅ : Finset 𝔼) ∅
      rw [signFlip_empty] at h2
      linarith
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_signFlip_le _ _)
  · exact (card_singleton e).le
  · exact mem_singleton.2 (mem_singleton.1 hx).symm
  · exact (card_singleton e).le.trans (by norm_num)
  · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    exact Nat.le_add_right _ _
  · rw [hneg]
    exact hsmul _ _ (star_signFlip (.inr rfl))
  · have h2 := signFlip_mem_region (shiftPlaquette s v) ∅
    rw [union_empty] at h2
    exact Subalgebra.smul_mem _ h2 _
  · rcases mem_shiftPlaquette hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 := hs v.1
    have h2 := hs v.2
    rcases mem_shiftPlaquette hx with rfl | rfl | rfl | rfl <;>
      rcases mem_shiftPlaquette hy with rfl | rfl | rfl | rfl <;>
      simp only [linkDistance] <;> omega
  · rw [hneg]
    exact hsmul _ _ (star_signFlip (.inl rfl))
  · have h2 := signFlip_mem_region ∅ (shiftStar s v)
    rw [empty_union] at h2
    exact Subalgebra.smul_mem _ h2 _
  · rcases mem_shiftStar hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 := hs.symm v.1
    have h2 := hs.symm v.2
    rcases mem_shiftStar hx with rfl | rfl | rfl | rfl <;>
      rcases mem_shiftStar hy with rfl | rfl | rfl | rfl <;>
      simp only [linkDistance] <;> omega

/-- The terms near `Z` depend only on the successor map near `Z`. -/
theorem shiftPotential_congr {s s' : Equiv.Perm ℤ} (κ b J h : ℝ) {Z : Finset 𝔼}
    (hZ : ∀ e ∈ Z, s e.1.1 = s' e.1.1 ∧ s e.1.2 = s' e.1.2 ∧ s.symm e.1.1 = s'.symm e.1.1 ∧
      s.symm e.1.2 = s'.symm e.1.2) :
    shiftPotential s κ b J h Z = shiftPotential s' κ b J h Z := by
  have h1 : ∀ e ∈ Z, shiftPlaquette s e.1 = shiftPlaquette s' e.1 := fun e he ↦ by
    obtain ⟨h1, h2, -, -⟩ := hZ e he
    rw [shiftPlaquette, shiftPlaquette, h1, h2]
  have h2 : ∀ e ∈ Z, shiftStar s e.1 = shiftStar s' e.1 := fun e he ↦ by
    obtain ⟨-, -, h1, h2⟩ := hZ e he
    rw [shiftStar, shiftStar, h1, h2]
  simp only [shiftPotential, Pi.add_apply]
  rw [Potential.ofTerms_congr (T := shiftPlaquette s) (T' := shiftPlaquette s')
      (f' := fun v ↦ (-b : ℂ) • signFlip (shiftPlaquette s' v) ∅)
      fun e he ↦ ⟨h1 e he, by rw [h1 e he]⟩,
    Potential.ofTerms_congr (T := shiftStar s) (T' := shiftStar s')
      (f' := fun v ↦ (-J : ℂ) • signFlip ∅ (shiftStar s' v))
      fun e he ↦ ⟨h2 e he, by rw [h2 e he]⟩]

/-! ### The torus on the plane -/

variable (L : ℕ) [NeZero L]

/-- The coordinate in `(-L/2, L/2]`. -/
def centred : ZMod L ↪ ℤ := ⟨ZMod.valMinAbs, ZMod.injective_valMinAbs⟩

/-- **The torus cut open**: the link of the plane with the coordinates in `(-L/2, L/2]`. -/
def torusLink : (ZMod L × ZMod L) × Bool ↪ 𝔼 :=
  ((centred L).prodMap (centred L)).prodMap (.refl Bool)

/-- The cyclic shift of the coordinates in `(-L/2, L/2]`. -/
def torusShift : Equiv.Perm ℤ := Equiv.Perm.viaEmbedding (Equiv.addRight 1) (centred L)

/-- The links of the plane in the square that represents the torus. -/
def torusWindow : Finset 𝔼 := univ.map (torusLink L)

/-- **The potential of the torus on the plane.** -/
def torusPotential (κ b J h : ℝ) : Finset 𝔼 → ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ :=
  shiftPotential (torusShift L) κ b J h

theorem torusShift_centred (x : ZMod L) : torusShift L (centred L x) = centred L (x + 1) :=
  Equiv.Perm.viaEmbedding_apply _ _ x

theorem torusShift_symm_centred (x : ZMod L) :
    (torusShift L).symm (centred L x) = centred L (x - 1) := by
  rw [Equiv.symm_apply_eq, torusShift_centred, sub_add_cancel]

theorem isNearShift_torusShift : IsNearShift (torusShift L) := fun x ↦ by
  by_cases hx : x ∈ Set.range (centred L)
  · obtain ⟨y, rfl⟩ := hx
    rw [torusShift_centred]
    have h1 : ((1 : ZMod L).valMinAbs).natAbs ≤ 1 := by
      have h2 := ZMod.valMinAbs_natAbs_eq_min (1 : ZMod L)
      have h3 : (1 : ZMod L).val ≤ 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_le _ _
      omega
    have h2 := ZMod.natAbs_valMinAbs_add_le y 1
    have h3 := ZMod.natAbs_valMinAbs_add_le (y + 1) (-1)
    rw [add_neg_cancel_right] at h3
    have h4 := ZMod.natAbs_valMinAbs_neg (1 : ZMod L)
    change (y + 1).valMinAbs.natAbs ≤ y.valMinAbs.natAbs + 1 ∧
      y.valMinAbs.natAbs ≤ (y + 1).valMinAbs.natAbs + 1
    omega
  · rw [torusShift, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
    omega

/-- A small integer is its own representative. -/
theorem centred_intCast {x : ℤ} (hx : 2 * x.natAbs < L) : centred L (x : ZMod L) = x := by
  refine (ZMod.valMinAbs_spec (x : ZMod L) x).2 ⟨rfl, ?_⟩
  constructor <;> omega

theorem torusShift_eq {x : ℤ} (hx : 2 * x.natAbs + 2 < L) : torusShift L x = x + 1 := by
  rw [← centred_intCast L (x := x) (by omega), torusShift_centred]
  have h1 := centred_intCast L (x := x + 1) (by omega)
  rw [centred_intCast L (x := x) (by omega)]
  push_cast at h1
  exact h1

theorem torusShift_symm_eq {x : ℤ} (hx : 2 * x.natAbs + 2 < L) :
    (torusShift L).symm x = x - 1 := by
  rw [← centred_intCast L (x := x) (by omega), torusShift_symm_centred]
  have h1 := centred_intCast L (x := x - 1) (by omega)
  rw [centred_intCast L (x := x) (by omega)]
  push_cast at h1
  exact h1

theorem mem_torusWindow {e : 𝔼} (h1 : 2 * e.1.1.natAbs < L) (h2 : 2 * e.1.2.natAbs < L) :
    e ∈ torusWindow L :=
  mem_map.2 ⟨((e.1.1, e.1.2), e.2), mem_univ _, Prod.ext (Prod.ext (centred_intCast L h1)
    (centred_intCast L h2)) rfl⟩

/-! ### The Hamiltonian of the torus -/

/-- The vertex of the plane with the coordinates in `(-L/2, L/2]`. -/
def torusVertex : ZMod L × ZMod L ↪ ℤ × ℤ := (centred L).prodMap (centred L)

theorem map_plaquetteSet (v : ZMod L × ZMod L) :
    (plaquetteSet L v).map (torusLink L) = shiftPlaquette (torusShift L) (torusVertex L v) := by
  have h1 : torusShift L (torusVertex L v).1 = centred L (v.1 + 1) := torusShift_centred L v.1
  have h2 : torusShift L (torusVertex L v).2 = centred L (v.2 + 1) := torusShift_centred L v.2
  rw [shiftPlaquette, h1, h2, plaquetteSet]
  simp only [map_eq_image, image_symmDiff _ _ (torusLink L).injective, image_singleton]
  rfl

theorem map_starSet (v : ZMod L × ZMod L) :
    (starSet L v).map (torusLink L) = shiftStar (torusShift L) (torusVertex L v) := by
  have h1 : (torusShift L).symm (torusVertex L v).1 = centred L (v.1 - 1) :=
    torusShift_symm_centred L v.1
  have h2 : (torusShift L).symm (torusVertex L v).2 = centred L (v.2 - 1) :=
    torusShift_symm_centred L v.2
  rw [shiftStar, h1, h2, starSet]
  simp only [map_eq_image, image_symmDiff _ _ (torusLink L).injective, image_singleton]
  rfl

private theorem mem_vertices_iff {T : ℤ × ℤ → Finset 𝔼} {S : ZMod L × ZMod L → Finset
    ((ZMod L × ZMod L) × Bool)} (hT : ∀ v, (S v).map (torusLink L) = T (torusVertex L v))
    (hS : ∀ v, ∃ i, (v, i) ∈ S v) (v : ℤ × ℤ) :
    v ∈ univ.map (torusVertex L) ↔ T v ⊆ torusWindow L ∧ v ∈ (T v).image Prod.fst := by
  constructor
  · intro hv
    obtain ⟨w, -, rfl⟩ := mem_map.1 hv
    rw [← hT]
    obtain ⟨i, hi⟩ := hS w
    exact ⟨map_subset_map.2 (subset_univ _),
      mem_image.2 ⟨torusLink L (w, i), mem_map_of_mem _ hi, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he, rfl⟩ := mem_image.1 h2
    obtain ⟨e', -, rfl⟩ := mem_map.1 (h1 he)
    exact mem_map.2 ⟨e'.1, mem_univ _, rfl⟩

variable {L} in
/-- The Hamiltonian as an operator on the functions of the configurations. -/
theorem linkFun_twoFieldHamiltonian_apply (κ b J h : ℝ)
    (φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))
    (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    linkFun (twoFieldHamiltonian L κ b J h φ) g =
      ∑ e, ((κ : ℂ) * (linkFun φ g - linkFun φ (g * ManyBody.flipAt {e})) -
        h * (signAt {e} g * linkFun φ g)) +
        ∑ v, (-b : ℂ) * (signAt (plaquetteSet L v) g * linkFun φ g) +
          ∑ v, (-J : ℂ) * linkFun φ (g * ManyBody.flipAt (starSet L v)) := by
  have h1 : ∀ e : (ZMod L × ZMod L) × Bool, ManyBody.flipAt {e} = Pi.mulSingle e (-1) := fun e ↦ by
    have h2 := prod_mulSingle_eq_flipOn ({e} : Finset ((ZMod L × ZMod L) × Bool))
    rw [prod_singleton] at h2
    exact h2.symm
  have h2 : ∀ v, signAt (plaquetteSet L v) g = ((plaquetteSign g v : ℤ) : ℂ) := fun v ↦ by
    rw [← prod_plaquetteSet, signAt]
    push_cast
    rfl
  have h3 : ∀ v, GroupElement.gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (-1)) g =
      g * ManyBody.flipAt (starSet L v) := fun v ↦ funext fun e ↦ by
    rw [gaugeAct_mulSingle, Pi.mul_apply, ManyBody.flipAt]
    split_ifs <;> simp
  have h4 : ∀ v : ZMod L × ZMod L, (squarePlaquette v).holonomy g = plaquetteSign g v := fun v ↦ by
    exact holonomy_squarePlaquette_eq_plaquetteSign g v
  rw [← linkFieldHamiltonian_torus, linkFun_linkFieldHamiltonian]
  have h5 : ∀ e, signAt {e} g = ((g e : ℤ) : ℂ) := fun e ↦ by rw [signAt, prod_singleton]
  simp only [h1, h2, h3, h4, h5, sum_sub_distrib, ← mul_sum, neg_mul, sum_neg_distrib]
  ring

/-- **The potential of the torus on the plane gives the Hamiltonian of the torus.** -/
theorem totalOn_torusPotential_placeState (hL : 2 ≤ L) (κ b J h : ℝ)
    (φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    Potential.totalOn (torusWindow L) (torusPotential L κ b J h)
        (placeState (torusLink L) (linkFun φ)) =
      placeState (torusLink L) (linkFun (twoFieldHamiltonian L κ b J h φ)) := by
  have hL1 : (1 : ZMod L) ≠ 0 := by
    have : Fact (1 < L) := ⟨hL⟩
    exact one_ne_zero
  have hp : ∀ v : ZMod L × ZMod L, ∃ i, (v, i) ∈ plaquetteSet L v := fun v ↦ ⟨false, by
    simp [plaquetteSet, mem_symmDiff, Prod.ext_iff, hL1]⟩
  have hs : ∀ v : ZMod L × ZMod L, ∃ i, (v, i) ∈ starSet L v := fun v ↦ ⟨true, by
    have h1 : v.2 ≠ v.2 - 1 := fun h ↦ hL1 (sub_eq_self.1 h.symm)
    simp [starSet, mem_symmDiff, Prod.ext_iff, h1]⟩
  have hw : ∀ e : 𝔼, e ∈ torusWindow L ↔ ({e} : Finset 𝔼) ⊆ torusWindow L ∧
      e ∈ ({e} : Finset 𝔼).image id := fun e ↦ by simp
  rw [torusPotential, shiftPotential, Potential.totalOn_add, Potential.totalOn_add,
    Potential.totalOn_ofTerms _ hw,
    Potential.totalOn_ofTerms _ (mem_vertices_iff L (map_plaquetteSet L) hp),
    Potential.totalOn_ofTerms _ (mem_vertices_iff L (map_starSet L) hs), torusWindow, sum_map,
    sum_map, sum_map]
  simp only [← map_plaquetteSet, ← map_starSet, ← map_singleton]
  have hemp : (∅ : Finset 𝔼) = (∅ : Finset ((ZMod L × ZMod L) × Bool)).map (torusLink L) := rfl
  simp only [hemp, _root_.add_apply, _root_.sum_apply, _root_.sub_apply, _root_.smul_apply,
    signFlip_placeState, one_apply_eq_self]
  simp only [← map_smul, ← map_sub, ← map_sum, ← map_add]
  congr 1
  funext g
  rw [linkFun_twoFieldHamiltonian_apply]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, signAt_empty,
    one_mul, flipAt_empty, mul_one]

/-! ### Larger and larger tori -/

/-- **The tori converge locally to the plane.** -/
theorem convergesLocally_torusPotential (κ b J h : ℝ) {I : Type*} {l : Filter I} {L : I → ℕ}
    [∀ i, NeZero (L i)] (hL : Tendsto L l atTop) :
    ConvergesLocally l (fun i ↦ torusPotential (L i) κ b J h) (fun i ↦ torusWindow (L i))
      (planePotential κ b J h) linkDistance 2 4 (linkStrength κ b J h) linkGrowth where
  limit := isFiniteRange_shiftPotential isNearShift_addRight κ b J h
  finite i := isFiniteRange_shiftPotential (isNearShift_torusShift (L i)) κ b J h
  ball_subset R := by
    filter_upwards [hL.eventually_ge_atTop (2 * R + 3)] with i hi e he
    rw [linkDistance] at he
    exact mem_torusWindow (L i) (by omega) (by omega)
  eq_of_ball R := by
    filter_upwards [hL.eventually_ge_atTop (2 * R + 3)] with i hi Z hZ
    refine shiftPotential_congr κ b J h fun e he ↦ ?_
    have h1 := hZ e he
    rw [linkDistance] at h1
    exact ⟨torusShift_eq (L i) (by omega), torusShift_eq (L i) (by omega),
      torusShift_symm_eq (L i) (by omega), torusShift_symm_eq (L i) (by omega)⟩

end LGT.Z2

end
