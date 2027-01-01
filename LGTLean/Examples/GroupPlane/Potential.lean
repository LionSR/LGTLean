/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.PlanePotential
import LGTLean.Net.RegionOperator

/-!
# The gauge theory of a finite group on the infinite plane

On the links `(v, i)`, `v ∈ ℤ²`, of the infinite square lattice, for a finite group `G`, abelian or
not, the Hamiltonian

  `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`

is a potential of finite range (`LGT.GroupPlane.gaugePotential`). `P_e` is the projection of a link
on zero flux, the mean over the values of the link, and `Q_p` that of a plaquette on trivial
holonomy.

As in `LGTLean/Examples/Z2Square/PlanePotential.lean` the terms are written for any successor map of
the coordinates: `x ↦ x + 1` in the plane, and the cyclic shift of a square for the torus. The torus
is cut open and placed on the plane with the vertex `(L/2, L/2)` at the origin
(`LGT.GroupPlane.planeLink`).

* `LGT.GroupPlane.isFiniteRange_gaugePotential`: the range is finite, with constants that are the
  same for all couplings below given bounds.
* `LGT.GroupPlane.onPlane`: a state of the torus as a state of the links of the plane.
* `LGT.GroupPlane.apply_onPlane_mem`: the local operators on the links of the torus preserve the
  space of these states.
* `LGT.GroupPlane.totalOn_gaugePotential`: the operator of the potential of the torus is the
  Hamiltonian of the torus.

The model with an energy of the charges, for abelian groups, is in
`LGTLean/Examples/AbelianPlane/Potential.lean`.
-/

open Finset Filter ManyBody
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupPlane

open Z2 (linkGrowth IsNearShift centred torusLink torusShift torusWindow torusVertex)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ### The terms for a successor map -/

/-- The links of the plaquette at `v`, if `s` is the successor map of both coordinates. -/
def plaquetteLinks (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : Finset 𝔼 :=
  {(v, false), ((s v.1, v.2), true), ((v.1, s v.2), false), (v, true)}

/-- The flux of the plaquette at `v`. -/
def shiftFlux (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (x : 𝔼 → G) : G :=
  x (v, false) * x ((s v.1, v.2), true) * (x ((v.1, s v.2), false))⁻¹ * (x (v, true))⁻¹

/-- The mean over translations of the configurations. -/
def shiftMean (u : G → 𝔼 → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k, diagShift (fun _ ↦ 1) (u k)

/-- The projection on trivial holonomy. -/
def flatPlane (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if shiftFlux s v x = 1 then 1 else 0) 1

variable (G) in
/-- **The potential of the gauge theory** without an energy of the charges, if `s` is the successor
map of both coordinates. -/
def gaugePotential (s : Equiv.Perm ℤ) (a b : ℝ) : Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  Potential.ofTerms id (fun e ↦ {e}) (fun e ↦ (a : ℂ) • (1 - shiftMean fun k ↦ Pi.mulSingle e k)) +
    Potential.ofTerms Prod.fst (plaquetteLinks s) (fun v ↦ (b : ℂ) • (1 - flatPlane s v))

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

/-- **The potential has a finite range**, with constants that depend on bounds for the couplings
only. -/
theorem isFiniteRange_gaugePotential {s : Equiv.Perm ℤ} (hs : IsNearShift s) {a b A B : ℝ}
    (hA : |a| ≤ A) (hB : |b| ≤ B) :
    IsFiniteRange (gaugePotential G s a b) Z2.linkDistance 2 4
      ((1 : ℕ) * (A * 2) + (3 : ℕ) * (B * 2)) linkGrowth := by
  have hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ Z2.linkDistance x ≤ linkGrowth := fun Λ ↦
    Z2.summable_linkDistance.sum_le_tsum Λ fun _ _ ↦ by positivity
  have hA0 := (abs_nonneg a).trans hA
  have hB0 := (abs_nonneg b).trans hB
  have ha := fun e : 𝔼 ↦ term_properties (S := {e})
    (star_shiftMean fun k : G ↦ (Pi.mulSingle_inv (f := fun _ : 𝔼 ↦ G) e k))
    (shiftMean_mem_region fun k e' he' ↦ Pi.mulSingle_eq_of_ne (by simpa using he') _)
    (norm_shiftMean_le _) a
  have hb := fun v ↦ term_properties (star_flatPlane (G := G) s v) (flatPlane_mem_region s v)
    (norm_flatPlane_le s v) b
  refine (IsFiniteRange.ofTerms (C := fun e ↦ {e}) (fun e ↦ (ha e).1) (fun e ↦ (ha e).2.1)
    (by positivity) (fun e ↦ (ha e).2.2.trans (by linarith)) (fun e ↦ (card_singleton e).le)
    (fun e x hx ↦ mem_singleton.2 (mem_singleton.1 hx).symm)
    (fun e ↦ (card_singleton e).le.trans (by norm_num)) (fun e x hx y hy ↦ ?_) hK).add
      (IsFiniteRange.ofTerms (C := fun e ↦ {e.1, (s.symm e.1.1, e.1.2), (e.1.1, s.symm e.1.2)})
        (fun v ↦ (hb v).1) (fun v ↦ (hb v).2.1) (by positivity)
        (fun v ↦ (hb v).2.2.trans (by linarith)) (fun e ↦ card_le_three) (fun v x hx ↦ ?_)
        (fun v ↦ card_le_four) (fun v x hx y hy ↦ ?_) hK)
  · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    exact Nat.le_add_right _ _
  · simp only [plaquetteLinks, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 := hs v.1
    have h2 := hs v.2
    simp only [plaquetteLinks, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [Z2.linkDistance] <;> omega

/-- The terms near `Z` depend only on the successor map near `Z`. -/
theorem gaugePotential_congr {s s' : Equiv.Perm ℤ} (a b : ℝ) {Z : Finset 𝔼}
    (hZ : ∀ e ∈ Z, s e.1.1 = s' e.1.1 ∧ s e.1.2 = s' e.1.2) :
    gaugePotential G s a b Z = gaugePotential G s' a b Z := by
  simp only [gaugePotential, Pi.add_apply]
  rw [Potential.ofTerms_congr (T := plaquetteLinks s) (T' := plaquetteLinks s')
      (f' := fun v ↦ (b : ℂ) • (1 - flatPlane s' v)) fun e he ↦ ?_]
  obtain ⟨h1, h2⟩ := hZ e he
  have h3 : (shiftFlux s e.1 : (𝔼 → G) → G) = shiftFlux s' e.1 := by
    funext x
    rw [shiftFlux, shiftFlux, h1, h2]
  exact ⟨by simp only [plaquetteLinks, h1, h2], by simp only [flatPlane, h3]⟩

/-! ### The torus on the plane -/

variable (L : ℕ) [NeZero L]

/-- The middle of the torus. -/
def middle : ZMod L × ZMod L := ((L / 2 : ℕ), (L / 2 : ℕ))

/-- **The torus cut open**, with the vertex `(L/2, L/2)` at the origin. -/
def planeLink : (ZMod L × ZMod L) × Bool ↪ 𝔼 :=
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

variable {L}

/-- **A state of the torus as a state of the links of the plane.** -/
def onPlane (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    ConfigL2 𝔼 G := finiteL2 (placeValues (planeLink L)) f

theorem mulSingle_eq_placeValues {E : Type*} [Fintype E] [DecidableEq E] (w : E ↪ 𝔼) (e : E)
    (k : G) : (Pi.mulSingle (w e) k : 𝔼 → G) = placeValues w (Pi.mulSingle e k) := by
  funext x
  by_cases hx : ∃ e', w e' = x
  · obtain ⟨e', rfl⟩ := hx
    rw [placeValues_apply, Pi.mulSingle_apply, Pi.mulSingle_apply]
    simp only [w.injective.eq_iff]
  · push Not at hx
    rw [placeValues_of_notMem w _ hx, Pi.mulSingle_eq_of_ne (hx e).symm]

theorem shiftMean_onPlane {u : G → 𝔼 → G} {u' : G → (ZMod L × ZMod L) × Bool → G}
    (hu : ∀ k, u k = placeValues (planeLink L) (u' k)) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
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

theorem shiftFlux_placeValues (v : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → G) :
    shiftFlux (torusShift L) (planeVertex L v) (placeValues (planeLink L) g) =
      (squarePlaquette v).holonomy g := by
  rw [shiftFlux, torusShift_planeVertex_fst, torusShift_planeVertex_snd, holonomy_squarePlaquette]
  simp only [← planeLink_apply, placeValues_apply]

theorem flatPlane_onPlane_holonomy (v : ZMod L × ZMod L) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    flatPlane (torusShift L) (planeVertex L v) (onPlane f) =
      onPlane fun g ↦ if (squarePlaquette v).holonomy g = 1 then f g else 0 := by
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

theorem mem_vertices_iff {T : ℤ × ℤ → Finset 𝔼}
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

theorem planeLink_mem_torusWindow (e : (ZMod L × ZMod L) × Bool) :
    planeLink L e ∈ torusWindow L := by
  rw [← univ_map_planeLink]
  exact mem_map_of_mem _ (mem_univ e)

theorem onPlane_add (f f' : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    onPlane (f + f') = onPlane f + onPlane f' := finiteL2_add _ _ _

theorem onPlane_smul (c : ℂ) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    onPlane (c • f) = c • onPlane f := finiteL2_smul _ _ _

theorem onPlane_injective : Function.Injective (onPlane (G := G) (L := L)) := fun f f' h ↦ by
  funext g
  have h1 := congrArg (fun F : ConfigL2 𝔼 G ↦ F (placeValues (planeLink L) g)) h
  simpa only [onPlane, finiteL2_apply] using h1

theorem inner_onPlane_eq_sum (f f' : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    ⟪onPlane f, onPlane f'⟫_ℂ = ∑ g, (starRingEnd ℂ) (f g) * f' g := by
  rw [onPlane, inner_finiteL2_left]
  exact sum_congr rfl fun g _ ↦ congrArg (star (f g) * ·) (finiteL2_apply _ _ g)

variable (G L) in
/-- The states of the torus as a space of states on the plane. -/
def planeSpace : Submodule ℂ (ConfigL2 𝔼 G) :=
  LinearMap.range ({ toFun := onPlane, map_add' := onPlane_add, map_smul' := onPlane_smul } :
    (((ZMod L × ZMod L) × Bool → G) → ℂ) →ₗ[ℂ] ConfigL2 𝔼 G)

instance : FiniteDimensional ℂ (planeSpace G L) := by
  unfold planeSpace
  infer_instance

theorem onPlane_mem (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    onPlane f ∈ planeSpace G L := ⟨f, rfl⟩

/-- The local operators on the links of the torus preserve the states of the torus. -/
theorem apply_onPlane_mem {S : Finset 𝔼} (hS : S ⊆ torusWindow L)
    {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G} (hX : X ∈ (configNet 𝔼 G).region S)
    (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) : X (onPlane f) ∈ planeSpace G L := by
  rw [eq_regionOperator hX]
  set A : ({e // e ∈ S} → G) → ({e // e ∈ S} → G) → ℂ := fun h h' ↦
    X (ketL2 (withValues S h' 1)) (withValues S h 1)
  refine ⟨fun g ↦ regionOperator S A (onPlane f) (placeValues (planeLink L) g),
    lp.ext (funext fun x ↦ ?_)⟩
  change onPlane _ x = _
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    rw [onPlane, finiteL2_apply]
  · push Not at hx
    rw [onPlane, finiteL2_apply_of_notMem _ _ hx, regionOperator_apply]
    refine (sum_eq_zero fun h' _ ↦ ?_).symm
    rw [onPlane, finiteL2_apply_of_notMem _ _ fun g hg ↦ ?_, mul_zero]
    have h1 : x ∉ Set.range (placeValues (G := G) (planeLink L)) := fun ⟨g, hg⟩ ↦ hx g hg
    rw [mem_range_placeValues] at h1
    push Not at h1
    obtain ⟨y, hy, hxy⟩ := h1
    have hyS : y ∉ S := fun h ↦ by
      have h2 := hS h
      rw [← univ_map_planeLink] at h2
      obtain ⟨e, -, he⟩ := mem_map.1 h2
      exact hy e he
    refine hxy ?_
    rw [← withValues_of_notMem h' x hyS, ← hg, placeValues_of_notMem _ _ hy]

/-! ### The Hamiltonian of the torus -/

/-- **The potential of the torus on the plane gives the Hamiltonian of the torus.** -/
theorem totalOn_gaugePotential (a b : ℝ) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    Potential.totalOn (torusWindow L) (gaugePotential G (torusShift L) a b) (onPlane f) =
      onPlane fun g ↦ a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ k, f (Function.update g e k)) +
        b * ∑ v, (f g - if (squarePlaquette v).holonomy g = 1 then f g else 0) := by
  have hw : ∀ e : 𝔼, e ∈ torusWindow L ↔ ({e} : Finset 𝔼) ⊆ torusWindow L ∧
      e ∈ ({e} : Finset 𝔼).image id := fun e ↦ by simp
  have hp : ∀ v : ZMod L × ZMod L,
      plaquetteLinks (torusShift L) (planeVertex L v) ⊆ torusWindow L := fun v e he ↦ by
    rw [plaquetteLinks, torusShift_planeVertex_fst, torusShift_planeVertex_snd] at he
    simp only [← planeLink_apply, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact planeLink_mem_torusWindow _
  rw [gaugePotential, Potential.totalOn_add, Potential.totalOn_ofTerms _ hw,
    Potential.totalOn_ofTerms _ (mem_vertices_iff hp fun v ↦ by simp [plaquetteLinks]),
    ← univ_map_planeLink, sum_map, sum_map]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, flatPlane_onPlane_holonomy, shiftMean_onPlane (mulSingle_eq_placeValues _ _)]
  refine lp.ext (funext fun x ↦ ?_)
  simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    simp only [onPlane, finiteL2_apply, mul_sum]
    have h1 : ∀ (e : (ZMod L × ZMod L) × Bool) (k : G), g * Pi.mulSingle e k =
        Function.update g e (g e * k) := fun e k ↦ by
      funext e'
      by_cases he : e' = e
      · subst he; simp
      · simp [he]
    simp only [h1]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    congr 2
    exact Fintype.sum_equiv (Equiv.mulLeft (g e)) _ _ fun k ↦ rfl
  · push Not at hx
    simp only [onPlane, finiteL2_apply_of_notMem _ _ hx, sub_zero, mul_zero, sum_const_zero,
      add_zero]

/-- The four links at the vertex `v`. -/
def vertexLinks (s : Equiv.Perm ℤ) (v : ℤ × ℤ) : Finset 𝔼 :=
  {(v, false), (v, true), ((s.symm v.1, v.2), false), ((v.1, s.symm v.2), true)}

end LGT.GroupPlane

end
