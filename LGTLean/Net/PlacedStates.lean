/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuasiLocalStar
import LGTLean.Net.RegionOperator
import LGTLean.Net.RegisterMatrix

/-!
# The states of a finite system as states of an infinite one

Let `w` be an injective map of a finite set of sites into a set `𝔼` of sites, with values in a
finite group `G` on each site. A function of the configurations of the finite system is a state of
the sites in `𝔼`, with the value one outside of the image (`LGT.placed`).

* `LGT.inner_placed`, `LGT.norm_placed`: this is an isometry.
* `LGT.apply_placed_mem`: the local operators on sites in the image preserve the space of these
  states (`LGT.placedSpace`).
* `LGT.actOp`: the operator `f ↦ f ∘ φ` for a map `φ` of the configurations that changes finitely
  many sites, depending on their values only. It is a local operator.
* `LGT.meanOp`: the mean of these operators over a group of such maps. It is a projection of norm at
  most one.
-/

open Finset ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {𝔼 E G : Type*} [Group G] [Fintype G] [Fintype E] [DecidableEq E]

/-! ### The states of a finite system -/

/-- **A state of a finite system as a state of the sites in `𝔼`.** -/
def placed (w : E ↪ 𝔼) (f : (E → G) → ℂ) : ConfigL2 𝔼 G := finiteL2 (placeValues w) f

variable {w : E ↪ 𝔼}

theorem placed_apply (f : (E → G) → ℂ) (g : E → G) : placed w f (placeValues w g) = f g :=
  finiteL2_apply _ _ g

theorem placed_apply_of_notMem (f : (E → G) → ℂ) {x : 𝔼 → G} {y : 𝔼} (hy : ∀ e, w e ≠ y)
    (hx : x y ≠ 1) : placed w f x = 0 := by
  classical
  exact finiteL2_apply_of_notMem _ _ fun g hg ↦ hx (by rw [← hg, placeValues_of_notMem _ _ hy])

/-- Two functions on the configurations agree if they do on the placed ones and vanish on the
others. -/
theorem placed_ext {F : ConfigL2 𝔼 G} {f : (E → G) → ℂ} (h1 : ∀ g, F (placeValues w g) = f g)
    (h2 : ∀ x y, (∀ e, w e ≠ y) → x y ≠ 1 → F x = 0) : F = placed w f := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  by_cases hx : ∃ g, placeValues w g = x
  · obtain ⟨g, rfl⟩ := hx
    rw [h1, placed_apply]
  · have h3 : x ∉ Set.range (placeValues (G := G) w) := fun ⟨g, hg⟩ ↦ hx ⟨g, hg⟩
    rw [mem_range_placeValues] at h3
    push Not at h3
    obtain ⟨y, hy, hxy⟩ := h3
    rw [h2 x y hy hxy, placed_apply_of_notMem f hy hxy]

theorem placed_add (f f' : (E → G) → ℂ) : placed w (f + f') = placed w f + placed w f' :=
  finiteL2_add _ _ _

theorem placed_smul (c : ℂ) (f : (E → G) → ℂ) : placed w (c • f) = c • placed w f :=
  finiteL2_smul _ _ _

theorem inner_placed_left (f : (E → G) → ℂ) (F : ConfigL2 𝔼 G) :
    ⟪placed w f, F⟫_ℂ = ∑ g, (starRingEnd ℂ) (f g) * F (placeValues w g) := by
  rw [placed, inner_finiteL2_left]
  rfl

/-- **The inner product of placed states.** -/
theorem inner_placed (f f' : EuclideanSpace ℂ (E → G)) :
    ⟪placed w fun g ↦ f g, placed w fun g ↦ f' g⟫_ℂ = ⟪f, f'⟫_ℂ := by
  rw [inner_placed_left, PiLp.inner_apply]
  exact sum_congr rfl fun g _ ↦ by rw [placed_apply]; exact mul_comm _ _

theorem norm_placed (f : EuclideanSpace ℂ (E → G)) : ‖placed w fun g ↦ f g‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine Complex.ofReal_injective ?_
  have h1 := inner_placed (w := w) f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  push_cast
  exact h1

variable (G w) in
/-- The states of the finite system as a space of states on `𝔼`. -/
def placedSpace : Submodule ℂ (ConfigL2 𝔼 G) :=
  LinearMap.range ({ toFun := placed w, map_add' := placed_add, map_smul' := placed_smul } :
    ((E → G) → ℂ) →ₗ[ℂ] ConfigL2 𝔼 G)

instance : FiniteDimensional ℂ (placedSpace G w) := by
  unfold placedSpace
  infer_instance

theorem placed_mem (f : (E → G) → ℂ) : placed w f ∈ placedSpace G w := ⟨f, rfl⟩

theorem exists_of_mem_placedSpace {x : ConfigL2 𝔼 G} (hx : x ∈ placedSpace G w) :
    ∃ f : EuclideanSpace ℂ (E → G), placed w (fun g ↦ f g) = x :=
  let ⟨f, hf⟩ := hx
  ⟨WithLp.toLp 2 f, hf⟩

/-- **A function of the configuration as an operator on the states of a finite system.** -/
theorem diagShift_placed {d : (𝔼 → G) → ℂ} (hd : ∀ x, ‖d x‖ ≤ 1) (f : (E → G) → ℂ) :
    diagShift d 1 (placed w f) = placed w fun g ↦ d (placeValues w g) * f g := by
  classical
  refine placed_ext (fun g ↦ ?_) fun x y hy hxy ↦ ?_
  · rw [diagShift_apply hd, mul_one, placed_apply]
  · rw [diagShift_apply hd, mul_one, placed_apply_of_notMem f hy hxy, mul_zero]

section

omit [Group G] [Fintype G]

variable {S : Finset 𝔼}

/-- A term `c (1 - T)` of a Hamiltonian. -/
theorem term_properties {T : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G} (h1 : star T = T)
    (h2 : T ∈ (configNet 𝔼 G).region S) (h3 : ‖T‖ ≤ 1) (c : ℝ) :
    star ((c : ℂ) • (1 - T)) = (c : ℂ) • (1 - T) ∧
      (c : ℂ) • (1 - T) ∈ (configNet 𝔼 G).region S ∧ ‖(c : ℂ) • (1 - T)‖ ≤ |c| * 2 := by
  refine ⟨?_, Subalgebra.smul_mem _ (sub_mem (one_mem _) h2) _, ?_⟩
  · rw [star_smul, star_sub, star_one, h1, ← starRingEnd_apply, Complex.conj_ofReal]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    have h4 : ‖(1 : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith

end

/-- The local operators on the sites of the finite system preserve its states. -/
theorem apply_placed_mem {S : Finset 𝔼} (hS : S ⊆ univ.map w)
    {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G} (hX : X ∈ (configNet 𝔼 G).region S)
    (f : (E → G) → ℂ) : X (placed w f) ∈ placedSpace G w := by
  classical
  refine ⟨fun g ↦ X (placed w f) (placeValues w g), Eq.symm ?_⟩
  refine placed_ext (fun g ↦ rfl) fun x y hy hxy ↦ ?_
  have hyS : y ∉ S := fun h ↦ by
    obtain ⟨e, -, he⟩ := mem_map.1 (hS h)
    exact hy e he
  rw [eq_regionOperator hX, regionOperator_apply]
  refine sum_eq_zero fun h' _ ↦ ?_
  rw [placed_apply_of_notMem f hy (by rwa [withValues_of_notMem _ _ hyS]), mul_zero]

/-! ### Maps of the configurations -/

variable [DecidableEq G] [DecidableEq 𝔼]

/-- The operator `f ↦ f ∘ φ` on the sites in `S`. -/
def actOp (S : Finset 𝔼) (φ : (𝔼 → G) → 𝔼 → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  regionOperator S fun h h' ↦ if h' = valuesOn S (φ (withValues S h 1)) then 1 else 0

/-- A map of the configurations that changes the values on `S` only, and depends on them only. -/
structure ActsOn (S : Finset 𝔼) (φ : (𝔼 → G) → 𝔼 → G) : Prop where
  outside : ∀ x, ∀ e ∉ S, φ x e = x e
  inside : ∀ x y, (∀ e ∈ S, x e = y e) → ∀ e ∈ S, φ x e = φ y e

variable {S : Finset 𝔼} {φ : (𝔼 → G) → 𝔼 → G}

theorem actOp_mem_region : actOp S φ ∈ (configNet 𝔼 G).region S := regionOperator_mem_region _

theorem actOp_apply (hφ : ActsOn S φ) (f : ConfigL2 𝔼 G) (x : 𝔼 → G) :
    actOp S φ f x = f (φ x) := by
  classical
  rw [actOp, regionOperator_apply]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  refine congrArg f (funext fun e ↦ ?_)
  by_cases he : e ∈ S
  · have h1 : ∀ (h : {e // e ∈ S} → G) (y : 𝔼 → G), ∀ e' (he' : e' ∈ S),
        withValues S h y e' = h ⟨e', he'⟩ := fun h y e' he' ↦
      congrFun (valuesOn_withValues h y) ⟨e', he'⟩
    rw [h1 _ _ e he]
    exact hφ.inside _ _ (fun e' he' ↦ h1 _ _ e' he') e he
  · rw [withValues_of_notMem _ _ he, hφ.outside x e he]

/-- A family of maps of the configurations by the elements of the group `G`, with the inverse maps
for the inverse elements. -/
structure IsActionOn (S : Finset 𝔼) (φ : G → (𝔼 → G) → 𝔼 → G) : Prop where
  acts : ∀ k, ActsOn S (φ k)
  inv_left : ∀ k x, φ k⁻¹ (φ k x) = x

variable {φ : G → (𝔼 → G) → 𝔼 → G}

omit [Fintype G] [DecidableEq G] [DecidableEq 𝔼] in
theorem IsActionOn.inv_right (hφ : IsActionOn S φ) (k : G) (x : 𝔼 → G) : φ k (φ k⁻¹ x) = x := by
  have h1 := hφ.inv_left k⁻¹ x
  rwa [inv_inv] at h1

theorem star_actOp (hφ : IsActionOn S φ) (k : G) : star (actOp S (φ k)) = actOp S (φ k⁻¹) := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [star_ketL2_apply, actOp_apply (hφ.acts k), actOp_apply (hφ.acts k⁻¹), ketL2_apply,
    ketL2_apply]
  have h1 : φ k y = x ↔ φ k⁻¹ x = y := by
    constructor
    · rintro rfl
      exact hφ.inv_left k y
    · rintro rfl
      exact hφ.inv_right k x
  simp only [h1]
  split_ifs <;> simp

theorem norm_actOp_le (hφ : IsActionOn S φ) (k : G) : ‖actOp S (φ k)‖ ≤ 1 := by
  have h1 : star (actOp S (φ k)) * actOp S (φ k) = 1 := by
    refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
    rw [star_actOp hφ, mul_apply_eq_comp, actOp_apply (hφ.acts _), actOp_apply (hφ.acts _),
      hφ.inv_right]
    rfl
  have h2 : ‖actOp S (φ k)‖ * ‖actOp S (φ k)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (actOp S (φ k))]

/-- **The mean over the maps.** -/
def meanOp (S : Finset 𝔼) (φ : G → (𝔼 → G) → 𝔼 → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k, actOp S (φ k)

theorem meanOp_apply (hφ : IsActionOn S φ) (f : ConfigL2 𝔼 G) (x : 𝔼 → G) :
    meanOp S φ f x = (Fintype.card G : ℂ)⁻¹ * ∑ k, f (φ k x) := by
  rw [meanOp, _root_.smul_apply, _root_.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [actOp_apply (hφ.acts _)]

theorem star_meanOp (hφ : IsActionOn S φ) : star (meanOp S φ) = meanOp S φ := by
  rw [meanOp, star_smul, star_sum, star_inv₀, star_natCast]
  congr 1
  simp only [star_actOp hφ]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

theorem norm_meanOp_le (hφ : IsActionOn S φ) : ‖meanOp S φ‖ ≤ 1 := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [meanOp, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ ↦
    norm_actOp_le hφ k).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_one]

theorem meanOp_mem_region : meanOp S φ ∈ (configNet 𝔼 G).region S :=
  Subalgebra.smul_mem _ (sum_mem fun _ _ ↦ actOp_mem_region) _

/-- **The mean on the states of a finite system**, if the maps act on the finite system. -/
theorem meanOp_placed (hφ : IsActionOn S φ) (hS : S ⊆ univ.map w) {ψ : G → (E → G) → E → G}
    (hψ : ∀ k g e, φ k (placeValues w g) (w e) = ψ k g e) (f : (E → G) → ℂ) :
    meanOp S φ (placed w f) =
      placed w fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, f (ψ k g) := by
  have hnot : ∀ y, (∀ e, w e ≠ y) → y ∉ S := fun y hy h ↦ by
    obtain ⟨e, -, he⟩ := mem_map.1 (hS h)
    exact hy e he
  refine placed_ext (fun g ↦ ?_) fun x y hy hxy ↦ ?_
  · rw [meanOp_apply hφ]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : φ k (placeValues w g) = placeValues w (ψ k g) := funext fun y ↦ by
      by_cases hy : ∃ e, w e = y
      · obtain ⟨e, rfl⟩ := hy
        rw [hψ, placeValues_apply]
      · push Not at hy
        rw [(hφ.acts k).outside _ y (hnot y hy), placeValues_of_notMem _ _ hy,
          placeValues_of_notMem _ _ hy]
    rw [h1, placed_apply]
  · rw [meanOp_apply hφ, sum_eq_zero fun k _ ↦ ?_, mul_zero]
    exact placed_apply_of_notMem f hy (by rwa [(hφ.acts k).outside x y (hnot y hy)])

/-! ### Means of local operators -/

theorem withValues_placeValues (hS : S ⊆ univ.map w) (h' : {e // e ∈ S} → G) (g : E → G) :
    withValues S h' (placeValues w g) =
      placeValues w fun e ↦ if he : w e ∈ S then h' ⟨w e, he⟩ else g e := funext fun y ↦ by
  by_cases hy : ∃ e, w e = y
  · obtain ⟨e, rfl⟩ := hy
    rw [placeValues_apply]
    unfold withValues
    split_ifs
    · rfl
    · rw [placeValues_apply]
  · push Not at hy
    rw [placeValues_of_notMem _ _ hy, withValues_of_notMem, placeValues_of_notMem _ _ hy]
    intro h
    obtain ⟨e, -, he⟩ := mem_map.1 (hS h)
    exact hy e he

/-- **The mean of a local operator** depends on the place of the sites on which it acts only. -/
theorem inner_placed_congr {w' : E ↪ 𝔼} {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G}
    (hX : X ∈ (configNet 𝔼 G).region S) (hS : S ⊆ univ.map w)
    (h : ∀ e, w e ∈ S ∨ w' e ∈ S → w e = w' e) (f : (E → G) → ℂ) :
    ⟪placed w f, X (placed w f)⟫_ℂ = ⟪placed w' f, X (placed w' f)⟫_ℂ := by
  have hS' : S ⊆ univ.map w' := fun y hy ↦ by
    obtain ⟨e, -, rfl⟩ := mem_map.1 (hS hy)
    exact mem_map.2 ⟨e, mem_univ _, (h e (.inl hy)).symm⟩
  rw [inner_placed_left, inner_placed_left, eq_regionOperator hX]
  refine sum_congr rfl fun g _ ↦ congrArg _ ?_
  rw [regionOperator_apply, regionOperator_apply]
  have h1 : valuesOn S (placeValues w g) = valuesOn S (placeValues w' g) := funext fun ⟨y, hy⟩ ↦ by
    obtain ⟨e, -, rfl⟩ := mem_map.1 (hS hy)
    change placeValues w g (w e) = placeValues w' g (w e)
    rw [placeValues_apply, h e (.inl hy), placeValues_apply]
  refine sum_congr rfl fun h' _ ↦ ?_
  rw [h1, withValues_placeValues hS, withValues_placeValues hS', placed_apply, placed_apply]
  congr 2
  funext e
  by_cases he : w e ∈ S
  · have he' : w' e ∈ S := h e (.inl he) ▸ he
    rw [dite_eq_left he, dite_eq_left he']
    exact congrArg h' (Subtype.ext (h e (.inl he)))
  · rw [dite_eq_right he, dite_eq_right fun he' ↦ he (by rwa [h e (.inr he')])]

/-- The mean after a relabelling of the sites. -/
theorem inner_placed_relabel (σ : Equiv.Perm 𝔼) (X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G)
    (f : (E → G) → ℂ) : ⟪placed w f, relabelOperator σ X (placed w f)⟫_ℂ =
      ⟪placed (w.trans σ.symm.toEmbedding) f, X (placed (w.trans σ.symm.toEmbedding) f)⟫_ℂ := by
  have h1 : ContinuousLinearMap.adjoint (embedL2 (configRelabel G σ)).toContinuousLinearMap
      (placed w f) = placed (w.trans σ.symm.toEmbedding) f := by
    refine placed_ext (fun g ↦ ?_) fun x y hy hxy ↦ ?_
    · rw [inner_embedL2_ketL2]
      have h2 : configRelabel G σ (placeValues (w.trans σ.symm.toEmbedding) g) =
          placeValues w g := funext fun y ↦ by
        change placeValues (w.trans σ.symm.toEmbedding) g (σ.symm y) = _
        by_cases hy : ∃ e, w e = y
        · obtain ⟨e, rfl⟩ := hy
          rw [placeValues_apply]
          exact placeValues_apply (w.trans σ.symm.toEmbedding) g e
        · push Not at hy
          rw [placeValues_of_notMem _ _ hy, placeValues_of_notMem]
          exact fun e he ↦ hy e (σ.symm.injective he)
      rw [h2, placed_apply]
    · rw [inner_embedL2_ketL2]
      refine placed_apply_of_notMem (y := σ y) f (fun e he ↦ hy e ?_) ?_
      · change σ.symm (w e) = y
        rw [he, Equiv.symm_apply_apply]
      · change x (σ.symm (σ y)) ≠ 1
        rwa [Equiv.symm_apply_apply]
  rw [relabelOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
    ← ContinuousLinearMap.adjoint_inner_left, h1]

/-- A state after a permutation of the sites of the finite system. -/
theorem placed_perm (τ : Equiv.Perm E) {f : (E → G) → ℂ} (hf : ∀ g, f (g ∘ τ) = f g) :
    placed (τ.toEmbedding.trans w) f = placed w f := by
  refine placed_ext (fun g ↦ ?_) fun x y hy hxy ↦ ?_
  · have h1 : placeValues w g = placeValues (τ.toEmbedding.trans w) (g ∘ τ) := funext fun y ↦ by
      by_cases hy : ∃ e, w e = y
      · obtain ⟨e, rfl⟩ := hy
        obtain ⟨e', rfl⟩ := τ.surjective e
        rw [placeValues_apply]
        exact (placeValues_apply (τ.toEmbedding.trans w) (g ∘ τ) e').symm
      · push Not at hy
        rw [placeValues_of_notMem _ _ hy, placeValues_of_notMem _ _ fun e ↦ hy (τ e)]
    rw [h1, placed_apply, hf]
  · exact placed_apply_of_notMem f (fun e ↦ hy (τ e)) hxy

/-! ### The local operators -/

theorem unitRegion_mem (S : Finset 𝔼) (h h' : {e // e ∈ S} → G) :
    unitRegion S h h' ∈ (configNet 𝔼 G).region S := by
  refine diagShift_mem_region (fun k ↦ by split_ifs <;> simp) _ (fun x y hxy ↦ ?_) fun e he ↦
    withValues_of_notMem _ _ he
  have h1 : valuesOn S x = valuesOn S y := funext fun e ↦ hxy e e.property
  rw [h1]

variable (𝔼 G) in
/-- The operators with one matrix element. -/
def matrixUnits : Set (quasiLocalStarAlgebra 𝔼 G) :=
  Set.range fun p : Σ S : Finset 𝔼, ({e // e ∈ S} → G) × ({e // e ∈ S} → G) ↦
    ⟨unitRegion p.1 p.2.1 p.2.2, LocalNet.region_le_quasiLocal _ _
      (unitRegion_mem p.1 p.2.1 p.2.2)⟩

theorem countable_matrixUnits [Countable 𝔼] : (matrixUnits 𝔼 G).Countable :=
  Set.countable_range _

theorem mem_span_matrixUnits (S : Finset 𝔼) (X : quasiLocalStarAlgebra 𝔼 G)
    (hX : X.val ∈ (configNet 𝔼 G).region S) : X ∈ Submodule.span ℂ (matrixUnits 𝔼 G) := by
  have h1 : X = ∑ h : {e // e ∈ S} → G, ∑ h' : {e // e ∈ S} → G,
      X.val (ketL2 (withValues S h' 1)) (withValues S h 1) •
        (⟨unitRegion S h h', LocalNet.region_le_quasiLocal _ _ (unitRegion_mem S h h')⟩ :
          quasiLocalStarAlgebra 𝔼 G) := by
    refine Subtype.ext ((eq_regionOperator hX).trans ?_)
    simp only [regionOperator, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [h1]
  exact sum_mem fun h _ ↦ sum_mem fun h' _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨S, h, h'⟩, rfl⟩)

end LGT

end
