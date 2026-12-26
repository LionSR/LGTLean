/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkPhase

/-!
# Position-dependent phases of the matter

Let `u_v` be an invertible matter operator at every vertex `v` that multiplies the creation
operators by a phase `ζ_v` and the annihilation operators by `ζ_v⁻¹`: for example `u_v = ζ_v^{n_v}`
with the number `n_v` of the fermions. The product `R` of the `u_v`
(`LGT.GaugeSystem.matterRotation`) commutes with the gauge field, and

`R ψ†_x W(p) ψ_y R⁻¹ = ζ_x ζ_y⁻¹ ψ†_x W(p) ψ_y`

for the hopping term along a path `p` from `x` to `y`
(`LGT.GaugeSystem.isPhased_matterRotation_fermionHopping`). With the translations of the links by
elements that act as scalars (`LGTLean/Gauge/LinkPhase.lean`) the phase is `ζ_x ζ(p) ζ_y⁻¹`
(`LGT.GaugeSystem.isPhased_matterRotation_mul_linkTranslation`).
-/

open Matrix

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  (u : ∀ v, (AM v)ˣ)

/-- The operator `u_v` at the vertex `v`, as a unit of the observables. -/
def matterUnit (v : V) : 𝒜ˣ := Units.map (S.matterEmb v : AM v →* 𝒜) (u v)

theorem coe_matterUnit (v : V) : (S.matterUnit u v : 𝒜) = S.matterEmb v (u v) := rfl

theorem pairwise_commute_matterUnit (s : Set V) :
    s.Pairwise (Function.onFun Commute fun v ↦ S.matterUnit u v) := fun _ _ _ _ h ↦
  Units.ext (S.matter_commute h _ _)

variable [Fintype V]

/-- **The product of the operators `u_v` over the vertices.** -/
def matterRotation : 𝒜ˣ :=
  Finset.univ.noncommProd (fun v ↦ S.matterUnit u v) (S.pairwise_commute_matterUnit u _)

theorem commute_matterRotation {X : 𝒜} (h : ∀ v, Commute (S.matterEmb v (u v)) X) :
    Commute (S.matterRotation u : 𝒜) X := by
  refine Finset.noncommProd_induction _ _ _ (fun w : 𝒜ˣ ↦ Commute (w : 𝒜) X)
    (fun a b ha hb ↦ ?_) (Commute.one_left X) fun v _ ↦ h v
  rw [Units.val_mul]
  exact ha.mul_left hb

/-- The product commutes with the gauge field. -/
theorem commute_matterRotation_linkEmb (e : E) (a : AL e) :
    Commute (S.matterRotation u : 𝒜) (S.linkEmb e a) :=
  S.commute_matterRotation u fun v ↦ (S.link_matter_commute e v a _).symm

/-- An operator at the vertex `v` has under the product the phase it has under `u_v`. -/
theorem isPhased_matterRotation_matterEmb {v : V} {a : AM v} {ζ : 𝕜}
    (h : IsPhased (u v : AM v) ζ a) :
    IsPhased (S.matterRotation u : 𝒜) ζ (S.matterEmb v a) := by
  classical
  have hT : S.matterRotation u = S.matterUnit u v *
      (Finset.univ.erase v).noncommProd (fun v ↦ S.matterUnit u v)
        (S.pairwise_commute_matterUnit u _) :=
    (Finset.mul_noncommProd_erase _ (Finset.mem_univ v) _ _).symm
  have hc : Commute (((Finset.univ.erase v).noncommProd (fun v ↦ S.matterUnit u v)
      (S.pairwise_commute_matterUnit u _) : 𝒜ˣ) : 𝒜) (S.matterEmb v a) := by
    refine Finset.noncommProd_induction _ _ _
      (fun w : 𝒜ˣ ↦ Commute (w : 𝒜) (S.matterEmb v a))
      (fun a b ha hb ↦ ?_) (Commute.one_left _) fun w hw ↦
        S.matter_commute (Finset.ne_of_mem_erase hw) _ _
    rw [Units.val_mul]
    exact ha.mul_left hb
  rw [hT, Units.val_mul, ← mul_one ζ]
  exact (h.map (S.matterEmb v)).mul_left (IsPhased.of_commute hc)

theorem commute_matterRotation_matterEmb {v : V} {a : AM v} (h : Commute (u v : AM v) a) :
    Commute (S.matterRotation u : 𝒜) (S.matterEmb v a) :=
  (S.isPhased_matterRotation_matterEmb u (IsPhased.of_commute (𝕜 := 𝕜) h)).commute

/-- The product commutes with the Wilson lines. -/
theorem commute_matterRotation_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    Commute (S.matterRotation u : 𝒜) (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [Commute.one_right _, Commute.zero_right _]
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (S.commute_matterRotation_linkEmb u e _).mul_right (commute_matterRotation_wilsonLine p k j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (S.commute_matterRotation_linkEmb u e _).mul_right (commute_matterRotation_wilsonLine p k j)

theorem commute_matterRotation_wilsonLoop {x : V} (p : Λ.Path x x) :
    Commute (S.matterRotation u : 𝒜) (S.wilsonLoop p) :=
  Commute.sum_right _ _ _ fun i _ ↦ S.commute_matterRotation_wilsonLine u p i i

section Hopping

variable [LinearOrder V] {τ : ∀ v, AM v} {ζ : V → 𝕜ˣ} {u}
  (hτ : ∀ v, Commute (u v : AM v) (τ v))
  (hd : ∀ v a, IsPhased (u v : AM v) (ζ v : 𝕜) ((S.matter v).ψdag a))
  (ha : ∀ v a, IsPhased (u v : AM v) (((ζ v)⁻¹ : 𝕜ˣ) : 𝕜) ((S.matter v).ψ a))

include hτ

omit [LinearOrder V] in
/-- The product commutes with the Jordan–Wigner strings, if every `u_v` commutes with the parity of
its vertex. -/
theorem commute_matterRotation_jwStringOn (s : Finset V) :
    Commute (S.matterRotation u : 𝒜) (S.jwStringOn τ s) :=
  Finset.noncommProd_commute _ _ _ _ fun v _ ↦ S.commute_matterRotation_matterEmb u (hτ v)

include hd ha

/-- **The phase of a hopping term under phases of the matter**, `ζ_x ζ_y⁻¹`. -/
theorem isPhased_matterRotation_fermionHopping {x y : V} (p : Λ.Path x y) :
    IsPhased (S.matterRotation u : 𝒜) ((ζ x * (ζ y)⁻¹ : 𝕜ˣ) : 𝕜) (S.fermionHopping τ p) := by
  have hstr := S.commute_matterRotation_jwStringOn hτ
  have h := IsPhased.dotProduct_mulVec (𝕜 := 𝕜)
    (fun a ↦ (IsPhased.of_commute (𝕜 := 𝕜) (hstr (Finset.univ.filter (· < x)))).mul
      (S.isPhased_matterRotation_matterEmb u (hd x a)))
    (fun i j ↦ IsPhased.of_commute (𝕜 := 𝕜) (S.commute_matterRotation_wilsonLine u p i j))
    (fun b ↦ (IsPhased.of_commute (𝕜 := 𝕜) (hstr (Finset.univ.filter (· < y)))).mul
      (S.isPhased_matterRotation_matterEmb u (ha y b)))
  rw [one_mul, one_mul, one_mul] at h
  rw [Units.val_mul]
  exact h

variable [Fintype E] {z : E → G} {χ : E → 𝕜ˣ}
  (hz : ∀ e, D (z e)⁻¹ = (χ e : 𝕜) • (1 : Matrix n n 𝕜))

include hz

/-- **The phase of a hopping term under phases of the matter and translations of the links**. -/
theorem isPhased_matterRotation_mul_linkTranslation {x y : V} (p : Λ.Path x y) :
    IsPhased ((S.matterRotation u * S.linkTranslation z : 𝒜ˣ) : 𝒜)
      ((ζ x * (ζ y)⁻¹ * p.holonomy χ : 𝕜ˣ) : 𝕜) (S.fermionHopping τ p) := by
  rw [Units.val_mul, Units.val_mul (ζ x * (ζ y)⁻¹)]
  exact (S.isPhased_matterRotation_fermionHopping hτ hd ha p).mul_left
    (S.isPhased_linkTranslation_fermionHopping hz τ p)

end Hopping

/-- The phase of a Wilson loop is the holonomy of the phases of the links. -/
theorem isPhased_matterRotation_mul_linkTranslation_wilsonLoop [Fintype E] {z : E → G}
    {χ : E → 𝕜ˣ} (hz : ∀ e, D (z e)⁻¹ = (χ e : 𝕜) • (1 : Matrix n n 𝕜)) {x : V}
    (p : Λ.Path x x) :
    IsPhased ((S.matterRotation u * S.linkTranslation z : 𝒜ˣ) : 𝒜)
      ((p.holonomy χ : 𝕜ˣ) : 𝕜) (S.wilsonLoop p) := by
  rw [Units.val_mul, ← one_mul ((p.holonomy χ : 𝕜ˣ) : 𝕜)]
  exact (IsPhased.of_commute (S.commute_matterRotation_wilsonLoop u p)).mul_left
    (S.isPhased_linkTranslation_wilsonLoop hz p)

end GaugeSystem

end LGT
