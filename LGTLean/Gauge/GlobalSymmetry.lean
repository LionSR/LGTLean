/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.GaussGenerator
import LGTLean.Gauge.StringEnergy

/-!
# Global symmetries of fermionic matter acting on the multiplet index

Let `T_v` be operators of the vertices with `[T_v, ψ†_a] = Σ_b ψ†_b X_{ba}` and
`[T_v, ψ_a] = -Σ_b X_{ab} ψ_b`, for one matrix `X` on the multiplet index. Unlike the Gauss-law
generators, which act at one vertex and on the links at it, the global generator
`Σ_v T_v` acts at all vertices and on no link. It commutes with the fermionic hopping term
`ψ†_x Γ W(p) ψ_y` of a path as soon as `X` commutes with the matrix `Γ` and with the Wilson line
of the path. For matter with several species of one charge the Wilson line is a multiple of the
identity on the species index, and the condition is that `X` commute with `Γ`: this gives the
flavour symmetry of the Schwinger model with several flavours of equal masses, and the
conservation of the number of fermions of every flavour when the masses differ
(arXiv:1611.00705, section on the sectors of the model).

## Main definitions

* `LGT.GaugeSystem.globalGenerator` — `Σ_v T_v`.

## Main results

* `LGT.GaugeSystem.commute_globalGenerator_diracHopping` — it commutes with the hopping terms.
* `LGT.GaugeSystem.commute_globalGenerator_linkEmb`,
  `LGT.GaugeSystem.commute_globalGenerator_matterEmb`,
  `LGT.GaugeSystem.commute_globalGenerator_wilsonLoop` — and with the other terms.
-/

open Matrix

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [Fintype V] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  (T : ∀ v, AM v)

/-- The global operator `Σ_v T_v`. -/
def globalGenerator : 𝒜 :=
  ∑ v, S.matterEmb v (T v)

theorem commute_globalGenerator_linkEmb (e : E) (a : AL e) :
    Commute (S.globalGenerator T) (S.linkEmb e a) :=
  Commute.sum_left _ _ _ fun v _ ↦ (S.link_matter_commute e v a (T v)).symm

/-- The commutator of the global operator with an operator of one vertex. -/
theorem globalGenerator_mul_matterEmb_sub (x : V) (A : AM x) :
    S.globalGenerator T * S.matterEmb x A - S.matterEmb x A * S.globalGenerator T =
      S.matterEmb x (T x * A - A * T x) := by
  classical
  have h : ∀ v ∈ Finset.univ.erase x, Commute (S.matterEmb v (T v)) (S.matterEmb x A) :=
    fun v hv ↦ S.matter_commute (Finset.ne_of_mem_erase hv) _ _
  rw [globalGenerator, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_mul, mul_add,
    (Commute.sum_left _ _ _ h).eq, add_sub_add_right_eq_sub, map_sub, map_mul, map_mul]

variable {T}

theorem commute_globalGenerator_matterEmb {x : V} {A : AM x} (h : Commute (T x) A) :
    Commute (S.globalGenerator T) (S.matterEmb x A) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, S.globalGenerator_mul_matterEmb_sub T, h.eq, sub_self,
    map_zero]

theorem commute_globalGenerator_wilsonLine {x y : V} (p : Λ.Path x y) (a b : n) :
    Commute (S.globalGenerator T) (S.wilsonLine p a b) :=
  Commute.sum_left _ _ _ fun v _ ↦ S.commute_matterEmb_wilsonLine v (T v) p a b

theorem commute_globalGenerator_wilsonLoop {x : V} (p : Λ.Path x x) :
    Commute (S.globalGenerator T) (S.wilsonLoop p) :=
  Commute.sum_right _ _ _ fun a _ ↦ S.commute_globalGenerator_wilsonLine p a a

variable [LinearOrder V] {τ : ∀ v, AM v} {X : Matrix n n 𝕜}

theorem commute_globalGenerator_jwString (hτ : ∀ v, Commute (T v) (τ v)) (x : V) :
    Commute (S.globalGenerator T) (S.jwString τ x) := by
  unfold jwString jwStringOn
  exact Finset.noncommProd_commute _ _ _ _ fun v _ ↦ S.commute_globalGenerator_matterEmb (hτ v)

/-- `[Σ_v T_v, ψ†_{x,a}] = Σ_b ψ†_{x,b} X_{ba}` for the global creation operators. -/
theorem globalGenerator_mul_jwCreation (hT : ∀ v, (S.matter v).IsGenerator X (T v))
    (hτ : ∀ v, Commute (T v) (τ v)) (x : V) (a : n) :
    S.globalGenerator T * S.jwCreation τ x a - S.jwCreation τ x a * S.globalGenerator T =
      (S.jwCreation τ x ᵥ* liftMatrix 𝒜 X) a := by
  have h := S.globalGenerator_mul_matterEmb_sub T x ((S.matter x).ψdag a)
  rw [(hT x).ψdag a] at h
  have hr : (S.jwCreation τ x ᵥ* liftMatrix 𝒜 X) a =
      S.jwString τ x * S.matterEmb x (((S.matter x).ψdag ᵥ* liftMatrix (AM x) X) a) := by
    simp [jwCreation, creation, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hr, ← h, jwCreation, ← mul_assoc, (S.commute_globalGenerator_jwString hτ x).eq, mul_assoc,
    mul_assoc, ← mul_sub]
  rfl

/-- `[Σ_v T_v, ψ_{x,a}] = -Σ_b X_{ab} ψ_{x,b}` for the global annihilation operators. -/
theorem globalGenerator_mul_jwAnnihilation (hT : ∀ v, (S.matter v).IsGenerator X (T v))
    (hτ : ∀ v, Commute (T v) (τ v)) (x : V) (a : n) :
    S.globalGenerator T * S.jwAnnihilation τ x a - S.jwAnnihilation τ x a * S.globalGenerator T =
      -(liftMatrix 𝒜 X *ᵥ S.jwAnnihilation τ x) a := by
  have h := S.globalGenerator_mul_matterEmb_sub T x ((S.matter x).ψ a)
  rw [(hT x).ψ a] at h
  have hr : (liftMatrix 𝒜 X *ᵥ S.jwAnnihilation τ x) a =
      S.jwString τ x * S.matterEmb x ((liftMatrix (AM x) X *ᵥ (S.matter x).ψ) a) := by
    simp only [jwAnnihilation, annihilation, Matrix.mulVec, dotProduct, liftMatrix_apply,
      Function.comp_apply, map_sum, map_mul, AlgHom.commutes, Finset.mul_sum, ← mul_assoc,
      (Algebra.commutes _ (S.jwString τ x)).symm]
  rw [hr, ← mul_neg, ← map_neg, ← h, jwAnnihilation, ← mul_assoc,
    (S.commute_globalGenerator_jwString hτ x).eq, mul_assoc, mul_assoc, ← mul_sub]
  rfl

/-- **A global symmetry of the fermionic hopping terms**: `Σ_v T_v` commutes with
`ψ†_x Γ W(p) ψ_y` when the matrix `X` by which the `T_v` act on the multiplets commutes with `Γ`
and with the Wilson line of the path. -/
theorem commute_globalGenerator_diracHopping (hT : ∀ v, (S.matter v).IsGenerator X (T v))
    (hτ : ∀ v, Commute (T v) (τ v)) {Γ : Matrix n n 𝕜} (hΓ : Commute X Γ) {x y : V}
    (p : Λ.Path x y) (hW : Commute (liftMatrix 𝒜 X) (S.wilsonLine p)) :
    Commute (S.globalGenerator T) (S.diracHopping τ Γ p) := by
  set 𝒢 := S.globalGenerator T with h𝒢
  set M := liftMatrix 𝒜 Γ * S.wilsonLine p with hM
  have hd : S.diracHopping τ Γ p = S.jwCreation τ x ⬝ᵥ (M *ᵥ S.jwAnnihilation τ y) := by
    rw [diracHopping, ← dotProduct_mulVec, mulVec_mulVec]
  have hMc : ∀ a b, 𝒢 * M a b - M a b * 𝒢 = 0 := fun a b ↦ by
    rw [sub_eq_zero]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (Algebra.commute_algebraMap_right _ 𝒢).mul_right (S.commute_globalGenerator_wilsonLine p c b)
  have hXM : liftMatrix 𝒜 X * M = M * liftMatrix 𝒜 X := by
    rw [hM, ← mul_assoc, ← map_mul, hΓ.eq, map_mul, mul_assoc, hW.eq, mul_assoc]
  rw [Commute, SemiconjBy, ← sub_eq_zero, hd]
  have key : 𝒢 * (S.jwCreation τ x ⬝ᵥ (M *ᵥ S.jwAnnihilation τ y)) -
      S.jwCreation τ x ⬝ᵥ (M *ᵥ S.jwAnnihilation τ y) * 𝒢 =
      (fun a ↦ 𝒢 * S.jwCreation τ x a - S.jwCreation τ x a * 𝒢) ⬝ᵥ
          (M *ᵥ S.jwAnnihilation τ y) +
        S.jwCreation τ x ⬝ᵥ ((Matrix.of fun a b ↦ 𝒢 * M a b - M a b * 𝒢) *ᵥ
          S.jwAnnihilation τ y) +
        S.jwCreation τ x ⬝ᵥ
          (M *ᵥ fun b ↦ 𝒢 * S.jwAnnihilation τ y b - S.jwAnnihilation τ y b * 𝒢) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Matrix.of_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by noncomm_ring
  have h1 : (fun a ↦ 𝒢 * S.jwCreation τ x a - S.jwCreation τ x a * 𝒢) =
      S.jwCreation τ x ᵥ* liftMatrix 𝒜 X :=
    funext fun a ↦ S.globalGenerator_mul_jwCreation hT hτ x a
  have h2 : (fun b ↦ 𝒢 * S.jwAnnihilation τ y b - S.jwAnnihilation τ y b * 𝒢) =
      -(liftMatrix 𝒜 X *ᵥ S.jwAnnihilation τ y) :=
    funext fun a ↦ S.globalGenerator_mul_jwAnnihilation hT hτ y a
  have h3 : (Matrix.of fun a b ↦ 𝒢 * M a b - M a b * 𝒢) = 0 := by
    ext a b
    exact hMc a b
  rw [key, h1, h2, h3, Matrix.zero_mulVec, dotProduct_zero, add_zero, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec, hXM,
    add_neg_cancel]

end GaugeSystem

end LGT
