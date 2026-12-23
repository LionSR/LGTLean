/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Gauge.TensorSystem

/-!
# The matter of a gauge theory without its links

The operators on the tensor product `⨂_v MM v` of the matter spaces of the vertices form a gauge
system on the lattice with the same vertices and no links. It is the matter that remains when the
gauge field has been eliminated: the gauge group acts by the charges of the vertices alone, and the
fermionic multiplets with their Jordan–Wigner strings are those of the general definition.

The operators of the vertices in the theory with links are the operators of this system, acting on
the first factor of `(⨂_v MM v) ⊗ (⨂_e ML e)`.

## Main definitions

* `LGT.Lattice.noLinks` — the vertices `V` without links.
* `LGT.matterSystem` — the operators of the matter alone.

## Main results

* `LGT.coe_gauge_matterSystem` — a gauge transformation is the tensor product of the charges.
* `LGT.GaugeSystem.tensor_jwCreation`, `LGT.GaugeSystem.tensor_jwAnnihilation` — the fermionic
  multiplets of the theory with links.
-/

open scoped TensorProduct
open Matrix ManyBody

noncomputable section

namespace LGT

/-- The lattice with the vertices `V` and no links. -/
abbrev Lattice.noLinks (V : Type*) : Lattice V Empty where
  src := Empty.elim
  dst := Empty.elim

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] {D : G →* Matrix n n 𝕜}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]

/-- **The gauge system of the matter alone**: the operators on `⨂_v MM v`, on the lattice without
links. -/
def matterSystem (matter : ∀ v, Matter D (Module.End 𝕜 (MM v))) :
    GaugeSystem (Lattice.noLinks V) D (fun _ : Empty ↦ 𝕜) (fun v ↦ Module.End 𝕜 (MM v))
      (Module.End 𝕜 (⨂[𝕜] v, MM v)) where
  linkEmb e := e.elim
  matterEmb v := siteEnd v
  link e := e.elim
  matter := matter
  link_commute e := e.elim
  matter_commute _ _ h a b := commute_siteEnd h a b
  link_matter_commute e := e.elim

variable (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

@[simp]
theorem matterSystem_matterEmb (v : V) (K : Module.End 𝕜 (MM v)) :
    (matterSystem matter).matterEmb v K = siteEnd v K :=
  rfl

/-- The operators of the matter in the theory with links act on the first tensor factor. -/
theorem GaugeSystem.tensor_matterEmb [DecidableEq E] (Λ : Lattice V E)
    (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e))) (v : V) (K : Module.End 𝕜 (MM v)) :
    (GaugeSystem.tensor Λ link matter).matterEmb v K =
      ((matterSystem matter).matterEmb v K).rTensor (⨂[𝕜] e, ML e) :=
  rfl

section Fintype

variable [Fintype V]

omit [Fintype V] in
theorem pairwise_commute_siteEnd (K : ∀ v, Module.End 𝕜 (MM v)) (s : Finset V) :
    (s : Set V).Pairwise (Function.onFun Commute fun v ↦ siteEnd v (K v)) :=
  fun _ _ _ _ hv ↦ commute_siteEnd hv _ _

omit [Fintype V] in
/-- A product of operators at the vertices of `s` is their tensor product. -/
theorem noncommProd_siteEnd (K : ∀ v, Module.End 𝕜 (MM v)) (s : Finset V) :
    s.noncommProd (fun v ↦ siteEnd v (K v)) (pairwise_commute_siteEnd K s) =
      PiTensorProduct.map fun v ↦ if v ∈ s then K v else 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_apply, ih, siteEnd_tprod]
    congr 1
    funext v
    by_cases hv : v = a
    · subst hv
      simp [ha]
    · simp [hv]

/-- **A gauge transformation of the matter alone** is the tensor product of the charges of the
vertices. -/
theorem coe_gauge_matterSystem (h : V → G) :
    ((matterSystem matter).gauge h : Module.End 𝕜 (⨂[𝕜] v, MM v)) =
      PiTensorProduct.map fun v ↦ ((matter v).charge (h v) : Module.End 𝕜 (MM v)) := by
  have h1 : (matterSystem matter).gaugeLinks h = 1 :=
    (MonoidHom.noncommPiCoprod_apply
      (hcomm := (matterSystem matter).linkUnitHom_pairwise) _
      fun e ↦ (matterSystem matter).linkAct e h).trans
        (Finset.noncommProd_induction _ _ _ (· = 1) (fun _ _ ha hb ↦ by rw [ha, hb, one_mul]) rfl
          fun e ↦ e.elim)
  rw [GaugeSystem.coe_gauge, h1, one_mul]
  refine (MonoidHom.noncommPiCoprod_apply
    (hcomm := (matterSystem matter).matterUnitHom_pairwise) _ _).trans
    ((noncommProd_siteEnd (fun v ↦ ((matter v).charge (h v) : Module.End 𝕜 (MM v))) _).trans ?_)
  simp

end Fintype

/-! ### Fermions -/

section Fermions

variable [DecidableEq E] (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
  (τ : ∀ v, Module.End 𝕜 (MM v))

theorem GaugeSystem.tensor_jwStringOn (s : Finset V) :
    (GaugeSystem.tensor Λ link matter).jwStringOn τ s =
      ((matterSystem matter).jwStringOn τ s).rTensor (⨂[𝕜] e, ML e) :=
  (Finset.map_noncommProd _ _ _
    (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e))).symm

end Fermions

section Order

variable {V : Type*} [LinearOrder V] [Fintype V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module 𝕜 (MM v)] [DecidableEq E] (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))
  (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
  (τ : ∀ v, Module.End 𝕜 (MM v))

/-- The creation multiplets of the theory with links are those of the matter alone. -/
theorem GaugeSystem.tensor_jwCreation (x : V) (a : n) :
    (GaugeSystem.tensor Λ link matter).jwCreation τ x a =
      ((matterSystem matter).jwCreation τ x a).rTensor (⨂[𝕜] e, ML e) := by
  unfold GaugeSystem.jwCreation GaugeSystem.jwString
  rw [GaugeSystem.tensor_jwStringOn]
  exact (map_mul (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e)) _ _).symm

/-- The annihilation multiplets of the theory with links are those of the matter alone. -/
theorem GaugeSystem.tensor_jwAnnihilation (y : V) (a : n) :
    (GaugeSystem.tensor Λ link matter).jwAnnihilation τ y a =
      ((matterSystem matter).jwAnnihilation τ y a).rTensor (⨂[𝕜] e, ML e) := by
  unfold GaugeSystem.jwAnnihilation GaugeSystem.jwString
  rw [GaugeSystem.tensor_jwStringOn]
  exact (map_mul (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e)) _ _).symm

end Order

end LGT

end
