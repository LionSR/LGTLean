/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ForestState
import LGTLean.Models.YangMills.PairMatrix
import LGTLean.Models.YangMills.StaticRepresentation
import LGTLean.Realization.FiniteFourier

/-!
# The singlet at the identity configuration

Gauge transformations act on a static pair by multiplication on the left
and on the right, with the orientations of arXiv:1503.02312v2, lines
1087–1093. At the identity configuration the two multipliers can be
chosen to be inverses of each other. Schur's lemma then determines
the colour tensor up to a scalar.
-/

open Matrix ManyBody LGT.StaticColour LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {V n : Type*} [DecidableEq V] {x y : V}

variable [Fintype n] [DecidableEq n] [Fintype V] {G : Type*} [Group G]
  {m : Type*} [Fintype m] [DecidableEq m] {B : G →* Matrix n n ℂ}
  {D : G →* Matrix m m ℂ}

theorem gauge_pairVec (D : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)
    (hxy : x ≠ y) (g : V → G) (u v : n → ℂ) :
    ((matterSystem (staticPair D B x y)).gauge g).val (pairVec x y u v) =
      pairVec x y (B (g x) *ᵥ u) ((B (g y)⁻¹)ᵀ *ᵥ v) := by
  rw [coe_gauge_matterSystem, pairVec, PiTensorProduct.map_tprod, pairVec]
  congr 1
  funext z
  refine (hom_mulVec_vec B (g z) u v (pairColour x y z)).trans ?_
  by_cases hx : z = x
  · subst z
    rw [pairColour_left]
    rfl
  by_cases hy : z = y
  · subst z
    rw [pairColour_right hxy]
    rfl
  rw [pairColour_of_ne hx hy]
  rfl

theorem gauge_pairTensor (D : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)
    (hxy : x ≠ y) (g : V → G) (A : Matrix n n ℂ) :
    ((matterSystem (staticPair D B x y)).gauge g).val (pairTensor x y A) =
      pairTensor x y (B (g x) * A * B (g y)⁻¹) := by
  let f := fun i j a b ↦ (A i j * (B (g x) a i * B (g y)⁻¹ j b)) •
    pairVec x y (Pi.single a 1) (Pi.single b 1)
  have he : ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    let F (i j : n × n) := f i.1 i.2 j.1 j.2
    have hc : ∑ i, ∑ j, F i j = ∑ j, ∑ i, F i j := Finset.sum_comm
    simpa only [Fintype.sum_prod_type, F] using hc
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f i j a b := by
      simp only [pairTensor, map_sum, map_smul, gauge_pairVec D B hxy]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pairVec_eq_sum hxy]
      simp [Finset.smul_sum, smul_smul, f]
    _ = _ := by
      rw [he, pairTensor]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul, f]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ring

variable {E : Type*} [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {ψ φ : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
  [(mulVecRepresentation B).IsIrreducible]

theorem exists_value_one_staticPair (hxy : x ≠ y)
    (hψ : ψ ∈ (system Λ (staticPair D B x y)).physical) :
    ∃ c : ℂ, value (1 : E → G) ψ = c • pairTensor x y (1 : Matrix n n ℂ) := by
  let A := pairMatrix (value (1 : E → G) ψ)
  have hA : pairTensor x y A = value (1 : E → G) ψ := pairTensor_pairMatrix hxy _
  have h (g : G) : B g * A = A * B g := by
    have hh := gauge_value_one hψ g
    rw [← hA, gauge_pairTensor D B hxy] at hh
    have hm : B g * A * B g⁻¹ = A := pairTensor_injective hxy hh
    have he := congrArg (· * B g) hm
    rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at he
  obtain ⟨c, hc⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible B h
  refine ⟨c, ?_⟩
  rw [← hA, ← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  simp only [pairTensor, Matrix.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- Every physical pair state supported on the links of a forest is
proportional to the Wilson line if these links contain a path joining
the endpoints and the charge representation is irreducible. -/
theorem eq_smul_of_staticPair (hxy : x ≠ y) {s : Finset E}
    (hf : (Λ.sublattice s id).IsForest) (hψ : ψ ∈ (system Λ (staticPair D B x y)).physical)
    (hs : DependsOnLinks s ψ) (p : Λ.Path x y) (hp : p.links ⊆ s)
    (hφ : ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E))) :
    ∃ c : ℂ, ψ = c • φ := by
  obtain ⟨c, hc⟩ := exists_value_one_staticPair hxy hψ
  refine ⟨c, eq_smul_of_value_one_of_isForest hf hψ (mem_physical_staticPair hxy p hφ) hs ?_ ?_⟩
  · intro u v huv
    rw [hφ, hφ, value_pairState_pureVacuum, value_pairState_pureVacuum,
      p.holonomy_eq_of_eq_on_links (fun i hi ↦ huv i (hp hi))]
  rw [hc, hφ, value_pairState_pureVacuum, p.holonomy_one, map_one]
  rfl

end LGT.YangMills
