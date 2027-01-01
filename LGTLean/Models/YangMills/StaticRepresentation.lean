/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.GaugeRemoval
import LGTLean.Models.YangMills.HaarValue
import LGTLean.Models.YangMills.StaticPotential

/-!
# Static charges transforming in a second representation

The gauge link is described by `D` and the charges transform under
`B` and its dual. The usual pair state in the link space of `B`
specifies the required function of the configuration. Any realization
of that function on the links of `D` has the same gauge invariance
and the same Haar norm. See arXiv:1503.02312v2, lines 1087–1093
and 1127–1157 for the static charges and their string.
-/

open MeasureTheory
open Matrix ManyBody LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {E : Type*} {K : Module.End ℂ (Space D)} {c : ℂ}
  {m : Type*} [Fintype m] [DecidableEq m] {B : G →* Matrix m m ℂ}
variable {V : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

open StaticColour

variable [Fintype V] [Fintype E] {x y : V}
  {φ : (⨂[ℂ] v, ((pairColour x y v).Index m → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

/-- A static charge in representation `B` and its conjugate, with
the original link variables in representation `D`. -/
def staticPair (D : G →* Matrix n n ℂ) (B : G →* Matrix m m ℂ) (x y v : V) :
    Matter D (Module.End ℂ ((pairColour x y v).Index m → ℂ)) :=
  Matter.static D ((pairColour x y v).hom B)

omit [Fintype V] in
theorem staticPair_charge {z : G} {ζ : ℂ} (hζ : ζ ≠ 0) (hz : B z = ζ • 1)
    (x y v : V) (w : (pairColour x y v).Index m → ℂ) :
    ((staticPair D B x y v).charge z : Module.End ℂ _) w =
      (pairColour x y v).centralCharge ζ • w :=
  quarkPair_charge_of_eq_smul hζ hz x y v w

/-- The value of the pair state on the vacuum is the holonomy
written in the colour basis of the charges. -/
theorem value_pairState_pureVacuum (u : E → G) (p : Λ.Path x y) :
    value u (pairState Λ p (pureVacuum B V E)) =
      ∑ i, ∑ j, B (p.holonomy u) i j • pairVec x y (Pi.single i 1) (Pi.single j 1) := by
  rw [pairState, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let f := (LinearMap.toSpanSingleton ℂ _ (pairVec x y (Pi.single i 1) (Pi.single j 1))).comp
    (PiTensorProduct.constantBaseRingEquiv V ℂ).toLinearMap
  change value u (f.rTensor _ ((system Λ (noMatter V B)).wilsonLine p i j
    (pureVacuum B V E))) = _
  rw [value_rTensor, value_wilsonLine, map_smul, ← value_rTensor]
  change B (p.holonomy u) i j • value u
    (insertMatter B E (pairVec x y (Pi.single i 1) (Pi.single j 1)) (pureVacuum B V E)) = _
  rw [pureVacuum, vacuum, insertMatter_tmul_tprod]
  simp

/-- Transferring the wave function preserves the Gauss constraint. -/
theorem mem_physical_staticPair (hxy : x ≠ y) (p : Λ.Path x y)
    (hv : ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E))) :
    φ ∈ (system Λ (staticPair D B x y)).physical := by
  have h := pairState_mem_physical Λ hxy p (pureVacuum_mem_physical (D := B) Λ)
  refine ((system Λ (staticPair D B x y)).mem_physical_iff _).mpr fun g ↦ ?_
  have he := ((system Λ (quarkPair B x y)).mem_physical_iff _).mp h g
  refine value_ext fun u ↦ ?_
  have hu := congrArg (value u) he
  rw [value_gauge, coe_gauge_matterSystem] at hu
  rw [value_gauge, coe_gauge_matterSystem, hv, hv]
  exact hu

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- A realization of the string in the original link space does
not vanish, even when the second representation is unfaithful. -/
theorem ne_zero_staticPair [Nonempty m] (hB : Continuous B)
    (hU : ∀ g, B g ∈ unitaryGroup m ℂ) (hxy : x ≠ y) (p : Λ.Path x y)
    (hv : ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E))) : φ ≠ 0 := by
  intro h
  apply pairState_pureVacuum_ne_zero Λ hB hU hxy p
  refine value_ext fun u ↦ ?_
  rw [← hv, h, map_zero, map_zero]

/-- The squared Haar norm of the string is the dimension of its colour. -/
theorem latticeInner_staticPair [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hD : Continuous D) (hB : Continuous B) (hU : ∀ g, B g ∈ unitaryGroup m ℂ)
    (hxy : x ≠ y) (p : Λ.Path x y)
    (hv : ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E))) :
    latticeInner (pairBasis m x y) μ φ φ = Fintype.card m := by
  have hh := latticeInner_pairState μ hB hU Λ hxy p (pureVacuum B V E) (pureVacuum B V E)
  rw [latticeInner_pureVacuum_self, mul_one, latticeInner_eq_integral _ μ hB] at hh
  rw [latticeInner_eq_integral _ μ hD]
  simpa only [hv] using hh

end LGT.YangMills
