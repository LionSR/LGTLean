/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.OrientationFlip
import LGTLean.Models.YangMills.AxisReflection

/-!
# An axis reflection acts on an oriented hopping matrix

A plaquette containing the reflected axis changes both its orientation
and its base point. This dependence on the plane survives the Fourier
transform as a change of basis. The group need not have a real trace.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites
open scoped InnerProductSpace lp

variable {L D : ℕ}

/-- The induced permutation of the two orientations in a fixed plane. -/
def plaquetteReversalAt (i : Fin D) (q : Directions D) : Equiv.Perm Bool :=
  if i = q.val.1 ∨ i = q.val.2 then Equiv.boolNot else Equiv.refl _

/-- Internal action, forgetting the translation of the corners. -/
def reflectionPair (i : Fin D) : Equiv.Perm (Directions D × Bool) :=
  Equiv.prodCongrRight (plaquetteReversalAt i)

/-- The full action on oriented plaquettes. -/
def reflectOriented (L : ℕ) (i : Fin D) : Equiv.Perm (OrientedIndex L D) where
  toFun p := (reflectCorner L i p.2.1 p.1, reflectionPair i p.2)
  invFun p := (reflectCorner L i p.2.1 p.1, reflectionPair i p.2)
  left_inv p := by
    refine Prod.ext (reflectCorner_reflectCorner i p.2.1 p.1) (Prod.ext rfl ?_)
    change plaquetteReversalAt i p.2.1 (plaquetteReversalAt i p.2.1 p.2.2) = _
    unfold plaquetteReversalAt
    split <;> simp
  right_inv p := by
    refine Prod.ext (reflectCorner_reflectCorner i p.2.1 p.1) (Prod.ext rfl ?_)
    change plaquetteReversalAt i p.2.1 (plaquetteReversalAt i p.2.1 p.2.2) = _
    unfold plaquetteReversalAt
    split <;> simp

theorem plaquetteTrace_reflect {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (D₀ : G →* Matrix n n ℂ) (i : Fin D) (p : PlaquetteIndex L D) (s : Bool)
    (u : TorusEdge L D → G) :
    plaquetteTrace D₀ p s (pullConfig (axisReflection L i) u) =
      plaquetteTrace D₀ (reflectPlaquettes L i p) (plaquetteReversalAt i p.2 s) u := by
  have hc (g h : G) : orientedTrace D₀ s (g * h) = orientedTrace D₀ s (h * g) := by
    cases s <;> simp only [orientedTrace, _root_.mul_inv_rev, map_mul, Bool.false_eq_true,
      ite_false, ite_true] <;> apply Matrix.trace_mul_comm
  rw [plaquetteTrace, holonomy_reflect_oriented hc, plaquetteTrace, plaquetteReversalAt]
  split <;> cases s <;> simp [orientedTrace]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D₀ : G →* Matrix n n ℂ} [NeZero L]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}

variable {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusEdge L D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : OrientedIndex L D → ConfigL2 (TorusEdge L D) κ}
  {t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- **Reflection covariance for the two orientations**. -/
theorem IsLinkBasis.IsCovariantBand.oriented_reflection {β : ℂ}
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hT : IsColourBasis T) (hinj : Function.Injective D₀) (hβ : star β = β) (i : Fin D)
    (p q : OrientedIndex L D) : t (reflectOriented L i p) (reflectOriented L i q) = t p q := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso hinj (hypercubicTorus L D)
  let S := latticeSymmetry J (axisReflection L i)
  have hloop (p : PlaquetteIndex L D) (s : Bool) (ψ) :
      S (hb.loopOperator (orientedSteps p s) ψ) =
        hb.loopOperator (orientedSteps (reflectPlaquettes L i p) (plaquetteReversalAt i p.2 s))
          (S ψ) := by
    refine J.injective (Lp.ext ?_)
    filter_upwards [coeFn_latticeSymmetry (J := J) (axisReflection L i)
      (hb.loopOperator (orientedSteps p s) ψ), coeFn_latticeSymmetry (J := J)
      (axisReflection L i) ψ, (measurePreserving_pullConfig (μ := μ)
      (axisReflection L i)).quasiMeasurePreserving.ae
        (hb.coeFn_loopOperator_orientedSteps hJ p s ψ),
      hb.coeFn_loopOperator_orientedSteps hJ (reflectPlaquettes L i p)
        (plaquetteReversalAt i p.2 s) (S ψ)] with u k1 k2 k3 k4
    rw [k4]
    unfold S
    rw [k1, k2, k3, plaquetteTrace_reflect]
  let A (r : PlaquetteIndex L D) := hb.magneticOperator β (hypercubicSquares L D r).2.steps
  have hmag (ψ) : S ((∑ r, A r) ψ) = (∑ r, A r) (S ψ) := by
    rw [_root_.sum_apply, map_sum, _root_.sum_apply]
    refine Finset.sum_equiv (reflectPlaquettes L i) (by simp) fun r _ ↦ ?_
    have hA (r : PlaquetteIndex L D) (φ) : A r φ =
        β • (∑ s : Bool, hb.loopOperator (orientedSteps r s) φ) := by
      rw [Fintype.sum_bool, add_comm, smul_add]
      simp only [A, IsLinkBasis.magneticOperator, _root_.add_apply, _root_.smul_apply, hβ]
      rfl
    rw [hA, hA, map_smul, map_sum]
    exact congrArg (β • ·) (Finset.sum_equiv (plaquetteReversalAt i r.2)
      (by simp) fun s _ ↦ hloop r s ψ)
  have hE : IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ r, A r)
      (invariantLinks b (hypercubicTorus L D)) S := by
    refine ⟨inner_latticeSymmetry _, fun _ hψ ↦ hb.latticeSymmetry_mem_invariantLinks hJ _ hψ,
      fun ψ z hz x ↦ ?_⟩
    have h1 := hb.latticeSymmetry_electric hJ hT (axisReflection L i) a (ψ := ψ)
      (w := z - (∑ r, A r) ψ) (fun y ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) x
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, show latticeSymmetry J (axisReflection L i) = S
      from rfl, hmag] at h1
    exact sub_eq_iff_eq_add.mp h1
  obtain ⟨-, -, -, -, ht⟩ := h.symmetry S (reflectOriented L i) hE
    (fun r ψ ↦ hloop (r.1, r.2.1) r.2.2 ψ)
  exact ht p q

end LGT.YangMills

end
