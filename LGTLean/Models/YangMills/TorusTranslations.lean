/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballProbes
import LGTLean.Models.YangMills.LatticeTranslations

/-!
# Translating states on tori and on the infinite lattice

Each torus is represented by a box with the origin near its center. A translation by a
fixed lattice vector eventually agrees on every fixed finite set of links. Consequently
any family of translates with the phase of the vacuum converges, if it has local limits,
to translates by the physical unitary on the infinite lattice.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open ProductVacuum RepFunctions

variable {D L : ℕ} {κ Q : Type*} {V E : Type*}

theorem linkFunctions_latticeRelabel (o : κ) (σ : Equiv.Perm E)
    (w : ℓ²((V → Unit) × (E → κ), ℂ)) :
    linkFunctions o V E (latticeRelabel V σ w) = relabelL2 σ (linkFunctions o V E w) := by
  rw [linkFunctions, latticeRelabel, relabelL2, LinearIsometry.coe_toContinuousLinearMap,
    embedL2_trans, embedL2_trans]
  congr 2
  refine Function.Embedding.ext fun x ↦ ?_
  simp only [Function.Embedding.trans_apply, placeLinks_refl]
  rfl

theorem latticeRelabel_of_linkFunctions {o : κ} {σ : Equiv.Perm E}
    {w w' : ℓ²((V → Unit) × (E → κ), ℂ)} {φ φ' : ConfigL2 E κ} {u z : ℂ}
    (hw : linkFunctions o V E w = z • φ) (hw' : linkFunctions o V E w' = z • φ')
    (hφ : relabelL2 σ φ = u • φ') : latticeRelabel V σ w = u • w' := by
  apply (linkFunctions o V E).injective
  rw [linkFunctions_latticeRelabel, hw, map_smul, hφ, map_smul, hw', smul_comm]

/-- Transport a function of the links to a vector with the phase of the chosen vacuum. -/
def liftTorusVector (o : κ) (z : ℂ) (w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :=
  z • (linkEquiv o (Fin D → ZMod L) _).symm w

theorem linkFunctions_liftTorusVector (o : κ) (z : ℂ)
    (w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    linkFunctions o (Fin D → ZMod L) _ (liftTorusVector o z w) = z • w := by
  rw [liftTorusVector, map_smul, linkFunctions_symm]

/-- A translation-invariant expansion inherits the phase of the translated basis. -/
theorem latticeRelabel_of_expansion [NeZero L] [Fintype Q] (o : κ) (z : ℂ)
    {Φ w : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {lam : (Fin D → ZMod L) → ℂ} (hΦ : ∀ v x q,
      relabelL2 (torusLinkShift v) (Φ (x, q)) = lam v • Φ (x + v, q))
    {f : (Fin D → ZMod L) → Matrix Q Q ℂ}
    (hf : ∀ x q', w (x, q') = ∑ y, ∑ q, f y q q' • Φ (y + x, q))
    (v x : Fin D → ZMod L) (q : Q) :
    latticeRelabel (Fin D → ZMod L) (torusLinkShift v) (liftTorusVector o z (w (x, q))) =
      lam v • liftTorusVector o z (w (x + v, q)) := by
  refine latticeRelabel_of_linkFunctions (linkFunctions_liftTorusVector _ _ _)
    (linkFunctions_liftTorusVector _ _ _) ?_
  simp only [hf, map_sum, map_smul, hΦ, Finset.smul_sum, add_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- A displacement has no corner offset, in contrast to the position `torusPoint`. -/
def torusDisplacement (L : ℕ) (z : Fin D → ℤ) : Fin D → ZMod L := fun j ↦ z j

theorem torusPoint_add (L : ℕ) (x z : Fin D → ℤ) :
    torusPoint L (x + z) = torusPoint L x + torusDisplacement L z := by
  ext j
  simp [torusPoint, torusDisplacement]
  ring

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)]

theorem eventually_torusDisplacement (hP : Tendsto P l atTop) (z : Fin D → ℤ) (t : IntLink D) :
    ∀ᶠ i in l, ∃ e, torusLinkEmb (torusCorner (P i) D) (P i) e = t ∧
      torusLinkEmb (torusCorner (P i) D) (P i) (torusLinkShift (torusDisplacement (P i) z) e) =
        linkShift z t := by
  filter_upwards [eventually_inBox_torusCorner hP t.1 0,
    eventually_inBox_torusCorner hP (t.1 + z) 0] with i h₁ h₂
  refine ⟨(torusPoint (P i) t.1, t.2), Prod.ext (funext (torusCorner_add_val h₁)) rfl, ?_⟩
  change torusLinkEmb _ _ (torusPoint (P i) t.1 + torusDisplacement (P i) z, t.2) = _
  rw [← torusPoint_add]
  exact Prod.ext (funext (torusCorner_add_val h₂)) rfl

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D₀}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c a ρ : ℝ} {β : ℂ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ)

/-- The physical shifts of all locally convergent covariant families of torus states. -/
theorem IsLinkBasis.exists_torusTranslations [l.NeBot] (hP : Tendsto P l atTop)
    {Ω : ∀ i, ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (hu : ∀ X, Tendsto (fun i ↦
      ‖localVector o (torusLinkEmb (torusCorner (P i) D) (P i)) (Ω i) X‖)
      l (𝓝 ‖hb.localVacuumVector hs X‖))
    (hlam : ∀ i v, ‖lam i v‖ = 1)
    (hΩ : ∀ i v, latticeRelabel (Fin D → ZMod (P i)) (torusLinkShift v) (Ω i) = lam i v • Ω i) :
    ∃ U : (Fin D → ℤ) → (hb.infiniteVolumeFunctional hs).GNS ≃ₗᵢ[ℂ]
      (hb.infiniteVolumeFunctional hs).GNS,
      (∀ z X, U z (hb.localVacuumVector hs X) = hb.localVacuumVector hs (localShift z X)) ∧
      ∀ (w : ∀ i, (Fin D → ZMod (P i)) × Q →
        ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ))
        (g : (Fin D → ℤ) × Q → (hb.infiniteVolumeFunctional hs).GNS),
        (∀ i v x q, latticeRelabel (Fin D → ZMod (P i)) (torusLinkShift v) (w i (x, q)) =
          lam i v • w i (x + v, q)) →
        (∀ k, TendstoLocally l (fun i ↦
          localVector o (torusLinkEmb (torusCorner (P i) D) (P i)) (Ω i)) (hb.localVacuumVector hs)
          (fun i ↦ w i (plaquettePosition (P i) k)) (g k)) →
        ∀ z x q, U z (g (x, q)) = g (x + z, q) := by
  choose U hU hlim using fun z ↦ hb.exists_vacuumTranslation hs hu z
    (fun i ↦ hlam i (torusDisplacement (P i) z)) (fun i ↦ hΩ i _)
    (eventually_torusDisplacement hP z)
  refine ⟨U, hU, fun w g hw hg z x q ↦ TendstoLocally.unique hu ?_ (hg (x + z, q))⟩
  refine (hlim z (hg (x, q))).congr' (Eventually.of_forall fun i ↦ ?_)
  simp only [plaquettePosition, torusPoint_add]
  exact normalizedRelabel_apply _ (hw i _ _ _)

end LGT.YangMills

end
