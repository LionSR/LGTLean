/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballProbes
import LGTLean.Models.YangMills.LatticeTranslations

/-!
# Translations on tori and on the infinite lattice

The torus of period `P` is represented by a box of `ℤ^D` with the origin near its centre. A
translation by a fixed `z ∈ ℤ^D` of the torus then agrees with the translation of `ℤ^D` on every
fixed link, for large `P`. Let `Ω_i` be the vacua of tori of periods `P_i → ∞`, multiplied by phases
`λ_i(v)` under the translations, such that `‖X Ω_i‖ → ‖X Ω‖` for all local operators `X`, where `Ω`
is the vacuum of the infinite lattice.

The main theorem gives unitary operators `U_z` on the vacuum representation with
`U_z (X Ω) = (τ_z X) Ω`. Moreover, let `w_i (x, q)` be vectors on the tori that the translations
permute, with the phases of the vacuum, and that converge locally to `g (x, q)`. Then
`U_z (g (x, q)) = g (x + z, q)`.

The other lemmas relate the two descriptions of states on a torus, with and without the label of the
empty matter (`linkFunctions`), and show that vectors expanded in a covariant basis are covariant.

## Main definitions

* `LGT.YangMills.liftTorusVector`: a function of the links as a state of the lattice, times a phase.

## Main results

* `LGT.YangMills.eventually_torusDisplacement`: translations of large tori and of `ℤ^D` agree
  locally.
* `LGT.YangMills.IsLinkBasis.exists_torusTranslations`: the unitary translations.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open ProductVacuum RepFunctions

variable {D L : ℕ} {κ Q : Type*} {V E : Type*}

/-- A permutation of the links acts in the same way on the states with and without the label of the
empty matter. -/
theorem linkFunctions_latticeRelabel (o : κ) (σ : Equiv.Perm E)
    (w : ℓ²((V → Unit) × (E → κ), ℂ)) :
    linkFunctions o V E (latticeRelabel V σ w) = relabelL2 σ (linkFunctions o V E w) := by
  rw [linkFunctions, latticeRelabel, relabelL2, LinearIsometry.coe_toContinuousLinearMap,
    embedL2_trans, embedL2_trans]
  congr 2
  refine Function.Embedding.ext fun x ↦ ?_
  simp only [Function.Embedding.trans_apply, placeLinks_refl]
  rfl

/-- If two states correspond to the functions `z φ` and `z φ'` of the links, and a permutation of
the links maps `φ` to `u φ'`, then it maps the first state to `u` times the second. -/
theorem latticeRelabel_of_linkFunctions {o : κ} {σ : Equiv.Perm E}
    {w w' : ℓ²((V → Unit) × (E → κ), ℂ)} {φ φ' : ConfigL2 E κ} {u z : ℂ}
    (hw : linkFunctions o V E w = z • φ) (hw' : linkFunctions o V E w' = z • φ')
    (hφ : relabelL2 σ φ = u • φ') : latticeRelabel V σ w = u • w' := by
  apply (linkFunctions o V E).injective
  rw [linkFunctions_latticeRelabel, hw, map_smul, hφ, map_smul, hw', smul_comm]

/-- The state of the torus with empty matter that corresponds to the function `w` of the labels of
the links, multiplied by the number `z`. -/
def liftTorusVector (o : κ) (z : ℂ) (w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :=
  z • (linkEquiv o (Fin D → ZMod L) _).symm w

theorem linkFunctions_liftTorusVector (o : κ) (z : ℂ)
    (w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    linkFunctions o (Fin D → ZMod L) _ (liftTorusVector o z w) = z • w := by
  rw [liftTorusVector, map_smul, linkFunctions_symm]

/-- Let the translations permute the vectors `Φ (x, q)` up to phases `λ_v`, and let
`w (x, q') = ∑_{y,q} f(y)_{q q'} Φ (y + x, q)`. Then they permute the vectors `w (x, q)` with the
same phases. -/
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

/-- The point of the torus that represents `x + z ∈ ℤ^D` is the translate of the point representing
`x`. -/
theorem torusPoint_add (L : ℕ) (x z : Fin D → ℤ) :
    torusPoint L (x + z) = torusPoint L x + torusDisplacement L z := by
  ext j
  simp [torusPoint, torusDisplacement]
  ring

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)]

/-- For periods tending to infinity, every link `t` of `ℤ^D` is eventually in the box of the torus,
and the translation by `z` on the torus and on `ℤ^D` agree on it. -/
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

/-- **The translations of the vacuum representation as limits from tori.** For periods `P_i → ∞` let
the vectors `Ω_i` be multiplied by phases under the translations and satisfy `‖X Ω_i‖ → ‖X Ω‖` for
all local `X`. Then there are unitary operators `U_z`, `z ∈ ℤ^D`, with `U_z (X Ω) = (τ_z X) Ω`, and
with `U_z (g (x, q)) = g (x + z, q)` for the local limits `g` of every family of vectors that the
translations of the tori permute with the phases of `Ω_i`. -/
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
