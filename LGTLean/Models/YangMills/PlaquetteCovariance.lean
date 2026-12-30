/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballCompleteness
import LGTLean.Models.YangMills.TorusProbeSymmetry
import LGTLean.Reduction.LimitDynamics
import LGTLean.Net.TimeCorrelation

/-!
# Real-time plaquette correlations in the vacuum

Local convergence of the two evolved plaquette vectors passes the spatial
symmetries of their scalar product from the tori to infinite volume.
The statement includes all energy components of both vectors.
-/

open Filter Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {D : ℕ}

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {μ : Measure G} {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {β : ℂ} {a θ K g : ℝ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)}
  {C : ι → ℝ} {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)]
  {m : I → ℕ} {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {E : ∀ i, Fin (m i + 1) → ℝ}
  {Φ : ∀ i, OrientedIndex (P i) D → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {t : ∀ i, Matrix (OrientedIndex (P i) D) (OrientedIndex (P i) D) ℂ}
  {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
  (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
  (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
  (h : ∀ i, hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g (Ψ i) (E i)
    (Φ i) (t i) (lam i))
  (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
  (hg : 0 < g) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
  (hsm' : 4 * (K * θ) ≤ bandGap a c g) (hβ : star β = β)

include hR hT hP h5 h hg hK hθ hsm hsm' hβ

/-- **Space group covariance of the two-time plaquette correlation.**
The translations and permutations of axes act simultaneously on both sites. -/
theorem IsLinkBasis.plaquette_covariance (σ : Equiv.Perm (Fin D)) (v : Fin D → ℤ)
    (p q : (Fin D → ℤ) × Directions D × Bool) (s r : ℝ) :
    let π : ((Fin D → ℤ) × Directions D × Bool) → (Fin D → ℤ) × Directions D × Bool :=
      fun j ↦ (j.1 ∘ σ.symm + v, axisOrientedPair σ j.2)
    let W := hb.vacuumFlow hs
    let f := hb.plaquetteVector Prod.fst Prod.snd hs
    W.timeCorrelation s r (f p) (f q) = W.timeCorrelation s r (f (π p)) (f (π q)) := by
  intro π W f
  classical
  have : ∀ i, Fact (1 < P i) := fun i ↦ ⟨by have := h5 i; omega⟩
  have ha := hs.electric_pos
  have hγ : 0 < bandGap a c g := mul_pos ha (lt_min (mul_pos four_pos hs.gap_pos) (half_pos hg))
  have hKθ : K * θ < 4 * a * c := by
    have h₁ : bandGap a c g ≤ a * (4 * c) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith
  choose Ω z U hΩ _ hΩz hU using fun i ↦
    (h i).exists_groundVector (h5 i) hT hs hg hsm hKθ
  have H := hb.isBandApproximation hR hT hP h5 h hs hg hK hθ hsm hsm' hΩ hΩz hU
  let V := fun i ↦ ((U i).rotate (E i 0)).rotate (4 * a * c)
  let F := fun i j ↦ hb.torusExcitation Prod.fst Prod.snd (Ω i) (plaquettePosition (P i) j)
  have he (j : (Fin D → ℤ) × Directions D × Bool) (t : ℝ) :
      TendstoLocally l (torusVector (D := D) o P Ω) (hb.localVacuumVector hs)
        (fun i ↦ V i t (F i j))
        (W.rotate (4 * a * c) t (f j)) := by
    have ht : TendstoLocally l (torusVector (D := D) o P Ω) (hb.localVacuumVector hs)
        (fun i ↦ F i j) (f j) :=
      (TendstoLocally.of_local (hb.localPlaquette j.1 j.2.1 j.2.2)).congr'
        (eventually_torusVector_localPlaquette hP Ω j.1 j.2.1 j.2.2)
    exact ht.unitaryFlow_of_core H.norms H.core tendsto_const_nhds
  have hi := (he p s).tendsto_inner H.norms (he q r)
  have hj := (he (π p) s).tendsto_inner H.norms (he (π q) r)
  have hh := tendsto_nhds_unique (hi.congr (f₂ := fun i ↦
      ⟪V i s (F i (π p)), V i r (F i (π q))⟫_ℂ) (fun i ↦ by
    have heq (j) : plaquettePosition (P i) (π j) =
        (axisSites (P i) σ (torusPoint (P i) j.1) + torusDisplacement (P i) v,
          axisOrientedPair σ j.2) := by
      exact Prod.ext (torusPoint_add (P i) (j.1 ∘ σ.symm) v) rfl
    simp only [F, heq]
    exact (h i).torus_probe_covariance (hΩz i) (hU i) hβ σ (torusDisplacement (P i) v)
      (plaquettePosition (P i) p) (plaquettePosition (P i) q) s r)) hj
  exact UnitaryFlow.timeCorrelation_eq_of_rotate (W := W) (c := 4 * a * c) hh

/-- **Universality of the local orbit Gram matrix.** Every single oriented
plaquette, at any site, has the same two-time correlation in the vacuum. -/
theorem IsLinkBasis.plaquette_orbit_inner (p q : (Fin D → ℤ) × Directions D × Bool) (s r : ℝ) :
    let W := hb.vacuumFlow hs
    let f := hb.plaquetteVector Prod.fst Prod.snd hs
    W.timeCorrelation s r (f p) (f p) = W.timeCorrelation s r (f q) (f q) := by
  obtain ⟨σ, hσ⟩ := exists_axisOrientedPair_eq p.2 q.2
  have he := IsLinkBasis.plaquette_covariance (hb := hb) hR hT hP h5 h hs hg hK hθ hsm hsm' hβ σ
    (q.1 - p.1 ∘ σ.symm) p p s r
  simpa only [add_sub_cancel, hσ, Prod.mk.eta] using he

end LGT.YangMills
