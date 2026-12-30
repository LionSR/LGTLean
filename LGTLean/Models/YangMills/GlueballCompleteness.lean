/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballCoordinates
import LGTLean.Models.YangMills.GlueballIsolated

/-!
# Completeness of the one-glueball band on the infinite lattice

The projected plaquettes form a Riesz basis of the *entire* isolated spectral band.
After orthonormalization the band is unitarily equivalent to vector-valued `L²` of
momentum with exactly one component per label in `Q`. This determines the joint
multiplicity of the translations and identifies the Hamiltonian up to a measurable
change of basis with the holomorphic matrix of the large tori.

The proof uses the same uniform strong-coupling estimates as the construction of
that matrix. The finite probes are centered before taking the limit. This operation
preserves their projections on the excited band and permits use of clustering even
against a state that is only approximately local.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)}
  {C : ι → ℝ} {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K K' g : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}

section Family

variable {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)]
  {m : I → ℕ} {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {E : ∀ i, Fin (m i + 1) → ℝ}
  {Φ : ∀ i, (Fin D → ZMod (P i)) × Q → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
  {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ} {ζ z : I → ℂ}
  {g' y : ∀ i, (Fin D → ZMod (P i)) × Q →
    ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {Ω : ∀ i, ℓ²(((Fin D → ZMod (P i)) → Unit) ×
    ((Fin D → ZMod (P i)) × Fin D → Σ J, d J × d J), ℂ)}

omit [DecidableEq Q] [l.NeBot] in
/-- The uniform spectral separation and the common core hold in the same
comparison with the vacuum representation. -/
theorem IsLinkBasis.isBandApproximation (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
    (hg : 0 < g) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
    (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    {U : ∀ i, UnitaryFlow ℓ²(((Fin D → ZMod (P i)) → Unit) ×
      ((Fin D → ZMod (P i)) × Fin D → Σ J, d J × d J), ℂ)}
    (hΩ : ∀ i, IsGroundVector (pureBasis b (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D))
      (pureHamiltonian T (hypercubicTorus (P i) D) (fun _ ↦ a) (hypercubicSquares (P i) D)
        fun _ ↦ β) (E i 0) (Ω i))
    (hΩz : ∀ i, linkFunctions o (Fin D → ZMod (P i)) _ (Ω i) = z i • Ψ i 0)
    (hU : ∀ i, IsGeneratedBy (pureBasis b (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D))
      (U i) (pureHamiltonian T (hypercubicTorus (P i) D) (fun _ ↦ a)
        (hypercubicSquares (P i) D) fun _ ↦ β)) :
    IsBandApproximation l (torusVector o P Ω) (hb.localVacuumVector hs)
      (fun i ↦ (((U i).rotate (E i 0)).rotate (4 * a * c)).generator)
      ((hb.vacuumFlow hs).rotate (4 * a * c)).generator
      (fun i ↦ (invariantLinks b (hypercubicTorus (P i) D)).comap
        (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap)
      (hb.gaugeInvariantSector hs)
      (fun i j ↦ (linkEquiv o (Fin D → ZMod (P i)) _).symm (Ψ i j))
      (fun i j ↦ E i j - E i 0 - 4 * a * c) (K * θ) (bandGap a c g) := by
  classical
  have hbox := fun i ↦ agreesOnBox_hypercubicTorus (torusCorner (P i) D) (P i)
  have hcard : ∀ i e, (Finset.univ.filter fun p ↦
      e ∈ (hypercubicSquares (P i) D p).2.links).card ≤ 2 * (D - 1) := fun i ↦ by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    exact card_filter_mem_links_hypercubicSquares_le
  have hinv : ∀ i, linkFunctions o (Fin D → ZMod (P i)) _ (Ω i) ∈
      invariantLinks b (hypercubicTorus (P i) D) := fun i ↦ by
    rw [hΩz]
    exact Submodule.smul_mem _ _ ((h i).mem_invariantLinks 0)
  have hM := (hb.preserves_gaugeInvariantSector hT hs).rotate (4 * a * c)
  have hlim := hb.tendsto_norm_localVector hs hbox (fun i ↦ length_hypercubicSquares_le) hcard hΩ
    (eventually_inBox_torusCorner hP)
  refine ⟨fun i ↦ (((U i).rotate (E i 0)).rotate (4 * a * c)).isSelfAdjoint_generator,
    ((hb.vacuumFlow hs).rotate (4 * a * c)).isSelfAdjoint_generator, hlim, ?_, ?_,
    Submodule.isClosed_topologicalClosure _, fun r hr x hx ↦ hM.resolventI_mem _ hr hx, ?_,
    fun i ↦ (h i).isIsolatedBand hs.electric_pos hs.gap_pos hg hsm (hU i), mul_nonneg hK hθ,
    mul_pos hs.electric_pos (lt_min (mul_pos four_pos hs.gap_pos) (half_pos hg)), hsm'⟩
  · exact fun r hr Y ε hε ↦ hb.exists_common_core hs hbox (fun i ↦ length_hypercubicSquares_le)
      hcard hΩ (eventually_inBox_torusCorner hP) hU _ hr Y hε
  · exact fun r hr i w hw ↦ hb.resolventI_mem_invariant hR (hypercubicSquares (P i) D)
      (fun _ ↦ β) (hU i) _ _ _ hr hw
  · exact fun x hx ε hε ↦ hb.exists_near_invariant hs (eventually_inBox_torusCorner hP)
      (fun i ↦ (hΩ i).norm_eq_one) hinv hx hε

/-- **The projected Wilson loops exhaust the isolated glueball band.** The statement
uses any family of tori with periods tending to infinity and the analytic matrix `M`
of the limiting plane waves. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_glueballRepresentation
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
    (hg : 0 < g) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
    (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card Q * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8) :
    ∃ B : hb.GlueballRepresentation dir ori hs θ K g M,
      ∀ z X, B.translation z (hb.localVacuumVector hs X) =
        hb.localVacuumVector hs (localShift z X) := by
  classical
  have : ∀ i, Fact (1 < P i) := fun i ↦ ⟨by have := h5 i; omega⟩
  have ha := hs.electric_pos
  have hγ : 0 < bandGap a c g := mul_pos ha (lt_min (mul_pos four_pos hs.gap_pos) (half_pos hg))
  have hgap : K * θ < bandGap a c g := by linarith
  have hKθ : K * θ < 4 * a * c := by
    have h₁ : bandGap a c g ≤ a * (4 * c) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith
  choose Ω z U hΩ hz hΩz hU using fun i ↦
    (h i).exists_groundVector (h5 i) hT hs hg hsm hKθ
  choose ζ g' y hc using fun i ↦ (h i).exists_isCreatedFrame
  have H := hb.isBandApproximation hR hT hP h5 h hs hg hK hθ hsm hsm' hΩ hΩz hU
  let raw := fun i ↦ hb.torusExcitation dir ori (Ω i)
  let f := fun i j ↦ centeredVector (Ω i) (raw i j)
  let p := fun i j ↦ liftTorusVector o (z i) (g' i j)
  let w := fun i j ↦ liftTorusVector o (z i) (y i j)
  have hη : 0 ≤ K * (θ / a) := by positivity
  have hbnd (i) (r : (Fin D → ZMod (P i)) × Q → ℂ) :
      1 / 8 * ∑ j, ‖r j‖ ^ 2 ≤ ‖∑ j, r j • p i j‖ ^ 2 ∧
      ‖∑ j, r j • p i j‖ ^ 2 ≤ ((Fintype.card n : ℝ) ^ 2 + 1 + K * (θ / a)) *
        ∑ j, ‖r j‖ ^ 2 := by
    have hn := IsLinkBasis.norm_projection_le (hb := hb) ((h i).orthonormal.norm_eq_one 0)
      (hc i).mem_span (hc i).inner_sub_eq_zero
    unfold p
    rw [norm_sum_liftTorusVector o (hz i)]
    exact norm_sum_projections_sq_mem hη (hc i).half_le_norm hn hN (hc i).norm_inner_sub_le r
  have hmem (k : (Fin D → ℤ) × Q) : hb.plaquetteVector dir ori hs k ∈
      hb.gaugeInvariantSector hs := hb.plaquette_mem_gaugeInvariantSector hs k.1
    (dir k.2).property _ (hb.localPlaquette_val k.1 (dir k.2) (ori k.2))
  have ht (k : (Fin D → ℤ) × Q) : TendstoLocally l (torusVector o P Ω) (hb.localVacuumVector hs)
      (fun i ↦ raw i (plaquettePosition (P i) k)) (hb.plaquetteVector dir ori hs k) :=
    (TendstoLocally.of_local (hb.localPlaquette k.1 (dir k.2) (ori k.2))).congr'
      (eventually_torusVector_localPlaquette hP Ω k.1 (dir k.2) (ori k.2))
  obtain ⟨p₀, w₀, hf, hp, hw⟩ := H.exists_localBandBasis
    (label := fun _ ↦ plaquetteLabel) (pos := fun i ↦ plaquettePosition (P i))
    (raw := raw) (f := f) (p := p) (z := w) hP (fun _ ↦ plaquettePosition_label)
    (eventually_plaquetteLabel_position hP) hmem ht
    (fun i j ↦ (h i).exists_split (hU i) (torusLinkEmb (torusCorner (P i) D) (P i))
      (hΩz i) j ((hc i).mem_span j) ((hc i).energy_mem_span j)
      ((hc i).inner_sub_eq_zero j) ((hc i).energy j))
    (fun i ↦ exists_torusVector_basis o (h i).basis_orthonormal (h i).span_eq)
    (by norm_num) (by positivity) hbnd
    (fun i j ↦ sub_centeredVector_mem (h i).orthonormal (hΩz i) (raw i j))
    (hb.exists_torusExcitation_bound dir ori hs hΩ)
    (hb.exists_torusExcitation_majorant dir ori hs hΩ hP)
  exact hM.exists_of_localBasis hP h5 h hc hs hK hθ hgap hN hz hΩz H.norms hf hp hw

end Family

/-- **The complete one-glueball band.** Uniform finite bands for small coupling
give a unitary momentum representation on the whole infinite-volume band, with
one component per label, the same holomorphic matrix up to similarity and the
physical action of translations. -/
theorem exists_complete_glueball_band (hR : IsIrrepBasis R b) (hT : IsColourBasis T) (hc : 0 < c)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hK : 0 < K) (hg : 0 < g)
    (H : ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
      ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
        (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
        hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ x₁ > 0, x₁ ≤ x₀ ∧ ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a → ‖β‖ ≤ θ →
      ∃ M : (Fin D → ℂ) → Matrix Q Q ℂ,
        hb.IsInfiniteBlochMatrix dir ori β a θ K g (blochConstant K D) M ∧
        ∃ hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2),
        ∃ B : hb.GlueballRepresentation dir ori hs θ K g M,
          ∀ z X, B.translation z (hb.localVacuumVector hs X) =
            hb.localVacuumVector hs (localShift z X) := by
  have hbl : 0 < blochConstant K D := by
    have h₁ : 0 < distanceSum D (1 / 8) :=
      (summable_distanceSum D (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
    rw [blochConstant]
    positivity
  obtain ⟨x₁, hx₁, Hx⟩ :=
    exists_coupling_bound (Fintype.card n) D (Fintype.card Q) hc hK hbl hg le_rfl
  refine ⟨min x₀ x₁, lt_min hx₀ hx₁, min_le_left _ _, fun {β a θ} ha hθ hθx hβ ↦ ?_⟩
  obtain ⟨hs, m₁, m₂, -, m₃⟩ := Hx ha hθ
    (hθx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)) hβ
  have hband := H ha hθ (hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) hβ
  obtain ⟨M, hM⟩ := hb.exists_isInfiniteBlochMatrix (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
    hθ.le m₁ m₂ m₃ hband
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP : Tendsto (fun i : ℕ ↦ i + 5) atTop atTop := tendsto_add_atTop_nat 5
  exact ⟨M, hM, hs, hM.exists_glueballRepresentation hR hT hP (fun _ ↦ by omega) h hs
    hg hK.le hθ.le m₁ m₂ m₃⟩

end LGT.YangMills

end
