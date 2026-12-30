/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballSpectrum
import LGTLean.Models.YangMills.TorusVectors
import LGTLean.Reduction.OneParticleBand

/-!
# The infinite Bloch matrix in the basis of projected plaquettes

The unitaries here implement translations of actual local observables. The matrix in
the coordinates of the projected plaquettes is the same holomorphic matrix `M` that
describes the limit of the energies of the tori. In the orthonormal coordinates the
matrix is Hermitian and similar to `M` almost everywhere.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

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

variable (hb dir ori) in
/-- The vector created by an oriented plaquette on the infinite lattice. -/
def IsLinkBasis.plaquetteVector
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
    (k : (Fin D → ℤ) × Q) : (hb.infiniteVolumeFunctional hs).GNS :=
  hb.localVacuumVector hs (hb.localPlaquette k.1 (dir k.2) (ori k.2))

variable (hb dir ori) in
/-- The whole isolated band in the gauge-invariant sector, its projected
plaquettes, and the Hamiltonian in two momentum representations. -/
abbrev IsLinkBasis.GlueballRepresentation
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
    (θ K g : ℝ) (M : (Fin D → ℂ) → Matrix Q Q ℂ) :=
  OneParticleBand (hb.vacuumFlow hs) (hb.gaugeInvariantSector hs) (hb.plaquetteVector dir ori hs)
    (4 * a * c) (K * θ) (bandGap a c g) (1 / 8) ((Fintype.card n : ℝ) ^ 2 + 1 + K * (θ / a))
    (fun t ↦ M fun j ↦ physicalMomentum t j)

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

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The equation determining the matrix on the local basis, now at all real momenta. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.gram_equation
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hc : ∀ i, hb.IsCreatedFrame dir ori β a θ K (Ψ i) (E i) (Φ i) (ζ i) (g' i) (y i))
    {S Y : Q → Q → (Fin D → ℤ) → ℂ}
    (hS : IsKernelLimit l P (fun i ↦ torusCorrelation (g' i) (g' i)) S)
    (hY : IsKernelLimit l P (fun i ↦ torusCorrelation (g' i) (y i)) Y)
    (hu : ∀ i k, IsUnit (torusSeries (P i) (torusCorrelation (g' i) (g' i)) k).det)
    (u : UnitAddTorus (Fin D)) :
    BlochSpace.series S u * (M (fun j ↦ physicalMomentum u j) - ((4 * a * c : ℝ) : ℂ) • 1) =
      BlochSpace.series Y u := by
  refine series_mul_eq_of_torus hP hS hY (hM.continuous.sub continuous_const) hu ?_ u
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := hM.frame ε hε
  filter_upwards [hP.eventually_ge_atTop L₀] with i hi k hk
  obtain ⟨χ, hχ⟩ := hk
  obtain ⟨A, -, hA, ha⟩ := hL₀ (h5 i) hi (h i) (hc i) _ (ofReal_mem_momentumStrip k) χ hχ
  exact ⟨_, torusSum_mul_eq hχ hA, ha⟩

omit [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **Identify the physical representation from locally converging band vectors.**
The finite phase of the vacuum is removed from both the shifts and the comparison
of scalar products. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_of_localBasis
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hc : ∀ i, hb.IsCreatedFrame dir ori β a θ K (Ψ i) (E i) (Φ i) (ζ i) (g' i) (y i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hgap : K * θ < bandGap a c g)
    (hN : Fintype.card Q * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    (hz : ∀ i, ‖z i‖ = 1) (hΩz : ∀ i, linkFunctions o (Fin D → ZMod (P i)) _ (Ω i) = z i • Ψ i 0)
    (hu : ∀ X, Tendsto (fun i ↦ ‖torusVector o P Ω i X‖) l (𝓝 ‖hb.localVacuumVector hs X‖))
    {B : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS}
    {p w : (Fin D → ℤ) × Q → (hb.infiniteVolumeFunctional hs).GNS}
    (hf : IsLocalBandBasis ((hb.vacuumFlow hs).rotate (4 * a * c)).generator
      (hb.gaugeInvariantSector hs) B (hb.plaquetteVector dir ori hs) p w (K * θ) (bandGap a c g)
      (1 / 8) ((Fintype.card n : ℝ) ^ 2 + 1 + K * (θ / a)))
    (hp : ∀ k, TendstoLocally l (torusVector o P Ω) (hb.localVacuumVector hs)
      (fun i ↦ liftTorusVector o (z i) (g' i (plaquettePosition (P i) k))) (p k))
    (hw : ∀ k, TendstoLocally l (torusVector o P Ω) (hb.localVacuumVector hs)
      (fun i ↦ liftTorusVector o (z i) (y i (plaquettePosition (P i) k))) (w k)) :
    ∃ B : hb.GlueballRepresentation dir ori hs θ K g M,
      ∀ z X, B.translation z (hb.localVacuumVector hs X) =
        hb.localVacuumVector hs (localShift z X) := by
  classical
  have ha := hs.electric_pos
  have hη : 0 ≤ K * (θ / a) := by positivity
  -- The same translations act on the local vectors, the projections and their energies.
  obtain ⟨V, hV, hv⟩ := hb.exists_torusTranslations (Q := Q) hs hP hu
    (fun i ↦ (h i).norm_phase) (fun i v ↦
      latticeRelabel_of_linkFunctions (hΩz i) (hΩz i) ((h i).shift_vacuum v))
  choose f hcoeff using fun i ↦ (h i).exists_expansion (hc i).mem_span (hc i).inner_sub_eq_zero
  have hgp := hv (fun i j ↦ liftTorusVector o (z i) (g' i j)) p (fun i ↦
    latticeRelabel_of_expansion o (z i) (h i).shift_basis (hcoeff i)) hp
  choose f' hy using fun i ↦ (h i).exists_expansion_energy (hc i)
  have hgw := hv (fun i j ↦ liftTorusVector o (z i) (y i j)) w (fun i ↦
    latticeRelabel_of_expansion o (z i) (h i).shift_basis (hy i)) hw
  -- The finite Fourier equations pass to the matrix elements of these very vectors.
  have hd (i) := by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    have hn := IsLinkBasis.norm_projection_le (hb := hb) ((h i).orthonormal.norm_eq_one 0)
      (hc i).mem_span (hc i).inner_sub_eq_zero
    exact torusSum_pair_bounds (P := P i) (g := g' i) (y := y i) (p := torusPoint (P i))
      torusPoint_minRep hη (mul_nonneg hK hθ) (hc i).half_le_norm hn hN
      (hc i).norm_inner_sub_le (hc i).norm_inner_energy_le
  have hc₀ : 0 ≤ (Fintype.card n : ℝ) ^ 2 + K * (θ / a) + K * θ := by positivity
  have hS := isKernelLimit_of_torus hz hu hp hp hc₀ (fun i ↦ (hd i).1)
  have hY := isKernelLimit_of_torus hz hu hp hw hc₀ (fun i ↦ (hd i).2.1)
  have he := hM.gram_equation hP h5 h hc hS hY fun i k ↦
    isUnit_det_of_le_norm_mulVec (by norm_num : (0 : ℝ) < 1 / 8)
      ((hd i).2.2.1 _ (ofReal_mem_momentumStrip k).le)
  obtain ⟨R, -, -, -, hR⟩ := hf.exists_oneParticleBand (F := fun t ↦ M fun j ↦ physicalMomentum t j)
    (mul_nonneg hK hθ) hgap V hgp hgw (hS.summable hP) (hY.summable hP) he
  exact ⟨R, hR.symm ▸ hV⟩

end LGT.YangMills

end
