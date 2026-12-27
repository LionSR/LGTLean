/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteDispersion
import LGTLean.Examples.GlueballSpectrum
import LGTLean.Models.YangMills.TorusGaugeInvariance
import LGTLean.Net.IsolatedLevels

/-!
# The glueballs are isolated in the spectrum of the infinite lattice

For `SU(2)` in `D` dimensions at strong coupling the spectrum of the Hamiltonian of the infinite
lattice in the gauge-invariant sector consists of `0`, the energy of the vacuum, of the eigenvalues
of the matrices `M(k)` of one glueball at the real momenta `k`, and of energies that are higher by a
gap (`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.eq_or_le_of_mem_spectrumSet`).
`LGT.YangMills.exists_glueball_matrix_infinite` collects the results on the glueballs in infinite
volume, and `LGT.YangMills.exists_glueball_dispersion_infinite` those for `D = 2`, where the matrix
`M(k)` is one function `F(k)`, the dispersion relation.

*Proof.* Let `e` be a real number that is not `0`, not an eigenvalue of a matrix `M(k)`, and below
the bound of the other levels. The determinant of `M(k) - e` is periodic and continuous in `k`, so
it has a lower bound, and the energies of the band on large tori are eigenvalues of matrices close
to `M(k)`. So on all large tori `e` has a distance of at least `δ > 0` from the levels
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_le_abs_energy_sub`), and
`δ ‖w‖ ≤ ‖(H - E_0 - e) w‖` for the gauge-invariant states `w` of the torus
(`LGT.YangMills.IsLinkBasis.IsGlueballBand.mul_norm_le`). The vectors of the gauge-invariant sector
of the infinite lattice are approximated by local operators whose vectors on the tori are nearly
gauge invariant (`LGT.YangMills.IsLinkBasis.exists_near_invariant`), and the bound passes to
infinite volume (`LGT.le_norm_of_finite_volumes`,
`LGT.YangMills.notMem_spectrumSet_gaugeInvariantFlow`).

It is not proved here that in infinite volume there are exactly `D (D - 1) / 2` states for each
momentum, that is, that `H` on the spectral subspace of the band is the multiplication by a matrix
on the vector-valued functions of `k`.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {D : ℕ} {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {U : UnitaryFlow ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)}

/-- **Between the levels of a torus**: if the number `e` has a distance of at least `δ` from the
excitation energies `E_k - E_0` of the vacuum and of the band, and is less than the bound of the
other levels by at least `δ`, then `δ ‖w‖ ≤ ‖(H - E_0 - e) w‖` for the gauge-invariant states
`w`. -/
theorem IsLinkBasis.IsGlueballBand.mul_norm_le
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hUH : IsGeneratedBy (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) U
      (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D) fun _ ↦ β))
    {e δ : ℝ} (hδ : 0 ≤ δ) (hE : ∀ j, δ ≤ |E j - E 0 - e|)
    (htop : e + δ ≤ (1 - K * (θ / a)) * (a * (3 + g)))
    {w y : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)}
    (hwy : (w, y) ∈ ((U.rotate (E 0)).rotate e).generator.graph)
    (hw : linkFunctions o _ _ w ∈ invariantLinks b (hypercubicTorus L D)) : δ * ‖w‖ ≤ ‖y‖ := by
  refine mul_norm_le_of_levels ((U.rotate (E 0)).rotate e).isSelfAdjoint_generator
    (F := (invariantLinks b (hypercubicTorus L D)).comap
      (linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).toLinearMap)
    (Ψ := fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j)) (lam := fun j ↦ E j - E 0 - e)
    (h.orthonormal.comp_linearIsometryEquiv _) (fun j ↦ ?_) (fun j ↦ ?_) hδ hE
    (fun x y hxy hx hj ↦ ?_) hwy hw
  · refine (hb.mem_rotate_graph_iff (hypercubicSquares L D) (fun _ ↦ β) hUH _ _).2 fun k ↦ ?_
    rw [map_smul, linkFunctions_symm, h.eigen j k]
    change ((E j - E 0 - e : ℝ) : ℂ) * Ψ j k = _
    push_cast
    ring
  · change linkFunctions o _ _ ((linkEquiv o _ _).symm (Ψ j)) ∈
      invariantLinks b (hypercubicTorus L D)
    rw [linkFunctions_symm]
    exact h.mem_invariantLinks j
  · have h1 := (hb.mem_rotate_graph_iff (hypercubicSquares L D) (fun _ ↦ β) hUH _ _).1 hxy
    set x' := linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) x with hx'
    set y' := linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) y with hy'
    have h2 := h.gap x' hx (y' + ((E 0 + e : ℝ) : ℂ) • x') (fun k ↦ by
      change y' k + ((E 0 + e : ℝ) : ℂ) * x' k = _
      rw [h1, sub_add_cancel]) fun j ↦ by
        rw [← hj j, hx', ← linkEquiv_apply, ← (linkEquiv o _ _).inner_map_map,
          LinearIsometryEquiv.apply_symm_apply]
    have h3 : ⟪x', y'⟫_ℂ = ⟪x, y⟫_ℂ := (linkFunctions o _ _).inner_map_map x y
    have h4 : ‖x'‖ = ‖x‖ := (linkFunctions o _ _).norm_map x
    have h5 : (⟪x', ((E 0 + e : ℝ) : ℂ) • x'⟫_ℂ).re = (E 0 + e) * ‖x‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul, h4]
      norm_cast
    rw [inner_add_right, Complex.add_re, h5, h3, h4] at h2
    have h7 := mul_le_mul_of_nonneg_right htop (sq_nonneg ‖x‖)
    linarith

end Band

section Limit

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {D : ℕ} {β : ℂ} {a θ K g ρ : ℝ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    (fun k ↦ C k.1) o c}

/-- **Between the levels of the infinite lattice**: a number `e` that has a distance of at least
`δ > 0` from the excitation energies of the vacuum and of the bands of all large tori, and that is
less than the bound of the other levels by at least `δ`, is not in the spectrum of the Hamiltonian
of the infinite lattice in the gauge-invariant sector. -/
theorem notMem_spectrumSet_gaugeInvariantFlow (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, PlaquetteIndex (P i) D →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix (PlaquetteIndex (P i) D) (PlaquetteIndex (P i) D) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsGlueballBand (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hKθ : K * θ < 3 * a) {e δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ᶠ i in l, ∀ j, δ ≤ |E i j - E i 0 - e|)
    (htop : e + δ ≤ (1 - K * (θ / a)) * (a * (3 + g))) :
    (e : ℂ) ∉ spectrumSet (hb.gaugeInvariantFlow hT hs).generator := by
  classical
  choose Ω z U hΩ hz hΩz hU using fun i ↦
    (h i).exists_groundVector (h5 i) hT hs hg hsm hKθ
  have hbox := fun i ↦ agreesOnBox_hypercubicTorus (torusCorner (P i) D) (P i)
  have hcard : ∀ i e, (Finset.univ.filter fun p ↦
      e ∈ (hypercubicSquares (P i) D p).2.links).card ≤ 2 * (D - 1) := fun i ↦ by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    exact card_filter_mem_links_hypercubicSquares_le
  have hM := hb.preserves_gaugeInvariantSector hT hs
  have hinv : ∀ i, linkFunctions o (Fin D → ZMod (P i)) _ (Ω i) ∈
      invariantLinks b (hypercubicTorus (P i) D) := fun i ↦ by
    rw [hΩz]
    exact Submodule.smul_mem _ _ ((h i).mem_invariantLinks 0)
  have key : ∀ x y, (x, y) ∈ (hb.vacuumFlow hs).generator.graph →
      x ∈ hb.gaugeInvariantSector hs → δ * ‖x‖ ≤ ‖y - (e : ℂ) • x‖ := fun x y hxy hx ↦ by
    have hy := hM.snd_mem_of_mem_graph (Submodule.isClosed_topologicalClosure _) hxy hx
    refine le_norm_of_finite_volumes
      (fun i ↦ (((U i).rotate (E i 0)).rotate e).isSelfAdjoint_generator)
      ((hb.vacuumFlow hs).rotate e).isSelfAdjoint_generator
      (hb.tendsto_norm_localVector hs hbox (fun i ↦ length_hypercubicSquares_le) hcard hΩ
        (eventually_inBox_torusCorner hP))
      (fun Y ε hε ↦ hb.exists_common_core hs hbox (fun i ↦ length_hypercubicSquares_le) hcard hΩ
        (eventually_inBox_torusCorner hP) hU e one_ne_zero Y hε)
      (F := fun i ↦ (invariantLinks b (hypercubicTorus (P i) D)).comap
        (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap)
      (fun i w hw ↦ hb.resolventI_mem_invariant hR (hypercubicSquares (P i) D)
        (fun _ ↦ β) (hU i) _ _ _ one_ne_zero hw) hδ.le
      (hE.mono fun i hi w y hwy hw ↦ (h i).mul_norm_le (hU i) hδ.le hi htop hwy hw)
      (M := hb.gaugeInvariantSector hs)
      (fun x hx ε hε ↦ hb.exists_near_invariant hs (eventually_inBox_torusCorner hP)
        (fun i ↦ (hΩ i).norm_eq_one) hinv hx hε)
      (UnitaryFlow.mem_generator_graph_rotate e hxy) hx
      (Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hx))
  have key' : ∀ x y, (x, y) ∈ (hb.gaugeInvariantFlow hT hs).generator.graph →
      δ * ‖x‖ ≤ ‖y - (e : ℂ) • x‖ := fun x y hxy ↦
    key x y ((UnitaryFlow.mem_generator_graph_restrict hM).1 hxy) x.property
  refine notMem_spectrumSet_of_le (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hδ key' ?_
  rwa [Complex.conj_ofReal]

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The energies of the bands of all large tori have a distance from every number that is not an
eigenvalue** of a matrix `M(k)` at a real momentum. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_le_abs_energy_sub {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ}
    (hM : hb.IsInfiniteBlochMatrix β a θ K g K' M) {e : ℝ}
    (he : ∀ k : Fin D → ℝ, (e : ℂ) ∉ spectrum ℂ (M fun μ ↦ k μ)) :
    ∃ δ > 0, ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ},
      5 ≤ L → L₀ ≤ L → hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam →
        ∀ j : Fin m, δ ≤ |E j.succ - E 0 - e| := by
  classical
  let G : (Fin D → ℝ) → ℂ := fun k ↦ (M (fun μ ↦ (k μ : ℂ)) - (e : ℂ) • 1).det
  have hG : Continuous G := (hM.continuous.sub continuous_const).matrix_det
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_sub_of_periodic hG (fun k n ↦ by
    have h : M (fun μ ↦ ((k μ + 2 * Real.pi * n μ : ℝ) : ℂ)) = M fun μ ↦ (k μ : ℂ) := by
      rw [← hM.periodic (fun μ ↦ (k μ : ℂ)) n]
      congr 1
      funext μ
      push_cast
      ring
    simp only [G, h]) (z := 0) fun k h ↦ he k (mem_spectrum_iff_det.2 h)
  have hone : ∀ (x : ℝ) (q q' : Directions D),
      ‖((x : ℂ) • (1 : Matrix (Directions D) (Directions D) ℂ)) q q'‖ ≤ |x| := fun x q q' ↦ by
    rw [Matrix.smul_apply, Matrix.one_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs <;> simp
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_norm_det_sub_lt (Directions D) (K' * θ + |3 * a| + |e|) hδ₁
  obtain ⟨L₀, hL₀⟩ := hM.limit (half_pos hδ₂)
  refine ⟨δ₂ / 2, half_pos hδ₂, L₀, fun {L} _ {m Ψ E Φ t lam} hL hL' h j ↦ ?_⟩
  by_contra! hlt
  obtain ⟨χ, k, hk, hE⟩ := h.exists_mem_spectrum j
  obtain ⟨A, hA, h3⟩ := hL₀ hL hL' h _ (ofReal_mem_momentumStrip k) ⟨χ, hk⟩
  set N := A⁻¹ * (blochMatrix t (fun μ ↦ (k μ : ℂ)) - (E 0 : ℂ) • 1) * A with hN
  set x : ℝ := E j.succ - E 0 with hx
  have h4 : (N - (x : ℂ) • 1).det = 0 := by
    have h5 : blochMatrix t (fun μ ↦ (k μ : ℂ)) - (E 0 : ℂ) • 1 - (x : ℂ) • 1 =
        blochMatrix t (fun μ ↦ (k μ : ℂ)) - (E j.succ : ℂ) • 1 := by
      rw [sub_sub, ← add_smul, hx]
      congr 2
      push_cast
      ring
    rw [hN, ← inv_mul_sub_smul_mul hA, Matrix.det_mul, Matrix.det_mul, h5,
      mem_spectrum_iff_det.1 hE, mul_zero, zero_mul]
  have h5 := h2 (M (fun μ ↦ (k μ : ℂ)) - (e : ℂ) • 1) (N - (x : ℂ) • 1) (fun q q' ↦ by
    have h6 := hM.norm_sub_le _ (ofReal_mem_momentumStrip k) q q'
    have h7 : (M (fun μ ↦ (k μ : ℂ)) - (e : ℂ) • 1) q q' =
        (M (fun μ ↦ (k μ : ℂ)) - ((3 * a : ℝ) : ℂ) • 1) q q' +
          (((3 * a : ℝ) : ℂ) • (1 : Matrix (Directions D) (Directions D) ℂ)) q q' -
            ((e : ℂ) • (1 : Matrix (Directions D) (Directions D) ℂ)) q q' := by
      simp only [Matrix.sub_apply]
      ring
    rw [h7]
    exact (_root_.norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h6 (hone _ q q'))) (hone _ q q'))) fun q q' ↦ by
    have h7 : (N - (x : ℂ) • 1 - (M (fun μ ↦ (k μ : ℂ)) - (e : ℂ) • 1)) q q' =
        (N - M fun μ ↦ (k μ : ℂ)) q q' -
          (((x - e : ℝ) : ℂ) • (1 : Matrix (Directions D) (Directions D) ℂ)) q q' := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h7]
    refine (_root_.norm_sub_le _ _).trans ?_
    linarith [h3 q q', hone (x - e) q q']
  have h6 := h1 k
  rw [h4, zero_sub, norm_neg] at h5
  rw [sub_zero] at h6
  exact absurd h5 (not_lt.2 h6)

/-- **The glueballs are isolated in the spectrum of the infinite system**: every point of the
spectrum of the Hamiltonian in the gauge-invariant sector is `0`, an eigenvalue of the matrix `M(k)`
of one glueball for a real momentum `k`, or a real number that is at least
`(1 - K θ / a) a (3 + g)`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.eq_or_le_of_mem_spectrumSet {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ}
    (hM : hb.IsInfiniteBlochMatrix β a θ K g K' M) (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hKθ : K * θ < 3 * a)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) {z : ℂ}
    (hz : z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) :
    z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
      ∃ e : ℝ, z = e ∧ (1 - K * (θ / a)) * (a * (3 + g)) ≤ e := by
  classical
  have him := im_eq_zero_of_mem_spectrumSet
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, z = e :=
    ⟨z.re, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 him)).symm⟩
  by_contra! hcon
  obtain ⟨h0, hk, htop⟩ := hcon
  have h0' : e ≠ 0 := fun h ↦ h0 (by rw [h, Complex.ofReal_zero])
  obtain ⟨δ₁, hδ₁, L₀, hL₀⟩ := hM.exists_le_abs_energy_sub hk
  set top := (1 - K * (θ / a)) * (a * (3 + g)) with htop'
  have h1 := htop e rfl
  set δ : ℝ := min δ₁ (min |e| (top - e)) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (lt_min (abs_pos.2 h0') (sub_pos.2 h1))
  have d1 : δ ≤ δ₁ := min_le_left _ _
  have d2 : δ ≤ |e| := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ top - e := (min_le_right _ _).trans (min_le_right _ _)
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  refine notMem_spectrumSet_gaugeInvariantFlow hR hT (tendsto_add_atTop_nat 5)
    (fun i ↦ by omega) h hs hg hsm hKθ hδ0 ?_ (by linarith) hz
  filter_upwards [eventually_ge_atTop L₀] with i hi j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · rw [sub_self, zero_sub, abs_neg]
    exact d2
  · exact d1.trans (hL₀ (by omega) (by omega) (h i) j)

end Limit

/-- **The conditions on the coupling** hold for `θ ≤ x₁ a` with a number `x₁ > 0`. -/
theorem exists_coupling_bound (D : ℕ) {K K' g : ℝ} (hK : 0 < K) (hK' : 0 < K') (hg : 0 < g)
    (hK1 : blochConstant K D ≤ K') : ∃ x₁ > 0, ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a →
      ‖β‖ ≤ θ → IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
          (1 / 2) ∧ K * (θ / a) * (3 + g) ≤ g / 2 ∧ 4 * (K * θ) ≤ bandGap a g ∧
        Fintype.card (Directions D) * (K' * (θ / a)) ≤ min 1 (g / 4) ∧
        Fintype.card (Directions D) * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8 := by
  set n : ℝ := (Fintype.card (Directions D) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hgap : 0 < min 3 (g / 2) := lt_min three_pos (half_pos hg)
  have hgap' : 0 < min 1 (g / 4) := lt_min one_pos (by positivity)
  obtain ⟨x₁, hx₁', y1, y2, y3, y4⟩ : ∃ x₁ > 0,
      x₁ ≤ 3 / (2560 * Real.exp 1 * (D + 1)) ∧ x₁ ≤ g / (2 * K * (3 + g)) ∧
        x₁ ≤ min 3 (g / 2) / (4 * K) ∧ x₁ ≤ min 1 (g / 4) / ((n + 1) * K') :=
    ⟨min (3 / (2560 * Real.exp 1 * (D + 1))) (min (g / (2 * K * (3 + g)))
      (min (min 3 (g / 2) / (4 * K)) (min 1 (g / 4) / ((n + 1) * K')))),
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨x₁, hx₁', fun {β a θ} ha hθ hθx hβ ↦ ?_⟩
  have hx : θ / a ≤ x₁ := (div_le_iff₀ ha).2 hθx
  have hx0 : 0 ≤ θ / a := by positivity
  have hθa : θ = θ / a * a := by field_simp
  have e1 := hx.trans y1
  have e2 := hx.trans y2
  have e3 := hx.trans y3
  have e4 := hx.trans y4
  rw [le_div_iff₀ (by positivity)] at e1 e2 e3 e4
  have hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
      (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_, ha, ?_⟩
    · rw [fundamentalCasimir_two]; norm_num
    · rw [fundamentalCasimir_two, Fintype.card_fin]
      have h0 : ((D - 1 : ℕ) : ℝ) ≤ D + 1 := by
        exact_mod_cast (Nat.sub_le D 1).trans (Nat.le_succ D)
      have h1 : 160 * Real.exp 1 * ((2 : ℕ) : ℝ) * ((D - 1 : ℕ) : ℝ) * ‖β‖ ≤
          320 * Real.exp 1 * (D + 1) * θ := by
        have h2 := mul_le_mul h0 hβ (norm_nonneg _) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 320 * Real.exp 1)
        refine (le_of_eq ?_).trans (h3.trans (le_of_eq ?_)) <;> push_cast <;> ring
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right e1 ha.le
      rw [hθa]
      linarith
  have m1 : K * (θ / a) * (3 + g) ≤ g / 2 := by linarith
  have m2 : 4 * (K * θ) ≤ bandGap a g := by
    have h3 := mul_le_mul_of_nonneg_right e3 ha.le
    rw [bandGap, hθa]
    linarith
  have m5 : n * (K' * (θ / a)) ≤ min 1 (g / 4) := by
    have h3 := mul_nonneg hK'.le hx0
    linarith
  have m3 : n * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8 := by
    have h3 := mul_le_mul_of_nonneg_right hK1 hx0
    have h4 := (mul_le_mul_of_nonneg_left h3 hn0).trans (m5.trans (min_le_left _ _))
    rw [blochConstant] at h4
    linarith
  exact ⟨hs, m1, m2, m5, m3⟩

/-- **The glueballs of `SU(2)` at strong coupling in infinite volume**, in every dimension `D`.
There are an orthonormal basis `b` of the functions of a link and constants `x₀, K, K', g > 0` with
the following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let
`H_L = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the torus of period `L ≥ 5` and dimension `D`.

* On every such torus the states of one glueball form a band
  (`LGT.YangMills.IsLinkBasis.IsGlueballBand`), with the matrix `ε_L(k)` at the momentum `k`, one
  row for each of the `D (D - 1) / 2` pairs of directions.
* There is one matrix `M(k)`, holomorphic for `∑_μ |Im k_μ| < 1 / 16` and with the periods `2 π`,
  such that `ε_L(k) - E_0(L)` converges to `M(k)` for `L → ∞` up to similarity, uniformly in the
  momenta `k` of the torus (`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`).
* For real `k` the matrix `M(k)` has the characteristic polynomial of a Hermitian matrix whose
  elements differ by at most `K' θ³ / a²` from those of the explicit matrix
  `3 a + LGT.YangMills.secondOrderMatrix ((2 Re β)² / a) k`. The eigenvalues of `M(k)` differ by at
  most `a min (1, g / 4)` from `3 a`.
* **For every real `k` the eigenvalues of `M(k)` are in the spectrum of the Hamiltonian of the
  infinite lattice in the gauge-invariant sector**, the closed span of the vectors `X Ω`, `Ω` the
  vacuum, for gauge-invariant quasi-local operators `X`.
* **Every other point of this spectrum** is `0`, the energy of the vacuum, or at least
  `a (3 + g / 2)`. So the lowest excitations are the bands of one glueball. -/
theorem exists_glueball_matrix_infinite [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        (∀ (L : ℕ) [NeZero L], 5 ≤ L →
          ∃ (Ψ : Fin (Fintype.card (PlaquetteIndex L D) + 1) →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (Fintype.card (PlaquetteIndex L D) + 1) → ℝ)
            (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
            hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) ∧
        ∃ M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ,
          hb.IsInfiniteBlochMatrix β a θ K g K' M ∧
          (∀ k : Fin D → ℝ, (∃ N : Matrix (Directions D) (Directions D) ℂ, N.IsHermitian ∧
              N.charpoly = (M fun μ ↦ k μ).charpoly ∧ ∀ q q', ‖(N - (((3 * a : ℝ) : ℂ) • 1 +
                secondOrderMatrix ((2 * β.re) ^ 2 / a) fun μ ↦ k μ)) q q'‖ ≤
                  K' * (θ ^ 3 / a ^ 2)) ∧
            ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
              ‖z - ((3 * a : ℝ) : ℂ)‖ ≤ a * min 1 (g / 4)) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
              (1 / 2),
            (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
              z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
            ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
              z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
                ∃ e : ℝ, z = e ∧ a * (3 + g / 2) ≤ e := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT D
  have hD : ∀ {c : ℝ}, 0 < c → 0 < distanceSum D c := fun {c} hc ↦
    (summable_distanceSum D hc).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hD8 := hD (show (0 : ℝ) < 1 / 8 by norm_num)
  have hD4 := hD (show (0 : ℝ) < 1 / 4 by norm_num)
  set K' : ℝ := blochConstant K D + K * distanceSum D (1 / 4) with hK'e
  have hbl : 0 < blochConstant K D := by
    rw [blochConstant]
    positivity
  have hK' : 0 < K' := by positivity
  have hK1 : blochConstant K D ≤ K' := le_add_of_nonneg_right (by positivity)
  have hK2 : K * distanceSum D (1 / 4) ≤ K' := le_add_of_nonneg_left hbl.le
  set n : ℝ := (Fintype.card (Directions D) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨x₁, hx₁, Hx⟩ := exists_coupling_bound D hK hK' hg hK1
  refine ⟨b, C, o, hb, hR, min x₀ x₁, K, K', g, lt_min hx₀ hx₁, hK, hK', hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  have hθa : θ = θ / a * a := by field_simp
  obtain ⟨hs, m1, m2, m5, m3⟩ := Hx ha hθ
    (hθx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)) hβ
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → _ := fun L _ hL ↦
    H (β := fun _ ↦ β) hL ha hθ
      (hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) (fun _ ↦ hβ) rfl
  refine ⟨fun L _ hL ↦ hband L hL, ?_⟩
  have m4 : K * θ < 3 * a := by
    have h3 : bandGap a g ≤ a * 3 := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    have h4 : 0 < K * θ := mul_pos hK hθ
    linarith
  have hband' : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam := fun L _ hL ↦ ⟨_, hband L hL⟩
  obtain ⟨M, hM₀⟩ := hb.exists_isInfiniteBlochMatrix (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
    hθ.le m1 m2 m3 hband'
  have hM : hb.IsInfiniteBlochMatrix β a θ K g K' M :=
    ⟨hM₀.differentiableOn, hM₀.periodic, hM₀.frame, fun k hk q q' ↦
      (hM₀.norm_sub_le k hk q q').trans (mul_le_mul_of_nonneg_right hK1 hθ.le)⟩
  have hreal : ∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 := fun k z hz ↦ by
    obtain ⟨N, hN, hN', -⟩ := hM.exists_isHermitian hK.le hθ.le hband' k
    exact im_eq_zero_of_mem_spectrum hN (spectrum_eq_of_charpoly_eq hN' ▸ hz)
  refine ⟨M, hM, fun k ↦ ⟨?_, fun z hz ↦ ⟨hreal k z hz, ?_⟩⟩, hs, fun k z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨N, hN, hN', h1⟩ := hM.exists_isHermitian hK.le hθ.le hband' k
    exact ⟨N, hN, hN', fun q q' ↦ (h1 q q').trans
      (mul_le_mul_of_nonneg_right hK2 (by positivity))⟩
  · refine (norm_sub_le_of_mem_spectrum (by positivity)
      (hM.norm_sub_le _ (ofReal_mem_momentumStrip k)) hz).trans ?_
    have h3 := mul_le_mul_of_nonneg_right m5 ha.le
    refine (le_of_eq ?_).trans (h3.trans (le_of_eq (mul_comm _ _)))
    rw [← hn, mul_assoc, mul_assoc, ← hθa]
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, (Complex.conj_eq_iff_re.1
      (Complex.conj_eq_iff_im.2 (hreal k z hz))).symm⟩
    exact hM.mem_spectrumSet_gaugeInvariantFlow hR hT hs hg hK.le hθ.le m1 m2 m3 hband' hz
  · refine (hM.eq_or_le_of_mem_spectrumSet hR hT hs hg m1 m4 hband' hz).imp_right
      (Or.imp_right ?_)
    rintro ⟨e, he, h3⟩
    refine ⟨e, he, le_trans ?_ h3⟩
    have h5 := mul_le_mul_of_nonneg_left m1 ha.le
    linarith

/-- **The dispersion relation of the glueball of `SU(2)` in two dimensions in infinite volume.**
There are an orthonormal basis `b` of the functions of a link and constants `x₀, K, K', g > 0` with
the following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let
`H_L = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the torus of period `L ≥ 5` and dimension two.

* On every such torus the states of one glueball form a band
  (`LGT.YangMills.IsLinkBasis.IsGlueballBand`), with the energies `ε_L(k)` at the momenta `k` of the
  torus (`LGT.YangMills.IsLinkBasis.IsSquareDispersion`).
* There is one function `F` such that `ε_L(k) - E_0(L) - F(k)` tends to zero for `L → ∞`, uniformly
  in the momenta `k` of the torus, along all `L` and for every choice of the basis of the band. It
  is holomorphic for `|Im k_1| + |Im k_2| < 1 / 16`, real for real `k`, and has the periods `2 π`.
* `|F(k) - 3 a| ≤ K' θ ≤ a min (1, g / 4)`, and with `h = (2 Re β)² / (21 a)`,
  `|F(k) - F(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³ / a²) (2 - cos k_1 - cos k_2)` for real `k`.
* **The mass**: `|F(0) - (3 a + (3 / 35) (2 Re β)² / a)| ≤ K' θ³ / a²`.
* If `21 K' θ³ < 8 a (Re β)²`, then the minimum of `F` over the real momenta lies at `k = 0`, and
  nowhere else modulo `2 π`.
* **For every real `k` the energy `F(k)` is in the spectrum of the Hamiltonian of the infinite
  lattice in the gauge-invariant sector**, the closed span of the vectors `X Ω`, `Ω` the vacuum, for
  gauge-invariant quasi-local operators `X`.
* **Every other point of this spectrum** is `0`, the energy of the vacuum, or at least
  `a (3 + g / 2)`, while `|F(k) - 3 a| ≤ a g / 4`. So the lowest excitations are one isolated band.
-/
theorem exists_glueball_dispersion_infinite [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        (∀ (L : ℕ) [NeZero L], 5 ≤ L →
          ∃ (Ψ : Fin (Fintype.card (PlaquetteIndex L 2) + 1) →
              ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
            (E : Fin (Fintype.card (PlaquetteIndex L 2) + 1) → ℝ)
            (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
            (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
            hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
            hb.IsSquareDispersion β a θ K' E Φ t) ∧
        ∃ F : (Fin 2 → ℂ) → ℂ, hb.IsInfiniteDispersion β a θ K g K' F ∧ K' * θ ≤ a * min 1 (g / 4) ∧
          (21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∀ k : Fin 2 → ℝ,
            (F 0).re ≤ (F fun μ ↦ k μ).re ∧
              ((F fun μ ↦ k μ).re = (F 0).re → ∀ μ, Real.cos (k μ) = 1)) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2)) a β
              (1 / 2),
            (∀ k : Fin 2 → ℝ,
              (F fun μ ↦ k μ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
            ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
              z = 0 ∨ (∃ k : Fin 2 → ℝ, z = F fun μ ↦ k μ) ∨
                ∃ e : ℝ, z = e ∧ a * (3 + g / 2) ≤ e := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  have hD : 0 < distanceSum 2 (1 / 8) :=
    (summable_distanceSum 2 (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hK' : 0 < dispersionConstant K := by
    rw [dispersionConstant]
    positivity
  have hgap : 0 < min 3 (g / 2) := lt_min three_pos (half_pos hg)
  have hgap' : 0 < min 1 (g / 4) := lt_min one_pos (by positivity)
  set x₁ := min x₀ (min (3 / (2560 * Real.exp 1)) (min (g / (2 * K * (3 + g)))
    (min (min 3 (g / 2) / (4 * K)) (min 1 (g / 4) / dispersionConstant K)))) with hx₁
  have hx₁' : 0 < x₁ := by
    refine lt_min hx₀ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))) <;> positivity
  refine ⟨b, C, o, hb, hR, x₁, K, dispersionConstant K, g, hx₁', hK, hK', hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  have hx : θ / a ≤ x₁ := (div_le_iff₀ ha).2 hθx
  have hx0 : 0 ≤ θ / a := by positivity
  have hθa : θ = θ / a * a := by field_simp
  have e0 : x₁ ≤ x₀ := min_le_left _ _
  have r1 := min_le_right x₀ (min (3 / (2560 * Real.exp 1)) (min (g / (2 * K * (3 + g)))
    (min (min 3 (g / 2) / (4 * K)) (min 1 (g / 4) / dispersionConstant K))))
  have e1 := (hx.trans r1).trans (min_le_left _ _)
  have r2 := (hx.trans r1).trans (min_le_right _ _)
  have e2 := r2.trans (min_le_left _ _)
  have r3 := r2.trans (min_le_right _ _)
  have e3 := r3.trans (min_le_left _ _)
  have e4 := r3.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at e1 e2 e3 e4
  have hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2)) a β
      (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_, ha, ?_⟩
    · rw [fundamentalCasimir_two]; norm_num
    · rw [fundamentalCasimir_two, Fintype.card_fin]
      have h1 : 160 * Real.exp 1 * ((2 : ℕ) : ℝ) * ((2 - 1 : ℕ) : ℝ) * ‖β‖ ≤
          320 * Real.exp 1 * θ := by
        have h2 := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 320 * Real.exp 1)
        refine (le_of_eq ?_).trans h2
        rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num]
        ring
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right e1 ha.le
      rw [hθa]
      linarith
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → _ := fun L _ hL ↦
    H (β := fun _ ↦ β) hL ha hθ (hθx.trans (mul_le_mul_of_nonneg_right e0 ha.le)) (fun _ ↦ hβ)
      rfl
  refine ⟨fun L _ hL ↦ ?_, ?_⟩
  · obtain ⟨Ψ, E, Φ, t, lam, h⟩ := hband L hL
    exact ⟨Ψ, E, Φ, t, lam, h, h.isSquareDispersion hL hK.le hθ.le ha⟩
  · have m1 : K * (θ / a) * (3 + g) ≤ g / 2 := by linarith
    have m2 : 4 * (K * θ) ≤ bandGap a g := by
      have h3 := mul_le_mul_of_nonneg_right e3 ha.le
      rw [bandGap, hθa]
      linarith
    have m3 : Fintype.card (Directions 2) * (K * (θ / a) * distanceSum 2 (1 / 8)) ≤ 1 / 8 := by
      rw [Fintype.card_unique, Nat.cast_one, one_mul]
      rw [dispersionConstant] at e4
      have h5 := min_le_left (1 : ℝ) (g / 4)
      nlinarith [mul_nonneg (mul_nonneg hK.le hx0) hD.le]
    obtain ⟨M, hM⟩ := hb.exists_isInfiniteBlochMatrix (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
      hθ.le m1 m2 m3 (fun L _ hL ↦ ⟨_, hband L hL⟩)
    have hF := hM.isInfiniteDispersion ha hK.le hθ.le fun L _ hL ↦ ⟨_, hband L hL⟩
    have m4 : K * θ < 3 * a := by
      have h3 : bandGap a g ≤ a * 3 := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
      have h4 : 0 < K * θ := mul_pos hK hθ
      linarith
    refine ⟨_, hF, ?_, hF.minimum ha, hs, fun k ↦ ?_, fun z hz ↦ ?_⟩
    · have h3 := mul_le_mul_of_nonneg_right e4 ha.le
      rw [hθa]
      linarith
    · rw [← Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hF.im_eq_zero k))]
      refine hM.mem_spectrumSet_gaugeInvariantFlow hR hT hs hg hK.le hθ.le m1 m2 m3
        (fun L _ hL ↦ ⟨_, hband L hL⟩) (k₀ := k) (mem_spectrum_square_iff.2 ?_)
      exact Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hF.im_eq_zero k))
    · refine (hM.eq_or_le_of_mem_spectrumSet hR hT hs hg m1 m4
        (fun L _ hL ↦ ⟨_, hband L hL⟩) hz).imp_right (Or.imp
          (fun ⟨k, hk⟩ ↦ ⟨k, mem_spectrum_square_iff.1 hk⟩) ?_)
      rintro ⟨e, he, h3⟩
      refine ⟨e, he, le_trans ?_ h3⟩
      have h5 := mul_le_mul_of_nonneg_left m1 ha.le
      linarith

end YangMills

end LGT

end
