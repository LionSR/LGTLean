/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballSpectrum
import LGTLean.Models.YangMills.TorusGaugeInvariance
import LGTLean.Net.IsolatedLevels
import LGTLean.Net.RealSpectrumLimit
import LGTLean.Reduction.RestrictedSpectrum

/-!
# The glueballs are isolated in the spectrum of the infinite lattice

For a compact gauge group in `D` dimensions at strong coupling, with bands of one glueball on all
tori (`LGT.YangMills.IsLinkBasis.IsCovariantBand`), the spectrum of the Hamiltonian of the infinite
lattice in the gauge-invariant sector consists of `0`, the energy of the vacuum, of the eigenvalues
of the matrices `M(k)` of one glueball at the real momenta `k`, and of energies that are higher by a
gap (`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.eq_or_le_of_mem_spectrumSet`).
`LGT.YangMills.exists_infinite_spectrum` collects the results, and
`LGT.YangMills.exists_mass_gap_first_order` draws the conclusion for the mass gap. For `SU(2)` see
`LGTLean/Examples/GlueballIsolated.lean`, for `SU(3)`
`LGTLean/Examples/GlueballSplittingInfinite.lean`.

*Proof.* Let `e` be a real number that is not `0`, not an eigenvalue of a matrix `M(k)`, and below
the bound of the other levels. The determinant of `M(k) - e` is periodic and continuous in `k`, so
it has a lower bound, and the energies of the band on large tori are eigenvalues of matrices close
to `M(k)`. So on all large tori `e` has a distance of at least `δ > 0` from the levels
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_le_abs_energy_sub`), and
`δ ‖w‖ ≤ ‖(H - E_0 - e) w‖` for the gauge-invariant states `w` of the torus
(`LGT.YangMills.IsLinkBasis.IsCovariantBand.mul_norm_le`). The vectors of the gauge-invariant sector
of the infinite lattice are approximated by local operators whose vectors on the tori are nearly
gauge invariant (`LGT.YangMills.IsLinkBasis.exists_near_invariant`), and the bound passes to
infinite volume (`LGT.le_norm_of_finite_volumes`,
`LGT.YangMills.notMem_spectrumSet_gaugeInvariantFlow`).

For the multiplicity of this band see `LGTLean/Models/YangMills/GlueballCompleteness.lean`.
It constructs a unitary equivalence of the whole band with vector-valued `L²` of momentum,
with one component per index `q ∈ Q`, under which `H` acts by matrix multiplication.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Band

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {D : ℕ} {Q : Type*} [Fintype Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {U : UnitaryFlow ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)}

/-- **Between the levels of a torus**: if the number `e` has a distance of at least `δ` from the
excitation energies `E_k - E_0` of the vacuum and of the band, and is less than the bound of the
other levels by at least `δ`, then `δ ‖w‖ ≤ ‖(H - E_0 - e) w‖` for the gauge-invariant states
`w`. -/
theorem IsLinkBasis.IsCovariantBand.mul_norm_le
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hUH : IsGeneratedBy (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) U
      (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D) fun _ ↦ β))
    {e δ : ℝ} (hδ : 0 ≤ δ) (hE : ∀ j, δ ≤ |E j - E 0 - e|)
    (htop : e + δ ≤ (1 - K * (θ / a)) * (a * (4 * c + g)))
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

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b
    (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g ρ : ℝ}

omit [DecidableEq Q] in
/-- **Between the levels of the infinite lattice**: a number `e` that has a distance of at least
`δ > 0` from the excitation energies of the vacuum and of the bands of all large tori, and that is
less than the bound of the other levels by at least `δ`, is not in the spectrum of the Hamiltonian
of the infinite lattice in the gauge-invariant sector. -/
theorem notMem_spectrumSet_gaugeInvariantFlow (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hKθ : K * θ < 4 * a * c) {e δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ᶠ i in l, ∀ j, δ ≤ |E i j - E i 0 - e|)
    (htop : e + δ ≤ (1 - K * (θ / a)) * (a * (4 * c + g))) :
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
  have hF : ∀ i, ∀ w ∈ (invariantLinks b (hypercubicTorus (P i) D)).comap
      (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap,
      (((U i).rotate (E i 0)).rotate e).isSelfAdjoint_generator.resolventI one_ne_zero w ∈
        (invariantLinks b (hypercubicTorus (P i) D)).comap
          (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap :=
    fun i w hw ↦ hb.resolventI_mem_invariant hR (hypercubicSquares (P i) D)
      (fun _ ↦ β) (hU i) _ _ _ one_ne_zero hw
  have hlev : ∀ᶠ i in l, ∀ w y, (w, y) ∈ (((U i).rotate (E i 0)).rotate e).generator.graph →
      w ∈ (invariantLinks b (hypercubicTorus (P i) D)).comap
        (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap →
      δ * ‖w‖ ≤ ‖y‖ :=
    hE.mono fun i hi w y hwy hw ↦ (h i).mul_norm_le (hU i) hδ.le hi htop hwy hw
  have hnear := fun x (hx : x ∈ hb.gaugeInvariantSector hs) (ε : ℝ) (hε : 0 < ε) ↦
    hb.exists_near_invariant hs (eventually_inBox_torusCorner hP)
      (fun i ↦ (hΩ i).norm_eq_one) hinv hx hε
  have hlim := hb.tendsto_norm_localVector hs hbox (fun i ↦ length_hypercubicSquares_le) hcard hΩ
    (eventually_inBox_torusCorner hP)
  have hcore := fun Y (ε : ℝ) (hε : ε > 0) ↦ hb.exists_common_core hs hbox
    (fun i ↦ length_hypercubicSquares_le) hcard hΩ (eventually_inBox_torusCorner hP) hU e
      one_ne_zero Y hε
  exact notMem_spectrumSet_restrict_of_finite_volumes hM
    (fun i ↦ (((U i).rotate (E i 0)).rotate e).isSelfAdjoint_generator) hδ hlim hcore hF hlev hnear

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The energies of the bands of all large tori have a distance from every number that is not an
eigenvalue** of a matrix `M(k)` at a real momentum. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_le_abs_energy_sub {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) {e : ℝ}
    (he : ∀ k : Fin D → ℝ, (e : ℂ) ∉ spectrum ℂ (M fun μ ↦ k μ)) :
    ∃ δ > 0, ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ},
      5 ≤ L → L₀ ≤ L → hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam →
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
  have hone : ∀ (x : ℝ) (q q' : Q),
      ‖((x : ℂ) • (1 : Matrix (Q) (Q) ℂ)) q q'‖ ≤ |x| := fun x q q' ↦ by
    rw [Matrix.smul_apply, Matrix.one_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs <;> simp
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_norm_det_sub_lt (Q) (K' * θ + |4 * a * c| + |e|) hδ₁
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
        (M (fun μ ↦ (k μ : ℂ)) - ((4 * a * c : ℝ) : ℂ) • 1) q q' +
          (((4 * a * c : ℝ) : ℂ) • (1 : Matrix (Q) (Q) ℂ)) q q' -
            ((e : ℂ) • (1 : Matrix (Q) (Q) ℂ)) q q' := by
      simp only [Matrix.sub_apply]
      ring
    rw [h7]
    exact (_root_.norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h6 (hone _ q q'))) (hone _ q q'))) fun q q' ↦ by
    have h7 : (N - (x : ℂ) • 1 - (M (fun μ ↦ (k μ : ℂ)) - (e : ℂ) • 1)) q q' =
        (N - M fun μ ↦ (k μ : ℂ)) q q' -
          (((x - e : ℝ) : ℂ) • (1 : Matrix (Q) (Q) ℂ)) q q' := by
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
`(1 - K θ / a) a (4 * c + g)`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.eq_or_le_of_mem_spectrumSet {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (hR : IsIrrepBasis R b)
    (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hKθ : K * θ < 4 * a * c)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) {z : ℂ}
    (hz : z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) :
    z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
      ∃ e : ℝ, z = e ∧ (1 - K * (θ / a)) * (a * (4 * c + g)) ≤ e := by
  classical
  have him := im_eq_zero_of_mem_spectrumSet
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, z = e :=
    ⟨z.re, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 him)).symm⟩
  by_contra! hcon
  obtain ⟨h0, hk, htop⟩ := hcon
  have h0' : e ≠ 0 := fun h ↦ h0 (by rw [h, Complex.ofReal_zero])
  obtain ⟨δ₁, hδ₁, L₀, hL₀⟩ := hM.exists_le_abs_energy_sub hk
  set top := (1 - K * (θ / a)) * (a * (4 * c + g)) with htop'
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

/-- **The conditions on the coupling** hold for `θ ≤ x₁ a` with a number `x₁ > 0`. -/
theorem exists_coupling_bound (N D q : ℕ) {c K K' g : ℝ} (hc : 0 < c) (hK : 0 < K) (hK' : 0 < K')
    (hg : 0 < g) (hK1 : blochConstant K D ≤ K') : ∃ x₁ > 0, ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ →
      θ ≤ x₁ * a → ‖β‖ ≤ θ → IsUniformStrongCoupling N D c a β (1 / 2) ∧
        K * (θ / a) * (4 * c + g) ≤ g / 2 ∧ 4 * (K * θ) ≤ bandGap a c g ∧
        q * (K' * (θ / a)) ≤ min (min 1 c) (g / 4) ∧
        q * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8 := by
  have hn0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hgap : 0 < min (4 * c) (g / 2) := lt_min (by positivity) (half_pos hg)
  have hgap' : 0 < min (min 1 c) (g / 4) := lt_min (lt_min one_pos hc) (by positivity)
  obtain ⟨x₁, hx₁', y1, y2, y3, y4⟩ : ∃ x₁ > 0,
      x₁ ≤ c / (320 * Real.exp 1 * (N + 1) * (D + 1)) ∧ x₁ ≤ g / (2 * K * (4 * c + g)) ∧
        x₁ ≤ min (4 * c) (g / 2) / (4 * K) ∧ x₁ ≤ min (min 1 c) (g / 4) / ((q + 1) * K') :=
    ⟨min (c / (320 * Real.exp 1 * (N + 1) * (D + 1))) (min (g / (2 * K * (4 * c + g)))
      (min (min (4 * c) (g / 2) / (4 * K)) (min (min 1 c) (g / 4) / ((q + 1) * K')))),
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
  have hs : IsUniformStrongCoupling N D c a β (1 / 2) := by
    refine ⟨by norm_num, by norm_num, hc, ha, ?_⟩
    have h0 : ((D - 1 : ℕ) : ℝ) ≤ D + 1 := by
      exact_mod_cast (Nat.sub_le D 1).trans (Nat.le_succ D)
    have h1 : 160 * Real.exp 1 * (N : ℝ) * ((D - 1 : ℕ) : ℝ) * ‖β‖ ≤
        160 * Real.exp 1 * (N + 1) * (D + 1) * θ := by gcongr; linarith
    have h3 := mul_le_mul_of_nonneg_right e1 ha.le
    refine h1.trans ?_
    rw [hθa]
    linarith
  have m5 : q * (K' * (θ / a)) ≤ min (min 1 c) (g / 4) := by
    have h3 := mul_nonneg hK'.le hx0
    linarith
  refine ⟨hs, by linarith, ?_, m5, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_right e3 ha.le
    rw [bandGap, hθa]
    linarith
  · have h3 := mul_le_mul_of_nonneg_right hK1 hx0
    have h4 := (mul_le_mul_of_nonneg_left h3 hn0).trans
      (m5.trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [blochConstant] at h4
    linarith

/-- **The spectrum at a fixed magnetic coefficient.** Once the smallness
threshold has been chosen from the band constants, it suffices to have
bands on the tori at the particular couplings under consideration. -/
theorem exists_infinite_spectrum_of_bands
    (hR : IsIrrepBasis R b) (hT : IsColourBasis T) (hc : 0 < c)
    (hK : 0 < K) (hg : 0 < g) :
    ∃ x₁ > 0, ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a → ‖β‖ ≤ θ →
      (∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
        (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
        hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) →
      ∃ M : (Fin D → ℂ) → Matrix Q Q ℂ,
        hb.IsInfiniteBlochMatrix dir ori β a θ K g (blochConstant K D) M ∧
        (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
          ‖z - ((4 * a * c : ℝ) : ℂ)‖ ≤ a * min (min 1 c) (g / 4)) ∧
        ∃ hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2),
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
            z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
              ∃ e : ℝ, z = e ∧ a * (4 * c + g / 2) ≤ e := by
  have hbl : 0 < blochConstant K D := by
    have h1 : 0 < distanceSum D (1 / 8) :=
      (summable_distanceSum D (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
    rw [blochConstant]
    positivity
  obtain ⟨x₁, hx₁, Hx⟩ :=
    exists_coupling_bound (Fintype.card n) D (Fintype.card Q) hc hK hbl hg le_rfl
  refine ⟨x₁, hx₁, fun {β a θ} ha hθ hθx hβ hband ↦ ?_⟩
  have hθa : θ = θ / a * a := by field_simp
  obtain ⟨hs, m1, m2, m5, m3⟩ := Hx ha hθ hθx hβ
  have m4 : K * θ < 4 * a * c := by
    have h3 : bandGap a c g ≤ a * (4 * c) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    have h4 : 0 < K * θ := mul_pos hK hθ
    linarith
  obtain ⟨M, hM⟩ := hb.exists_isInfiniteBlochMatrix (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
    hθ.le m1 m2 m3 hband
  have hreal : ∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 := fun k z hz ↦ by
    obtain ⟨N, hN, hN'⟩ := hM.exists_isHermitian hband k
    exact im_eq_zero_of_mem_spectrum hN (spectrum_eq_of_charpoly_eq hN' ▸ hz)
  refine ⟨M, hM, fun k z hz ↦ ⟨hreal k z hz, ?_⟩, hs, fun k z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine (norm_sub_le_of_mem_spectrum (by positivity)
      (hM.norm_sub_le _ (ofReal_mem_momentumStrip k)) hz).trans ?_
    have h3 := mul_le_mul_of_nonneg_right m5 ha.le
    refine (le_of_eq ?_).trans (h3.trans (le_of_eq (mul_comm _ _)))
    rw [mul_assoc, mul_assoc, ← hθa]
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, (Complex.conj_eq_iff_re.1
      (Complex.conj_eq_iff_im.2 (hreal k z hz))).symm⟩
    exact hM.mem_spectrumSet_gaugeInvariantFlow hR hT hs hg hK.le hθ.le m1 m2 m3 hband hz
  · refine (hM.eq_or_le_of_mem_spectrumSet hR hT hs hg m1 m4 hband hz).imp_right
      (Or.imp_right ?_)
    rintro ⟨e, he, h3⟩
    refine ⟨e, he, le_trans ?_ h3⟩
    have h5 := mul_le_mul_of_nonneg_left m1 ha.le
    linarith

/-- **The spectrum of the infinite lattice up to the energies of one glueball.** Let the tori of all
periods `L ≥ 5` have bands of one glueball with the constants `K` and `g`, for `θ ≤ x₀ a`. Then
there is `x₁ > 0` such that for `θ ≤ x₁ a` there is the matrix `M(k)` of the infinite lattice; for
real `k` its eigenvalues are real, differ by at most `a min (1, c, g / 4)` from `4 a c` and belong
to the spectrum of the Hamiltonian in the gauge-invariant sector; and every other point of this
spectrum is `0` or at least `a (4 c + g / 2)`. -/
theorem exists_infinite_spectrum (hR : IsIrrepBasis R b) (hT : IsColourBasis T) (hc : 0 < c)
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
        (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
          ‖z - ((4 * a * c : ℝ) : ℂ)‖ ≤ a * min (min 1 c) (g / 4)) ∧
        ∃ hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2),
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
            z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
              ∃ e : ℝ, z = e ∧ a * (4 * c + g / 2) ≤ e := by
  obtain ⟨x₁, hx₁, Hx⟩ := exists_infinite_spectrum_of_bands (hb := hb)
    (dir := dir) (ori := ori) hR hT hc hK hg
  refine ⟨min x₀ x₁, lt_min hx₀ hx₁, min_le_left _ _, fun {β a θ} ha hθ hθx hβ ↦ ?_⟩
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hθx
  exact Hx ha hθ hθx.2 hβ (H ha hθ hθx.1 hβ)

omit [DecidableEq Q] in
/-- **The mass gap of the infinite lattice to the first order.** Under the conditions of
`LGT.YangMills.exists_infinite_spectrum`, with at least one index `q ∈ Q`, there is for `θ ≤ x₁ a` a
number `m > 0` in the spectrum of the Hamiltonian in the gauge-invariant sector such that every
other point is `0` or a real number larger than `m`, and `|m - 4 a c| ≤ K' θ`. Every point of the
spectrum is `0`, or at a distance of at most `K' θ` from `4 a c`, or at least `a (4 c + g / 2)`. -/
theorem exists_mass_gap_first_order [Nonempty Q] (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hc : 0 < c)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hK : 0 < K) (hg : 0 < g)
    (H : ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
      ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
        (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
        hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ x₁ K' : ℝ, 0 < x₁ ∧ 0 < K' ∧ ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a → ‖β‖ ≤ θ →
      ∃ (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2)) (m : ℝ), 0 < m ∧
        (m : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
        (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
          z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
        |m - 4 * a * c| ≤ K' * θ ∧
        ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ ∃ e : ℝ, z = e ∧
          (|e - 4 * a * c| ≤ K' * θ ∨ a * (4 * c + g / 2) ≤ e) := by
  classical
  obtain ⟨x₁, hx₁, -, Hx⟩ := exists_infinite_spectrum (hb := hb) hR hT hc hx₀ hK hg H
  have hbl : 0 ≤ blochConstant K D := by
    have h1 : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun r ↦ by positivity
    rw [blochConstant]
    positivity
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set K' : ℝ := n * blochConstant K D + 1 with hK'
  refine ⟨x₁, K', hx₁, by positivity, ?_⟩
  intro β a θ ha hθ hθx hβ
  obtain ⟨M, hM, h1, hs, h2, h3⟩ := Hx ha hθ hθx hβ
  have hac : 0 < 4 * a * c := by positivity
  -- the eigenvalues of one glueball
  have hone : ∀ (k : Fin D → ℝ), ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), ∃ e : ℝ, z = e ∧
      3 * a * c ≤ e ∧ |e - 4 * a * c| ≤ K' * θ := fun k z hz ↦ by
    obtain ⟨e, rfl⟩ : ∃ e : ℝ, z = e := ⟨z.re, (Complex.conj_eq_iff_re.1
      (Complex.conj_eq_iff_im.2 (h1 k z hz).1)).symm⟩
    refine ⟨e, rfl, ?_, ?_⟩
    · have h4 := (h1 k _ hz).2
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
      have h5 := (abs_le.1 h4).1
      have h6 := mul_le_mul_of_nonneg_left ((min_le_left (min 1 c) (g / 4)).trans
        (min_le_right _ _)) ha.le
      linarith
    · have h4 := norm_sub_le_of_mem_spectrum (mul_nonneg hbl hθ.le)
        (hM.norm_sub_le _ (ofReal_mem_momentumStrip k)) hz
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
      refine h4.trans ?_
      rw [hK', ← mul_assoc]
      linarith
  have hlist : ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ ∃ e : ℝ, z = e ∧
      3 * a * c ≤ e ∧ (|e - 4 * a * c| ≤ K' * θ ∨ a * (4 * c + g / 2) ≤ e) := fun z hz ↦ by
    rcases h3 z hz with h | ⟨k, hk⟩ | ⟨e, rfl, he⟩
    · exact .inl h
    · obtain ⟨e, he, h4, h5⟩ := hone k z hk
      exact .inr ⟨e, he, h4, .inl h5⟩
    · exact .inr ⟨e, rfl, by nlinarith [mul_pos ha hg], .inr he⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
    (M fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ))
  obtain ⟨e, rfl, he, he'⟩ := hone 0 z hz
  have hy0 : 0 ≤ K' * θ := by positivity
  have h3ac : 0 < 3 * a * c := by positivity
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := exists_least_mem_spectrumSet
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator
    (c := max (3 * a * c) (4 * a * c - K' * θ)) (lt_max_of_lt_left h3ac) (fun z hz ↦ by
      refine (hlist z hz).imp_right fun ⟨e, he, h6, h7⟩ ↦ ?_
      rw [he, Complex.ofReal_re]
      refine max_le h6 ?_
      rcases h7 with h7 | h7
      · linarith [(abs_le.1 h7).1]
      · nlinarith [mul_pos ha hg]) (h2 0 _ hz) (h3ac.trans_le he).ne'
  refine ⟨hs, m, h3ac.trans_le ((le_max_left _ _).trans hm2), hm1,
    fun z hz ↦ (hm4 z hz).imp_right fun h ↦ ⟨im_eq_zero_of_mem_spectrumSet
      (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz, h⟩, ?_,
    fun z hz ↦ (hlist z hz).imp_right fun ⟨e, he, _, h⟩ ↦ ⟨e, he, h⟩⟩
  have h6 := (le_max_right _ _).trans hm2
  have h7 := (abs_le.1 he').2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Limit

end YangMills

end LGT

end
