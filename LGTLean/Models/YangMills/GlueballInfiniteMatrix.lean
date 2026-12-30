/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballPlaneWaves

/-!
# The glueballs at a momentum in infinite volume

On the torus of the dimension `D` and the period `L`, at strong coupling and with one coupling `β`
for all plaquettes, there are finitely many states of one glueball with the momentum `k`, one for
each index `q ∈ Q`, a pair of directions with an orientation, and the Hamiltonian is a matrix
`ε_L(k)` of this size (`LGT.blochMatrix`). For `L → ∞` the matrices `ε_L(k) - E_0(L)` converge up to
similarity, uniformly in the momenta of the tori, to one matrix `M(k)`, which is holomorphic in a
strip around the real momenta (`LGT.YangMills.IsLinkBasis.exists_isInfiniteBlochMatrix`). The basis
of the band of a torus is not unique, so the matrices `ε_L(k)` themselves need not converge. The
statements hold for a compact gauge group with bands as in
`LGT.YangMills.IsLinkBasis.IsCovariantBand`.

For real `k` the matrix `M(k)` has the characteristic polynomial of a Hermitian matrix, a limit of
matrices `ε_L(k_L) - E_0(L)`, so its eigenvalues are real.

*Proof.* Let `g_{(x, q)}` be the projection on the band of the state `tr U_p Ψ_0`, `p` the plaquette
at `x` with the directions and the orientation of `q`, and let `y = (H - E_0 - 4 a c) g`, `c` the
electric energy of the defining representation. In the plane waves `∑_x e^{i k · x} g_{(x, q)}` the
operator `H - E_0 - 4 a c` has the matrix `N_L(k) = S_L(k)⁻¹ Y_L(k)` with the Fourier sums `S_L` and
`Y_L` of the scalar products `⟨g_0, g_x⟩` and `⟨g_0, y_x⟩` (`LGT.YangMills.torusSum_mul_eq`). The
scalar products decay exponentially, uniformly in `L`, and converge for every fixed `x`
(`LGT.YangMills.exists_tendsto_projections`), so the sums converge uniformly
(`LGT.exists_matrix_limit`).
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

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

/-- **The matrices of the tori converge** up to similarity, uniformly on the momenta of the tori,
along every filter of tori whose periods tend to infinity. -/
theorem exists_limit_blochMatrix (hR : IsIrrepBasis R b) (hT : IsColourBasis T) {I : Type*}
    {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    {ζ : I → ℂ}
    {g' y : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    (hc : ∀ i, hb.IsCreatedFrame dir ori β a θ K (Ψ i) (E i) (Φ i) (ζ i) (g' i) (y i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card Q * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8) :
    ∃ F : (Fin D → ℂ) → Matrix (Q) (Q) ℂ,
      (∀ q q', DifferentiableOn ℂ (fun k ↦ F k q q') (momentumStrip (1 / 16))) ∧
      (∀ k (n : Fin D → ℤ), F (fun μ ↦ k μ + 2 * Real.pi * n μ) = F k) ∧
      (∀ k ∈ momentumStrip (1 / 16), ∀ q q', ‖F k q q'‖ ≤ 8 * (K * θ * distanceSum D (1 / 8))) ∧
      ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), ∀ χ : AddChar (Fin D → ZMod (P i)) ℂ,
        (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
        ∃ A : Matrix (Q) (Q) ℂ, IsUnit A.det ∧
          (∀ q', ∑ x, χ x • y i (x, q') = ∑ q, (A⁻¹ * (blochMatrix (t i) k -
            ((E i 0 + 4 * a * c : ℝ) : ℂ) • 1) * A) q q' • ∑ x, χ x • g' i (x, q)) ∧
          ∀ q q', ‖(A⁻¹ * (blochMatrix (t i) k - ((E i 0 + 4 * a * c : ℝ) : ℂ) • 1) * A -
            F k) q q'‖ ≤ δ := by
  classical
  have ha := hs.electric_pos
  have hη : 0 ≤ K * (θ / a) := by positivity
  have hζ := fun i ↦ (hc i).half_le_norm
  have hg' := fun i ↦ (hc i).mem_span
  have hy := fun i ↦ (hc i).energy_mem_span
  have hgo := fun i ↦ (hc i).inner_sub_eq_zero
  have hgy := fun i ↦ (hc i).energy
  have hS := fun i ↦ (hc i).norm_inner_sub_le
  have hH := fun i ↦ (hc i).norm_inner_energy_le
  have hconv := fun q q' z ↦ exists_tendsto_projections hR hT hP h5 h hs hg hK hθ hsm hsm' hg' hy
    hgo hgy 0 z q q'
  choose s₀ hs₀ using fun q q' z ↦ (hconv q q' z).1
  choose h₀ hh₀ using fun q q' z ↦ (hconv q q' z).2
  have hn := fun i ↦ IsLinkBasis.norm_projection_le (hb := hb) ((h i).orthonormal.norm_eq_one 0)
    (hg' i) (hgo i)
  have hbd := fun i ↦ by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    exact torusSum_pair_bounds (P := P i) (g := g' i) (y := y i) (p := torusPoint (P i))
      torusPoint_minRep hη (mul_nonneg hK hθ) (hζ i) (hn i) hN (hS i) (hH i)
  have hbd' := fun i ↦ by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    exact norm_sum_projections_sq_mem (g' := g' i) hη (hζ i) (hn i) hN (hS i)
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_matrix_limit hP
    (C := (Fintype.card n : ℝ) ^ 2 + K * (θ / a) + K * θ)
    (by positivity) (M := K * θ * distanceSum D (1 / 8))
    (mul_nonneg (mul_nonneg hK hθ) (tsum_nonneg fun r ↦ by positivity))
    (fun i ↦ (hbd i).1) (fun i ↦ (hbd i).2.1) hs₀ hh₀ (fun i ↦ (hbd i).2.2.1)
    (fun i ↦ (hbd i).2.2.2)
  refine ⟨F, h1, h2, h3, fun δ hδ ↦ (h4 δ hδ).mono fun i hi k hk χ hχ ↦ ?_⟩
  obtain ⟨A, hA, hA'⟩ := (h i).exists_frame (hg' i) (hgo i) (hgy i) (hbd' i) hχ
  exact ⟨A, hA, hA', hi k hk _ (torusSum_mul_eq hχ hA')⟩

/-- The constant `8 K ∑_z e^{-|z| / 8}`, up to a bound of the sum. -/
def blochConstant (K : ℝ) (D : ℕ) : ℝ := 8 * (K * distanceSum D (1 / 8))

variable (hb dir ori β a θ K g) in
/-- **The Hamiltonian `M(k)` of one glueball at the momentum `k` in infinite volume**: a matrix with
one row for each index `q ∈ Q`, for the coupling `β` of all plaquettes of the lattice `ℤ^D`,
with the energy of the ground state subtracted. The constants `K` and `g` are those of the bands of
the tori. -/
structure IsLinkBasis.IsInfiniteBlochMatrix (K' : ℝ)
    (M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ) : Prop where
  /-- `M` is holomorphic for `∑_μ |Im k_μ| < 1 / 16`. -/
  differentiableOn : ∀ q q', DifferentiableOn ℂ (fun k ↦ M k q q') (momentumStrip (1 / 16))
  /-- `M` has the periods `2 π`. -/
  periodic : ∀ k (n : Fin D → ℤ), M (fun μ ↦ k μ + 2 * Real.pi * n μ) = M k
  /-- **`M` is the limit of the matrices of the tori**: for every `δ > 0`, all tori of large period
  `L`, all bases `Ψ` and `Φ` of the band, and all momenta `k` of the torus, `H - E_0 - 4 a c` has in
  the plane waves of the projections `g'` of the created states a matrix that is similar to
  `ε_L(k) - E_0 - 4 a c` and whose elements differ by at most `δ` from those of `M(k) - 4 a c`. -/
  frame : ∀ δ > 0, ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    {ζ : ℂ}
    {g' y : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)},
    5 ≤ L → L₀ ≤ L → hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam →
      hb.IsCreatedFrame dir ori β a θ K Ψ E Φ ζ g' y →
      ∀ k ∈ momentumStrip (1 / 16), ∀ χ : AddChar (Fin D → ZMod L) ℂ,
        (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
        ∃ A : Matrix (Q) (Q) ℂ, IsUnit A.det ∧
          (∀ q', ∑ x, χ x • y (x, q') = ∑ q, (A⁻¹ * (blochMatrix t k -
            ((E 0 + 4 * a * c : ℝ) : ℂ) • 1) * A) q q' • ∑ x, χ x • g' (x, q)) ∧
          ∀ q q', ‖(A⁻¹ * (blochMatrix t k - ((E 0 + 4 * a * c : ℝ) : ℂ) • 1) * A -
            (M k - ((4 * a * c : ℝ) : ℂ) • 1)) q q'‖ ≤ δ
  /-- `|M(k) - 4 a c| ≤ K' θ` for all matrix elements. -/
  norm_sub_le : ∀ k ∈ momentumStrip (1 / 16), ∀ q q',
    ‖(M k - ((4 * a * c : ℝ) : ℂ) • 1) q q'‖ ≤ K' * θ

variable (hb dir ori β a θ K g D) in
/-- A band of glueballs on one of the tori of period at least five. The filter of these bands whose
periods tend to infinity treats all tori and all bases of the bands at once. -/
private structure TorusBand where
  /-- the period -/
  period : ℕ
  [neZero : NeZero period]
  five_le : 5 ≤ period
  /-- the number of the states -/
  size : ℕ
  /-- the states `Ψ_k` -/
  states : Fin (size + 1) → ConfigL2 ((Fin D → ZMod period) × Fin D) (Σ J, d J × d J)
  /-- the energies `E_k` -/
  energies : Fin (size + 1) → ℝ
  /-- the basis `Φ_p` -/
  basis : (Fin D → ZMod period) × Q → ConfigL2 ((Fin D → ZMod period) × Fin D) (Σ J, d J × d J)
  /-- the hopping matrix -/
  hopping : Matrix ((Fin D → ZMod period) × Q) ((Fin D → ZMod period) × Q) ℂ
  /-- the phases of the translations -/
  phase : (Fin D → ZMod period) → ℂ
  isBand : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g states energies basis hopping phase
  /-- the factor of the created states -/
  factor : ℂ
  /-- the projections `g'` -/
  created : (Fin D → ZMod period) × Q → ConfigL2 ((Fin D → ZMod period) × Fin D) (Σ J, d J × d J)
  /-- the vectors `y` -/
  image : (Fin D → ZMod period) × Q → ConfigL2 ((Fin D → ZMod period) × Fin D) (Σ J, d J × d J)
  isFrame : hb.IsCreatedFrame dir ori β a θ K states energies basis factor created image

/-- **The matrix `M(k)` in infinite volume** exists, if there are bands of glueballs on all large
tori. -/
theorem IsLinkBasis.exists_isInfiniteBlochMatrix (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card Q * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ,
      hb.IsInfiniteBlochMatrix dir ori β a θ K g (blochConstant K D) M := by
  classical
  let I := TorusBand D hb dir ori β a θ K g
  let P : I → ℕ := TorusBand.period
  have h5 : ∀ i : I, 5 ≤ P i := TorusBand.five_le
  have : ∀ i : I, NeZero (P i) := TorusBand.neZero
  let l : Filter I := comap P atTop
  have hP : Tendsto P l atTop := tendsto_comap
  have : l.NeBot := by
    refine comap_neBot fun s hs ↦ ?_
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
    have : NeZero (max N 5) := ⟨by omega⟩
    obtain ⟨m, Ψ, E, Φ, t, lam, h⟩ := hband (max N 5) (le_max_right _ _)
    obtain ⟨ζ, g', y, hc⟩ := h.exists_isCreatedFrame
    exact ⟨⟨max N 5, le_max_right _ _, m, Ψ, E, Φ, t, lam, h, ζ, g', y, hc⟩,
      hN _ (le_max_left _ _)⟩
  have hI := fun i : I ↦ i.isBand
  obtain ⟨F, hF, hper, hle, hlim⟩ := exists_limit_blochMatrix hR hT hP h5 hI
    (fun i : I ↦ i.isFrame) hs hg hK hθ hsm hsm' hN
  refine ⟨fun k ↦ F k + ((4 * a * c : ℝ) : ℂ) • 1, fun q q' ↦ (hF q q').add_const _,
    fun k n ↦ by rw [hper], fun δ hδ ↦ ?_, fun k hk q q' ↦ ?_⟩
  · obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim δ hδ)
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
    refine ⟨N, fun {L} _ {m Ψ E Φ t lam ζ g' y} hL hL₀ h hc k hk χ hχ ↦ ?_⟩
    rw [add_sub_cancel_right]
    exact hsub
      (a := (⟨L, hL, m, Ψ, E, Φ, t, lam, h, ζ, g', y, hc⟩ : TorusBand D hb dir ori β a θ K g))
      (hN L hL₀) k hk χ hχ
  · rw [add_sub_cancel_right]
    refine (hle k hk q q').trans (le_of_eq ?_)
    rw [blochConstant]
    ring

section Consequences

variable {K' : ℝ} {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}

/-- A multiple of the identity commutes with a change of the basis. -/
theorem inv_mul_sub_smul_mul {Q' : Type*} [Fintype Q'] [DecidableEq Q']
    {A : Matrix Q' Q' ℂ}
    (hA : IsUnit A.det) (B : Matrix Q' Q' ℂ) (e : ℂ) :
    A⁻¹ * (B - e • 1) * A = A⁻¹ * B * A - e • 1 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ hA]

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- For every `δ > 0`, all tori of large period `L` and all bases `Ψ` and `Φ` of the band, and for
all momenta `k` of the torus the matrix `ε_L(k) - E_0` is similar to a matrix whose elements differ
by at most `δ` from those of `M(k)`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.limit
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ},
      5 ≤ L → L₀ ≤ L → hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam →
        ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum L k →
          ∃ A : Matrix (Q) (Q) ℂ, IsUnit A.det ∧
            ∀ q q', ‖(A⁻¹ * (blochMatrix t k - (E 0 : ℂ) • 1) * A - M k) q q'‖ ≤ δ := by
  obtain ⟨L₀, H⟩ := hM.frame δ hδ
  refine ⟨L₀, fun {L} _ {m Ψ E Φ t lam} hL hL₀ h k hk ⟨χ, hχ⟩ ↦ ?_⟩
  obtain ⟨ζ, g', y, hc⟩ := h.exists_isCreatedFrame
  obtain ⟨A, hA, -, h1⟩ := H hL hL₀ h hc k hk χ hχ
  refine ⟨A, hA, fun q q' ↦ (le_of_eq ?_).trans (h1 q q')⟩
  rw [inv_mul_sub_smul_mul hA, inv_mul_sub_smul_mul hA, Complex.ofReal_add, add_smul]
  refine congrArg (fun B : Matrix (Q) (Q) ℂ ↦ ‖B q q'‖) ?_
  abel

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The matrix `M` is continuous on the real momenta. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.continuous
    (h : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) :
    Continuous fun k : Fin D → ℝ ↦ M fun μ ↦ k μ := by
  have h3 : Continuous fun (k : Fin D → ℝ) (μ : Fin D) ↦ (k μ : ℂ) := by fun_prop
  exact continuous_pi fun q ↦ continuous_pi fun q' ↦
    (h.differentiableOn q q').continuousOn.comp_continuous h3 ofReal_mem_momentumStrip

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- Along every sequence of bands of tori whose periods tend to infinity, and for momenta `k_i` of
the tori with the limit `k`, there are matrices that are similar to `ε_i(k_i) - E_0` and have the
limit `M(k)`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_of_momenta
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) {I : Type*} {l : Filter I} {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    {k : Fin D → ℝ} {k' : I → Fin D → ℝ} (h1 : ∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ))
    (h2 : Tendsto k' l (𝓝 k)) :
    ∃ A : I → Matrix (Q) (Q) ℂ, (∀ i, IsUnit (A i).det) ∧
      Tendsto (fun i ↦ (A i)⁻¹ *
        (blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) * A i) l (𝓝 (M fun μ ↦ k μ)) := by
  classical
  -- choose the best similarity up to `1 / P`
  let err : I → Matrix (Q) (Q) ℂ → ℝ := fun i A ↦
    ∑ q, ∑ q', ‖(A⁻¹ * (blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) * A -
      M fun μ ↦ k' i μ) q q'‖
  have hne : ∀ i, ∃ A, IsUnit A.det ∧ ∀ B, IsUnit B.det → err i A ≤ err i B + 1 / P i := fun i ↦ by
    have hpos : (0 : ℝ) < 1 / P i := one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos (P i)))
    let S : Set ℝ := err i '' {A | IsUnit A.det}
    have hS : S.Nonempty := ⟨_, 1, by simp, rfl⟩
    have hSb : BddBelow S := ⟨0, by
      rintro _ ⟨A, -, rfl⟩
      exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun q' _ ↦ norm_nonneg _⟩
    obtain ⟨_, ⟨A, hA, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hS hpos
    exact ⟨A, hA, fun B hB ↦ hlt.le.trans (by gcongr; exact csInf_le hSb ⟨B, hB, rfl⟩)⟩
  choose A hA hmin using hne
  refine ⟨A, hA, ?_⟩
  have h3 : Tendsto (fun i ↦ err i (A i)) l (𝓝 0) := by
    have h4 : Tendsto (fun i ↦ (1 : ℝ) / P i) l (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hP).const_div_atTop _
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set n : ℝ := (Fintype.card Q : ℝ) with hn
    obtain ⟨L₀, hL₀⟩ := hM.limit (δ := ε / (4 * (n ^ 2 + 1))) (by positivity)
    filter_upwards [hP.eventually_ge_atTop L₀, h4.eventually_lt_const (half_pos hε)] with i hi hi'
    obtain ⟨B, hB, hB'⟩ := hL₀ (h5 i) hi (h i) _ (ofReal_mem_momentumStrip (k' i)) (h1 i)
    have h6 : err i B ≤ ε / 4 := by
      refine (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun q' _ ↦ hB' q q').trans ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← hn,
        ← mul_assoc, ← pow_two, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg n]
    have h7 : 0 ≤ err i (A i) :=
      Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun q' _ ↦ norm_nonneg _
    rw [dist_zero_right, Real.norm_of_nonneg h7]
    linarith [hmin i B hB]
  have h8 : Tendsto (fun i ↦ M fun μ ↦ k' i μ) l (𝓝 (M fun μ ↦ k μ)) :=
    (hM.continuous.tendsto k).comp h2
  have h9 : Tendsto (fun i ↦ (A i)⁻¹ * (blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) *
      A i - M fun μ ↦ k' i μ) l (𝓝 0) :=
    tendsto_pi_nhds.2 fun q ↦ tendsto_pi_nhds.2 fun q' ↦ squeeze_zero_norm (fun i ↦
      (Finset.single_le_sum (f := fun q' ↦ ‖((A i)⁻¹ * (blochMatrix (t i) (fun μ ↦ k' i μ) -
        (E i 0 : ℂ) • 1) * A i - M fun μ ↦ k' i μ) q q'‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ q')).trans
        (Finset.single_le_sum (f := fun q ↦ ∑ q', ‖((A i)⁻¹ * (blochMatrix (t i)
          (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) * A i - M fun μ ↦ k' i μ) q q'‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ q))) h3
  simpa using h9.add h8

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **Real momenta as limits of momenta of the tori.** Along every sequence of bands of tori whose
periods tend to infinity there are momenta `k_i` of the tori with the limit `k`, matrices that are
similar to `ε_i(k_i) - E_0` with the limit `M(k)`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) {I : Type*} {l : Filter I} {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (k : Fin D → ℝ) :
    ∃ (k' : I → Fin D → ℝ) (A : I → Matrix (Q) (Q) ℂ),
      (∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ)) ∧ Tendsto k' l (𝓝 k) ∧
      (∀ i, IsUnit (A i).det) ∧ Tendsto (fun i ↦ (A i)⁻¹ *
        (blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) * A i) l (𝓝 (M fun μ ↦ k μ)) := by
  obtain ⟨k', h1, h2⟩ := exists_tendsto_isTorusMomentum hP k
  obtain ⟨A, hA, hA'⟩ := hM.exists_tendsto_of_momenta hP h5 h h1 h2
  exact ⟨k', A, h1, h2, hA, hA'⟩

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The first-order bound for a torus extends to a common strip of complex momenta. -/
theorem IsLinkBasis.IsCovariantBand.norm_blochMatrix_sub_first_le_of_strip
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {m : ℕ} {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    {k : Fin D → ℂ} (hk : k ∈ momentumStrip (1 / 4 / 2)) (q q' : Q) :
    ‖(blochMatrix t k - (E 0 : ℂ) • 1 - ((4 * a * c : ℝ) : ℂ) • 1) q q'‖ ≤
      K * θ * distanceSum D (1 / 4 / 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h2 := norm_blochMatrix_sub_le (t := t) (M := K * θ) (c := 1 / 4)
    (e := ((E 0 + 4 * a * c : ℝ) : ℂ)) (by norm_num) (fun j j' ↦ by
      have h2 := h.norm_sub_le j j'
      rw [one_div_mul_eq_div (4 : ℝ)]
      convert h2) (k := k) (le_of_lt hk) q q'
  refine (le_of_eq (congrArg norm ?_)).trans h2
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · push_cast
    ring
  · ring

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- On a torus the matrix `ε(k) - E_0` is `4 a c` up to the first order. -/
theorem IsLinkBasis.IsCovariantBand.norm_blochMatrix_sub_first_le {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {m : ℕ} {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) (q q' : Q) :
    ‖(blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1 - ((4 * a * c : ℝ) : ℂ) • 1) q q'‖ ≤
      K * θ * distanceSum D (1 / 4 / 2) := by
  exact h.norm_blochMatrix_sub_first_le_of_strip hL (k := fun μ ↦ (k μ : ℂ))
    (by simp [momentumStrip]) q q'

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- Along every sequence of bands of tori whose periods tend to infinity, and for momenta `k_i` of
the tori with the limit `k`, the Hermitian matrices `ε_i(k_i) - E_0` converge along an ultrafilter
to a matrix with the characteristic polynomial of `M(k)`. If the matrices of the tori are known up
to an error `ε`, for a continuous function `S` of the momentum, then so is the limit. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_isHermitian_of_approx
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) {I : Type*}
    {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    {k : Fin D → ℝ} {k' : I → Fin D → ℝ} (hk' : ∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ))
    (hk'' : Tendsto k' l (𝓝 k)) {S : (Fin D → ℝ) → Matrix Q Q ℂ} (hS : Continuous S) {ε : ℝ}
    (h1 : ∀ i q q', ‖(blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1 - S (k' i)) q q'‖ ≤ ε) :
    ∃ (U : Ultrafilter I) (N : Matrix Q Q ℂ), ↑U ≤ l ∧
      Tendsto (fun i ↦ blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) U (𝓝 N) ∧
      N.IsHermitian ∧ N.charpoly = (M fun μ ↦ k μ).charpoly ∧ ∀ q q', ‖(N - S k) q q'‖ ≤ ε := by
  classical
  let N : I → Matrix Q Q ℂ := fun i ↦ blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1
  have hN : ∀ i, (N i).IsHermitian := fun i ↦
    (isHermitian_blochMatrix (h i).isHermitian (h i).shift_matrix fun μ ↦ Complex.ofReal_im _).sub
        (Matrix.isHermitian_one.smul (Complex.conj_ofReal (E i 0)))
  have hR : ∀ i q q', ‖N i q q'‖ ≤ K * θ * distanceSum D (1 / 4 / 2) + |4 * a * c| :=
      fun i q q' ↦ by
    have h2 := (h i).norm_blochMatrix_sub_first_le (h5 i) (k' i) q q'
    have h3 : N i q q' = (blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1 -
        ((4 * a * c : ℝ) : ℂ) • 1) q q' + (((4 * a * c : ℝ) : ℂ) • (1 : Matrix Q Q ℂ)) q q' := by
      rw [Matrix.sub_apply _ (((4 * a * c : ℝ) : ℂ) • 1), sub_add_cancel]
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add h2 ?_)
    rw [Matrix.smul_apply, Matrix.one_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    split_ifs <;> simp
  obtain ⟨A, hA, hlim⟩ := hM.exists_tendsto_of_momenta hP h5 h hk' hk''
  obtain ⟨U, N₀, hU, h2, h3, h4⟩ := exists_hermitian_limit hN hR hA hlim
  refine ⟨U, N₀, hU, h2, h3, h4, fun q q' ↦ ?_⟩
  have h7 : Tendsto (fun i ↦ (N i - S (k' i)) q q') U (𝓝 ((N₀ - S k) q q')) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (h2.sub ((hS.tendsto k).comp (hk''.mono_left hU))) q) q'
  exact le_of_tendsto h7.norm (.of_forall fun i ↦ h1 i q q')

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **At a real momentum `M(k)` has the characteristic polynomial of a Hermitian matrix**, which is
known up to an error `ε` if the matrices of the tori are. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_isHermitian_of_approx
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {S : (Fin D → ℝ) → Matrix Q Q ℂ} (hS : Continuous S) {ε : ℝ}
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
        ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ q q',
          ‖(blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1 - S k) q q'‖ ≤ ε) (k : Fin D → ℝ) :
    ∃ N : Matrix Q Q ℂ, N.IsHermitian ∧ N.charpoly = (M fun μ ↦ k μ).charpoly ∧
      ∀ q q', ‖(N - S k) q q'‖ ≤ ε := by
  choose m Ψ E Φ t lam h h1 using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP := tendsto_add_atTop_nat 5
  obtain ⟨k', hk', hk''⟩ := exists_tendsto_isTorusMomentum hP k
  obtain ⟨-, N, -, -, h2, h3, h4⟩ := hM.exists_tendsto_isHermitian_of_approx hP
    (fun i ↦ by omega) h hk' hk'' hS fun i ↦ h1 i _ (hk' i)
  exact ⟨N, h2, h3, h4⟩

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **At a real momentum `M(k)` has the characteristic polynomial of a Hermitian matrix.** -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_isHermitian
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) :
    ∃ N : Matrix Q Q ℂ, N.IsHermitian ∧ N.charpoly = (M fun μ ↦ k μ).charpoly := by
  obtain ⟨N, h1, h2, -⟩ := hM.exists_isHermitian_of_approx
    (S := fun _ ↦ ((4 * a * c : ℝ) : ℂ) • 1) continuous_const
    (ε := K * θ * distanceSum D (1 / 4 / 2)) (fun L _ hL ↦ by
      obtain ⟨m, Ψ, E, Φ, t, lam, h⟩ := hband L hL
      exact ⟨m, Ψ, E, Φ, t, lam, h, fun k _ q q' ↦ h.norm_blochMatrix_sub_first_le hL k q q'⟩) k
  exact ⟨N, h1, h2⟩

end Consequences

end Limit

end YangMills

end LGT

end
