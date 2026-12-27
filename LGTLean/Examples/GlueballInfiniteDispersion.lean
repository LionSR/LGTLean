/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSquareLattice
import LGTLean.Models.YangMills.GlueballInfiniteMatrix

/-!
# The dispersion relation of the glueball of `SU(2)` in two dimensions in infinite volume

On the square lattice with periods `L`, at strong coupling and with one coupling `β` for all
plaquettes, let `ε_L(k)` be the energy of one glueball with the momentum `k`, and `E_0(L)` the
energy of the ground state. Then `ε_L(k) - E_0(L)` converges for `L → ∞`, uniformly in the momenta
of the tori, to a function `F(k)`, which is holomorphic in a strip around the real momenta and has
its minimum over them at `k = 0`
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.isInfiniteDispersion`,
`LGT.YangMills.IsLinkBasis.IsInfiniteDispersion.minimum`).

In two dimensions there is one pair of directions, and `F(k)` is the element of the matrix `M(k)` of
the size one of `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`. The bounds for `F(k)` at real
momenta are the limits of those of the tori (`LGT.YangMills.IsLinkBasis.IsSquareDispersion`), whose
momenta are dense in the limit.

That the values of `F` at real momenta belong to the spectrum of the Hamiltonian of the infinite
system is a case of the statement for all dimensions in `LGTLean/Examples/GlueballSpectrum.lean`.
The final statement (`LGT.YangMills.exists_glueball_dispersion_infinite`) is in
`LGTLean/Examples/GlueballIsolated.lean`.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Limit

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {β : ℂ} {a θ K g ρ : ℝ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    (fun k ↦ C k.1) o c}

variable (hb β a θ K g) in
/-- **The dispersion relation `F` of the glueball in infinite volume**: the excitation energy above
the ground state as a function of the momentum, for the coupling `β` of all plaquettes of the square
lattice. The constants `K` and `g` are those of the bands of the tori, and `h` stands for
`(2 Re β)² / (21 a)`. -/
structure IsLinkBasis.IsInfiniteDispersion (K' : ℝ) (F : (Fin 2 → ℂ) → ℂ) : Prop where
  /-- `F` is holomorphic for `|Im k_1| + |Im k_2| < 1 / 16`. -/
  differentiableOn : DifferentiableOn ℂ F (momentumStrip (1 / 16))
  /-- `F` has the periods `2 π`. -/
  periodic : ∀ k (n : Fin 2 → ℤ), F (fun μ ↦ k μ + 2 * Real.pi * n μ) = F k
  /-- `F(k)` is real for real `k`. -/
  im_eq_zero : ∀ k : Fin 2 → ℝ, (F fun μ ↦ k μ).im = 0
  /-- **`F` is the limit of the dispersion relations of the tori**: `|ε_L(k) - E_0 - F(k)| ≤ δ` for
  all momenta `k` of all tori of large period `L`, whatever the bases `Ψ` and `Φ` of the band. -/
  limit : ∀ δ > 0, ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J)}
    {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J)}
    {t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ} {lam : (Fin 2 → ZMod L) → ℂ},
    5 ≤ L → L₀ ≤ L → hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam →
      ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum L k →
        ‖glueballEnergy t k - (E 0 : ℂ) - F k‖ ≤ δ
  /-- `|F(k) - 3 a| ≤ K' θ`. -/
  norm_sub_le : ∀ k ∈ momentumStrip (1 / 16), ‖F k - ((3 * a : ℝ) : ℂ)‖ ≤ K' * θ
  /-- **The mass to the second order**: `|F(0) - (3 a + (3 / 35) (2 Re β)² / a)| ≤ K' θ³ / a²`. -/
  norm_mass_sub_le : ‖F 0 - ((3 * a + 3 / 35 * ((2 * β.re) ^ 2 / a) : ℝ) : ℂ)‖ ≤
    K' * (θ ^ 3 / a ^ 2)
  /-- `F(k) - F(0)` is `2 h (2 - cos k_1 - cos k_2)` up to a relative error of the order `θ / a`, if
  `|Re β|` is of the order `θ`. -/
  abs_sub_zero_le : ∀ k : Fin 2 → ℝ, |(F fun μ ↦ k μ).re - (F 0).re -
    2 * ((2 * β.re) ^ 2 / (21 * a)) * (2 - Real.cos (k 0) - Real.cos (k 1))| ≤
      K' * (θ ^ 3 / a ^ 2) * (2 - Real.cos (k 0) - Real.cos (k 1))

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- The dispersion relation in infinite volume, from the bands of tori whose periods tend to
infinity. -/
private theorem abs_sub_zero_le_of_limit {I : Type*} {l : Filter I} [l.NeBot] {e : I → (Fin 2 → ℂ) →
    ℂ} {F : (Fin 2 → ℂ) → ℂ} {k : Fin 2 → ℝ} {k' : I → Fin 2 → ℝ} {A B : ℝ}
    (hk : Tendsto k' l (𝓝 k)) (hF : Tendsto (fun i ↦ e i fun μ ↦ k' i μ) l (𝓝 (F fun μ ↦ k μ)))
    (h0 : Tendsto (fun i ↦ e i 0) l (𝓝 (F 0)))
    (h : ∀ i, |(e i fun μ ↦ k' i μ).re - (e i 0).re -
      A * (2 - Real.cos (k' i 0) - Real.cos (k' i 1))| ≤
        B * (2 - Real.cos (k' i 0) - Real.cos (k' i 1))) :
    |(F fun μ ↦ k μ).re - (F 0).re - A * (2 - Real.cos (k 0) - Real.cos (k 1))| ≤
      B * (2 - Real.cos (k 0) - Real.cos (k 1)) := by
  have h1 : ∀ μ, Tendsto (fun i ↦ Real.cos (k' i μ)) l (𝓝 (Real.cos (k μ))) := fun μ ↦
    (Real.continuous_cos.tendsto _).comp ((tendsto_pi_nhds.1 hk) μ)
  have h2 := (tendsto_const_nhds (x := (2 : ℝ)).sub (h1 0)).sub (h1 1)
  have hre : ∀ {f : I → ℂ} {z : ℂ}, Tendsto f l (𝓝 z) → Tendsto (fun i ↦ (f i).re) l (𝓝 z.re) :=
    fun hf ↦ (Complex.continuous_re.tendsto _).comp hf
  exact le_of_tendsto_of_tendsto' (((hre hF).sub (hre h0)).sub (h2.const_mul A)).abs
    (h2.const_mul B) h

instance : Unique (Directions 2) := ⟨⟨squareDirections⟩, eq_squareDirections⟩

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- A change of the basis does nothing to a matrix of the size one. -/
theorem inv_mul_mul_apply_square {A : Matrix (Directions 2) (Directions 2) ℂ} (hA : IsUnit A.det)
    (B : Matrix (Directions 2) (Directions 2) ℂ) : A⁻¹ * B * A = B := by
  have h1 : A⁻¹ * B = B * A⁻¹ := by
    ext q q'
    rw [Subsingleton.elim q' q, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
      Fintype.sum_unique, Subsingleton.elim q default, mul_comm]
  rw [h1, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- The spectrum of a matrix of the size one. -/
theorem mem_spectrum_square_iff {B : Matrix (Directions 2) (Directions 2) ℂ} {z : ℂ} :
    z ∈ spectrum ℂ B ↔ z = B squareDirections squareDirections := by
  rw [mem_spectrum_iff_det, Matrix.det_unique, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_eq_zero, eq_comm]
  rfl

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The dispersion relation in infinite volume** is the matrix `M(k)` of the size one. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.isInfiniteDispersion
    {M : (Fin 2 → ℂ) → Matrix (Directions 2) (Directions 2) ℂ}
    (hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g (blochConstant K 2) M)
    (ha : 0 < a) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    hb.IsInfiniteDispersion β a θ K g (dispersionConstant K)
      fun k ↦ M k squareDirections squareDirections := by
  classical
  have hD : 0 ≤ distanceSum 2 (1 / 8) := tsum_nonneg fun r ↦ by positivity
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP : Tendsto (fun i : ℕ ↦ i + 5) atTop atTop := tendsto_add_atTop_nat 5
  have hentry : ∀ {L : ℕ} [NeZero L] (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ)
      (E₀ : ℝ) (k : Fin 2 → ℂ), (blochMatrix t k - (E₀ : ℂ) • 1) squareDirections
        squareDirections = glueballEnergy t k - E₀ := fun t E₀ k ↦ by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  have hlim : ∀ δ > 0, ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J)}
      {t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ} {lam : (Fin 2 → ZMod L) → ℂ},
      5 ≤ L → L₀ ≤ L → hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam →
        ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum L k →
          ‖glueballEnergy t k - (E 0 : ℂ) - M k squareDirections squareDirections‖ ≤ δ :=
    fun δ hδ ↦ by
      obtain ⟨L₀, H⟩ := hM.limit hδ
      refine ⟨L₀, fun {L} _ {m Ψ E Φ t lam} hL hL₀ h k hk hk' ↦ ?_⟩
      obtain ⟨A, hA, h1⟩ := H hL hL₀ h.toIsCovariantBand k hk hk'
      have h2 := h1 squareDirections squareDirections
      rwa [inv_mul_mul_apply_square hA, Matrix.sub_apply, hentry] at h2
  let e : ℕ → (Fin 2 → ℂ) → ℂ := fun i k ↦ glueballEnergy (t i) k - (E i 0 : ℂ)
  have hlim' : ∀ δ > 0, ∀ᶠ i in atTop, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (i + 5) k →
      ‖e i k - M k squareDirections squareDirections‖ ≤ δ := fun δ hδ ↦ by
    obtain ⟨L₀, H⟩ := hlim δ hδ
    exact (eventually_ge_atTop L₀).mono fun i hi k hk hk' ↦
      H (by omega) (by omega) (h i) k hk hk'
  have hF := hM.differentiableOn squareDirections squareDirections
  have hz : Tendsto (fun i ↦ e i 0) atTop (𝓝 (M 0 squareDirections squareDirections)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    filter_upwards [hlim' (δ / 2) (by positivity)] with i hi
    rw [dist_eq_norm]
    exact (hi 0 (by simp [momentumStrip]) (isTorusMomentum_zero _)).trans_lt (by linarith)
  refine ⟨hF, fun k n ↦ by rw [hM.periodic], fun k ↦ ?_, hlim, fun k hk ↦ ?_, ?_, fun k ↦ ?_⟩
  · obtain ⟨k', -, -, h3⟩ := exists_tendsto_of_uniform hP hF hlim' k
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h3)
      (tendsto_const_nhds.congr fun i ↦ ?_)
    change 0 = (glueballEnergy _ _ - _).im
    rw [Complex.sub_im, (h i).energy_im fun μ ↦ Complex.ofReal_im _, Complex.ofReal_im, sub_zero]
  · have h1 := hM.norm_sub_le k hk squareDirections squareDirections
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      (h 0).energy_eq] at h1
    refine h1.trans ?_
    rw [dispersionConstant, blochConstant]
    nlinarith [mul_nonneg (mul_nonneg hK hθ) hD]
  · refine le_of_tendsto (hz.sub_const _).norm (.of_forall fun i ↦ ?_)
    have h4 := ((h i).isSquareDispersion (by omega) hK hθ ha).norm_mass_sub_le
    refine (le_of_eq (congrArg norm ?_)).trans h4
    change glueballEnergy _ 0 - (E i 0 : ℂ) - _ = _
    push_cast
    ring
  · obtain ⟨k', -, h2, h3⟩ := exists_tendsto_of_uniform hP hF hlim' k
    refine abs_sub_zero_le_of_limit (F := fun k ↦ M k squareDirections squareDirections) h2 h3 hz
      fun i ↦ ?_
    have h4 := ((h i).isSquareDispersion (by omega) hK hθ ha).abs_sub_zero_le (k' i)
    simpa only [e, Complex.sub_re, sub_sub_sub_cancel_right] using h4

section Consequences

variable {K' : ℝ} {F : (Fin 2 → ℂ) → ℂ}

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The minimum of the dispersion relation in infinite volume** lies at `k = 0`, and nowhere else
modulo `2 π`. -/
theorem IsLinkBasis.IsInfiniteDispersion.minimum (h : hb.IsInfiniteDispersion β a θ K g K' F)
    (ha : 0 < a) (hs : 21 * K' * θ ^ 3 < 8 * a * β.re ^ 2) (k : Fin 2 → ℝ) :
    (F 0).re ≤ (F fun μ ↦ k μ).re ∧
      ((F fun μ ↦ k μ).re = (F 0).re → ∀ μ, Real.cos (k μ) = 1) := by
  have h1 : 0 < 2 * ((2 * β.re) ^ 2 / (21 * a)) - K' * (θ ^ 3 / a ^ 2) := by
    have h2 : 2 * ((2 * β.re) ^ 2 / (21 * a)) - K' * (θ ^ 3 / a ^ 2) =
        1 / (21 * a ^ 2) * (8 * a * β.re ^ 2 - 21 * K' * θ ^ 3) := by
      field_simp
      ring
    rw [h2]
    exact mul_pos (by positivity) (sub_pos.2 hs)
  have h2 := (abs_le.1 (h.abs_sub_zero_le k)).1
  have h3 := Real.cos_le_one (k 0)
  have h4 := Real.cos_le_one (k 1)
  have h5 := mul_nonneg h1.le (by linarith : 0 ≤ 2 - Real.cos (k 0) - Real.cos (k 1))
  refine ⟨by linarith, fun h6 ↦ ?_⟩
  have h7 : 2 - Real.cos (k 0) - Real.cos (k 1) = 0 := by
    refine le_antisymm ?_ (by linarith)
    refine le_of_mul_le_mul_left ?_ h1
    linarith
  exact Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The excitation energies of the glueball on large tori** are values of the dispersion relation
in infinite volume at momenta of the torus, up to an arbitrarily small error. -/
theorem IsLinkBasis.IsInfiniteDispersion.exists_energy
    (h : hb.IsInfiniteDispersion β a θ K g K' F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J)}
      {t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ} {lam : (Fin 2 → ZMod L) → ℂ},
      5 ≤ L → L₀ ≤ L → hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam →
        ∀ j : Fin m, ∃ k : Fin 2 → ℝ, IsTorusMomentum L (fun μ ↦ k μ) ∧
          |E j.succ - E 0 - (F fun μ ↦ k μ).re| ≤ δ := by
  obtain ⟨L₀, H⟩ := h.limit δ hδ
  refine ⟨L₀, fun {L} _ {m Ψ E Φ t lam} hL hL₀ hB j ↦ ?_⟩
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨χ, k, hk, hE⟩ := hB.exists_momentum j
  refine ⟨k, ⟨χ, hk⟩, ?_⟩
  have h1 := (Complex.abs_re_le_norm _).trans
    (H hL hL₀ hB _ (ofReal_mem_momentumStrip k) ⟨χ, hk⟩)
  rwa [hE] at h1

end Consequences

end Limit

end YangMills

end LGT

end
