/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballLimit
import LGTLean.Reduction.BlochFrame
import LGTLean.Reduction.BlochMatrixLimit
import LGTLean.Reduction.WavePacket

/-!
# Plane waves of the created states of glueballs

On the torus of the dimension `D` and the period `L` let `g_p` be the projection on the band of the
state `tr U_p Ψ_0`, `p = (x, q)` the plaquette at `x` with the directions and the orientation of the
index `q`, and let `y_p = (H - E_0 - 4 a c) g_p`. The translations permute the `g_p`, up to a phase
of the ground state. At strong coupling the plane waves `∑_x e^{i k · x} g_{(x, q)}`, one for each
`q`, are linearly independent, uniformly in `L` (`LGT.YangMills.norm_planeWave_sq_mem`), and
`H - E_0 - 4 a c` has in them a matrix `N(k)` that is similar to the matrix `ε(k) - E_0 - 4 a c` of
the band (`LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_frame`). The matrix `N(k)` solves the
linear equations `S(k) N(k) = Y(k)` with the Fourier sums `S(k)` and `Y(k)` of the scalar products
`⟨g_0, g_x⟩` and `⟨g_0, y_x⟩` (`LGT.YangMills.torusSum_mul_eq`).
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

theorem torusPoint_minRep {D P : ℕ} [NeZero P] (w : Fin D → ZMod P) :
    torusPoint P (minRep w) = w + torusPoint P 0 := by
  funext j
  simp [torusPoint, minRep, ZMod.coe_valMinAbs, sub_eq_add_neg]

/-- **The linear equations** for the matrix `N` of an operator in the plane waves of vectors `g`. -/
theorem torusSum_mul_eq {D L : ℕ} [NeZero L] {H Q : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype Q] {g y : (Fin D → ZMod L) × Q → H}
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hχ : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) {N : Matrix Q Q ℂ}
    (hN : ∀ q', ∑ x, χ x • y (x, q') = ∑ q, N q q' • ∑ x, χ x • g (x, q)) :
    Matrix.of (fun q q' ↦ torusSum (P := L) (fun z ↦
        ⟪g (torusPoint L 0, q), g (torusPoint L z, q')⟫_ℂ) k) * N =
      Matrix.of fun q q' ↦ torusSum (P := L) (fun z ↦
        ⟪g (torusPoint L 0, q), y (torusPoint L z, q')⟫_ℂ) k := by
  have h1 : ∀ f : (Fin D → ZMod L) → ℂ, torusSum (P := L) (fun z ↦ f (torusPoint L z)) k =
      χ (-torusPoint L 0) * ∑ x, χ x * f x := fun f ↦ by
    rw [torusSum, ← Equiv.sum_comp (Equiv.addRight (torusPoint L 0)) fun x ↦ χ x * f x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [torusPoint_minRep, ← addChar_eq_exp_momentumPairing hχ, Equiv.coe_addRight, ← mul_assoc,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [add_comm, add_neg_cancel_right]
  ext q q'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [h1 fun x ↦ ⟪g (torusPoint L 0, q), y (x, q')⟫_ℂ]
  have h3 : ∀ p, torusSum (P := L) (fun z ↦ ⟪g (torusPoint L 0, q), g (torusPoint L z, p)⟫_ℂ) k =
      χ (-torusPoint L 0) * ∑ x, χ x * ⟪g (torusPoint L 0, q), g (x, p)⟫_ℂ := fun p ↦
    h1 fun x ↦ ⟪g (torusPoint L 0, q), g (x, p)⟫_ℂ
  simp_rw [h3]
  have h2 := congrArg (fun w ↦ ⟪g (torusPoint L 0, q), w⟫_ℂ) (hN q')
  simp only [inner_smul_right, inner_sum] at h2
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

section Band

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {g' y : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

variable (hb dir ori β a θ K Ψ E Φ) in
/-- **The projections `g'_p` of the created states** `tr U_p Ψ_0` on the band of glueballs, with
`y_p = (H - E_0 - 4 a c) g'_p` and the bounds of `LGT.HasLocalizedProjections`. The vectors `g'` and
`y` are determined by these conditions. -/
structure IsLinkBasis.IsCreatedFrame (ζ : ℂ)
    (g' y : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) : Prop where
  half_le_norm : 1 / 2 ≤ ‖ζ‖
  mem_span : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ)
  energy_mem_span : ∀ p, y p ∈ Submodule.span ℂ (Set.range Φ)
  /-- `g'_p` is the projection of `tr U_p Ψ_0`. -/
  inner_sub_eq_zero : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
    ⟪w, hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g' p⟫_ℂ = 0
  /-- `y_p = (H - E_0 - 4 a c) g'_p`. -/
  energy : ∀ p k, y p k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' p k +
    (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) (g' p) k -
        ((E 0 + 4 * a * c : ℝ) : ℂ) * g' p k
  norm_inner_sub_le : ∀ p q, ‖⟪g' p, g' q⟫_ℂ - if p = q then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
    K * (θ / a) * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist p.1 q.1))
  norm_inner_energy_le : ∀ p q, ‖⟪g' p, y q⟫_ℂ‖ ≤
    K * θ * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist p.1 q.1))

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsCovariantBand.exists_isCreatedFrame
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ ζ g' y, hb.IsCreatedFrame dir ori β a θ K Ψ E Φ ζ g' y := by
  obtain ⟨ζ, g', y, h1, h2, h3, h4, h5, h6, h7⟩ := h.projections
  exact ⟨ζ, g', y, h1, h2, h3, h4, h5, fun p q ↦ by convert h6 p q, h7⟩

omit [DecidableEq Q] in
/-- The scalar products of the created states with the basis of the band are invariant under the
translations. -/
theorem IsLinkBasis.IsCovariantBand.inner_created_shift
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g' p⟫_ℂ = 0)
    (v : Fin D → ZMod L)
    (x : Fin D → ZMod L) (p : Q) (y : Fin D → ZMod L) (q : Q) :
    ⟪Φ (x + v, p), g' (y + v, q)⟫_ℂ = ⟪Φ (x, p), g' (y, q)⟫_ℂ := by
  have h1 : ∀ p q, ⟪Φ p, g' q⟫_ℂ =
      ⟪Φ p, hb.loopOperator (orientedSteps (q.1, dir q.2) (ori q.2)) (Ψ 0)⟫_ℂ :=
    fun p q ↦ by
      have h2 := hgo q (Φ p) (Submodule.subset_span (Set.mem_range_self p))
      rw [inner_sub_right, sub_eq_zero] at h2
      exact h2.symm
  rw [h1, h1, ← inner_relabelL2 (torusLinkShift v) (Φ (x, p)), h.shift_basis,
    hb.relabelL2_loopOperator_shift v (y, dir q) (ori q) (h.shift_vacuum v), inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', h.norm_phase]
  simp
  rfl

omit [DecidableEq Q] in
/-- The projections `g'_x` have the same coefficients in the basis `Φ_p`, up to the translation. -/
theorem IsLinkBasis.IsCovariantBand.exists_expansion
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g' p⟫_ℂ = 0) :
    ∃ f : (Fin D → ZMod L) → Matrix (Q) (Q) ℂ, ∀ x q',
      g' (x, q') = ∑ z, ∑ q, f z q q' • Φ (z + x, q) := by
  classical
  refine ⟨fun z ↦ .of fun q q' ↦ ⟪Φ (z, q), g' (0, q')⟫_ℂ, fun x q' ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hg' (x, q'))
  have h2 : ∀ p, u p = ⟪Φ p, g' (x, q')⟫_ℂ := fun p ↦ by
    rw [← hu, h.basis_orthonormal.inner_right_fintype]
  rw [← hu, Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [h2]
  have h4 := h.inner_created_shift hgo x z q 0 q'
  rw [zero_add] at h4
  change _ = ⟪Φ (z, q), g' (0, q')⟫_ℂ • _
  rw [← h4]
  rfl

omit [Fintype Q] [DecidableEq Q] [μ.IsMulLeftInvariant] [NeZero L] in
/-- The projections of the created states have at most the norm `N`. -/
theorem IsLinkBasis.norm_projection_le (hΨ : ‖Ψ 0‖ = 1)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g' p⟫_ℂ = 0)
    (p : (Fin D → ZMod L) × Q) : ‖g' p‖ ≤ Fintype.card n := by
  have h1 : ‖hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0)‖ ≤ Fintype.card n := by
    have h := (hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2))).le_of_opNorm_le
      (hb.norm_loopOperator_le _) (Ψ 0)
    rwa [hΨ, mul_one] at h
  have h2 := hgo p _ (hg' p)
  rw [inner_sub_right, sub_eq_zero] at h2
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (g' p)
    (hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0))
  rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
  by_contra! h4
  have h5 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  nlinarith

/-- The norms of the combinations of the projections, from their scalar products. -/
theorem norm_sum_projections_sq_mem [Fact (1 < L)] {ζ : ℂ} {η r : ℝ} (hη : 0 ≤ η)
    (hζ : 1 / 2 ≤ ‖ζ‖) (hn : ∀ p, ‖g' p‖ ≤ r)
    (hηN : Fintype.card (Q) * (η * distanceSum D (1 / 8)) ≤ 1 / 8)
    (h1 : ∀ p q : (Fin D → ZMod L) × Q,
      ‖⟪g' p, g' q⟫_ℂ - if p = q then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
        η * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist p.1 q.1)))
    (φ : (Fin D → ZMod L) × Q → ℂ) :
    1 / 8 * ∑ p, ‖φ p‖ ^ 2 ≤ ‖∑ p, φ p • g' p‖ ^ 2 ∧
      ‖∑ p, φ p • g' p‖ ^ 2 ≤ (r ^ 2 + 1 + η) * ∑ p, ‖φ p‖ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ((Fin D → ZMod L) × Q) with hQ | ⟨⟨p₀⟩⟩
  · simp
  have h2 := abs_norm_sum_sq_sub_le (g := g') (z := ‖ζ‖ ^ 2) (N := 1 / 8)
    (k := fun p q ↦ η * Real.exp (-(1 / 8 * (hypercubicNeighbours L D).dist p.1 q.1)))
    (fun p q ↦ by
      refine (h1 p q).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hη)
      have : (0 : ℝ) ≤ (hypercubicNeighbours L D).dist p.1 q.1 := Nat.cast_nonneg _
      linarith)
    (fun p q ↦ by rw [SimpleGraph.dist_comm]) (fun p ↦ by
      rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_exp_neg_dist_le (by norm_num) p.1) hη) (Nat.cast_nonneg _)).trans hηN) φ
  have h4 : ‖ζ‖ ^ 2 ≤ r ^ 2 + η := by
    have h5 := h1 p₀ p₀
    rw [ite_eq_left rfl, SimpleGraph.dist_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero,
      mul_one, norm_sub_rev] at h5
    have h6 := norm_le_norm_add_norm_sub' ((‖ζ‖ ^ 2 : ℝ) : ℂ) ⟪g' p₀, g' p₀⟫_ℂ
    have h7 := (norm_inner_le_norm (𝕜 := ℂ) (g' p₀) (g' p₀)).trans
      (mul_le_mul (hn _) (hn _) (norm_nonneg _) ((norm_nonneg _).trans (hn p₀)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h6
    linarith
  have h8 : 0 ≤ ∑ p, ‖φ p‖ ^ 2 := by positivity
  have h9 : 1 / 4 ≤ ‖ζ‖ ^ 2 := by nlinarith
  obtain ⟨h10, h11⟩ := abs_le.1 h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h9 h8]
  · nlinarith [mul_le_mul_of_nonneg_right h4 h8]

omit [DecidableEq Q] in
/-- **The plane waves of the projections are linearly independent**, uniformly in the period. -/
theorem norm_planeWave_sq_mem {B : ℝ}
    (hbd : ∀ φ : (Fin D → ZMod L) × Q → ℂ, 1 / 8 * ∑ p, ‖φ p‖ ^ 2 ≤ ‖∑ p, φ p • g' p‖ ^ 2 ∧
      ‖∑ p, φ p • g' p‖ ^ 2 ≤ B * ∑ p, ‖φ p‖ ^ 2) (χ : AddChar (Fin D → ZMod L) ℂ)
    (u : Q → ℂ) :
    1 / 8 * (Fintype.card (Fin D → ZMod L) * ∑ q, ‖u q‖ ^ 2) ≤
        ‖∑ q, u q • ∑ x, χ x • g' (x, q)‖ ^ 2 ∧
      ‖∑ q, u q • ∑ x, χ x • g' (x, q)‖ ^ 2 ≤
        B * (Fintype.card (Fin D → ZMod L) * ∑ q, ‖u q‖ ^ 2) := by
  have h1 : ∑ p : (Fin D → ZMod L) × Q, (χ p.1 * u p.2) • g' p =
      ∑ q, u q • ∑ x, χ x • g' (x, q) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, mul_comm]
  have h2 : ∑ p : (Fin D → ZMod L) × Q, ‖χ p.1 * u p.2‖ ^ 2 =
      Fintype.card (Fin D → ZMod L) * ∑ q, ‖u q‖ ^ 2 := by
    simp_rw [norm_mul, AddChar.norm_apply, one_mul]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 := hbd fun p ↦ χ p.1 * u p.2
  rwa [h1, h2] at h3

omit [DecidableEq Q] in
theorem eq_zero_of_sum_planeWave {B : ℝ}
    (hbd : ∀ φ : (Fin D → ZMod L) × Q → ℂ, 1 / 8 * ∑ p, ‖φ p‖ ^ 2 ≤ ‖∑ p, φ p • g' p‖ ^ 2 ∧
      ‖∑ p, φ p • g' p‖ ^ 2 ≤ B * ∑ p, ‖φ p‖ ^ 2) (χ : AddChar (Fin D → ZMod L) ℂ)
    (u : Q → ℂ) (hu : ∑ q, u q • ∑ x, χ x • g' (x, q) = 0) : u = 0 := by
  have h2 := (norm_planeWave_sq_mem hbd χ u).1
  rw [hu, norm_zero] at h2
  have h3 : ∑ q, ‖u q‖ ^ 2 ≤ 0 := by
    have h4 : (0 : ℝ) < Fintype.card (Fin D → ZMod L) := Nat.cast_pos.2 Fintype.card_pos
    by_contra! h5
    nlinarith [mul_pos h4 h5]
  funext q
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg ‖u q‖).1
    (le_antisymm h3 (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)) q (Finset.mem_univ q)
  simpa using h4

/-- **The matrix of `H - E_0 - 4 a c` in the plane waves of the projections** is similar to that of
the band. -/
theorem IsLinkBasis.IsCovariantBand.exists_frame
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g' p⟫_ℂ = 0)
    (hgy : ∀ p k, y p k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' p k +
      (∑ p : PlaquetteIndex L D,
        hb.magneticOperator β (hypercubicSquares L D p).2.steps) (g' p) k -
          ((E 0 + 4 * a * c : ℝ) : ℂ) * g' p k) {B : ℝ}
    (hbd : ∀ φ : (Fin D → ZMod L) × Q → ℂ, 1 / 8 * ∑ p, ‖φ p‖ ^ 2 ≤ ‖∑ p, φ p • g' p‖ ^ 2 ∧
      ‖∑ p, φ p • g' p‖ ^ 2 ≤ B * ∑ p, ‖φ p‖ ^ 2)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) :
    ∃ A : Matrix (Q) (Q) ℂ, IsUnit A.det ∧ ∀ q', ∑ x, χ x • y (x, q') =
      ∑ q, (A⁻¹ * (blochMatrix t k - ((E 0 + 4 * a * c : ℝ) : ℂ) • 1) * A) q q' •
        ∑ x, χ x • g' (x, q) := by
  obtain ⟨f, hf⟩ := h.exists_expansion hg' hgo
  exact exists_frame_blochMatrix (d := fun x ↦ ∑ e, a * ev (x e))
    (T := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
    h.basis_eigen h.shift_matrix hf
    (e := ((E 0 + 4 * a * c : ℝ) : ℂ)) (fun p x ↦ hgy p x) hk (eq_zero_of_sum_planeWave hbd χ)

omit [μ.IsMulLeftInvariant] in
/-- **Every energy of the band is an eigenvalue at a real momentum of the torus.** -/
theorem IsLinkBasis.IsCovariantBand.exists_mem_spectrum
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) (j : Fin m) :
    ∃ (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℝ),
      (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) ∧
        (E j.succ : ℂ) ∈ spectrum ℂ (blochMatrix t fun μ ↦ k μ) := by
  classical
  -- the state in the basis of the plaquettes
  have h1 : Ψ j.succ ∈ Submodule.span ℂ (Set.range Φ) := by
    rw [h.span_eq]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
  have h2 : ∀ (χ : AddChar (Fin D → ZMod L) ℂ) q, ⟪∑ y, χ y • Φ (y, q), Ψ j.succ⟫_ℂ =
      ∑ y, χ (-y) * w (y, q) := fun χ q ↦ by
    rw [← hw, sum_inner]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, h.basis_orthonormal.inner_right_fintype, AddChar.map_neg_eq_conj]
  -- one of the plane waves is not orthogonal to it
  obtain ⟨χ, q₀, hχ⟩ : ∃ (χ : AddChar (Fin D → ZMod L) ℂ) (q : Q),
      ⟪∑ y, χ y • Φ (y, q), Ψ j.succ⟫_ℂ ≠ 0 := by
    by_contra! h0
    have h3 : ∀ y₀ q, w (y₀, q) = 0 := fun y₀ q ↦ by
      have h4 : ∑ χ : AddChar (Fin D → ZMod L) ℂ, χ y₀ * ∑ y, χ (-y) * w (y, q) = 0 :=
        Finset.sum_eq_zero fun χ _ ↦ by rw [← h2, h0, mul_zero]
      simp_rw [Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul] at h4
      rw [Finset.sum_comm] at h4
      simp_rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h4
      exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    refine h.orthonormal.ne_zero j.succ ?_
    rw [← hw]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [show p = (p.1, p.2) from rfl, h3, zero_smul]
  have hk : ∀ μ, χ (Pi.single μ 1) =
      Complex.exp (Complex.I * (((χ (Pi.single μ 1)).arg : ℝ) : ℂ)) := fun μ ↦ by
    have h3 := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single μ 1))
    rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h3
    rw [mul_comm, h3]
  refine ⟨χ, fun μ ↦ (χ (Pi.single μ 1)).arg, hk, ?_⟩
  set ε := blochMatrix t fun μ ↦ (((χ (Pi.single μ 1)).arg : ℝ) : ℂ) with hε
  have hεH : ε.IsHermitian := isHermitian_blochMatrix h.isHermitian
    h.shift_matrix fun μ ↦ Complex.ofReal_im _
  set u : Q → ℂ := fun q ↦ ⟪∑ y, χ y • Φ (y, q), Ψ j.succ⟫_ℂ with hu
  have h5 : ∀ q, (ε *ᵥ u) q = E j.succ * u q := fun q ↦ by
    have hTs : IsSelfAdjoint (∑ p : PlaquetteIndex L D,
        hb.magneticOperator β (hypercubicSquares L D p).2.steps) :=
      isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
    have h3 := LGT.energy_planeWave (d := fun x : (Fin D → ZMod L) × Fin D → κ ↦ ∑ e, a * ev (x e))
      (T := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (Φ := Φ) (t := t) h.basis_eigen h.shift_matrix χ q
    have h4 := inner_energy_comm
      (d := fun x : (Fin D → ZMod L) × Fin D → κ ↦ ∑ e, a * ev (x e)) hTs
      (v := ∑ y, χ y • Φ (y, q)) (w := Ψ j.succ) (z := ∑ p, ε p q • ∑ y, χ y • Φ (y, p))
      (z' := (E j.succ : ℂ) • Ψ j.succ) (fun x ↦ by
        rw [h3 x, lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← blochMatrix_eq_of_addChar t hk p q]
        rfl) fun x ↦ (h.eigen j.succ x).symm
    rw [sum_inner, inner_smul_right] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ε q p * u p = _
    rw [inner_smul_left, ← hεH.apply q p]
    rfl
  refine mem_spectrum_iff_det.2 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, fun h0 ↦
    hχ (congrFun h0 q₀), ?_⟩)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact funext h5

end Band

end YangMills

end LGT

end
