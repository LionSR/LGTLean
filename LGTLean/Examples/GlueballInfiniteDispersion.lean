/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballLimit
import LGTLean.Examples.GlueballSquareLattice
import LGTLean.Reduction.BlochLimit

/-!
# The dispersion relation of the glueball of `SU(2)` in infinite volume

On the square lattice with periods `L`, at strong coupling and with one coupling `β` for all
plaquettes, let `ε_L(k)` be the energy of one glueball with the momentum `k`, and `E_0(L)` the
energy of the ground state. Then `ε_L(k) - E_0(L)` converges for `L → ∞`, uniformly in the momenta
of the tori, to a function `F(k)`, which is holomorphic in a strip around the real momenta and has
its minimum over them at `k = 0` (`LGT.YangMills.exists_glueball_dispersion_infinite`).

*Proof.* Let `g_x` be the projection on the band of the state `tr U_p Ψ_0`, `p` the plaquette at
`x`, and let `y_x = (H - E_0 - 3 a) g_x`. The plane waves `∑_x e^{i k · x} g_x` are eigenvectors, so
`(ε_L(k) - E_0 - 3 a) ∑_x e^{i k · x} ⟨g_0, g_x⟩ = ∑_x e^{i k · x} ⟨g_0, y_x⟩`
(`LGT.YangMills.IsLinkBasis.IsGlueballBand.torusSum_eq`). The scalar products decay exponentially,
uniformly in `L`, and converge for every fixed `x` (`LGT.YangMills.exists_tendsto_projections`), so
both sums converge uniformly (`LGT.exists_dispersion_limit`).

`F` is defined from the finite volumes. That it belongs to the spectrum of the Hamiltonian of the
infinite system is not proved here.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

theorem torusPoint_minRep {P : ℕ} [NeZero P] (w : Fin 2 → ZMod P) :
    torusPoint P (minRep w) = w + torusPoint P 0 := by
  funext j
  simp [torusPoint, minRep, ZMod.coe_valMinAbs, sub_eq_add_neg]

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}
  {t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ} {lam : (Fin 2 → ZMod L) → ℂ}
  {g' y : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}

/-- The scalar products of the created states with the basis of the band are invariant under the
translations. -/
theorem IsLinkBasis.IsGlueballBand.inner_created_shift
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0) (v : Fin 2 → ZMod L)
    (p q : PlaquetteIndex L 2) :
    ⟪Φ (plaquetteShift v p), g' (plaquetteShift v q)⟫_ℂ = ⟪Φ p, g' q⟫_ℂ := by
  have h1 : ∀ p q, ⟪Φ p, g' q⟫_ℂ = ⟪Φ p, hb.loopOperator (orientedSteps q false) (Ψ 0)⟫_ℂ :=
    fun p q ↦ by
      have h2 := hgo q (Φ p) (Submodule.subset_span (Set.mem_range_self p))
      rw [inner_sub_right, sub_eq_zero] at h2
      exact h2.symm
  rw [h1, h1, ← inner_relabelL2 (torusLinkShift v) (Φ p),
    h.shift_basis, hb.relabelL2_loopOperator_shift v q false (h.shift_vacuum v), inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', h.norm_phase]
  simp

/-- **The plane waves of the projections `g'_p`** are multiples of the plane waves of `Φ_p`. -/
theorem IsLinkBasis.IsGlueballBand.exists_planeWave_eq
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0)
    (χ : AddChar (Fin 2 → ZMod L) ℂ) :
    ∃ A : ℂ, ∑ x, χ x • g' (x, squareDirections) = A • ∑ x, χ x • Φ (x, squareDirections) := by
  classical
  have h1 : ∀ x, g' (x, squareDirections) =
      ∑ z, ⟪Φ (z, squareDirections), g' (0, squareDirections)⟫_ℂ •
        Φ (z + x, squareDirections) := fun x ↦ by
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hg' (x, squareDirections))
    have h2 : ∀ p, u p = ⟪Φ p, g' (x, squareDirections)⟫_ℂ := fun p ↦ by
      rw [← hu, h.basis_orthonormal.inner_right_fintype]
    have h3 : (Finset.univ : Finset {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) = {squareDirections} := by
      decide
    rw [← hu, Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.addRight x)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [h3, Finset.sum_singleton, h2]
    have h4 := h.inner_created_shift hgo x (z, squareDirections) (0, squareDirections)
    have h5 : plaquetteShift x ((0 : Fin 2 → ZMod L), squareDirections) =
        (x, squareDirections) := Prod.ext (zero_add x) rfl
    rw [h5] at h4
    rw [← h4]
    rfl
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod L) → ℂ, ∀ x, g' (x, squareDirections) =
      ∑ z, f z • Φ (z + x, squareDirections) := ⟨_, h1⟩
  refine ⟨∑ z, χ (-z) * f z, ?_⟩
  simp_rw [hf, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.smul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight z) fun x ↦
    (χ (-z) * f z) • χ x • Φ (x, squareDirections)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h6 : χ (-z) * χ z = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [Equiv.coe_addRight, smul_smul, smul_smul, add_comm z x, AddChar.map_add_eq_mul]
  congr 1
  linear_combination -(f z * χ x) * h6

/-- **The energy is the quotient of two Fourier sums.** -/
theorem IsLinkBasis.IsGlueballBand.sum_inner_eq
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0)
    (hgy : ∀ p k, y p k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' p k +
      (∑ p : PlaquetteIndex L 2,
        hb.magneticOperator β (hypercubicSquares L 2 p).2.steps) (g' p) k -
          ((E 0 + 3 * a : ℝ) : ℂ) * g' p k)
    {χ : AddChar (Fin 2 → ZMod L) ℂ} {k : Fin 2 → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (u : ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ) :
    ∑ x, χ x * ⟪u, y (x, squareDirections)⟫_ℂ =
      (glueballEnergy t k - ((E 0 + 3 * a : ℝ) : ℂ)) *
        ∑ x, χ x * ⟪u, g' (x, squareDirections)⟫_ℂ := by
  obtain ⟨A, hA⟩ := h.exists_planeWave_eq hg' hgo χ
  have h1 := h.energy_planeWave hk
  have h3 : ∀ (f : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ) z,
      (∑ x, χ x • f (x, squareDirections)) z = ∑ x, χ x * f (x, squareDirections) z :=
    fun f z ↦ by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
  have h2 : ∑ x, χ x • y (x, squareDirections) =
      (glueballEnergy t k - ((E 0 + 3 * a : ℝ) : ℂ)) • ∑ x, χ x • g' (x, squareDirections) := by
    generalize hM : (∑ p : PlaquetteIndex L 2,
      hb.magneticOperator β (hypercubicSquares L 2 p).2.steps) = M at hgy h1
    refine lp.ext (funext fun z ↦ ?_)
    have h4 : (∑ x, χ x • y (x, squareDirections)) z =
        ((∑ e, a * ev (z e) : ℝ) : ℂ) * (∑ x, χ x • g' (x, squareDirections)) z +
          M (∑ x, χ x • g' (x, squareDirections)) z -
            ((E 0 + 3 * a : ℝ) : ℂ) * (∑ x, χ x • g' (x, squareDirections)) z := by
      have h5 : M (∑ x, χ x • g' (x, squareDirections)) z =
          ∑ x, χ x * M (g' (x, squareDirections)) z := by
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul]
        rfl
      rw [h5, h3 y, h3 g', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hgy]
      ring
    rw [h4, hA, map_smul]
    have h6 := h1 z
    generalize ∑ x, χ x • Φ (x, squareDirections) = W at h6 ⊢
    change _ * (A * W z) + A * M W z - _ * (A * W z) = _ * (A * W z)
    linear_combination A * h6
  have h4 := congrArg (fun w ↦ ⟪u, w⟫_ℂ) h2
  simp only [inner_smul_right, inner_sum] at h4
  exact h4

/-- The quotient in terms of the Fourier sums around the point that represents the origin. -/
theorem IsLinkBasis.IsGlueballBand.torusSum_eq
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0)
    (hgy : ∀ p k, y p k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' p k +
      (∑ p : PlaquetteIndex L 2,
        hb.magneticOperator β (hypercubicSquares L 2 p).2.steps) (g' p) k -
          ((E 0 + 3 * a : ℝ) : ℂ) * g' p k)
    {k : Fin 2 → ℂ} (hk : IsTorusMomentum L k) :
    torusSum (P := L) (fun z ↦ ⟪g' (torusPoint L 0, squareDirections),
        y (torusPoint L z, squareDirections)⟫_ℂ) k =
      (glueballEnergy t k - ((E 0 + 3 * a : ℝ) : ℂ)) *
        torusSum (P := L) (fun z ↦ ⟪g' (torusPoint L 0, squareDirections),
          g' (torusPoint L z, squareDirections)⟫_ℂ) k := by
  obtain ⟨χ, hχ⟩ := hk
  have h1 : ∀ f : (Fin 2 → ZMod L) → ℂ, torusSum (P := L) (fun z ↦ f (torusPoint L z)) k =
      χ (-torusPoint L 0) * ∑ x, χ x * f x := fun f ↦ by
    rw [torusSum, ← Equiv.sum_comp (Equiv.addRight (torusPoint L 0)) fun x ↦ χ x * f x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [torusPoint_minRep, ← addChar_eq_exp_momentumPairing hχ, Equiv.coe_addRight, ← mul_assoc,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [add_comm, add_neg_cancel_right]
  rw [h1 fun x ↦ ⟪g' (torusPoint L 0, squareDirections), y (x, squareDirections)⟫_ℂ,
    h1 fun x ↦ ⟪g' (torusPoint L 0, squareDirections), g' (x, squareDirections)⟫_ℂ,
    h.sum_inner_eq hg' hgo hgy hχ]
  ring

omit [μ.IsMulLeftInvariant] [NeZero L] in
/-- The projections of the created states have at most the norm two. -/
theorem IsLinkBasis.norm_projection_le (hΨ : ‖Ψ 0‖ = 1)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0) (p : PlaquetteIndex L 2) :
    ‖g' p‖ ≤ 2 := by
  have h1 : ‖hb.loopOperator (orientedSteps p false) (Ψ 0)‖ ≤ 2 := by
    have h := (hb.loopOperator (orientedSteps p false)).le_of_opNorm_le
      (hb.norm_loopOperator_le _) (Ψ 0)
    rwa [hΨ, mul_one, Fintype.card_fin, Nat.cast_ofNat] at h
  have h2 := hgo p _ (hg' p)
  rw [inner_sub_right, sub_eq_zero] at h2
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (g' p) (hb.loopOperator (orientedSteps p false) (Ψ 0))
  rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
  by_contra! h4
  nlinarith

end Band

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

/-- **The dispersion relations of the tori converge**, uniformly on the momenta of the tori, along
every filter of tori whose periods tend to infinity. -/
theorem exists_limit_glueballEnergy (hR : IsIrrepBasis R b) (hT : IsColourBasis T) {I : Type*}
    {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin 2 → ZMod (P i)) × Fin 2) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, PlaquetteIndex (P i) 2 →
      ConfigL2 ((Fin 2 → ZMod (P i)) × Fin 2) (Σ J, d J × d J)}
    {t : ∀ i, Matrix (PlaquetteIndex (P i) 2) (PlaquetteIndex (P i) 2) ℂ}
    {lam : ∀ i, (Fin 2 → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsGlueballBand (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    (hN : K * (θ / a) * distanceSum 2 (1 / 8) ≤ 1 / 8) :
    ∃ F : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ F (momentumStrip (1 / 16)) ∧
      (∀ k (n : Fin 2 → ℤ), F (fun μ ↦ k μ + 2 * Real.pi * n μ) = F k) ∧
      (∀ k ∈ momentumStrip (1 / 16), ‖F k‖ ≤ 8 * (K * θ * distanceSum 2 (1 / 8))) ∧
      ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (P i) k →
        ‖glueballEnergy (t i) k - ((E i 0 + 3 * a : ℝ) : ℂ) - F k‖ ≤ δ := by
  classical
  have ha := hs.electric_pos
  have hη : 0 ≤ K * (θ / a) := by positivity
  choose ζ g' y hζ hg' hy hgo hgy hS hH using fun i ↦ (h i).projections
  have hconv := fun z ↦ exists_tendsto_projections hR hT hP h5 h hs hg hK hθ hsm hsm' hg' hy hgo
    hgy 0 z squareDirections squareDirections
  choose s₀ hs₀ using fun z ↦ (hconv z).1
  choose h₀ hh₀ using fun z ↦ (hconv z).2
  have hbd := fun i ↦ by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    exact torusSum_inner_bounds (P := P i) (g := fun x ↦ g' i (x, squareDirections))
      (y := fun x ↦ y i (x, squareDirections)) (p := torusPoint (P i)) torusPoint_minRep hη
      (mul_nonneg hK hθ) (hζ i)
      (fun x ↦ IsLinkBasis.norm_projection_le (hb := hb) ((h i).orthonormal.norm_eq_one 0) (hg' i)
        (hgo i) _) hN
      (fun x x' ↦ by simpa using hS i (x, squareDirections) (x', squareDirections))
      (fun x x' ↦ hH i (x, squareDirections) (x', squareDirections))
  refine exists_dispersion_limit hP (C := 4 + K * (θ / a) + K * θ)
    (by positivity) (M := K * θ * distanceSum 2 (1 / 8)) ?_
    (fun i ↦ (hbd i).1) (fun i ↦ (hbd i).2.1) hs₀ hh₀ (fun i ↦ (hbd i).2.2.1)
    (fun i ↦ (hbd i).2.2.2) (ε := fun i k ↦ glueballEnergy (t i) k - ((E i 0 + 3 * a : ℝ) : ℂ))
    fun i k hk ↦ (h i).torusSum_eq (hg' i) (hgo i) (hgy i) hk
  exact mul_nonneg (mul_nonneg hK hθ) (tsum_nonneg fun r ↦ by positivity)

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

variable (hb β a θ K g) in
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
  states : Fin (size + 1) → ConfigL2 ((Fin 2 → ZMod period) × Fin 2) (Σ J, d J × d J)
  /-- the energies `E_k` -/
  energies : Fin (size + 1) → ℝ
  /-- the basis `Φ_p` -/
  basis : PlaquetteIndex period 2 → ConfigL2 ((Fin 2 → ZMod period) × Fin 2) (Σ J, d J × d J)
  /-- the hopping matrix -/
  hopping : Matrix (PlaquetteIndex period 2) (PlaquetteIndex period 2) ℂ
  /-- the phases of the translations -/
  phase : (Fin 2 → ZMod period) → ℂ
  isBand : hb.IsGlueballBand (fun _ ↦ β) a θ K g states energies basis hopping phase

/-- **The dispersion relation in infinite volume** exists, if there are bands of glueballs on all
large tori. -/
theorem IsLinkBasis.exists_isInfiniteDispersion (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    (hN : K * (θ / a) * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ F, hb.IsInfiniteDispersion β a θ K g (dispersionConstant K) F := by
  classical
  let I := TorusBand β a θ K g hb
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
    exact ⟨⟨max N 5, le_max_right _ _, m, Ψ, E, Φ, t, lam, h⟩, hN _ (le_max_left _ _)⟩
  have hI := fun i : I ↦ i.isBand
  obtain ⟨F, hF, hper, hle, hlim⟩ := exists_limit_glueballEnergy hR hT hP h5 hI hs hg hK hθ hsm
    hsm' hN
  let e : I → (Fin 2 → ℂ) → ℂ := fun i k ↦ glueballEnergy i.hopping k - (i.energies 0 : ℂ)
  have hlim' : ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (P i) k →
      ‖e i k - (F k + ((3 * a : ℝ) : ℂ))‖ ≤ δ := fun δ hδ ↦ (hlim δ hδ).mono fun i hi k hk hk' ↦ by
    refine (le_of_eq (congrArg _ ?_)).trans (hi k hk hk')
    push_cast
    ring
  have hF' : DifferentiableOn ℂ (fun k ↦ F k + ((3 * a : ℝ) : ℂ)) (momentumStrip (1 / 16)) :=
    hF.add_const _
  have hz : Tendsto (fun i ↦ e i 0) l (𝓝 (F 0 + ((3 * a : ℝ) : ℂ))) := by
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    filter_upwards [hlim' (δ / 2) (by positivity)] with i hi
    rw [dist_eq_norm]
    exact (hi 0 (by simp [momentumStrip]) (isTorusMomentum_zero _)).trans_lt (by linarith)
  have hD : 0 ≤ distanceSum 2 (1 / 8) := tsum_nonneg fun r ↦ by positivity
  refine ⟨fun k ↦ F k + ((3 * a : ℝ) : ℂ), hF', fun k n ↦ by rw [hper], fun k ↦ ?_,
    fun δ hδ ↦ ?_, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨k', -, -, h3⟩ := exists_tendsto_of_uniform hP hF' hlim' k
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h3)
      (tendsto_const_nhds.congr fun i ↦ ?_)
    change 0 = (glueballEnergy _ _ - _).im
    rw [Complex.sub_im, (hI i).energy_im fun μ ↦ Complex.ofReal_im _, Complex.ofReal_im, sub_zero]
  · obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim' δ hδ)
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
    refine ⟨N, fun {L} _ {m Ψ E Φ t lam} hL hL₀ h k hk hk' ↦ ?_⟩
    exact hsub (a := (⟨L, hL, m, Ψ, E, Φ, t, lam, h⟩ : TorusBand β a θ K g hb)) (hN L hL₀) k hk
      hk'
  · rw [add_sub_cancel_right]
    refine (hle k hk).trans ?_
    rw [dispersionConstant]
    nlinarith [mul_nonneg (mul_nonneg hK hθ) hD]
  · obtain ⟨k', -, h2, h3⟩ := exists_tendsto_of_uniform hP hF' hlim' k
    refine abs_sub_zero_le_of_limit (F := fun k ↦ F k + ((3 * a : ℝ) : ℂ)) h2 h3 hz fun i ↦ ?_
    have h4 := ((hI i).isSquareDispersion (h5 i) hK hθ hs.electric_pos).abs_sub_zero_le (k' i)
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
* `|F(k) - 3 a| ≤ K' θ ≤ a`, and with `h = (2 Re β)² / (21 a)`,
  `|F(k) - F(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³ / a²) (2 - cos k_1 - cos k_2)` for real `k`.
* If `21 K' θ³ < 8 a (Re β)²`, then the minimum of `F` over the real momenta lies at `k = 0`, and
  nowhere else modulo `2 π`. -/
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
        ∃ F : (Fin 2 → ℂ) → ℂ, hb.IsInfiniteDispersion β a θ K g K' F ∧ K' * θ ≤ a ∧
          (21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∀ k : Fin 2 → ℝ,
            (F 0).re ≤ (F fun μ ↦ k μ).re ∧
              ((F fun μ ↦ k μ).re = (F 0).re → ∀ μ, Real.cos (k μ) = 1)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  have hD : 0 < distanceSum 2 (1 / 8) :=
    (summable_distanceSum 2 (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hK' : 0 < dispersionConstant K := by
    rw [dispersionConstant]
    positivity
  have hgap : 0 < min 3 (g / 2) := lt_min three_pos (half_pos hg)
  set x₁ := min x₀ (min (3 / (2560 * Real.exp 1)) (min (g / (2 * K * (3 + g)))
    (min (min 3 (g / 2) / (4 * K)) (1 / dispersionConstant K)))) with hx₁
  have hx₁' : 0 < x₁ := by
    refine lt_min hx₀ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))) <;> positivity
  refine ⟨b, C, o, hb, hR, x₁, K, dispersionConstant K, g, hx₁', hK, hK', hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  have hx : θ / a ≤ x₁ := (div_le_iff₀ ha).2 hθx
  have hx0 : 0 ≤ θ / a := by positivity
  have hθa : θ = θ / a * a := by field_simp
  have e0 : x₁ ≤ x₀ := min_le_left _ _
  have r1 := min_le_right x₀ (min (3 / (2560 * Real.exp 1)) (min (g / (2 * K * (3 + g)))
    (min (min 3 (g / 2) / (4 * K)) (1 / dispersionConstant K))))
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
  · obtain ⟨F, hF⟩ := hb.exists_isInfiniteDispersion (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
      hθ.le (by linarith)
      (by
        have h3 := mul_le_mul_of_nonneg_right e3 ha.le
        rw [bandGap, hθa]
        linarith)
      (by
        rw [dispersionConstant] at e4
        nlinarith [mul_nonneg (mul_nonneg hK.le hx0) hD.le])
      (fun L _ hL ↦ ⟨_, hband L hL⟩)
    refine ⟨F, hF, ?_, hF.minimum ha⟩
    have h3 := mul_le_mul_of_nonneg_right e4 ha.le
    rw [hθa]
    linarith

end YangMills

end LGT

end
