/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballProjections
import LGTLean.Reduction.LimitVectors

/-!
# The created states of glueballs on larger and larger tori

For `SU(2)` at strong coupling, with one coupling `β` for all plaquettes, let `g_p` be the
projection of `tr U_p Ψ_0` on the band of glueballs of the torus of period `P`. For fixed plaquettes
of `ℤ^D` the numbers `⟨g_p, g_q⟩` and `⟨g_p, (H - E_0 - 3 a) g_q⟩` converge for `P → ∞`
(`LGT.YangMills.exists_tendsto_projections`). Finite combinations of the `g_p` that are approximate
eigenvectors of `H - E_0` on all large tori give approximate eigenvectors of the Hamiltonian of the
infinite lattice (`LGT.YangMills.exists_mem_graph_of_projections`).

The proof compares no two volumes: the vectors `g_p` are approximated by local operators on the
ground states, uniformly in `P` (`LGT.IsAsymptoticallyLocal.band_projection`), and the ground states
converge on the local operators.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The corner of the box in `ℤ^D` that represents the torus of period `P`, with the origin in the
middle. -/
def torusCorner (P D : ℕ) : Fin D → ℤ := fun _ ↦ -((P / 2 : ℕ) : ℤ)

/-- The point of the torus of period `P` that represents the point `z` of `ℤ^D`. -/
def torusPoint (P : ℕ) {D : ℕ} (z : Fin D → ℤ) : Fin D → ZMod P :=
  fun j ↦ ((z j - torusCorner P D j : ℤ) : ZMod P)

theorem eventually_inBox_torusCorner {I : Type*} {l : Filter I} {P : I → ℕ} {D : ℕ}
    (hP : Tendsto P l atTop) (y : Fin D → ℤ) (m : ℕ) :
    ∀ᶠ i in l, InBox (torusCorner (P i) D) (P i) m y := by
  filter_upwards [hP.eventually_ge_atTop (2 * (Finset.univ.sup fun j ↦ (y j).natAbs) + 2 * m + 2)]
    with i hi j
  have h1 : (y j).natAbs ≤ Finset.univ.sup fun j ↦ (y j).natAbs :=
    Finset.le_sup (f := fun j ↦ (y j).natAbs) (Finset.mem_univ j)
  simp only [torusCorner]
  omega

/-- The coordinates of the point that represents `z`. -/
theorem torusCorner_add_val {P D : ℕ} [NeZero P] {z : Fin D → ℤ} {m : ℕ}
    (h : InBox (torusCorner P D) P m z) (j : Fin D) :
    torusCorner P D j + ((torusPoint P z j).val : ℤ) = z j := by
  have h1 := h j
  have h2 : ((torusPoint P z j).val : ℤ) = z j - torusCorner P D j := by
    rw [torusPoint, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2]
  ring

/-- **The plaquette of the torus that represents a plaquette of `ℤ^D`.** -/
theorem map_steps_torusPoint {P D : ℕ} [NeZero P] {z : Fin D → ℤ}
    (h : InBox (torusCorner P D) P 1 z) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    (hypercubicSquares P D (torusPoint P z, q)).2.steps.map
      (Prod.map (torusLinkEmb (torusCorner P D) P) id) = intPlaquetteSteps z q.val.1 q.val.2 := by
  have h1 := torusCorner_add_val h
  rw [map_steps_hypercubicSquares]
  · exact congrArg (intPlaquetteSteps · q.val.1 q.val.2) (funext h1)
  · have h2 := h1 q.val.1
    have h3 := h q.val.1
    dsimp only
    omega
  · have h2 := h1 q.val.2
    have h3 := h q.val.2
    dsimp only
    omega

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {D : ℕ} {β : ℂ} {a θ K g ρ : ℝ}

/-- **The ground state among all states on a torus**, its unitary group, and its phase relative to
the state `Ψ_0` of the band of glueballs. -/
theorem IsLinkBasis.IsGlueballBand.exists_groundVector {L : ℕ} [NeZero L] (hL : 5 ≤ L) {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : K * θ < 3 * a) :
    ∃ (Ω : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)) (z : ℂ)
      (U : UnitaryFlow ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)),
      IsGroundVector (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D))
        (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D) fun _ ↦ β)
          (E 0) Ω ∧ ‖z‖ = 1 ∧ linkFunctions o (Fin D → ZMod L) _ Ω = z • Ψ 0 ∧
      IsGeneratedBy (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) U
        (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D)
          fun _ ↦ β) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have ha := hs.electric_pos
  obtain ⟨E₀, Ω, hΩ⟩ := hb.exists_isGroundVector (Λ := hypercubicTorus L D)
    (plaq := hypercubicSquares L D) (β := fun _ ↦ β) (a := fun _ ↦ a) hs.gap_pos.le fun _ ↦ ha
  obtain ⟨U, hU, -⟩ := (isDiagonalAddTerms_couplingHamiltonian (Λ := hypercubicTorus L D)
    (noMatterBasis (Fin D → ZMod L)) μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup (noMatter (Fin D → ZMod L) (specialUnitaryHom (Fin 2)))
    (fun _ ↦ β) (hypercubicSquares L D) hb.haarInner_eq hb.casimir_eq
    fun _ ↦ a).existsUnique_isGeneratedBy
  have h1 : K * (θ / a) < 1 := by
    rw [mul_div_assoc', div_lt_one ha]
    have h2 := mul_le_mul_of_nonneg_left hsm ha.le
    have h3 : a * (K * (θ / a) * (3 + g)) = K * θ * (3 + g) := by
      field_simp
    rw [h3] at h2
    nlinarith
  obtain ⟨hE, z, hz, hΩz⟩ := hb.exists_phase_groundVector hs length_hypercubicSquares_le
    card_filter_mem_links_hypercubicSquares_le hΩ hT h.mem_invariantLinks h.orthonormal h.eigen
    h.gap (fun i hi ↦ by
      have h2 := (abs_le.1 (h.energy i hi)).1
      linarith) (by
      have : 0 < (1 - K * (θ / a)) * (a * (3 + g)) := mul_pos (by linarith) (by positivity)
      linarith)
  exact ⟨Ω, z, U, hE ▸ hΩ, hz, hΩz, hU⟩

section Family

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)] {m : I → ℕ}
  {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) κ}
  {E : ∀ i, Fin (m i + 1) → ℝ}
  {Φ : ∀ i, PlaquetteIndex (P i) D → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) κ}
  {t : ∀ i, Matrix (PlaquetteIndex (P i) D) (PlaquetteIndex (P i) D) ℂ}
  {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}

/-- The vectors of the local operators on the ground states of the tori. -/
def torusVector (o : κ) (P : I → ℕ) [∀ i, NeZero (P i)]
    (Ω : ∀ i, ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)) (i : I) :
    localOperators D κ →ₗ[ℂ]
      ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ) :=
  localVector o (torusLinkEmb (torusCorner (P i) D) (P i)) (Ω i)

/-- A Wilson loop around a plaquette of `ℤ^D`, as a local operator. -/
def IsLinkBasis.localPlaquette (hb : IsLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup T b ev o c) (x : Fin D → ℤ)
    (q : {μν : Fin D × Fin D // μν.1 < μν.2}) : localOperators D κ :=
  ⟨hb.loopOperator (intPlaquetteSteps x q.val.1 q.val.2), mem_localOperators.2
    ⟨_, hb.loopOperator_mem fun _ ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)⟩⟩

omit [DecidableEq ι'] in
/-- **The projections of the created states are asymptotically local**, and so are their images
under `H - E_0 - 3 a`. The local operators are given by an arbitrary common core that contains the
created states `tr U_p Ω`. -/
theorem IsLinkBasis.IsGlueballBand.isAsymptoticallyLocal
    (h : ∀ i, hb.IsGlueballBand (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    {Ω : ∀ i, ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)}
    {z : I → ℂ}
    {U : ∀ i, UnitaryFlow
      ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)}
    (hΩ : ∀ i, IsGroundVector (pureBasis b (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D))
      (pureHamiltonian T (hypercubicTorus (P i) D) (fun _ ↦ a) (hypercubicSquares (P i) D)
        fun _ ↦ β) (E i 0) (Ω i))
    (hΩz : ∀ i, linkFunctions o (Fin D → ZMod (P i)) _ (Ω i) = z i • Ψ i 0)
    (hU : ∀ i, IsGeneratedBy (pureBasis b (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D))
      (U i) (pureHamiltonian T (hypercubicTorus (P i) D) (fun _ ↦ a) (hypercubicSquares (P i) D)
        fun _ ↦ β))
    (hF : ∀ r : ℝ, ∀ hr : r ≠ 0, ∀ i, ∀ w ∈ (invariantLinks b (hypercubicTorus (P i) D)).comap
      (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap,
        (((U i).rotate (E i 0)).rotate (3 * a)).isSelfAdjoint_generator.resolventI hr w ∈
          (invariantLinks b (hypercubicTorus (P i) D)).comap
            (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).toLinearMap)
    {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    {v : ∀ i, 𝒜 →ₗ[ℂ] ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)}
    (hc : ∀ r : ℝ, r ≠ 0 →
      IsLocalCore l v (fun i ↦ (((U i).rotate (E i 0)).rotate (3 * a)).generator) r)
    {g' y : ∀ i, ConfigL2 ((Fin D → ZMod (P i)) × Fin D) κ} (x : Fin D → ℤ)
    (q : {μν : Fin D × Fin D // μν.1 < μν.2}) {X : 𝒜}
    (hX : ∀ᶠ i in l, v i X = latticeOperator o (Fin D → ZMod (P i))
      (torusLinkEmb (torusCorner (P i) D) (P i)) (hb.loopOperator
        ((hypercubicSquares (P i) D (torusPoint (P i) x, q)).2.steps.map
          (Prod.map (torusLinkEmb (torusCorner (P i) D) (P i)) id))) (Ω i))
    (hg' : ∀ i, g' i ∈ Submodule.span ℂ (Set.range (Φ i)))
    (hy : ∀ i, y i ∈ Submodule.span ℂ (Set.range (Φ i)))
    (hgo : ∀ i, ∀ w ∈ Submodule.span ℂ (Set.range (Φ i)),
      ⟪w, hb.loopOperator (orientedSteps (torusPoint (P i) x, q) false) (Ψ i 0) - g' i⟫_ℂ = 0)
    (hgy : ∀ i k, y i k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' i k +
      (∑ p : PlaquetteIndex (P i) D,
        hb.magneticOperator β (hypercubicSquares (P i) D p).2.steps) (g' i) k -
          ((E i 0 + 3 * a : ℝ) : ℂ) * g' i k) :
    IsAsymptoticallyLocal l v
        (fun i ↦ z i • (linkEquiv o (Fin D → ZMod (P i)) _).symm (g' i)) ∧
      IsAsymptoticallyLocal l v
        (fun i ↦ z i • (linkEquiv o (Fin D → ZMod (P i)) _).symm (y i)) := by
  classical
  have ha := hs.electric_pos
  have hδ : 0 ≤ K * θ := by positivity
  have hγ : 0 < bandGap a g := mul_pos ha (lt_min (by norm_num) (by positivity))
  have hA := fun i ↦ (((U i).rotate (E i 0)).rotate (3 * a)).isSelfAdjoint_generator
  have hB := fun i ↦ (h i).isIsolatedBand ha hg hsm (hU i)
  have hsp := fun i ↦ (h i).exists_split (hU i) (torusLinkEmb (torusCorner (P i) D) (P i)) (hΩz i)
    (torusPoint (P i) x, q) (hg' i) (hy i) (hgo i) (hgy i)
  refine isAsymptoticallyLocal_band_part hA hc hδ hγ hsm' hB hF (fun i ↦ (hsp i).1)
    (fun i ↦ (hsp i).2.1) (fun i ↦ (hsp i).2.2.1) (fun i ↦ (hsp i).2.2.2) hX
    (C := 2) (.of_forall fun i ↦ ?_)
  rw [← (linkFunctions o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).norm_map,
    hb.linkFunctions_latticeOperator_loop]
  refine ((hb.loopOperator _).le_of_opNorm_le (hb.norm_loopOperator_le _) _).trans ?_
  rw [LinearIsometry.norm_map, (hΩ i).norm_eq_one, Fintype.card_fin]
  norm_num

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] in
/-- The plaquettes of `ℤ^D` on large tori. -/
theorem eventually_torusVector_localPlaquette (hP : Tendsto P l atTop)
    (Ω : ∀ i, ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ))
    (x : Fin D → ℤ) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    ∀ᶠ i in l, torusVector o P Ω i (hb.localPlaquette x q) = latticeOperator o
      (Fin D → ZMod (P i)) (torusLinkEmb (torusCorner (P i) D) (P i)) (hb.loopOperator
        ((hypercubicSquares (P i) D (torusPoint (P i) x, q)).2.steps.map
          (Prod.map (torusLinkEmb (torusCorner (P i) D) (P i)) id))) (Ω i) :=
  (eventually_inBox_torusCorner hP x 1).mono fun i hi ↦ by
    change latticeOperator o _ _ _ (Ω i) = _
    rw [map_steps_torusPoint hi]
    rfl

end Family

/-- **The scalar products of the created states on the tori converge**, for the projections `g'_p`
of
`tr U_p Ψ_0` on the band of glueballs and for `y_p = (H - E_0 - 3 a) g'_p`. -/
theorem exists_tendsto_projections {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
    {o : Σ J, d J × d J} (hR : IsIrrepBasis R b)
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
      (fun k ↦ C k.1) o c} (hT : IsColourBasis T) {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, PlaquetteIndex (P i) D →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix (PlaquetteIndex (P i) D) (PlaquetteIndex (P i) D) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsGlueballBand (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    {g' y : ∀ i, PlaquetteIndex (P i) D →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    (hg' : ∀ i p, g' i p ∈ Submodule.span ℂ (Set.range (Φ i)))
    (hy : ∀ i p, y i p ∈ Submodule.span ℂ (Set.range (Φ i)))
    (hgo : ∀ i p, ∀ w ∈ Submodule.span ℂ (Set.range (Φ i)),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ i 0) - g' i p⟫_ℂ = 0)
    (hgy : ∀ i p k, y i p k = ((∑ e, a * C (k e).1 : ℝ) : ℂ) * g' i p k +
      (∑ p : PlaquetteIndex (P i) D,
        hb.magneticOperator β (hypercubicSquares (P i) D p).2.steps) (g' i p) k -
          ((E i 0 + 3 * a : ℝ) : ℂ) * g' i p k)
    (x x' : Fin D → ℤ) (q q' : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    (∃ s : ℂ, Tendsto (fun i ↦ ⟪g' i (torusPoint (P i) x, q), g' i (torusPoint (P i) x', q')⟫_ℂ) l
        (𝓝 s)) ∧
      ∃ s : ℂ, Tendsto (fun i ↦ ⟪g' i (torusPoint (P i) x, q), y i (torusPoint (P i) x', q')⟫_ℂ) l
        (𝓝 s) := by
  classical
  have ha := hs.electric_pos
  have hKθ : K * θ < 3 * a := by
    have h1 : bandGap a g ≤ a * 3 := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith
  choose Ω z U hΩ hz hΩz hU using fun i ↦
    (h i).exists_groundVector (h5 i) hT hs hg hsm hKθ
  have hc : ∀ r : ℝ, r ≠ 0 → IsLocalCore l (torusVector o P Ω)
      (fun i ↦ (((U i).rotate (E i 0)).rotate (3 * a)).generator) r := fun r hr ↦
    hb.isLocalCore hs (fun i ↦ agreesOnBox_hypercubicTorus (torusCorner (P i) D) (P i))
      (fun i ↦ length_hypercubicSquares_le) (fun i ↦ by
        have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
        exact card_filter_mem_links_hypercubicSquares_le) hΩ (eventually_inBox_torusCorner hP) hU
      (3 * a) hr
  have key := fun x q ↦ IsLinkBasis.IsGlueballBand.isAsymptoticallyLocal h hs hg hK hθ hsm
    hsm' hΩ hΩz hU (fun r hr i w hw ↦ hb.resolventI_mem_invariant hR (hypercubicSquares (P i) D)
      (fun _ ↦ β) (hU i) _ _ _ hr hw) hc x q (eventually_torusVector_localPlaquette hP Ω x q)
      (fun i ↦ hg' i _) (fun i ↦ hy i _) (fun i ↦ hgo i _) fun i ↦ hgy i _
  have hin : ∀ i (u w : ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)),
      ⟪z i • (linkEquiv o (Fin D → ZMod (P i)) _).symm u,
        z i • (linkEquiv o (Fin D → ZMod (P i)) _).symm w⟫_ℂ = ⟪u, w⟫_ℂ := fun i u w ↦ by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz,
      LinearIsometryEquiv.inner_map_map]
    simp
  have hv : ∀ X Y : localOperators D (Σ J, d J × d J), ∃ s : ℂ,
      Tendsto (fun i ↦ ⟪torusVector o P Ω i X, torusVector o P Ω i Y⟫_ℂ) l (𝓝 s) :=
    hb.exists_tendsto_inner_localVector hs
      (fun i ↦ agreesOnBox_hypercubicTorus (torusCorner (P i) D) (P i))
      (fun i ↦ length_hypercubicSquares_le) (fun i ↦ by
        have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
        exact card_filter_mem_links_hypercubicSquares_le) hΩ (eventually_inBox_torusCorner hP)
  constructor
  · obtain ⟨s, hs⟩ := (key x q).1.exists_tendsto_inner (key x' q').1 hv
    exact ⟨s, hs.congr fun i ↦ hin i _ _⟩
  · obtain ⟨s, hs⟩ := (key x q).1.exists_tendsto_inner (key x' q').2 hv
    exact ⟨s, hs.congr fun i ↦ hin i _ _⟩

/-- **Wave packets of glueballs in infinite volume.** Let `w = Σ_j c_j g'_{p_j}` for finitely many
plaquettes `p_j` of `ℤ^D`, and `w' = (H - E_0 - e) w`, on the tori. If `r ≤ ‖w‖` and `‖w'‖ ≤ s` on
all large tori, then the Hamiltonian `H` of the infinite lattice, with the ground state energy zero,
has a vector `x` with `‖x‖ ≥ r - ε` and `‖(H - e) x‖ ≤ s + ε`. It belongs to every closed subspace
`M` that is invariant under the dynamics and contains the vectors `tr U_p Ω`, for instance to the
gauge-invariant sector. -/
theorem exists_mem_graph_of_projections {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
    {o : Σ J, d J × d J} (hR : IsIrrepBasis R b)
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
      (fun k ↦ C k.1) o c} (hT : IsColourBasis T) {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, PlaquetteIndex (P i) D →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix (PlaquetteIndex (P i) D) (PlaquetteIndex (P i) D) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsGlueballBand (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    {g' y : ∀ i, PlaquetteIndex (P i) D →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    (hg' : ∀ i p, g' i p ∈ Submodule.span ℂ (Set.range (Φ i)))
    (hy : ∀ i p, y i p ∈ Submodule.span ℂ (Set.range (Φ i)))
    (hgo : ∀ i p, ∀ w ∈ Submodule.span ℂ (Set.range (Φ i)),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ i 0) - g' i p⟫_ℂ = 0)
    (hgy : ∀ i p k, y i p k = ((∑ e, a * C (k e).1 : ℝ) : ℂ) * g' i p k +
      (∑ p : PlaquetteIndex (P i) D,
        hb.magneticOperator β (hypercubicSquares (P i) D p).2.steps) (g' i p) k -
          ((E i 0 + 3 * a : ℝ) : ℂ) * g' i p k)
    {M : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS} [CompleteSpace M]
    (hM : (hb.vacuumFlow hs).Preserves M)
    (hMl : ∀ x q, hb.localVacuumVector hs (hb.localPlaquette x q) ∈ M)
    {J : Type*} [Fintype J] (x : J → Fin D → ℤ) (q : J → {μν : Fin D × Fin D // μν.1 < μν.2})
    (r : J → ℂ) (e : ℝ) {A B ε : ℝ}
    (hA : ∀ᶠ i in l, A ≤ ‖∑ j, r j • g' i (torusPoint (P i) (x j), q j)‖)
    (hB : ∀ᶠ i in l, ‖∑ j, r j • (y i (torusPoint (P i) (x j), q j) -
      ((e - 3 * a : ℝ) : ℂ) • g' i (torusPoint (P i) (x j), q j))‖ ≤ B) (hε : 0 < ε) :
    ∃ u w, (u, w) ∈ ((hb.vacuumFlow hs).rotate e).generator.graph ∧ u ∈ M ∧ A - ε ≤ ‖u‖ ∧
      ‖w‖ ≤ B + ε := by
  classical
  have ha := hs.electric_pos
  have hKθ : K * θ < 3 * a := by
    have h1 : bandGap a g ≤ a * 3 := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith
  choose Ω z U hΩ hz hΩz hU using fun i ↦
    (h i).exists_groundVector (h5 i) hT hs hg hsm hKθ
  have hbox := fun i ↦ agreesOnBox_hypercubicTorus (torusCorner (P i) D) (P i)
  have hcard : ∀ i e, (Finset.univ.filter fun p ↦
      e ∈ (hypercubicSquares (P i) D p).2.links).card ≤ 2 * (D - 1) := fun i ↦ by
    have : Fact (1 < P i) := ⟨by have := h5 i; omega⟩
    exact card_filter_mem_links_hypercubicSquares_le
  have hcc := fun (e r : ℝ) (hr : r ≠ 0) (Y : localOperators D (Σ J, d J × d J)) (ε : ℝ)
    (hε : ε > 0) ↦ hb.exists_common_core hs hbox (fun i ↦ length_hypercubicSquares_le) hcard hΩ
      (eventually_inBox_torusCorner hP) hU e hr Y hε
  have hsa := fun (e : ℝ) i ↦ (((U i).rotate (E i 0)).rotate e).isSelfAdjoint_generator
  have hsa' := fun e : ℝ ↦ ((hb.vacuumFlow hs).rotate e).isSelfAdjoint_generator
  have hMr := fun (e r : ℝ) (hr : r ≠ 0) x (hx : x ∈ M) ↦
    (hM.rotate e).resolventI_mem (hsa' e) hr hx
  have key := fun x q ↦ IsLinkBasis.IsGlueballBand.isAsymptoticallyLocal h hs hg hK hθ hsm
    hsm' hΩ hΩz hU (fun r hr i w hw ↦ hb.resolventI_mem_invariant hR (hypercubicSquares (P i) D)
      (fun _ ↦ β) (hU i) _ _ _ hr hw)
      (v := familyVector l (torusVector o P Ω) (hb.localVacuumVector hs) M)
      (fun r hr ↦ isLocalCore_limitFamilies (hsa (3 * a)) (hsa' (3 * a)) hr (hcc (3 * a) r hr)
        (hMr (3 * a) r hr)) x q
      (X := ⟨fun i ↦ torusVector o P Ω i (hb.localPlaquette x q), _, hMl x q, .of_local _⟩)
      (eventually_torusVector_localPlaquette hP Ω x q)
      (fun i ↦ hg' i _) (fun i ↦ hy i _) (fun i ↦ hgo i _) fun i ↦ hgy i _
  have hgr := fun i p ↦ ((h i).exists_split (hU i) (torusLinkEmb (torusCorner (P i) D) (P i))
    (hΩz i) p (hg' i p) (hy i p) (hgo i p) (hgy i p)).2.2.2
  let Θ : ∀ i, ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J) → _ := fun i u ↦
    z i • (linkEquiv o (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D)).symm u
  have hn : ∀ i u, ‖Θ i u‖ = ‖u‖ := fun i u ↦ by
    simp only [Θ]
    rw [norm_smul, hz, one_mul, LinearIsometryEquiv.norm_map]
  refine exists_mem_graph_of_limitFamilies (hsa e) (hsa' e)
    (hb.tendsto_norm_localVector hs hbox (fun i ↦ length_hypercubicSquares_le) hcard hΩ
      (eventually_inBox_torusCorner hP)) (hcc e 1 one_ne_zero) (hMr e 1 one_ne_zero)
    (y := fun i ↦ ∑ j, r j • Θ i (g' i (torusPoint (P i) (x j), q j)))
    (y' := fun i ↦ ∑ j, r j • (Θ i (y i (torusPoint (P i) (x j), q j)) -
      ((e - 3 * a : ℝ) : ℂ) • Θ i (g' i (torusPoint (P i) (x j), q j))))
    (.sum _ fun j _ ↦ (key (x j) (q j)).1.smul _)
    (.sum _ fun j _ ↦ ((key (x j) (q j)).2.sub ((key (x j) (q j)).1.smul _)).smul _)
    (.of_forall fun i ↦ ?_) (hA.mono fun i hi ↦ hi.trans (le_of_eq ?_))
    (hB.mono fun i hi ↦ (le_of_eq ?_).trans hi) hε
  · have h1 : ∀ j, (Θ i (g' i (torusPoint (P i) (x j), q j)),
        Θ i (y i (torusPoint (P i) (x j), q j)) -
          ((e - 3 * a : ℝ) : ℂ) • Θ i (g' i (torusPoint (P i) (x j), q j))) ∈
            (((U i).rotate (E i 0)).rotate e).generator.graph := fun j ↦ by
      have h2 := UnitaryFlow.mem_generator_graph_rotate e
        (UnitaryFlow.mem_generator_graph_of_rotate (3 * a)
          (hgr i (torusPoint (P i) (x j), q j)))
      convert h2 using 2
      simp only [Θ]
      push_cast
      module
    have h3 := Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) ↦
      Submodule.smul_mem _ (r j) (h1 j)
    convert h3 using 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; rfl
  · rw [← hn i]
    congr 1
    simp only [Θ, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  · rw [← hn i (∑ j, _)]
    congr 1
    simp only [Θ, map_sum, map_smul, map_sub, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    module

end YangMills

end LGT

end
