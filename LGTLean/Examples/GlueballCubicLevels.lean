/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballAxisSymmetry
import LGTLean.Examples.GlueballCubicLattice
import LGTLean.Examples.GlueballIsolated
import LGTLean.Reduction.SymmetricLevels

/-!
# The two levels of the glueballs of `SU(2)` at rest in three dimensions

On the cubic torus the three states of one glueball at rest have exactly two energies. In the basis
`G_q = ∑_x g_{(x, q)}` of the states with the momentum zero, one state for each pair of directions
`q`, the permutations of the three axes permute the `G_q`, up to the phase of the ground state. So

* `∑_q G_q` is an eigenvector, invariant under the permutations, with an energy `e_A`, and
* all combinations `∑_q u_q G_q` with `∑_q u_q = 0`, a space of the dimension two, are eigenvectors
  with one energy `e_E`,

and `e_A = E_0 + 3 a - (71 / 105) x`, `e_E = E_0 + 3 a - (11 / 105) x` up to the third order,
`x = (2 Re β)² / a` (`LGT.YangMills.IsLinkBasis.IsGlueballBand.exists_rest_levels`). In infinite
volume the matrix `M(0)` has the same form
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_levels`).
`LGT.YangMills.exists_glueball_levels_cubic` collects both statements.

*Proof.* Every bijection of the three pairs of directions comes from a permutation of the axes. So
the matrix of the Hamiltonian in the basis `G_q` is `α + β J`, all elements of `J` equal to one.

The permutations and the reflections of the axes generate the full cubic group. A reflection maps a
plaquette to one with the same directions, so it multiplies the ground state and all `G_q` by the
same number. Relative to the ground state the first state is in the trivial representation `A_1`,
the two others are in the representation `E`, both with the parity `+`. The states with these
representations are commonly denoted by `0⁺⁺` and `2⁺⁺`, the names of the representations of the
rotations of the continuum, of whose restriction to the cubic group they are a part. For `SU(2)` the
charge conjugation acts trivially on the traces of loops.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The permutations of the three axes act on the ordered pairs of different pairs of directions
transitively. -/
theorem exists_axisDirections_eq : ∀ q₁ q₂ q₃ q₄ : Directions 3, q₁ ≠ q₂ → q₃ ≠ q₄ →
    ∃ σ : Equiv.Perm (Fin 3), axisPair σ q₁ = q₃ ∧ axisPair σ q₂ = q₄ := by
  decide

/-- An invariant matrix has equal diagonal elements and equal other elements. -/
theorem exists_eq_symmetricMatrix {N : Matrix (Directions 3) (Directions 3) ℂ}
    (hN : ∀ (σ : Equiv.Perm (Fin 3)) q q', N (axisDirections σ q) (axisDirections σ q') = N q q') :
    ∃ α β, N = symmetricMatrix (Directions 3) α β := by
  let q₀ : Directions 3 := ⟨(0, 1), by decide⟩
  let q₁ : Directions 3 := ⟨(0, 2), by decide⟩
  have h01 : q₀ ≠ q₁ := by decide
  refine ⟨N q₀ q₀ - N q₀ q₁, N q₀ q₁, ?_⟩
  ext q q'
  change _ = (if q = q' then N q₀ q₀ - N q₀ q₁ else 0) + N q₀ q₁
  by_cases h : q = q'
  · subst h
    obtain ⟨r, hr⟩ : ∃ r, q ≠ r := by
      revert q
      decide
    obtain ⟨σ, h1, -⟩ := exists_axisDirections_eq q₀ q₁ q r h01 hr
    have h2 := hN σ q₀ q₀
    change N (axisPair σ q₀) (axisPair σ q₀) = _ at h2
    rw [h1] at h2
    rw [ite_eq_left rfl, h2, sub_add_cancel]
  · obtain ⟨σ, h1, h3⟩ := exists_axisDirections_eq q₀ q₁ q q' h01 h
    have h2 := hN σ q₀ q₁
    change N (axisPair σ q₀) (axisPair σ q₁) = _ at h2
    rw [h1, h3] at h2
    rw [ite_eq_right h, h2, zero_add]

theorem symmetricMatrix_add_smul_one (α β e : ℂ) :
    symmetricMatrix (Directions 3) α β + e • 1 = symmetricMatrix (Directions 3) (α + e) β := by
  ext q q'
  change (if q = q' then α else 0) + β + e * (1 : Matrix (Directions 3) (Directions 3) ℂ) q q' =
    (if q = q' then α + e else 0) + β
  rw [Matrix.one_apply]
  split_ifs <;> ring

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ}
  {t : Matrix (PlaquetteIndex L 3) (PlaquetteIndex L 3) ℂ} {lam : (Fin 3 → ZMod L) → ℂ} {ζ : ℂ}
  {g' y : PlaquetteIndex L 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ}

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
theorem blochMatrix_zero_eq_restMatrix : blochMatrix t (0 : Fin 3 → ℂ) = restMatrix t := by
  ext q q'
  rw [blochMatrix_eq_of_addChar t (χ := 1) (fun μ ↦ by simp)]
  simp [restMatrix]

/-- **A frame at rest is symmetric.** -/
theorem IsLinkBasis.IsGlueballBand.exists_symmetric_frame (hL : 5 ≤ L) (ha : 0 < a) (hg : 0 < g)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
    (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card (Directions 3) * (K * (θ / a) * distanceSum 3 (1 / 8)) ≤ 1 / 8)
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hc : hb.IsCreatedFrame id (fun _ ↦ false) β a θ K Ψ E Φ ζ g' y)
    {N : Matrix (Directions 3) (Directions 3) ℂ}
    (hNf : ∀ q', ∑ x, y (x, q') = ∑ q, N q q' • ∑ x, g' (x, q)) :
    ∃ α β, N = symmetricMatrix (Directions 3) α β := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hbd := norm_sum_projections_sq_mem (g' := g') (by positivity : 0 ≤ K * (θ / a))
    hc.half_le_norm (IsLinkBasis.norm_projection_le (hb := hb) (dir := id) (ori := fun _ ↦ false)
      (h.orthonormal.norm_eq_one 0) hc.mem_span hc.inner_sub_eq_zero) hN hc.norm_inner_sub_le
  obtain ⟨ω, hω1, hω, hW⟩ := h.exists_axis_phase ha hg hsm hsm'
  have h1 := fun σ p ↦ hc.map_created (hW σ) (hω σ) (hb.relabelL2_axisLinks_loopOperator σ p)
  exact exists_eq_symmetricMatrix fun σ q q' ↦ frame_axis hbd (σ := σ) (z := ω σ)
    (fun h0 ↦ by simpa [h0] using hω1 σ) (fun p ↦ (h1 σ p).1) (fun p ↦ (h1 σ p).2) hNf q q'

/-- **The two levels of one glueball at rest** on the cubic torus. -/
theorem IsLinkBasis.IsGlueballBand.exists_rest_levels (hL : 5 ≤ L) (ha : 0 < a) (hg : 0 < g)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
    (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card (Directions 3) * (K * (θ / a) * distanceSum 3 (1 / 8)) ≤ 1 / 8)
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ (G : Directions 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ)
      (ω : Equiv.Perm (Fin 3) → ℂ) (eA eE : ℝ), LinearIndependent ℂ G ∧
      (∀ q, G q ∈ Submodule.span ℂ (Set.range Φ)) ∧
      (∀ v q, relabelL2 (torusLinkShift v) (G q) = lam v • G q) ∧
      (∀ σ, relabelL2 (axisLinks L σ) (Ψ 0) = ω σ • Ψ 0) ∧
      (∀ σ q, relabelL2 (axisLinks L σ) (G q) = ω σ • G (axisDirections σ q)) ∧
      (∀ S, hb.IsAxisReflection S → ∃ ε : Fin 3 → ℂ, ∀ i,
        S i (Ψ 0) = ε i • Ψ 0 ∧ ∀ q, S i (G q) = ε i • G q) ∧
      (∀ x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * (∑ q, G q) x + (∑ p : PlaquetteIndex L 3,
        hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (∑ q, G q) x =
          eA * (∑ q, G q) x) ∧
      (∀ u : Directions 3 → ℂ, ∑ q, u q = 0 → ∀ x,
        ((∑ e, a * ev (x e) : ℝ) : ℂ) * (∑ q, u q • G q) x + (∑ p : PlaquetteIndex L 3,
          hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (∑ q, u q • G q) x =
            eE * (∑ q, u q • G q) x) ∧
      |eA - (E 0 + 3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        75 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) ∧
      |eE - (E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        75 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have hrest := h.norm_restMatrix_sub_le hL hK hθ
  rw [← h.energy_eq] at hrest ⊢
  obtain ⟨ζ, g', y, hc⟩ := h.exists_isCreatedFrame
  have hbd := norm_sum_projections_sq_mem (g' := g') (by positivity : 0 ≤ K * (θ / a))
    hc.half_le_norm (IsLinkBasis.norm_projection_le (hb := hb) (dir := id) (ori := fun _ ↦ false)
      (h.orthonormal.norm_eq_one 0) hc.mem_span hc.inner_sub_eq_zero) hN hc.norm_inner_sub_le
  obtain ⟨ω, hω1, hω, hW⟩ := h.exists_axis_phase ha hg hsm hsm'
  obtain ⟨A, hA, hAN⟩ := h.exists_frame hc.mem_span hc.inner_sub_eq_zero hc.energy hbd (χ := 1)
    (k := 0) (fun μ ↦ by simp)
  simp only [_root_.one_apply, one_smul] at hAN
  obtain ⟨α, γ, hsymm⟩ := h.exists_symmetric_frame hL ha hg hK hθ hsm hsm' hN hc hAN
  set e : ℝ := E 0 + 4 * a * c with he
  have hD : 0 ≤ distanceSum 3 (1 / 4) := tsum_nonneg fun r ↦ by positivity
  -- the levels
  obtain ⟨eA, eE, hA1, hE1, hA2, hE2⟩ := exists_symmetric_levels (B := restMatrix t)
    card_cubicDirections h.isHermitian_restMatrix (α := α + e) (β := γ) (by
      rw [← symmetricMatrix_add_smul_one, ← hsymm, inv_mul_sub_smul_mul hA, sub_add_cancel,
        charpoly_inv_mul_mul hA, blochMatrix_zero_eq_restMatrix])
    (c := 4 / 21 * ((2 * β.re) ^ 2 / a)) (by positivity) (by positivity)
    hrest
  set G : Directions 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ := fun q ↦ ∑ x, g' (x, q) with hG
  -- the energies of the combinations
  have hen : ∀ (u : Directions 3 → ℂ) x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * (∑ q, u q • G q) x +
      (∑ p : PlaquetteIndex L 3, hb.magneticOperator β (hypercubicSquares L 3 p).2.steps)
        (∑ q, u q • G q) x = (∑ q, (eE * u q + γ * ∑ q', u q') • G q) x := by
    intro u x
    have h2 : ∀ p x, (y p + (e : ℂ) • g' p) x =
        ((∑ e, a * ev (x e) : ℝ) : ℂ) * g' p x + (∑ p : PlaquetteIndex L 3,
          hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (g' p) x := fun p x ↦ by
      change y p x + (e : ℂ) * g' p x = _
      rw [hc.energy, sub_add_cancel]
    have h3 : ∀ q x, (∑ s : Fin 3 → ZMod L, (1 : ℂ) • (y (s, q) + (e : ℂ) • g' (s, q))) x =
        ((∑ e, a * ev (x e) : ℝ) : ℂ) * G q x + (∑ p : PlaquetteIndex L 3,
          hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (G q) x := fun q x ↦ by
      have h4 := energy_sum_smul (d := fun x : (Fin 3 → ZMod L) × Fin 3 → κ ↦ ∑ e, a * ev (x e))
        (fun s x ↦ h2 (s, q) x) (fun _ : Fin 3 → ZMod L ↦ 1) x
      simp only [one_smul] at h4 ⊢
      exact h4
    rw [← energy_sum_smul (d := fun x : (Fin 3 → ZMod L) × Fin 3 → κ ↦ ∑ e, a * ev (x e)) h3 u x]
    refine congrArg (fun w : ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ ↦ w x) ?_
    have h5 : ∀ q, ∑ s : Fin 3 → ZMod L, (1 : ℂ) • (y (s, q) + (e : ℂ) • g' (s, q)) =
        (e : ℂ) • G q + ∑ p, symmetricMatrix (Directions 3) α γ p q • G p := fun q ↦ by
      simp only [one_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hAN, hsymm, add_comm]
    simp_rw [h5, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Directions 3))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h6 := symmetricMatrix_mulVec α γ u p
    change ∑ q, symmetricMatrix (Directions 3) α γ p q * u q = _ at h6
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    have h7 : ∑ q, u q * symmetricMatrix (Directions 3) α γ p q =
        ∑ q, symmetricMatrix (Directions 3) α γ p q * u q :=
      Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    rw [h7, h6, hE1]
    ring
  have hgt : ∀ v p, relabelL2 (torusLinkShift v) (g' p) = lam v • g' (plaquetteShift v p) := by
    obtain ⟨f, hf⟩ := h.exists_expansion hc.mem_span hc.inner_sub_eq_zero
    intro v p
    have h2 : g' (plaquetteShift v p) = g' (p.1 + v, p.2) := rfl
    rw [h2, show p = (p.1, p.2) from rfl, hf, hf, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, h.shift_basis, smul_comm, ← add_assoc]
  refine ⟨G, ω, eA, eE, ?_, fun q ↦ Submodule.sum_mem _ fun x _ ↦ hc.mem_span _, fun v q ↦ ?_,
    hω, fun σ q ↦ ?_, fun S hS ↦ ?_, fun x ↦ ?_, fun u hu x ↦ ?_, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun u hu q ↦ congrFun (eq_zero_of_sum_planeWave hbd 1 u
      ?_) q
    simpa only [_root_.one_apply, one_smul] using hu
  · change relabelL2 (torusLinkShift v) (∑ x, g' (x, q)) = lam v • ∑ x, g' (x, q)
    rw [map_sum, ← Equiv.sum_comp (Equiv.addRight v) fun x ↦ g' (x, q), Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hgt v (x, q)
  · change relabelL2 (axisLinks L σ) (∑ x, g' (x, q)) = ω σ • ∑ x, g' (x, axisDirections σ q)
    rw [map_sum, ← Equiv.sum_comp (axisSites L σ) fun x ↦ g' (x, axisDirections σ q),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (hc.map_created (hW σ) (hω σ)
      (hb.relabelL2_axisLinks_loopOperator σ (x, q))).1
  · choose ε hε1 hε hεW using fun i ↦ h.exists_symmetry_phase ha hg hsm hsm'
      (hS.isEnergySymmetry β a i)
    refine ⟨ε, fun i ↦ ⟨hε i, fun q ↦ ?_⟩⟩
    change S i (∑ x, g' (x, q)) = ε i • ∑ x, g' (x, q)
    let f : Equiv.Perm (Fin 3 → ZMod L) := ⟨reflectCorner L i q, reflectCorner L i q,
      reflectCorner_reflectCorner i q, reflectCorner_reflectCorner i q⟩
    rw [map_sum, ← Equiv.sum_comp f fun x ↦ g' (x, q), Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (hc.map_created (hεW i) (hε i)
      (hS.loopOperator i (x, q))).1
  · have h2 := hen (fun _ ↦ 1) x
    simp only [one_smul, mul_one, Finset.sum_const, Finset.card_univ, card_cubicDirections,
      nsmul_eq_mul] at h2
    rw [h2, ← Finset.smul_sum]
    change _ * (∑ q, G q) x = _
    congr 1
    rw [hA1, hE1]
    push_cast
    ring
  · rw [hen u x, hu, mul_zero]
    simp_rw [add_zero, mul_smul]
    rw [← Finset.smul_sum]
    rfl
  · refine (le_of_eq (congrArg abs ?_)).trans hA2
    ring
  · exact hE2

end Band

section Limit

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {β : ℂ} {a θ K g : ℝ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    (fun k ↦ C k.1) o c}

omit [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The two levels of one glueball at rest in infinite volume.** -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_levels {K' : ℝ}
    {M : (Fin 3 → ℂ) → Matrix (Directions 3) (Directions 3) ℂ}
    (hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M) (ha : 0 < a) (hg : 0 < g)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
    (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card (Directions 3) * (K * (θ / a) * distanceSum 3 (1 / 8)) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 3) (PlaquetteIndex L 3) ℂ) (lam : (Fin 3 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ eA eE : ℝ, M 0 = symmetricMatrix (Directions 3) eE ((eA - eE) / 3) ∧
      |eA - (3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        75 * (K * distanceSum 3 (1 / 4) * (θ ^ 3 / a ^ 2)) ∧
      |eE - (3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        75 * (K * distanceSum 3 (1 / 4) * (θ ^ 3 / a ^ 2)) := by
  classical
  have h0 : (0 : Fin 3 → ℂ) ∈ momentumStrip (1 / 16) := by simp [momentumStrip]
  obtain ⟨α, γ, hsymm⟩ : ∃ α γ, M 0 = symmetricMatrix (Directions 3) α γ := by
    refine exists_eq_symmetricMatrix fun σ q q' ↦ ?_
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    obtain ⟨L₀, hL₀⟩ := hM.frame (ε / 2) (half_pos hε)
    have : NeZero (L₀ + 5) := ⟨by omega⟩
    obtain ⟨m, Ψ, E, Φ, t, lam, h⟩ := hband (L₀ + 5) (by omega)
    obtain ⟨ζ, g', y, hc⟩ := h.exists_isCreatedFrame
    obtain ⟨A, -, hAN, hclose⟩ := hL₀ (by omega) (by omega) h.toIsCovariantBand hc 0 h0 1 fun μ ↦
      by simp
    simp only [_root_.one_apply, one_smul] at hAN
    obtain ⟨α, γ, hsymm⟩ := h.exists_symmetric_frame (by omega) ha hg hK hθ hsm hsm' hN hc hAN
    rw [hsymm] at hclose
    have h1 := hclose (axisDirections σ q) (axisDirections σ q')
    have h2 := hclose q q'
    have h3 : M 0 (axisDirections σ q) (axisDirections σ q') - M 0 q q' =
        (symmetricMatrix (Directions 3) α γ - (M 0 - ((4 * a * c : ℝ) : ℂ) • 1)) q q' -
          (symmetricMatrix (Directions 3) α γ - (M 0 - ((4 * a * c : ℝ) : ℂ) • 1))
            (axisDirections σ q) (axisDirections σ q') := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, symmetricMatrix,
        Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
      ring
    rw [h3, zero_add]
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  obtain ⟨N, hNh, hNc, hNn⟩ := hM.exists_isHermitian_second hK hθ hband 0
  have hz : (fun μ ↦ ((0 : Fin 3 → ℝ) μ : ℂ)) = 0 := by
    funext μ
    simp
  rw [hz] at hNc hNn
  have hD : 0 ≤ distanceSum 3 (1 / 4) := tsum_nonneg fun r ↦ by positivity
  obtain ⟨eA, eE, hA1, hE1, hA2, hE2⟩ := exists_symmetric_levels card_cubicDirections hNh
    (hNc.trans (congrArg Matrix.charpoly hsymm)) (c := 4 / 21 * ((2 * β.re) ^ 2 / a))
    (m := 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a)) (by positivity) (by positivity)
    (δ := K * distanceSum 3 (1 / 4) * (θ ^ 3 / a ^ 2)) fun q q' ↦ by
      refine (le_of_eq (congrArg norm ?_)).trans (hNn q q')
      have h2 : ∑ κ, linkWave (0 : Fin 3 → ℂ) κ q * linkWave (-0) κ q' =
          if q = q' then 8 else 4 := by
        have h3 : ∀ q q' : Directions 3, ∑ κ, (if κ = q.val.1 ∨ κ = q.val.2 then 2 else 0) *
            (if κ = q'.val.1 ∨ κ = q'.val.2 then 2 else 0) = if q = q' then 8 else 4 := by decide
        have h4 := congrArg (Nat.cast (R := ℂ)) (h3 q q')
        push_cast at h4
        simp_rw [neg_zero, linkWave_zero]
        exact h4
      change _ = N q q' - (((3 * a : ℝ) : ℂ) * (1 : Matrix (Directions 3) (Directions 3) ℂ) q q' +
        ((if q = q' then _ else 0) - _ * ∑ κ, linkWave 0 κ q * linkWave (-0) κ q'))
      rw [h2, Matrix.one_apply]
      split_ifs <;> push_cast <;> ring
  refine ⟨eA, eE, ?_, (le_of_eq (congrArg abs ?_)).trans hA2, hE2⟩
  · rw [hsymm, hA1, hE1]
    congr 1
    ring
  · ring

end Limit

/-- **The two levels of the glueballs of `SU(2)` at rest in three dimensions.** There are an
orthonormal basis `b` of the functions of a link and constants `x₀, K, K', K'', g > 0` with the
following property. Let `0 < a`, `0 < θ ≤ x₀ a`, `|β| ≤ θ` and `x = (2 Re β)² / a`.

* On the cubic torus of period `L ≥ 5` there are, in the band of one glueball
  (`LGT.YangMills.IsLinkBasis.IsGlueballBand`), three linearly independent states `G_q` with the
  momentum zero, one for each pair of directions, which the permutations `σ` of the axes permute, up
  to the phase `ω_σ` by which they multiply the ground state. The reflection of an axis
  (`LGT.YangMills.IsLinkBasis.IsAxisReflection`) multiplies the ground state and the three states by
  the same number: relative to the ground state, all three have the parity `+`. The state
  `∑_q G_q` has the energy `e_A`, and all states `∑_q u_q G_q` with `∑_q u_q = 0` have the energy
  `e_E`, with
  `|e_A - (E_0 + 3 a - (71 / 105) x)| ≤ K'' θ³ / a²` and
  `|e_E - (E_0 + 3 a - (11 / 105) x)| ≤ K'' θ³ / a²`.
* In infinite volume the matrix `M(0)` of one glueball at rest
  (`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`) is `e_E + ((e_A - e_E) / 3) J`, all elements
  of `J` equal to one, with `e_A` and `e_E` as above for `E_0 = 0`. -/
theorem exists_glueball_levels_cubic [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' K'' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < K'' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        (∀ (L : ℕ) [NeZero L], 5 ≤ L →
          ∃ (Ψ : Fin (Fintype.card (PlaquetteIndex L 3) + 1) →
              ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
            (E : Fin (Fintype.card (PlaquetteIndex L 3) + 1) → ℝ)
            (Φ : PlaquetteIndex L 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
            (t : Matrix (PlaquetteIndex L 3) (PlaquetteIndex L 3) ℂ) (lam : (Fin 3 → ZMod L) → ℂ)
            (G : Directions 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
            (ω : Equiv.Perm (Fin 3) → ℂ) (eA eE : ℝ),
            hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧ LinearIndependent ℂ G ∧
            (∀ q, G q ∈ Submodule.span ℂ (Set.range Φ)) ∧
            (∀ v q, relabelL2 (torusLinkShift v) (G q) = lam v • G q) ∧
            (∀ σ, relabelL2 (axisLinks L σ) (Ψ 0) = ω σ • Ψ 0) ∧
            (∀ σ q, relabelL2 (axisLinks L σ) (G q) = ω σ • G (axisDirections σ q)) ∧
            (∀ S, hb.IsAxisReflection S → ∃ ε : Fin 3 → ℂ, ∀ i,
              S i (Ψ 0) = ε i • Ψ 0 ∧ ∀ q, S i (G q) = ε i • G q) ∧
            (∀ x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * (∑ q, G q) x + (∑ p : PlaquetteIndex L 3,
              hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (∑ q, G q) x =
                eA * (∑ q, G q) x) ∧
            (∀ u : Directions 3 → ℂ, ∑ q, u q = 0 → ∀ x,
              ((∑ e, a * C (x e).1 : ℝ) : ℂ) * (∑ q, u q • G q) x + (∑ p : PlaquetteIndex L 3,
                hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (∑ q, u q • G q) x =
                  eE * (∑ q, u q • G q) x) ∧
            |eA - (E 0 + 3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤ K'' * (θ ^ 3 / a ^ 2) ∧
            |eE - (E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤ K'' * (θ ^ 3 / a ^ 2)) ∧
        ∃ M : (Fin 3 → ℂ) → Matrix (Directions 3) (Directions 3) ℂ,
          hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M ∧
          ∃ eA eE : ℝ, M 0 = symmetricMatrix (Directions 3) eE ((eA - eE) / 3) ∧
            |eA - (3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤ K'' * (θ ^ 3 / a ^ 2) ∧
            |eE - (3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤ K'' * (θ ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 3
  have hD : ∀ {c : ℝ}, 0 < c → 0 < distanceSum 3 c := fun {c} hc ↦
    (summable_distanceSum 3 hc).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hD8 := hD (show (0 : ℝ) < 1 / 8 by norm_num)
  have hD4 := hD (show (0 : ℝ) < 1 / 4 by norm_num)
  have hbl : 0 < blochConstant K 3 := by
    rw [blochConstant]
    positivity
  obtain ⟨x₁, hx₁, Hx⟩ := exists_coupling_bound (Fintype.card (Fin 2)) 3
    (Fintype.card (Directions 3))
    (c := fundamentalCasimir (Fin 2)) (by rw [fundamentalCasimir_two]; norm_num) hK hbl hg le_rfl
  refine ⟨b, C, o, hb, hR, min x₀ x₁, K, blochConstant K 3, 75 * (K * distanceSum 3 (1 / 4)), g,
    lt_min hx₀ hx₁, hK, hbl, by positivity, hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  obtain ⟨hs, m1, m2, -, m3⟩ := Hx ha hθ
    (hθx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)) hβ
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → _ := fun L _ hL ↦
    H (β := fun _ ↦ β) hL ha hθ
      (hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) (fun _ ↦ hβ) rfl
  refine ⟨fun L _ hL ↦ ?_, ?_⟩
  · obtain ⟨Ψ, E, Φ, t, lam, h⟩ := hband L hL
    obtain ⟨G, ω, eA, eE, h1, h2, h3, h4, h5, hr, h6, h7, h8, h9⟩ :=
      h.exists_rest_levels hL ha hg hK.le hθ.le m1 m2 m3
    have h10 : 75 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) =
        75 * (K * distanceSum 3 (1 / 4)) * (θ ^ 3 / a ^ 2) := by ring
    rw [h10] at h8 h9
    exact ⟨Ψ, E, Φ, t, lam, G, ω, eA, eE, h, h1, h2, h3, h4, h5, hr, h6, h7, h8, h9⟩
  · obtain ⟨M, hM⟩ := hb.exists_isInfiniteBlochMatrix (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
      hθ.le m1 m2 m3 fun L _ hL ↦ by
        obtain ⟨Ψ, E, Φ, t, lam, h⟩ := hband L hL
        exact ⟨_, Ψ, E, Φ, t, lam, h.toIsCovariantBand⟩
    obtain ⟨eA, eE, h1, h2, h3⟩ := hM.exists_rest_levels ha hg hK.le hθ.le m1 m2 m3
      fun L _ hL ↦ ⟨_, hband L hL⟩
    rw [← mul_assoc] at h2 h3
    exact ⟨M, hM, eA, eE, h1, h2, h3⟩

end YangMills

end LGT

end
