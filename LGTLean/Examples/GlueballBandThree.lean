/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballFormThree
import LGTLean.Reduction.BandMatching

/-!
# Energies of the first band in SU(3) to second order

The magnetic coupling may vary from square to square on the hypercubic
torus. A finite Hermitian matrix, indexed by oriented squares, determines
all energies in the band up to an error of the third order in the
couplings, with a bound independent of the volume. This answers the
finite torus question on SU(3) in `mission.yaml`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Matrix

variable {L D : ℕ} [NeZero L]

omit [NeZero L] in
theorem sharedCorrection_comm (i j : PlaquetteIndex L D × Bool) :
    sharedCorrection i j = sharedCorrection j i := by
  rw [sharedCorrection_eq_sum, sharedCorrection_eq_sum, Finset.inter_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by simp only [eq_comm (a := squareDirection i e)]

/-- Linear and quadratic terms of the one-particle Hamiltonian in SU(3),
with both the vacuum energy and the constant electric energy subtracted. -/
def glueballMatrixThree (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ :=
  .of (glueballFormThree a β)

theorem isHermitian_glueballMatrixThree (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    (glueballMatrixThree a β).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, glueballMatrixThree, Matrix.of_apply, glueballFormThree]
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  by_cases hp : i.1 = j.1
  · rw [ite_eq_left hp, ite_eq_left hp.symm,
      (eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm h), loopCoefficient_flipLoop]
    simp
  rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), sharedCorrection_comm j i]
  simp [mul_comm]

/-- The eigenvalue shifts, including multiplicity. The indices are just
a set of the right cardinality. A state may extend over the entire torus. -/
def glueballShiftsThree (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    PlaquetteIndex L D × Bool → ℝ :=
  (isHermitian_glueballMatrixThree a β).eigenvalues

end Matrix

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {L D : ℕ} [NeZero L]

variable (hb) in
/-- The ground state and first isolated band on the physical Hilbert
space. Here `g a` is the distance from the electric reference level to the
lower bound on the rest of the spectrum. The last condition controls the
overlap of the basis vectors with traces applied to the true ground state. -/
structure IsLinkBasis.IsGlueballBandThree (β : PlaquetteIndex L D → ℂ) (a θ K g : ℝ)
    {m : ℕ} (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E : Fin (m + 1) → ℝ)
    (Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ) : Prop where
  isolated : PatternGap.IsIsolatedBand (invariantLinks b (hypercubicTorus L D))
    (fun x ↦ ∑ e, a * ev (x e))
    (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
    Ψ E Φ t (E 0 + a * (16 / 3 + g))
  energy : ∀ k, k ≠ 0 → |E k - E 0 - a * (16 / 3)| ≤ a * (g / 2)
  second_order : ∀ i j,
    ‖t i j - (if i = j then ((E 0 + a * (16 / 3) : ℝ) : ℂ) else 0) -
        glueballMatrixThree a β i j‖ ≤ K * (θ ^ 3 / a ^ 2) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2))
  creation : ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (p : PlaquetteIndex L D) (z : ℂ), ‖z‖ ≤ 1 → ∀ i,
    ‖⟪Φ i, hb.magneticOperator z (hypercubicSquares L D p).2.steps (Ψ 0)⟫_ℂ -
        ζ * ⟪hb.orientedSquare i, hb.magneticOperator z (hypercubicSquares L D p).2.steps
          (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
      K * (θ / a) * Real.exp (-((hypercubicNeighbours L D).dist p.1 i.1.1 / 2))

variable {β : PlaquetteIndex L D → ℂ} {a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- **Matching the energies with multiplicity.** The factor multiplying
the error depends on the dimension and the constants of the band. -/
theorem IsLinkBasis.IsGlueballBandThree.matching
    (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t)
    (hL : 5 ≤ L) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ (Ψ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (τ : PlaquetteIndex L D × Bool → ℝ), Orthonormal ℂ Ψ' ∧
      Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * Ψ' i x +
        (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
          τ i * Ψ' i x) ∧
      ∀ i, |τ i - (E 0 + a * (16 / 3)) - glueballShiftsThree a β i| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hN := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  refine h.isolated.exists_matching_states (e := E 0 + a * (16 / 3))
    (isHermitian_glueballMatrixThree a β) (by positivity) fun i ↦ ?_
  refine (Finset.sum_le_sum fun j _ ↦ h.second_order i j).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (sum_exp_dist_plaquette_le (Q := Directions D × Bool) i.1.1)
  rw [← f.sum_comp]
  refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.2 ?_
  change -((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2 : ℝ) ≤
    -(1 / 2 / 2 * ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ))
  linarith [show (0 : ℝ) ≤ (hypercubicNeighbours L D).dist i.1.1 j.1.1 from Nat.cast_nonneg _]

end Band

section Family

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))}

omit [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] in
private theorem glueball_window_three {a θ K g : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hg : 0 < g) (hg' : g ≤ 4 / 3) (hθ : θ ≤ g / (48 * K) * a) :
    K * (θ / a) * (4 * a * (4 / 3)) ≤ a * (g / 2 / 2) ∧
      a * (16 / 3 + g / 2) ≤ (1 - K * (θ / a)) * (a * (4 * (4 / 3) + g)) := by
  have h : K * (θ / a) ≤ g / 48 := by
    calc _ ≤ K * (g / (48 * K) * a / a) := by gcongr
      _ = g / 48 := by field_simp
  constructor
  · have hh := mul_le_mul_of_nonneg_right h ha.le
    nlinarith
  · have hh := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 4 * (4 / 3) + g)
    have h1 := mul_le_mul_of_nonneg_left hg' hg.le
    have h2 : 16 / 3 + g / 2 ≤ (1 - K * (θ / a)) * (4 * (4 / 3) + g) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]

/-- The basis of representation matrix elements may be chosen before
the volume and the magnetic couplings. -/
theorem exists_isGlueballBandThree (hT : IsColourBasis T)
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))}
    {C l : ι → ℝ} {o : Σ J, d J × d J} {M : ℕ} (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3)))
    (hl : IsIrrepLabel b C l o.1 (fundamentalCasimir (Fin 3)) M) (D : ℕ) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ g ≤ 2 / 3 ∧
      ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ),
          hb.IsGlueballBandThree β a θ K g Ψ E Φ t := by
  classical
  have hgapT := hasLinkGap_specialUnitary hT
  have hC : fundamentalCasimir (Fin 3) = 4 / 3 := by norm_num [fundamentalCasimir]
  obtain ⟨A, A', g, hconj, hCA, hCA', hg, hgc, hgap, hcard⟩ :=
    exists_fundamental_pair (by decide) μ hT hb hR
  have hpair : ({A, A'} : Finset ι).card = 2 := by simpa using hcard
  have hO := isTrivialIrrep_of_eq_algebraMap hR hb.vacuum
  obtain ⟨x₀, K, hx₀, hK, H⟩ := exists_glueball_frame hgapT.pos hR hb hl hO
    hb.finite hconj hg hgc hgap hCA hCA' D
  have hg' := hgc.trans_eq hC
  refine ⟨min x₀ (g / (48 * K)), K, g / 2, by positivity, hK, by positivity, by linarith, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hθx
  have hm' : m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card := by
    rw [hm, Fintype.card_prod, Fintype.card_bool, hpair]
  obtain ⟨hwF, hw, hQ, hsites, hc⟩ := plaquetteState_basis hL hgapT.pos hR hb hO hconj
    hg hgc hgap hCA hCA' hT.sum_mul_self_eq_fundamentalCasimir ha
    (Q := Directions D × Bool) (dir := Prod.fst) (ori := Prod.snd)
    (by rw [Fintype.card_prod, Fintype.card_bool, hpair])
    (fun x q ↦ norm_loopOperator_specialUnitary hb (x, q.1) _)
    (fun x q r hqr hdir ↦ by
      have hh : ((x, q.1), q.2) ≠ ((x, r.1), r.2) := fun h ↦
        hqr (Prod.ext hdir (Prod.mk.inj h).2)
      exact (hb.inner_orientedSquare_three hT (by omega) ((x, q.1), q.2)
        ((x, r.1), r.2)).trans (ite_eq_right hh))
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  obtain ⟨Ψ, E, Φ, t, hΨF, hΨ, hE, hEk, hγ, hΦF, hΦ, hspan, hhop, ht, -, ht₂, hcr⟩ :=
    H hL ha hθ hθx.1 hβ hm' (I := PlaquetteIndex L D × Bool) (pl := Prod.fst)
      (u := hb.orientedSquare) hm.symm (fun i ↦ hwF (f i)) (hw.comp f f.injective)
      (fun i ↦ hQ (f i)) (fun i ↦ hsites (f i)) fun v hv hv' h ↦
        hc v hv hv' fun j ↦ by obtain ⟨i, rfl⟩ := f.surjective j; exact h i
  obtain ⟨hw₁, hw₂⟩ := glueball_window_three ha hK hg hg' hθx.2
  refine ⟨Ψ, E, Φ, t, ⟨hΨF, hΨ, hE, ?_, hΦF, hΦ, hspan, hhop, ht⟩, ?_, ?_, hcr⟩
  · intro w hw hperp z hz
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg _))
      (hγ w hw z hz hperp)
    rw [hC]
    exact hw₂
  · intro k hk
    have he := hEk k hk
    rw [hC] at he
    rw [show a * (16 / 3) = 4 * a * (4 / 3) by ring]
    exact he.trans hw₁
  · intro i j
    have he := ht₂ i j
    rw [show 4 * a * fundamentalCasimir (Fin 3) = a * (16 / 3) by rw [hC]; ring,
      show 4 * fundamentalCasimir (Fin 3) = 16 / 3 by rw [hC]; norm_num,
      hb.secondForm_three hT hgapT.pos (by omega) β i j ha] at he
    by_cases h : i = j
    · rw [ite_eq_left h] at he ⊢
      exact he
    · rw [ite_eq_right h] at he ⊢
      exact he

end Family

/-- **All energies of one SU(3) glueball through the second order.**
Let `θ` bound the magnetic couplings, which may depend on the square.
For `θ / a` sufficiently small, the ground state is followed by two
states per square, counted with multiplicity. Relative to the ground
energy plus `16 a / 3` their energies agree with the eigenvalues of
`glueballMatrixThree` to within `K' θ³ / a²`. The next spectral threshold
is at least `a (16/3 + g)` above the ground energy. The constants are
uniform over all volumes with side at least five.

The band is nonempty in dimension at least two. The indices of the
eigenvalues specify a matching with multiplicities, without an assignment
of momenta. -/
theorem exists_glueball_energies_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧ g ≤ 2 / 3 ∧
      ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ)
          (Ψ' : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (τ : PlaquetteIndex L D × Bool → ℝ),
          hb.IsGlueballBandThree β a θ K g Ψ E Φ t ∧ Orthonormal ℂ Ψ' ∧
          Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ' i x +
            (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
              τ i * Ψ' i x) ∧
          ∀ i, |τ i - (E 0 + a * (16 / 3)) - glueballShiftsThree a β i| ≤
            K' * (θ ^ 3 / a ^ 2) := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx, hK, hg, hg', H⟩ := exists_isGlueballBandThree hT hR hb hl D
  have hN := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  refine ⟨b, C, o, hb, hR, x₀, K, K * plaquetteSum D (Fintype.card (Directions D × Bool)), g,
    hx, hK, by positivity, hg, hg', ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  obtain ⟨Ψ, E, Φ, t, h⟩ := H hL ha hθ hθx hβ hm
  obtain ⟨Ψ', τ, hΨ', hs, he, hτ⟩ := h.matching hL hK hθ
  exact ⟨Ψ, E, Φ, t, Ψ', τ, h, hΨ', hs, he, fun i ↦ (hτ i).trans (le_of_eq (by ring))⟩

end LGT.YangMills
