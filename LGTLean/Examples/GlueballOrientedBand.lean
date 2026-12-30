/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballFormThree
import LGTLean.Reduction.BandMatching

/-!
# The complete first glueball band through second order

For three or more colours the two orientations of a square label different
electric states. At three colours only, the magnetic term couples them at
first order. The theorem `exists_oriented_energies` treats both cases on
the same footing. It matches all the energies on a torus, counted with
multiplicity, with a bound independent of its side. The couplings can vary
from square to square.

This extends the three-colour question in `mission.yaml` to arbitrary
`SU(N)` with `N ≥ 3`. The spectral input is the first isolated band of
the untruncated Hamiltonian. The error constants can depend on `N`.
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
  exact squareExchange_comm 3 i j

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

/-- The linear and quadratic terms of the effective Hamiltonian for `N ≥ 3`. -/
def orientedCorrection (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ :=
  if N = 3 then glueballMatrixThree a β else glueballMatrix N a β

theorem isHermitian_orientedCorrection (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    (orientedCorrection N a β).IsHermitian := by
  rw [orientedCorrection]
  split
  · exact isHermitian_glueballMatrixThree a β
  · exact isHermitian_glueballMatrix N a β

/-- All the predicted shifts, counted with multiplicity. -/
def orientedShifts (N : ℕ) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    PlaquetteIndex L D × Bool → ℝ :=
  (isHermitian_orientedCorrection N a β).eigenvalues

theorem orientedShifts_three (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    orientedShifts 3 a β = glueballShiftsThree a β := rfl

theorem orientedShifts_eq {N : ℕ} (hN : 4 ≤ N) (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    orientedShifts N a β = glueballShifts N a β := by
  have he : orientedCorrection N a β = glueballMatrix N a β := ite_eq_right (by omega)
  unfold orientedShifts glueballShifts
  generalize_proofs hp hq
  revert hp
  rw [he]
  intro
  rfl

end Matrix

section Band

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {L D : ℕ} [NeZero L]

variable (hb) in
/-- The ground state and first isolated band on the physical Hilbert
space. Here `a ε` is the electric energy of a square and `g a` is the
distance from this level to the lower bound on the rest of the spectrum.
The last condition controls the overlap of the basis vectors with
traces applied to the true ground state. -/
structure IsLinkBasis.IsOrientedBand (β : PlaquetteIndex L D → ℂ) (ε a θ K g : ℝ)
    {m : ℕ} (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E : Fin (m + 1) → ℝ)
    (Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ) : Prop where
  isolated : PatternGap.IsIsolatedBand (invariantLinks b (hypercubicTorus L D))
    (fun x ↦ ∑ e, a * ev (x e))
    (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
    Ψ E Φ t (E 0 + a * (ε + g))
  energy : ∀ k, k ≠ 0 → |E k - E 0 - a * ε| ≤ a * (g / 2)
  second_order : ∀ i j,
    ‖t i j - (if i = j then ((E 0 + a * ε : ℝ) : ℂ) else 0) -
        orientedCorrection N a β i j‖ ≤ K * (θ ^ 3 / a ^ 2) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2))
  creation : ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (p : PlaquetteIndex L D) (z : ℂ), ‖z‖ ≤ 1 → ∀ i,
    ‖⟪Φ i, hb.magneticOperator z (hypercubicSquares L D p).2.steps (Ψ 0)⟫_ℂ -
        ζ * ⟪hb.orientedSquare i, hb.magneticOperator z (hypercubicSquares L D p).2.steps
          (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
      K * (θ / a) * Real.exp (-((hypercubicNeighbours L D).dist p.1 i.1.1 / 2))

variable {β : PlaquetteIndex L D → ℂ} {ε a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- **Matching the energies with multiplicity.** The factor multiplying
the error depends on the dimension and the constants of the band. -/
theorem IsLinkBasis.IsOrientedBand.matching
    (h : hb.IsOrientedBand β ε a θ K g Ψ E Φ t)
    (hL : 5 ≤ L) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ (Ψ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (τ : PlaquetteIndex L D × Bool → ℝ), Orthonormal ℂ Ψ' ∧
      Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * Ψ' i x +
        (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
          τ i * Ψ' i x) ∧
      ∀ i, |τ i - (E 0 + a * ε) - orientedShifts N a β i| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hsum := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  refine h.isolated.exists_matching_states (e := E 0 + a * ε)
    (isHermitian_orientedCorrection N a β) (by positivity) fun i ↦ ?_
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

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))}

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
private theorem oriented_window {a θ K g c : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    (hg : 0 < g) (hg' : g ≤ c) (hθ : θ ≤ g / (16 * c * K) * a) :
    K * (θ / a) * (4 * a * c) ≤ a * (g / 2 / 2) ∧
      a * (4 * c + g / 2) ≤ (1 - K * (θ / a)) * (a * (4 * c + g)) := by
  have h : K * (θ / a) * c ≤ g / 16 := by
    calc _ ≤ K * (g / (16 * c * K) * a / a) * c := by gcongr
      _ = g / 16 := by field_simp
  constructor
  · linarith [mul_le_mul_of_nonneg_left h ha.le]
  · have h₁ : K * (θ / a) * g ≤ g / 16 := by
      rcases le_total 0 (K * (θ / a)) with h' | h'
      · exact (mul_le_mul_of_nonneg_left hg' h').trans h
      · exact (mul_nonpos_of_nonpos_of_nonneg h' hg.le).trans (by positivity)
    linarith [mul_le_mul_of_nonneg_left h ha.le, mul_le_mul_of_nonneg_left h₁ ha.le,
      mul_pos ha hg]

/-- At three colours the determinant already enters at first order.
At four it enters at second order. -/
theorem IsLinkBasis.secondForm_eq_orientedCorrection {κ' : Type*}
    {b : Module.Basis κ' ℂ (Space (specialUnitaryHom (Fin N)))}
    {ev : κ' → ℝ} {o : κ'} {c : ℝ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (hN : 3 ≤ N) {L D : ℕ} [NeZero L] (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ) (i j : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
      (hb.orientedSquare i) (hb.orientedSquare j) = orientedCorrection N a β i j := by
  rcases eq_or_lt_of_le hN with rfl | h
  · rw [show 4 * fundamentalCasimir (Fin 3) = 16 / 3 by norm_num [fundamentalCasimir]]
    exact hb.secondForm_three hT hc hL β i j ha
  · rw [orientedCorrection, ite_eq_right (by omega)]
    exact hb.secondForm_eq_glueballForm hT hc h hL β i j ha

/-- The basis of representation matrix elements may be chosen before
the volume and the magnetic couplings. -/
theorem exists_isOrientedBand (hN : 3 ≤ N) (hT : IsColourBasis T)
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}
    {C l : ι → ℝ} {o : Σ J, d J × d J} {M : ℕ} (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)))
    (hl : IsIrrepLabel b C l o.1 (fundamentalCasimir (Fin N)) M) (D : ℕ) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ g ≤ fundamentalCasimir (Fin N) / 2 ∧
      ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ),
          hb.IsOrientedBand β (4 * fundamentalCasimir (Fin N)) a θ K g Ψ E Φ t := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hgapT := hasLinkGap_specialUnitary hT
  obtain ⟨A, A', g, hconj, hCA, hCA', hg, hgc, hgap, hcard⟩ :=
    exists_fundamental_pair (by omega) μ hT hb hR
  have hpair : ({A, A'} : Finset ι).card = 2 := by
    rw [hcard, ite_eq_right (by omega)]
  have hO := isTrivialIrrep_of_eq_algebraMap hR hb.vacuum
  obtain ⟨x₀, K, hx₀, hK, H⟩ := exists_glueball_frame hgapT.pos hR hb hl hO
    hb.finite hconj hg hgc hgap hCA hCA' D
  have hc := hgapT.pos
  refine ⟨min x₀ (g / (16 * fundamentalCasimir (Fin N) * K)), K, g / 2, by positivity,
    hK, by positivity, by gcongr, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hθx
  have hm' : m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card := by
    rw [hm, Fintype.card_prod, Fintype.card_bool, hpair]
  obtain ⟨hwF, hw, hQ, hsites, hcomplete⟩ := plaquetteState_basis hL hgapT.pos hR hb hO hconj
    hg hgc hgap hCA hCA' hT.sum_mul_self_eq_fundamentalCasimir ha
    (Q := Directions D × Bool) (dir := Prod.fst) (ori := Prod.snd)
    (by rw [Fintype.card_prod, Fintype.card_bool, hpair])
    (fun x q ↦ norm_loopOperator_specialUnitary hb (x, q.1) _)
    (fun x q r hqr hdir ↦ by
      have hh : ((x, q.1), q.2) ≠ ((x, r.1), r.2) := fun h ↦
        hqr (Prod.ext hdir (Prod.mk.inj h).2)
      exact (hb.inner_orientedSquare hT hN (by omega) ((x, q.1), q.2)
        ((x, r.1), r.2)).trans (ite_eq_right hh))
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  obtain ⟨Ψ, E, Φ, t, hΨF, hΨ, hE, hEk, hγ, hΦF, hΦ, hspan, hhop, ht, -, ht₂, hcr⟩ :=
    H hL ha hθ hθx.1 hβ hm' (I := PlaquetteIndex L D × Bool) (pl := Prod.fst)
      (u := hb.orientedSquare) hm.symm (fun i ↦ hwF (f i)) (hw.comp f f.injective)
      (fun i ↦ hQ (f i)) (fun i ↦ hsites (f i)) fun v hv hv' h ↦
        hcomplete v hv hv' fun j ↦ by obtain ⟨i, rfl⟩ := f.surjective j; exact h i
  obtain ⟨hw₁, hw₂⟩ := oriented_window ha hc hK hg hgc hθx.2
  refine ⟨Ψ, E, Φ, t, ⟨hΨF, hΨ, hE, ?_, hΦF, hΦ, hspan, hhop, ht⟩, ?_, ?_, hcr⟩
  · intro w hw hperp z hz
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg _))
      (hγ w hw z hz hperp)
    exact hw₂
  · intro k hk
    rw [show a * (4 * fundamentalCasimir (Fin N)) = 4 * a * fundamentalCasimir (Fin N)
      by ring]
    exact (hEk k hk).trans hw₁
  · intro i j
    have he := ht₂ i j
    rw [show 4 * a * fundamentalCasimir (Fin N) = a * (4 * fundamentalCasimir (Fin N))
      by ring, hb.secondForm_eq_orientedCorrection hT hc hN (by omega) β i j ha] at he
    by_cases h : i = j
    · rw [ite_eq_left h] at he ⊢
      exact he
    · rw [ite_eq_right h] at he ⊢
      exact he

end Family

/-- **All energies of one glueball through the second order for `N ≥ 3`.**
The magnetic coefficients may vary from square to square. The energy of
a square at zero magnetic coupling is `4 a C_F`. For `θ / a` small the
vacuum is followed by two states per square, counted with multiplicity.
Their energies measured from the vacuum plus `4 a C_F` agree with the
eigenvalues of `orientedCorrection` to within `K' θ³ / a²`. Higher levels
are at least `a (4 C_F + g)` above the vacuum. These estimates are uniform
over all tori of side at least five. The band is nonempty for `D ≥ 2`. -/
theorem exists_oriented_energies {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
        g ≤ fundamentalCasimir (Fin N) / 2 ∧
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
          hb.IsOrientedBand β (4 * fundamentalCasimir (Fin N)) a θ K g Ψ E Φ t ∧
          Orthonormal ℂ Ψ' ∧
          Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ' i x +
            (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
              τ i * Ψ' i x) ∧
          ∀ i, |τ i - (E 0 + a * (4 * fundamentalCasimir (Fin N))) - orientedShifts N a β i| ≤
            K' * (θ ^ 3 / a ^ 2) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx, hK, hg, hg', H⟩ := exists_isOrientedBand hN hT hR hb hl D
  have hsum := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  refine ⟨b, C, o, hb, hR, x₀, K, K * plaquetteSum D (Fintype.card (Directions D × Bool)), g,
    hx, hK, by positivity, hg, hg', ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  obtain ⟨Ψ, E, Φ, t, h⟩ := H hL ha hθ hθx hβ hm
  obtain ⟨Ψ', τ, hΨ', hs, he, hτ⟩ := h.matching hL hK hθ
  exact ⟨Ψ, E, Φ, t, Ψ', τ, h, hΨ', hs, he, fun i ↦ (hτ i).trans (le_of_eq (by ring))⟩

end LGT.YangMills
