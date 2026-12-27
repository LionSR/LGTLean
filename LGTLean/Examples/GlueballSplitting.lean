/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDispersion
import LGTLean.Examples.OneLink.HaarMoment
import LGTLean.Models.YangMills.PlaquetteTriples
import LGTLean.Reduction.EigenvalueMatching

/-!
# The splitting of the glueballs of `SU(3)`

For `SU(3)` a plaquette carries two states with one unit of flux, `tr U_p 1` and `tr U_p† 1`. Since
`∫ (tr U)³ dU = 1`, the magnetic energy `β tr U_p + h.c.` couples them in the first order, by the
matrix with the elements `0` on the diagonal and `β`, `β̄` outside of it. All other matrix elements
of the first order vanish. So the band of one glueball at `E_0 + (16 / 3) a` splits into two bands
with the same number of states, at

`E_0 + (16 / 3) a + |β_p|` and `E_0 + (16 / 3) a - |β_p|`, up to `K θ² / a`

(`LGT.YangMills.exists_glueball_splitting`). For real `β` the combination
`(tr U_p + tr U_p†) 1`, which is even under the charge conjugation, has in the first order the
energy `+ β`, and the odd one `- β`. So for `β = -1 / (2 g²) < 0` the even states are the
lower ones.

For `N ≠ 3` the integral of `(tr U)³` over `SU(N)`, `N ≥ 3`, vanishes, and the splitting is of the
second order.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- `Q_3(0, 1) = 1`: the trivial representation occurs once in `3 ⊗ 3 ⊗ 3`. -/
theorem coeffQ_three : OneLink.coeffQ 3 0 1 = 1 := by
  have h1 : (Finset.piAntidiag (univ : Finset (Fin 3)) 0).filter Antitone = {0} := by
    rw [Finset.piAntidiag_zero, Finset.filter_singleton, ite_eq_left]
    exact fun _ _ _ ↦ le_rfl
  have h2 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h3 : Ioi (1 : Fin 3) = {2} := by decide
  have h4 : Ioi (2 : Fin 3) = ∅ := by decide
  rw [OneLink.coeffQ]
  rw [show ((Finset.piAntidiag (univ : Finset (Fin 3)) 0).filter Antitone) = {0} from by
    convert h1, Finset.sum_singleton]
  norm_num [OneLink.dimSym, Fin.sum_univ_three, Fin.prod_univ_three, h2, h3, h4, Nat.factorial]

section Characters

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **The integrals of three characters of `SU(3)`**: one if all are `tr U` or all are `tr U†`, and
zero otherwise. -/
theorem integral_three_orientedTrace (s t s' : Bool) :
    ∫ g, orientedTrace (specialUnitaryHom (Fin 3)) s g *
      orientedTrace (specialUnitaryHom (Fin 3)) t g *
        orientedTrace (specialUnitaryHom (Fin 3)) s' g ∂μ =
      if s = t ∧ t = s' then 1 else 0 := by
  have h1 : ∫ g : specialUnitaryGroup (Fin 3) ℂ, (specialUnitaryHom (Fin 3) g).trace ^ 3 ∂μ =
      1 := by
    have h := OneLink.integral_trace_pow (N := 3) μ (by norm_num) 0 1
    rw [coeffQ_three, zero_add, one_mul, Complex.ofReal_one] at h
    simp only [pow_zero, star_one, mul_one] at h
    exact h
  have h2 : ∫ g : specialUnitaryGroup (Fin 3) ℂ, (specialUnitaryHom (Fin 3) g).trace ^ 2 *
      star (specialUnitaryHom (Fin 3) g).trace ∂μ = 0 := by
    have h := OneLink.integral_trace_pow_eq_zero (N := 3) μ (by norm_num) (a := 2) (b := 1)
      (by decide)
    simp only [pow_one] at h
    exact h
  have hs : ∀ g, orientedTrace (specialUnitaryHom (Fin 3)) true g =
      star (specialUnitaryHom (Fin 3) g).trace := fun g ↦
    (star_orientedTrace specialUnitaryHom_mem_unitaryGroup false g).symm
  have h1' : ∫ g : specialUnitaryGroup (Fin 3) ℂ, star (specialUnitaryHom (Fin 3) g).trace ^ 3 ∂μ =
      1 := by
    have h := congrArg (starRingEnd ℂ) h1
    rw [← integral_conj, map_one] at h
    simpa only [map_pow, ← Complex.star_def] using h
  have h2' : ∫ g : specialUnitaryGroup (Fin 3) ℂ, star (specialUnitaryHom (Fin 3) g).trace ^ 2 *
      (specialUnitaryHom (Fin 3) g).trace ∂μ = 0 := by
    have h := congrArg (starRingEnd ℂ) h2
    rw [← integral_conj, map_zero] at h
    simpa only [map_mul, map_pow, ← Complex.star_def, star_star] using h
  have hf : ∀ g, orientedTrace (specialUnitaryHom (Fin 3)) false g =
      (specialUnitaryHom (Fin 3) g).trace := fun g ↦ rfl
  cases s <;> cases t <;> cases s' <;> simp only [hs, hf, reduceCtorEq, and_true, and_false,
    and_self, ite_true, ite_false]
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h1
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h2
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h2
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h2'
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h2
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h2'
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h2'
  · exact (integral_congr_ae (.of_forall fun g ↦ by ring)).trans h1'

variable {μ} {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  {L D : ℕ} [NeZero L]

include hb

/-- **The first order for `SU(3)`**: the magnetic energy couples the two orientations of one
plaquette. -/
theorem IsLinkBasis.firstForm_three (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    (p q : PlaquetteIndex L D) (s s' : Bool) :
    firstForm (∑ r, hb.magneticOperator (β r) (hypercubicSquares L D r).2.steps) (fun _ ↦ o)
      (hb.loopOperator (orientedSteps p s) (ketL2 fun _ ↦ o))
      (hb.loopOperator (orientedSteps q s') (ketL2 fun _ ↦ o)) =
        if p = q ∧ s ≠ s' then if s then β p else star (β p) else 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  have h0 : ∀ v : Fin 3 → ℂ, (∀ g, specialUnitaryHom (Fin 3) g *ᵥ v = v) → v = 0 :=
    eq_zero_of_forall_mulVec_eq specialUnitaryHom_mem_unitaryGroup
      (fun X hX ↦ mem_range_scalar_of_commute_specialUnitary hX) (by
        obtain ⟨z₀, hz₀, -⟩ := exists_centre_rootN (N := 3)
        refine ⟨z₀, fun h ↦ (isPrimitiveRoot_rootN (N := 3)).ne_one (by norm_num) ?_⟩
        rw [hz₀] at h
        have h1 := congrFun (congrFun h 0) 0
        simpa using h1)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
    specialUnitaryHom_injective (hypercubicTorus L D)
  rw [firstForm, hb.inner_magnetic_bare h0, zero_mul, sub_zero,
    hb.inner_magnetic_plaquettes hJ hL h0, integral_three_orientedTrace,
    integral_three_orientedTrace]
  by_cases hpq : p = q
  · cases s <;> cases s' <;> simp [hpq]
  · simp [hpq]

end Characters

/-! ### The eigenvalues of the first order -/

section FirstOrder

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The matrix with the number `e` on the diagonal that couples the two values of a truth value by
`β_p`. -/
def splittingMatrix (e : ℝ) (β : P → ℂ) : Matrix (P × Bool) (P × Bool) ℂ :=
  .of fun i j ↦ (if i = j then (e : ℂ) else 0) +
    if i.1 = j.1 ∧ i.2 ≠ j.2 then if i.2 then β i.1 else star (β i.1) else 0

omit [Fintype P] in
theorem isHermitian_splittingMatrix (e : ℝ) (β : P → ℂ) : (splittingMatrix e β).IsHermitian := by
  ext ⟨p, s⟩ ⟨q, s'⟩
  simp only [splittingMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, Prod.mk.injEq, star_add]
  by_cases hpq : p = q
  · subst hpq
    cases s <;> cases s' <;> simp
  · simp [hpq, Ne.symm hpq]

/-- **The eigenvalues** of the matrix are `e ± |β_p|`. -/
theorem charpoly_splittingMatrix (e : ℝ) (β : P → ℂ) :
    (splittingMatrix e β).charpoly = ∏ i : P × Bool,
      (Polynomial.X - Polynomial.C ((e + (if i.2 then -1 else 1) * ‖β i.1‖ : ℝ) : ℂ)) := by
  refine Polynomial.funext fun z ↦ ?_
  let f : Bool × P ≃ P × Bool := Equiv.prodComm _ _
  have h1 : (Matrix.scalar (P × Bool) z - splittingMatrix e β).submatrix f f =
      Matrix.blockDiagonal fun p ↦ Matrix.of fun s s' : Bool ↦
        if s = s' then z - e else if s then -β p else -star (β p) := by
    ext ⟨s, p⟩ ⟨s', q⟩
    rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    change Matrix.scalar (P × Bool) z (p, s) (q, s') - splittingMatrix e β (p, s) (q, s') = _
    simp only [splittingMatrix, Matrix.of_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Prod.mk.injEq]
    by_cases hpq : p = q
    · subst hpq
      cases s <;> cases s' <;> simp
    · simp [hpq]
  rw [Matrix.eval_charpoly, ← Matrix.det_submatrix_equiv_self f, h1, Matrix.det_blockDiagonal,
    Polynomial.eval_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have h2 : starRingEnd ℂ (β p) * β p = (‖β p‖ : ℂ) ^ 2 := Complex.conj_mul' _
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two, Fintype.prod_bool]
  simp [finTwoEquiv, ← starRingEnd_apply]
  linear_combination -h2

end FirstOrder

/-! ### The states -/

section States

variable {X I : Type*} [Fintype I]

/-- An orthonormal basis of eigenvectors of the matrix of an operator gives orthonormal eigenvectors
of the operator, with the same span. -/
theorem exists_eigenstates {d : X → ℝ} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Φ : I → ℓ²(X, ℂ)}
    (hΦ : Orthonormal ℂ Φ) {t : Matrix I I ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x)
    (v : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) {τ : I → ℝ}
    (hv : ∀ i, t *ᵥ (v i).ofLp = (τ i : ℂ) • (v i).ofLp) :
    ∃ Ψ : I → ℓ²(X, ℂ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range Φ) ∧
      ∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = τ i * Ψ i x := by
  classical
  let Ψ : I → ℓ²(X, ℂ) := fun i ↦ ∑ j, v i j • Φ j
  have h1 : Orthonormal ℂ Ψ := orthonormal_iff_ite.2 fun i i' ↦ by
    rw [← orthonormal_iff_ite.1 v.orthonormal i i', PiLp.inner_apply]
    change ⟪∑ j, v i j • Φ j, ∑ j, v i' j • Φ j⟫_ℂ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, hΦ.inner_right_fintype, RCLike.inner_apply, mul_comm]
  refine ⟨Ψ, h1, ?_, fun i x ↦ ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Φ)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [finrank_span_eq_card h1.linearIndependent, finrank_span_eq_card hΦ.linearIndependent]
  · have h2 : Ψ i x = ∑ j, v i j * Φ j x := by
      simp only [Ψ, lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h3 : B (Ψ i) x = ∑ j, v i j * B (Φ j) x := by
      simp only [Ψ, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h4 : ∀ k, ∑ j, t k j * v i j = τ i * v i k := fun k ↦ congrFun (hv i) k
    calc _ = ∑ j, v i j * (d x * Φ j x + B (Φ j) x) := by
          rw [h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k, (∑ j, t k j * v i j) * Φ k x := by
          simp only [hHΦ, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [h2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [h4, mul_assoc]

end States

/-- **The matrix of the band of `SU(3)` up to the second order**: `16 a / 3` and the coupling of the
two orientations of a plaquette. -/
theorem IsLinkBasis.IsCovariantBand.norm_sub_splittingMatrix_le
    [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin 3))}
    {L D : ℕ} [NeZero L] (hL : 5 ≤ L) {β : Directions D → ℂ} {a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand Prod.fst Prod.snd β a θ K g Ψ E Φ t lam)
    (i j : PlaquetteIndex L D × Bool) :
    ‖(t.submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) -
        splittingMatrix (E 0 + 16 / 3 * a) fun p : PlaquetteIndex L D ↦ β p.2) i j‖ ≤
      K * (θ ^ 2 / a) * Real.exp (-(1 / 2 / 2 *
        ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ))) := by
  classical
  have hc : 4 * a * fundamentalCasimir (Fin 3) = 16 / 3 * a := by
    rw [fundamentalCasimir, Fintype.card_fin]
    norm_num
    ring
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  have h2 := h.first_order (f i) (f j)
  rw [hb.firstForm_three (by omega) (fun p ↦ β p.2) ((f i).1, (f i).2.1) ((f j).1, (f j).2.1)
    (f i).2.2 (f j).2.2, hc] at h2
  refine (le_of_eq (congrArg norm ?_)).trans (h2.trans (le_of_eq ?_))
  · change t (f i) (f j) - ((if i = j then ((E 0 + 16 / 3 * a : ℝ) : ℂ) else 0) + _) = _
    rw [← sub_sub]
    simp only [f.injective.eq_iff]
    rfl
  · congr 2
    change -((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4 : ℝ) = _
    ring

/-- **The splitting of the band of one glueball of `SU(3)`** on the torus. There are an orthonormal
basis `b` of the functions of a link and constants `x₀, K, K', g > 0` that depend on `D` only, with
the following property. On the hypercubic torus of period `L ≥ 5` let the coupling `β_{μν}` of a
plaquette depend on its directions only, and let `0 < a`, `0 < θ ≤ x₀ a` and `|β_{μν}| ≤ θ`. The
band of one glueball (`LGT.YangMills.IsLinkBasis.IsCovariantBand`) has an orthonormal basis of
eigenvectors `Ψ'_{p, r}`, two for each plaquette `p`, with the energies

`|E'_{p, ±} - (E_0 + (16 / 3) a ± |β_p|)| ≤ K' θ² / a`.

By the definition of the band, `Ψ_0` is the ground state with the energy `E_0`, and all
gauge-invariant states orthogonal to `Ψ_0` and to the band have the energy
`E_0 + (1 - K θ / a) a (16 / 3 + g)` or more. If `θ² / a` is small compared with `|β_p| > 0`, one
coupling for all plaquettes, the band consists of two separate parts with one state for each
plaquette. -/
theorem exists_glueball_splitting [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 3) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : Directions D → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, ‖β q‖ ≤ θ) →
        m = Fintype.card ((Fin D → ZMod L) × Directions D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : (Fin D → ZMod L) × Directions D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
            ((Fin D → ZMod L) × Directions D × Bool) ℂ) (lam : (Fin D → ZMod L) → ℂ)
          (Ψ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E' : PlaquetteIndex L D × Bool → ℝ),
          hb.IsCovariantBand Prod.fst Prod.snd β a θ K g Ψ E Φ t lam ∧ Orthonormal ℂ Ψ' ∧
          Submodule.span ℂ (Set.range Ψ') =
            Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ' i x + (∑ p : PlaquetteIndex L D,
            hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
              E' i * Ψ' i x) ∧
          ∀ p r, |E' (p, r) - (E 0 + 16 / 3 * a + (if r then -1 else 1) * ‖β p.2‖)| ≤
            K' * (θ ^ 2 / a) := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool le_rfl hT hR hb hl D
  have hN1 := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  set N := plaquetteSum D (Fintype.card (Directions D × Bool)) with hN
  refine ⟨b, C, o, hb, hR, x₀, K, K * N, g, hx₀, hK, by positivity, hg, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H hL ha hθ hθx hβ hm
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  set e : ℝ := E 0 + 16 / 3 * a with he
  -- the first order
  have h1 := h.norm_sub_splittingMatrix_le hL
  have h2 : ∀ x : Fin D → ZMod L, ∑ j : PlaquetteIndex L D × Bool, Real.exp (-(1 / 2 / 2 *
      ((hypercubicNeighbours L D).dist x j.1.1 : ℝ))) ≤ N := fun x ↦ by
    refine (le_of_eq ?_).trans (sum_exp_dist_plaquette_le (Q := Directions D × Bool) x)
    exact f.sum_comp fun j ↦ Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist x j.1 : ℝ)))
  have hM0 : 0 ≤ K * (θ ^ 2 / a) := by positivity
  obtain ⟨v, τ, hv, hτ, -⟩ := exists_eigenbasis_near (A := t.submatrix f f)
    (B := splittingMatrix e fun p : PlaquetteIndex L D ↦ β p.2) (h.isHermitian.submatrix f)
    (isHermitian_splittingMatrix _ _) (charpoly_splittingMatrix _ _)
    (η := K * (θ ^ 2 / a) * N) (norm_toLp_mulVec_le (by positivity)
      (fun i ↦ (Finset.sum_le_sum fun j _ ↦ h1 i j).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h2 _) hM0))
      (fun j ↦ (Finset.sum_le_sum fun i _ ↦ h1 i j).trans (by
        rw [← Finset.mul_sum]
        simp only [SimpleGraph.dist_comm (v := j.1.1)]
        exact mul_le_mul_of_nonneg_left (h2 _) hM0)))
  obtain ⟨Ψ', h3, h4, h5⟩ := exists_eigenstates (Φ := Φ ∘ f) (t := t.submatrix f f)
    (h.basis_orthonormal.comp f f.injective)
    (fun j x ↦ (h.basis_eigen (f j) x).trans (f.sum_comp fun i ↦ t i (f j) * Φ i x).symm) v hv
  refine ⟨Ψ, E, Φ, t, lam, Ψ', τ, h, h3, ?_, h5, fun p r ↦ ?_⟩
  · rw [h4, f.surjective.range_comp, h.span_eq]
  · refine (hτ (p, r)).trans (le_of_eq ?_)
    ring

end YangMills

end LGT

end
