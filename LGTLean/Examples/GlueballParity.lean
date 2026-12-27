/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSplitting
import LGTLean.Models.YangMills.FieldConjugation
import LGTLean.Models.YangMills.GlueballVacuumPhase

/-!
# The charge conjugation of the glueballs of `SU(3)`

For the group `SU(3)`, real couplings and strong coupling the band of one glueball splits in the
first order into two parts (`LGTLean/Examples/GlueballSplitting.lean`). The charge conjugation `C`
of the gauge field commutes with the Hamiltonian
`H = a Σ_e E_e² + Σ_p β_p (tr U_p + tr U_p†)` and tells the two parts apart. On the torus the ground
state has `C = +1`, and above its energy

* the states with `C = +1` have the energies `(16 / 3) a + β_p`;
* the states with `C = -1` have the energies `(16 / 3) a - β_p`,

up to `O(θ² / a)` (`LGT.YangMills.exists_glueball_parity`). In the Kogut–Susskind Hamiltonian
`β = -1 / (2 g²) < 0`, so the lighter glueball has `C = +1`.

*Proof.* `C` exchanges the two orientations of a plaquette, hence also the two states `Φ_{p, ±}` of
the covariant basis of the band. So the matrix `t` of `H` is
diagonal in the blocks of `Φ_{p, +} ± Φ_{p, -}`, and in each of them it is a multiple of the
identity in the first order. That `C` fixes the ground state follows from the case without magnetic
energy, since the gap is uniform in the coupling
(`LGTLean/Models/YangMills/GlueballVacuumPhase.lean`).

The volume is finite, with constants that do not depend on it.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-! ### Two states that a symmetry exchanges -/

section Pairs

variable {X P : Type*} [Fintype P] [DecidableEq P]

/-- The sign of a parity: `1` for `false` and `-1` for `true`. -/
def bandSign (r : Bool) : ℝ := if r then -1 else 1

theorem bandSign_mul_self (r : Bool) : bandSign r * bandSign r = 1 := by
  cases r <;> simp [bandSign]

/-- The combination `(Φ_{p, +} ± Φ_{p, -}) / √2`. -/
def parityState (Φ : P × Bool → ℓ²(X, ℂ)) (r : Bool) (p : P) : ℓ²(X, ℂ) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (Φ (p, false) + (bandSign r : ℂ) • Φ (p, true))

omit [Fintype P] [DecidableEq P] in
theorem apply_parityState {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {z : ℂ} {Φ : P × Bool → ℓ²(X, ℂ)}
    (hC : ∀ p s, C (Φ (p, s)) = z • Φ (p, !s)) (r : Bool) (p : P) :
    C (parityState Φ r p) = ((bandSign r : ℂ) * z) • parityState Φ r p := by
  have h1 : (bandSign r : ℂ) * bandSign r = 1 := by exact_mod_cast bandSign_mul_self r
  rw [parityState, map_smul, map_add, map_smul, hC, hC, Bool.not_false, Bool.not_true]
  match_scalars
  · linear_combination -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z * h1
  · ring

omit [Fintype P] in
theorem orthonormal_parityState {Φ : P × Bool → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ) (r : Bool) :
    Orthonormal ℂ (parityState Φ r) := by
  refine orthonormal_iff_ite.2 fun p q ↦ ?_
  have h1 : (bandSign r : ℂ) * bandSign r = 1 := by exact_mod_cast bandSign_mul_self r
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have h3 := orthonormal_iff_ite.1 hΦ
  simp only [parityState, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h3,
    Prod.mk.injEq, map_inv₀, Complex.conj_ofReal, and_true, and_false, ite_false,
    Bool.false_eq_true, reduceCtorEq]
  split_ifs
  · linear_combination h2 * 2 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * h1
  · ring

omit [Fintype P] [DecidableEq P] in
/-- The two parts together span the band. -/
theorem mem_span_parityState (Φ : P × Bool → ℓ²(X, ℂ)) (i : P × Bool) :
    Φ i ∈ Submodule.span ℂ (Set.range fun j : P × Bool ↦ parityState Φ j.2 j.1) := by
  obtain ⟨p, s⟩ := i
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 zero_lt_two).ne'
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h2
  have h4 : Φ (p, s) = (((Real.sqrt 2 : ℝ) : ℂ) / 2) • (parityState Φ false p +
      (bandSign s : ℂ) • parityState Φ true p) := by
    simp only [parityState, bandSign]
    cases s
    · simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_one, Complex.ofReal_neg]
      match_scalars <;> first | linear_combination h3 | linear_combination -h3 | ring
    · simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_one, Complex.ofReal_neg]
      match_scalars <;> first | linear_combination h3 | linear_combination -h3 | ring
  rw [h4]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨(p, false), rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, true), rfl⟩)))

/-- The matrix of one of the two parts. -/
def parityMatrix (t : Matrix (P × Bool) (P × Bool) ℂ) (r : Bool) : Matrix P P ℂ :=
  .of fun p q ↦ t (p, false) (q, false) + (bandSign r : ℂ) * t (p, false) (q, true)

omit [Fintype P] [DecidableEq P] in
theorem isHermitian_parityMatrix {t : Matrix (P × Bool) (P × Bool) ℂ} (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s')) (r : Bool) :
    (parityMatrix t r).IsHermitian := by
  ext p q
  simp only [parityMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_mul',
    ht.apply]
  rw [← hflip p true q false, Complex.star_def, Complex.conj_ofReal]
  rfl

omit [Fintype P] in
/-- The first order for a real coupling is diagonal in the two parts. -/
theorem parityMatrix_splittingMatrix (e : ℝ) (β : P → ℝ) (r : Bool) :
    parityMatrix (splittingMatrix e fun p ↦ (β p : ℂ)) r =
      Matrix.diagonal fun p ↦ ((e + bandSign r * β p : ℝ) : ℂ) := by
  ext p q
  rw [parityMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  simp only [splittingMatrix, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq]

omit [DecidableEq P] in
/-- **The Hamiltonian on one of the two parts.** -/
theorem energy_parityState {d : X → ℝ} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Φ : P × Bool → ℓ²(X, ℂ)}
    {t : Matrix (P × Bool) (P × Bool) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s')) (r : Bool) (q : P) (x : X) :
    (d x : ℂ) * parityState Φ r q x + B (parityState Φ r q) x =
      ∑ p, parityMatrix t r p q * parityState Φ r p x := by
  have h1 : (bandSign r : ℂ) * bandSign r = 1 := by exact_mod_cast bandSign_mul_self r
  have h2 : ∀ p, parityState Φ r p x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (Φ (p, false) x + bandSign r * Φ (p, true) x) := fun p ↦ rfl
  have h3 : B (parityState Φ r q) x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (B (Φ (q, false)) x + bandSign r * B (Φ (q, true)) x) := by
    rw [parityState, map_smul, map_add, map_smul]
    rfl
  have h4 := hHΦ (q, false) x
  have h5 := hHΦ (q, true) x
  rw [h2, h3]
  have h6 : (d x : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (Φ (q, false) x + bandSign r * Φ (q, true) x)) + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (B (Φ (q, false)) x + bandSign r * B (Φ (q, true)) x) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (∑ i, t i (q, false) * Φ i x + bandSign r * ∑ i, t i (q, true) * Φ i x) := by
    rw [← h4, ← h5]
    ring
  rw [h6, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [h2, Fintype.sum_bool, Fintype.sum_bool, parityMatrix, Matrix.of_apply]
  have h7 : t (p, true) (q, false) = t (p, false) (q, true) := hflip p false q true
  have h8 : t (p, true) (q, true) = t (p, false) (q, false) := hflip p false q false
  rw [h7, h8]
  linear_combination -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * t (p, false) (q, true) * Φ (p, true) x * h1

/-- **A band of pairs of states that a symmetry exchanges.** Let `H = d + B` have the matrix `t` in
the orthonormal states `Φ_{p, ±}`, and let the symmetry `C` exchange `Φ_{p, +}` and `Φ_{p, -}` up to
a phase `z`. If the matrices of `H` on the two parts `C = ± z` are close to the numbers `e_{p, ±}`,
then `H` has orthonormal eigenvectors with these parities and with energies close to `e_{p, ±}`,
and they have the same span as the `Φ`. -/
theorem exists_parity_eigenstates {d : X → ℝ} {B C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Φ : P × Bool → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ) {t : Matrix (P × Bool) (P × Bool) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x) (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s'))
    (hCi : ∀ u v, ⟪C u, C v⟫_ℂ = ⟪u, v⟫_ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hC : ∀ p s, C (Φ (p, s)) = z • Φ (p, !s)) {e : P × Bool → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ r p, ∑ q, ‖(parityMatrix t r - Matrix.diagonal fun p ↦ (e (p, r) : ℂ)) p q‖ ≤ η)
    (hcol : ∀ r q, ∑ p, ‖(parityMatrix t r - Matrix.diagonal fun p ↦ (e (p, r) : ℂ)) p q‖ ≤ η) :
    ∃ (Ψ : P × Bool → ℓ²(X, ℂ)) (E : P × Bool → ℝ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = E i * Ψ i x) ∧
      (∀ p r, C (Ψ (p, r)) = ((bandSign r : ℂ) * z) • Ψ (p, r)) ∧ ∀ i, |E i - e i| ≤ η := by
  have key : ∀ r : Bool, ∃ (Ψ : P → ℓ²(X, ℂ)) (τ : P → ℝ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range (parityState Φ r)) ∧
      (∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = τ i * Ψ i x) ∧
        ∀ p, |τ p - e (p, r)| ≤ η := fun r ↦ by
    have hdiag : (Matrix.diagonal fun p ↦ (e (p, r) : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun p ↦ Complex.conj_ofReal _)
    obtain ⟨v, τ, hv, hτ, -⟩ := exists_eigenbasis_near (isHermitian_parityMatrix ht hflip r) hdiag
      (lam := fun p ↦ e (p, r)) (Matrix.charpoly_diagonal _)
      (norm_toLp_mulVec_le hη (hrow r) (hcol r))
    obtain ⟨Ψ, h1, h2, h3⟩ := exists_eigenstates (orthonormal_parityState hΦ r)
      (energy_parityState hHΦ hflip r) v hv
    exact ⟨Ψ, τ, h1, h2, h3, hτ⟩
  choose Ψ τ h1 h2 h3 h4 using key
  have h5 : ∀ r, ∀ u ∈ Submodule.span ℂ (Set.range (parityState Φ r)),
      C u = ((bandSign r : ℂ) * z) • u := fun r u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨p, rfl⟩ := hu
      exact apply_parityState hC r p
    | zero => rw [map_zero, smul_zero]
    | add u v _ _ h h' => rw [map_add, h, h', smul_add]
    | smul k u _ h => rw [map_smul, h, smul_comm]
  have h6 : ∀ r p, C (Ψ r p) = ((bandSign r : ℂ) * z) • Ψ r p := fun r p ↦
    h5 r _ (h2 r ▸ Submodule.subset_span ⟨p, rfl⟩)
  refine ⟨fun i ↦ Ψ i.2 i.1, fun i ↦ τ i.2 i.1, orthonormal_iff_ite.2 ?_, le_antisymm ?_ ?_,
    fun i ↦ h3 i.2 i.1, fun p r ↦ h6 r p, fun i ↦ h4 i.2 i.1⟩
  · rintro ⟨p, r⟩ ⟨q, s⟩
    by_cases hrs : r = s
    · subst hrs
      simpa using orthonormal_iff_ite.1 (h1 r) p q
    · rw [ite_eq_right fun h ↦ hrs (congrArg Prod.snd h)]
      have h7 := hCi (Ψ r p) (Ψ s q)
      have h8 : (bandSign r : ℂ) * bandSign s = -1 := by
        cases r <;> cases s <;> simp [bandSign] at hrs ⊢
      have h9 : starRingEnd ℂ z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
      rw [h6, h6, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal] at h7
      have h10 : ⟪Ψ r p, Ψ s q⟫_ℂ = -⟪Ψ r p, Ψ s q⟫_ℂ := by
        linear_combination -h7 + starRingEnd ℂ z * z * ⟪Ψ r p, Ψ s q⟫_ℂ * h8 -
          ⟪Ψ r p, Ψ s q⟫_ℂ * h9
      exact self_eq_neg.1 h10
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨p, r⟩, rfl⟩
    have h7 : Ψ r p ∈ Submodule.span ℂ (Set.range (parityState Φ r)) :=
      h2 r ▸ Submodule.subset_span ⟨p, rfl⟩
    refine Submodule.span_le.2 ?_ h7
    rintro _ ⟨q, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (mem_span_parityState Φ i)
    rintro _ ⟨⟨p, r⟩, rfl⟩
    have h7 : parityState Φ r p ∈ Submodule.span ℂ (Set.range (Ψ r)) :=
      (h2 r).symm ▸ Submodule.subset_span ⟨p, rfl⟩
    refine Submodule.span_mono ?_ h7
    rintro _ ⟨q, rfl⟩
    exact ⟨(q, r), rfl⟩

end Pairs

/-- **The two glueballs of `SU(3)` and the charge conjugation**, on the torus. There are an
orthonormal basis `b` of the functions of a link and constants `x₀, K, K', g > 0` that depend on `D`
only, with the following property. On the hypercubic torus of period `L ≥ 5` let the coupling
`β_{μν}` of a plaquette be real and depend on its directions only, and let `0 < a`, `0 < θ ≤ x₀ a`
and `|β_{μν}| ≤ θ`. The charge conjugation `C` of the gauge field,
`(C ψ)(U) = ψ(Ū)` (`LGT.YangMills.IsLinkBasis.IsFieldConjugation`), exists. For the band of one
glueball (`LGT.YangMills.IsLinkBasis.IsCovariantBand`) with the ground state `Ψ_0`:

* `C Ψ_0 = Ψ_0`, and the translations fix `Ψ_0`;
* the band has an orthonormal basis of eigenvectors `Ψ'_{p, ±}`, two for each plaquette `p`, with
  `C Ψ'_{p, ±} = ± Ψ'_{p, ±}` and the energies
  `|E'_{p, ±} - (E_0 + (16 / 3) a ± β_p)| ≤ K' θ² / a`;
* **the gaps for the two parities**: a gauge-invariant eigenvector `w ≠ 0` of `H` with
  `C w = ± w` that is orthogonal to `Ψ_0` has one of the energies `E'_{p, ±}` with the same sign,
  or at least the energy `E_0 + (1 - K θ / a) a (16 / 3 + g)`.

The signs are `r = false` for `+` and `r = true` for `-`. -/
theorem exists_glueball_parity [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 3) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : Directions D → ℝ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, |β q| ≤ θ) →
        m = Fintype.card ((Fin D → ZMod L) × Directions D × Bool) →
        ∃ Cj : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
          hb.IsFieldConjugation (Fin D → ZMod L) (specialUnitaryConj (Fin 3)) Cj ∧
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : (Fin D → ZMod L) × Directions D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
            ((Fin D → ZMod L) × Directions D × Bool) ℂ) (lam : (Fin D → ZMod L) → ℂ)
          (Ψ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E' : PlaquetteIndex L D × Bool → ℝ),
          hb.IsCovariantBand Prod.fst Prod.snd (fun q ↦ (β q : ℂ)) a θ K g Ψ E Φ t lam ∧
          Cj (Ψ 0) = Ψ 0 ∧ (∀ v, lam v = 1) ∧ Orthonormal ℂ Ψ' ∧
          Submodule.span ℂ (Set.range Ψ') =
            Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ' i x + (∑ p : PlaquetteIndex L D,
            hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
              E' i * Ψ' i x) ∧
          (∀ p r, Cj (Ψ' (p, r)) = (bandSign r : ℂ) • Ψ' (p, r)) ∧
          (∀ p r, |E' (p, r) - (E 0 + 16 / 3 * a + bandSign r * β p.2)| ≤ K' * (θ ^ 2 / a)) ∧
          ∀ (r : Bool) (e : ℝ), ∀ w ∈ invariantLinks b (hypercubicTorus L D), w ≠ 0 →
            (∀ x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x + (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x = e * w x) →
            Cj w = (bandSign r : ℂ) • w → ⟪Ψ 0, w⟫_ℂ = 0 →
              (∃ p, e = E' (p, r)) ∨ E 0 + (1 - K * (θ / a)) * (a * (16 / 3 + g)) ≤ e := by
  classical
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool le_rfl hT hR hb hl D
  have hN1 := one_le_plaquetteSum D (Fintype.card (Directions D))
  set N := plaquetteSum D (Fintype.card (Directions D)) with hN
  refine ⟨b, C, o, hb, hR, min x₀ (1 / (2 * K)), K, 2 * (K * N), g,
    by positivity, hK, by positivity,
    hg, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  have hKθ : K * θ ≤ a / 2 := by
    have k1 := hθx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
    calc K * θ ≤ K * (1 / (2 * K) * a) := mul_le_mul_of_nonneg_left k1 hK.le
      _ = a / 2 := by field_simp
  replace hθx := hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have hc3 : fundamentalCasimir (Fin 3) = 4 / 3 := by
    rw [fundamentalCasimir, Fintype.card_fin]
    norm_num
  obtain ⟨Cj, hCj⟩ := hb.exists_isFieldConjugation (θ := specialUnitaryConj (Fin 3))
    specialUnitaryHom_injective (hypercubicTorus L D) continuous_specialUnitaryConj
    surjective_specialUnitaryConj
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun q ↦ (β q : ℂ)) hL ha hθ hθx
    (fun q ↦ by rw [Complex.norm_real]; exact hβ q) hm
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  -- the charge conjugation on the band
  have hsym : ∀ s : ℝ, _ := fun s ↦ hCj.isEnergySymmetry continuous_specialUnitaryConj
    surjective_specialUnitaryConj isDualHom_specialUnitaryConj hT a
      (β := fun p : PlaquetteIndex L D ↦ (s : ℂ) * β p.2)
      fun p ↦ by rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hloop := fun (i : (Fin D → ZMod L) × Directions D × Bool) w ↦
    hCj.loopOperator continuous_specialUnitaryConj surjective_specialUnitaryConj
      isDualHom_specialUnitaryConj (i.1, i.2.1) i.2.2 w
  let π : Equiv.Perm ((Fin D → ZMod L) × Directions D × Bool) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)
  obtain ⟨z, hz, hz0, hzΦ, hzt⟩ := h.symmetry Cj π
    (by simpa only [Complex.ofReal_one, one_mul] using hsym 1) hloop
  have hfam := fun (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) ↦
    H (β := fun q ↦ (s : ℂ) * β q) hL ha hθ hθx (fun q ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (hβ q)) hm
  have hc0 : 0 < fundamentalCasimir (Fin 3) := by rw [hc3]; norm_num
  have hK1 : K * (θ / a) ≤ 1 / 2 := by rw [← mul_div_assoc, div_le_iff₀ ha]; linarith
  have hK2 : K * θ ≤ 2 * a * fundamentalCasimir (Fin 3) := by rw [hc3]; linarith
  have hlam := h.shift_phase_eq_one hc0 hg ha hK1 hK2 hfam
  obtain rfl : z = 1 := h.phase_eq_one hc0 hg ha hK1 hK2
    (hCj.inner continuous_specialUnitaryConj surjective_specialUnitaryConj)
    (hCj.vacuum continuous_specialUnitaryConj surjective_specialUnitaryConj) (fun s hs0 hs1 ↦ by
      obtain ⟨Ψ', E', Φ', t', lam', h'⟩ := hfam s hs0 hs1
      obtain ⟨z', -, hz', -⟩ := h'.symmetry Cj π (hsym s) hloop
      exact ⟨Ψ', E', Φ', t', lam', h', z', hz'⟩) hz0
  rw [one_smul] at hz0
  have hM0 : 0 ≤ K * (θ ^ 2 / a) := by positivity
  -- the first order on the two parts
  set e : Bool → PlaquetteIndex L D → ℝ := fun r p ↦ E 0 + 16 / 3 * a + bandSign r * β p.2 with he
  have h1 : ∀ r (p q : PlaquetteIndex L D), ‖(parityMatrix (t.submatrix f f) r -
      Matrix.diagonal fun p ↦ (e r p : ℂ)) p q‖ ≤
        2 * (K * (θ ^ 2 / a)) * Real.exp (-(1 / 2 / 2 *
          ((hypercubicNeighbours L D).dist p.1 q.1 : ℝ))) := fun r p q ↦ by
    have k1 := h.norm_sub_splittingMatrix_le hL (p, false) (q, false)
    have k2 := h.norm_sub_splittingMatrix_le hL (p, false) (q, true)
    have k3 : (parityMatrix (t.submatrix f f) r -
        Matrix.diagonal fun p ↦ (e r p : ℂ)) p q =
        (t.submatrix f f - splittingMatrix (E 0 + 16 / 3 * a)
          fun p : PlaquetteIndex L D ↦ (β p.2 : ℂ)) (p, false) (q, false) + bandSign r *
        (t.submatrix f f - splittingMatrix (E 0 + 16 / 3 * a)
          fun p : PlaquetteIndex L D ↦ (β p.2 : ℂ)) (p, false) (q, true) := by
      rw [he]
      dsimp only
      rw [← parityMatrix_splittingMatrix (E 0 + 16 / 3 * a) (fun p : PlaquetteIndex L D ↦ β p.2) r]
      simp only [Matrix.sub_apply, parityMatrix, Matrix.of_apply]
      ring
    have k4 : ‖(bandSign r : ℂ)‖ = 1 := by cases r <;> simp [bandSign]
    rw [k3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, k4, one_mul]
    linarith [k1, k2]
  have h2 : ∀ x : Fin D → ZMod L, ∑ q : PlaquetteIndex L D, Real.exp (-(1 / 2 / 2 *
      ((hypercubicNeighbours L D).dist x q.1 : ℝ))) ≤ N := fun x ↦
    sum_exp_dist_plaquette_le (Q := Directions D) x
  obtain ⟨Ψ', E', h3, h4, h5, h6, h7⟩ := exists_parity_eigenstates (Φ := Φ ∘ f)
    (t := t.submatrix f f) (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦
      ∑ e, a * C (x e).1) (B := ∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (C := Cj)
    (h.basis_orthonormal.comp f f.injective)
    (fun j x ↦ (h.basis_eigen (f j) x).trans (f.sum_comp fun i ↦ t i (f j) * Φ i x).symm)
    (h.isHermitian.submatrix f) (fun p s q s' ↦ hzt (p.1, p.2, s) (q.1, q.2, s'))
    (hCj.inner continuous_specialUnitaryConj surjective_specialUnitaryConj) hz
    (fun p s ↦ hzΦ (p.1, p.2, s))
    (e := fun i ↦ e i.2 i.1)
    (η := 2 * (K * (θ ^ 2 / a)) * N) (by positivity)
    (fun r p ↦ (Finset.sum_le_sum fun q _ ↦ h1 r p q).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h2 _) (by positivity)))
    (fun r q ↦ (Finset.sum_le_sum fun p _ ↦ h1 r p q).trans (by
      rw [← Finset.mul_sum]
      simp only [SimpleGraph.dist_comm (v := q.1)]
      exact mul_le_mul_of_nonneg_left (h2 _) (by positivity)))
  have h8 : Submodule.span ℂ (Set.range Ψ') =
      Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) := by
    rw [h4, f.surjective.range_comp, h.span_eq]
  refine ⟨Cj, hCj, Ψ, E, Φ, t, lam, Ψ', E', h, hz0, hlam, h3, h8, h5,
    fun p r ↦ (h6 p r).trans (by rw [mul_one]), fun p r ↦ ?_,
    fun r e w hwF hw0 hwe hwC hw ↦ ?_⟩
  · refine (h7 (p, r)).trans (le_of_eq ?_)
    ring
  by_contra! hcon
  obtain ⟨hne, hlt⟩ := hcon
  -- the vector is orthogonal to the band
  have h9 : ∀ i, ⟪Ψ' i, w⟫_ℂ = 0 := by
    rintro ⟨p, s⟩
    by_cases hrs : s = r
    · subst hrs
      have hTs : IsSelfAdjoint (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) :=
        isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
      have k1 := inner_energy_comm (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦
        ∑ e, a * C (x e).1) hTs (v := Ψ' (p, s)) (w := w) (z := (E' (p, s) : ℂ) • Ψ' (p, s))
        (z' := (e : ℂ) • w) (fun x ↦ (h5 (p, s) x).symm) fun x ↦ (hwe x).symm
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul] at k1
      refine (mul_eq_zero.1 k1).resolve_left fun k2 ↦ hne p ?_
      exact_mod_cast (sub_eq_zero.1 k2).symm
    · have k1 := hCj.inner continuous_specialUnitaryConj surjective_specialUnitaryConj
        (Ψ' (p, s)) w
      have k2 : (bandSign s : ℂ) * bandSign r = -1 := by
        cases r <;> cases s <;> simp [bandSign] at hrs ⊢
      rw [h6, hwC, mul_one, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at k1
      have k4 : ⟪Ψ' (p, s), w⟫_ℂ = -⟪Ψ' (p, s), w⟫_ℂ := by
        linear_combination -k1 + ⟪Ψ' (p, s), w⟫_ℂ * k2
      exact self_eq_neg.1 k4
  have h10 : ∀ u ∈ Submodule.span ℂ (Set.range Ψ'), ⟪u, w⟫_ℂ = 0 := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact h9 i
    | zero => exact inner_zero_left _
    | add u v _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul k u _ h => rw [inner_smul_left, h, mul_zero]
  have h11 := h.gap w hwF ((e : ℂ) • w) (fun x ↦ (hwe x).symm) fun k ↦ by
    refine Fin.cases hw (fun k ↦ ?_) k
    exact h10 _ (h8 ▸ Submodule.subset_span ⟨k, rfl⟩)
  have hc : 4 * fundamentalCasimir (Fin 3) = 16 / 3 := by
    rw [hc3]
    norm_num
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul] at h11
  have h12 : 0 < ‖w‖ ^ 2 := by positivity
  have h13 : (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2 := by norm_cast
  have h14 := h11.trans_eq (congrArg (e * ·) h13)
  exact absurd (le_of_mul_le_mul_right h14 h12) (not_le.2 hlt)

end YangMills

end LGT

end
