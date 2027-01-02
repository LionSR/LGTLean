/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSplitting
import LGTLean.Examples.MesonBand
import LGTLean.Examples.MesonHopping
import LGTLean.Reduction.LineGraphBand
import LGTLean.Reduction.SecondFormAffine

/-!
# The mesons of the second order: flat bands

The setting is that of `LGTLean/Examples/MesonBand.lean`: `SU(N)`, one species of heavy staggered
quarks at half filling on the torus `(ℤ_L)^D`, at strong coupling. Let the hopping amplitudes have
one absolute value, `|t_e| = θ`, with any phases, and let the couplings of the plaquettes be
`O(θ² / a)`. This is the order of magnitude for the couplings of Kogut and Susskind, `a = g² / 2`,
`|t_e| = 1 / 2` and `β = -1 / (2 g²)`, for which `|β| = θ² / a`.

**Theorem** (`LGT.YangMills.exists_meson_flat_band`). Let `ε = (2 ρ + C_F) a` be the energy of a
quark, a hole and one flux quantum. The `D L^D` energies of the mesons are, up to `K θ³ / a²`
uniformly in the volume, `E_0 + m` with the mass

`m = ε + θ² ((2 N + 4 D - 4) / ε - 2 (N - 1) / σ)`, `σ = 2 ρ a + a (C₂ - C_F)`

(`LGT.YangMills.mesonMass`), `C₂ = (N + 1) (N - 2) / N`, plus

* `(θ² / ε) ∑_μ (2 + 2 cos (2 π k_μ / L))` for one band, `k ∈ (ℤ_L)^D`;
* nothing for the other `D - 1` bands: **they are flat in the second order**.

So for `D ≥ 2` the lightest meson has no definite momentum in this order, and its mass is `m` up to
`K θ³ / a²`. The phases of the hopping amplitudes, for instance the signs of staggered fermions, do
not influence the energies in this order.

*Proof.* In the second order a meson moves only to the links with a common vertex, with the
amplitude `τ_e τ̄_{e'} / ε` (`LGTLean/Examples/MesonHopping.lean`). This is a particle on the line
graph of the lattice (`LGTLean/Reduction/LineGraphBand.lean`). The plaquettes contribute to the
second order only `O(θ³ / a²)` (`LGTLean/Reduction/SecondFormAffine.lean`).

**Limits.** The quarks are heavy, the coupling is strong and the lattice spacing is fixed. The order
that lifts the degeneracy of the flat bands is not computed. The volume is finite, with constants
that do not depend on it.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap Polynomial
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

/-- A shift of a matrix by a number shifts the roots of the characteristic polynomial. -/
theorem charpoly_add_smul_one {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}
    {lam : I → ℂ} (h : M.charpoly = ∏ i, (X - C (lam i))) (z : ℂ) :
    (M + z • (1 : Matrix I I ℂ)).charpoly = ∏ i, (X - C (lam i + z)) := by
  have h1 : M + z • (1 : Matrix I I ℂ) = M - Matrix.scalar I (-z) := by
    rw [map_neg, sub_neg_eq_add, Matrix.smul_one_eq_diagonal]
    rfl
  rw [h1, Matrix.charpoly_sub_scalar, h, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg, map_add]
  ring

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-! ### The common vertices on the torus -/

section Torus

variable {L D : ℕ} [NeZero L] {s : (Fin D → ZMod L) → Bool}
  (hs : ∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e))

include hs

omit [NeZero L] in
/-- The four coincidences of the ends of two links, on a lattice with two sublattices. -/
theorem commonEnds_torus (e e' : (Fin D → ZMod L) × Fin D) :
    commonEnds (hypercubicTorus L D) s e e' =
      ((if e.1 = e'.1 then 1 else 0) + (if e.1 = e'.1 + Pi.single e'.2 1 then 1 else 0) +
        ((if e.1 + Pi.single e.2 1 = e'.1 then 1 else 0) +
          if e.1 + Pi.single e.2 1 = e'.1 + Pi.single e'.2 1 then 1 else 0)) := by
  have h1 := hs e
  have h2 := hs e'
  change s (e.1 + Pi.single e.2 1) = !s e.1 at h1
  change s (e'.1 + Pi.single e'.2 1) = !s e'.1 at h2
  have h3 : ∀ x y : Fin D → ZMod L, s x ≠ s y → x ≠ y := fun x y h h' ↦ h (by rw [h'])
  rw [commonEnds, fullEnd, fullEnd, freeEnd, freeEnd]
  change ((if (if s e.1 then e.1 else e.1 + Pi.single e.2 1) =
    (if s e'.1 then e'.1 else e'.1 + Pi.single e'.2 1) then (1 : ℝ) else 0) +
    if (if s e.1 then e.1 + Pi.single e.2 1 else e.1) =
      (if s e'.1 then e'.1 + Pi.single e'.2 1 else e'.1) then 1 else 0) = _
  cases hb : s e.1 <;> cases hb' : s e'.1 <;> rw [hb] at h1 <;> rw [hb'] at h2 <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false] at h1 h2 ⊢
  · rw [ite_eq_right (h3 e.1 (e'.1 + _) (by rw [hb, h2]; decide)),
      ite_eq_right (h3 (e.1 + _) e'.1 (by rw [hb', h1]; decide))]
    ring
  · rw [ite_eq_right (h3 e.1 e'.1 (by rw [hb, hb']; decide)),
      ite_eq_right (h3 (e.1 + _) (e'.1 + _) (by rw [h1, h2]; decide))]
    ring
  · rw [ite_eq_right (h3 e.1 e'.1 (by rw [hb, hb']; decide)),
      ite_eq_right (h3 (e.1 + _) (e'.1 + _) (by rw [h1, h2]; decide))]
    ring
  · rw [ite_eq_right (h3 e.1 (e'.1 + _) (by rw [hb, h2]; decide)),
      ite_eq_right (h3 (e.1 + _) e'.1 (by rw [hb', h1]; decide))]
    ring

/-- Every link has `2 (2 D - 1)` neighbours. -/
theorem sum_commonEnds_torus (e : (Fin D → ZMod L) × Fin D) :
    ∑ g with g ≠ e, commonEnds (hypercubicTorus L D) s e g = 4 * D - 2 := by
  have h1 : ∑ g, commonEnds (hypercubicTorus L D) s e g = 4 * D := by
    have h2 : ∀ (x : Fin D → ZMod L) (μ : Fin D) (y : Fin D → ZMod L),
        (y = x + Pi.single μ 1) = (x = y - Pi.single μ 1) := fun x μ y ↦
      propext ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp only [commonEnds_torus hs, Finset.sum_add_distrib, Fintype.sum_prod_type_right, h2]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have h2 : commonEnds (hypercubicTorus L D) s e e = 2 := by
    rw [commonEnds, ite_eq_left rfl, ite_eq_left rfl]
    norm_num
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = e), Finset.filter_eq',
    ite_eq_left (Finset.mem_univ e), Finset.sum_singleton, h2] at h1
  linarith

/-- The matrix of the hops through the vertices in terms of the common vertices. -/
theorem starMatrix_mul_apply_eq (τ : (Fin D → ZMod L) × Fin D → ℂ)
    (e e' : (Fin D → ZMod L) × Fin D) : (starMatrix τ * (starMatrix τ)ᴴ) e e' =
      τ e * star (τ e') * (commonEnds (hypercubicTorus L D) s e e' : ℂ) := by
  rw [starMatrix_mul_conjTranspose_apply, commonEnds_torus hs]
  simp only [Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

end Torus

/-! ### The matrix of the second order -/

section Matrix

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  [μ.IsMulLeftInvariant] [DecidableEq ι]
  {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
  {u₀ : κ → ℝ} {f : κ → ℕ} {L D : ℕ} [NeZero L]

/-- The energy `ε` of a quark, a hole and one flux quantum. -/
def bareMesonMass (N : ℕ) (ρ a : ℝ) : ℝ := 2 * (ρ * a) + a * fundamentalCasimir (Fin N)

/-- The part of the second order that does not depend on the link and the momentum. -/
def mesonShift (N D : ℕ) (ρ a θ : ℝ) : ℝ :=
  θ ^ 2 * ((2 * N + 4 * D - 4) / bareMesonMass N ρ a -
    2 * (N - 1) / doublePairEnergy N (ρ * a) a (fundamentalCasimir (Fin N)))

/-- **The mass of the lightest meson** up to the second order in the hopping amplitude. -/
def mesonMass (N D : ℕ) (ρ a θ : ℝ) : ℝ := bareMesonMass N ρ a + mesonShift N D ρ a θ

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [DecidableEq ι] in
theorem hermitianTerm_ofReal_mul {𝔼 κ : Type*} (x : ℝ) (z : ℂ)
    (X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) {B : ℝ}
    (h : IsL2Bounded (configBasisL2 𝔼 κ) (z • X + star z • X') B) :
    hermitianTerm (x * z) X X' = (x : ℂ) • hermitianTerm z X X' := by
  rw [hermitianTerm, hermitianTerm, ← extendL2_smul h, smul_add, smul_smul, smul_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal]

omit [μ.IsMulLeftInvariant] [DecidableEq ι] in
/-- **The plaquettes with a real factor.** -/
theorem IsMesonLink.quarkTerm_ofReal_mul (hl : IsMesonLink μ T b ev o u₀ f)
    (r : (Fin D → ZMod L) ↪ ℕ) (x : ℝ) (β : PlaquetteIndex L D → ℂ)
    (t : (Fin D → ZMod L) × Fin D → ℂ) :
    ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) (fun p ↦ x * β p) t r i =
      ∑ g, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inr g) +
        (x : ℂ) • ∑ p,
          quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inl p) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L)
    (specialUnitaryHom_mem (n := Fin N))
  rw [Fintype.sum_sum_type, add_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact hermitianTerm_ofReal_mul x (β p) _ _ (hF.isL2Bounded_smul_add hl.unitary r (β p) (.inl p))

/-- **The second order without plaquettes is the hopping on the line graph.** For the row of the
link `e` only the amplitudes of the links with a common vertex matter. -/
theorem IsMesonLink.mesonSecondForm_zero (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) (hL : 3 ≤ L) (r : (Fin D → ZMod L) ↪ ℕ) {ρ a θ : ℝ}
    {s : (Fin D → ZMod L) → Bool}
    (hm : IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a) s a
        (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * idleNumber N ρ))
    (hσ : 0 < doublePairEnergy N (ρ * a) a (fundamentalCasimir (Fin N)))
    {t : (Fin D → ZMod L) × Fin D → ℂ} (β : PlaquetteIndex L D → ℂ)
    (e e' : (Fin D → ZMod L) × Fin D)
    (ht : ∀ g, commonEnds (hypercubicTorus L D) s e g ≠ 0 → ‖t g‖ = θ) :
    mesonSecondForm b ev o u₀ r s ρ a (fun p ↦ ((0 : ℝ) : ℂ) * β p) t e e' =
      ((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ * (starMatrix (hopAmplitude (hypercubicTorus L D) s t) *
        (starMatrix (hopAmplitude (hypercubicTorus L D) s t))ᴴ) e e' +
      if e = e' then ((mesonShift N D ρ a θ : ℝ) : ℂ) else 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hsum : ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D)
      (fun p ↦ ((0 : ℝ) : ℂ) * β p) t r i =
        ∑ g, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inr g) := by
    rw [hl.quarkTerm_ofReal_mul, Complex.ofReal_zero, zero_smul, add_zero]
  have hsil := hm.isSilent_mesonState (plaq := hypercubicSquares L D)
    (β := fun p ↦ ((0 : ℝ) : ℂ) * β p) (t := t) r hU hl.unitary hl.basis
    (hasSimplePlaquettes_torus (d := D) hL)
  rw [hsum] at hsil
  have hε : bareMesonMass N ρ a = 2 * (ρ * a) + a * fundamentalCasimir (Fin N) := rfl
  have h1 := hm.secondForm_mesonState (plaq := hypercubicSquares L D) (β := β) (t := t) r hU
    hl.unitary hl.basis hT (fun X ↦ mem_lieAlgebra_specialUnitary X)
    (fun e e' ↦ eq_of_ends_torus (s := s) (d := D) hL e e') (by rwa [Fintype.card_fin])
    hsil.inner hsil.vacuum e e'
  rw [mesonSecondForm, hsum]
  refine h1.trans ?_
  rw [starMatrix_mul_apply_eq hm.bipartite, Fintype.card_fin, ← hε]
  by_cases hee : e = e'
  · subst hee
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h3 : commonEnds (hypercubicTorus L D) s e e = 2 := by
      rw [commonEnds, ite_eq_left rfl, ite_eq_left rfl]
      norm_num
    have hte : ‖t e‖ = θ := ht e (by rw [h3]; norm_num)
    have h2 : hopAmplitude (hypercubicTorus L D) s t e *
        star (hopAmplitude (hypercubicTorus L D) s t e) = ((θ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', norm_hopAmplitude, hte]
      push_cast
      rfl
    have h4 : ∑ g with g ≠ e, ‖t g‖ ^ 2 * commonEnds (hypercubicTorus L D) s e g /
        bareMesonMass N ρ a = θ ^ 2 * (4 * D - 2) / bareMesonMass N ρ a := by
      rw [← sum_commonEnds_torus hm.bipartite e, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hg : commonEnds (hypercubicTorus L D) s e g = 0
      · rw [hg, mul_zero, mul_zero]
      · rw [ht g hg]
    rw [h2, h3, h4, hte, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, mesonShift]
    congr 1
    ring
  · rw [ite_eq_right hee, ite_eq_right hee, add_zero]
    ring

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- The numbers in the proof of `LGT.YangMills.exists_meson_flat_band`. -/
theorem doublePairEnergy_pos (hN : 2 ≤ N) {ρ a : ℝ} (ha : 0 < a)
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) :
    0 < doublePairEnergy N (ρ * a) a (fundamentalCasimir (Fin N)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : doublePairEnergy N (ρ * a) a (fundamentalCasimir (Fin N)) =
      a * (2 * (ρ - (N + 1) / (4 * N)) + (N + 1) * (N - 2) / (2 * N)) := by
    rw [doublePairEnergy, antisymmetricCasimir, fundamentalCasimir, Fintype.card_fin]
    field_simp
    ring
  have h2 : 0 ≤ ((N : ℝ) + 1) * (N - 2) / (2 * N) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [h1]
  exact mul_pos ha (by linarith)

omit [μ.IsMulLeftInvariant] [DecidableEq ι] in
/-- **The plaquettes in the second order.** If the second order is bounded by `R` for the couplings
`x β` with `|x| ≤ S`, then the plaquettes with the couplings `β` change it by at most `3 R / S`. -/
theorem IsMesonLink.norm_mesonSecondForm_sub_le (hl : IsMesonLink μ T b ev o u₀ f)
    (r : (Fin D → ZMod L) ↪ ℕ) {ρ a g R S : ℝ} (ha : 0 < a) (hg : 0 < g)
    {s : (Fin D → ZMod L) → Bool}
    (hm : IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a) s a
        (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * idleNumber N ρ))
    (hgap : ∀ x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N),
      quarkHoleTotal N ev o u₀ s ρ a x = 2 * (ρ * a) + a * fundamentalCasimir (Fin N) ∨ a * g ≤
        |quarkHoleTotal N ev o u₀ s ρ a x - (2 * (ρ * a) + a * fundamentalCasimir (Fin N))|)
    (hS1 : 1 ≤ S) (β : PlaquetteIndex L D → ℂ) (t : (Fin D → ZMod L) × Fin D → ℂ)
    (e e' : (Fin D → ZMod L) × Fin D)
    (hbd : ∀ x : ℝ, |x| ≤ S →
      ‖mesonSecondForm b ev o u₀ r s ρ a (fun p ↦ (x : ℂ) * β p) t e e'‖ ≤ R) :
    ‖mesonSecondForm b ev o u₀ r s ρ a β t e e' -
      mesonSecondForm b ev o u₀ r s ρ a (fun p ↦ ((0 : ℝ) : ℂ) * β p) t e e'‖ ≤ 3 * R / S := by
  have hS0 : 0 < S := one_pos.trans_le hS1
  have hform : ∀ x : ℝ, mesonSecondForm b ev o u₀ r s ρ a (fun p ↦ (x : ℂ) * β p) t e e' =
      secondForm (quarkHoleTotal N ev o u₀ s ρ a) (2 * (ρ * a) + a * fundamentalCasimir (Fin N))
        (∑ g, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inr g) +
          (x : ℂ) • ∑ p, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inl p))
        (staggeredVacuum (Fin N) _ o s) (mesonState b (hypercubicTorus L D) o s r e)
        (mesonState b (hypercubicTorus L D) o s r e') := fun x ↦ by
    rw [mesonSecondForm, hl.quarkTerm_ofReal_mul]
  have h0 := hbd 0 (by rw [abs_zero]; positivity)
  have h1 := hbd S (abs_of_pos hS0).le
  have h2 := hbd (-S) (by rw [abs_neg]; exact (abs_of_pos hS0).le)
  have h3 := hform 1
  rw [hform] at h0 h1 h2
  rw [Complex.ofReal_zero, zero_smul, add_zero] at h0
  rw [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h2
  simp only [Complex.ofReal_one, one_mul, one_smul] at h3
  have hpos : ∀ x, quarkHoleTotal N ev o u₀ s ρ a x = 0 ∨
      a * idleNumber N ρ ≤ |quarkHoleTotal N ev o u₀ s ρ a x - 0| := fun x ↦ by
    have k1 := fun i ↦ hm.quarkHoleEnergy_eq_zero_or_le i x
    have k2 : ∀ i, 0 ≤ quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) s (ρ * a)
        (a * idleNumber N ρ) i x := fun i ↦ (k1 i).elim (fun h ↦ h.ge) fun h ↦ hm.pos.le.trans h
    by_cases h : ∀ i, quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) s (ρ * a)
        (a * idleNumber N ρ) i x = 0
    · exact .inl (Finset.sum_eq_zero fun i _ ↦ h i)
    · right
      obtain ⟨i, hi⟩ := not_forall.1 h
      rw [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ k2 i)]
      exact ((k1 i).resolve_left hi).trans (Finset.single_le_sum (fun i _ ↦ k2 i)
        (Finset.mem_univ i))
  have h4 := norm_secondForm_add_sub_le (mul_pos ha hg) hm.pos hgap hpos hS1 h0 h1 h2
  rw [← h3] at h4
  have h5 := hform 0
  rw [Complex.ofReal_zero, zero_smul, add_zero] at h5
  rw [Complex.ofReal_zero, h5]
  exact h4

/-- **The hopping matrix of the mesons** up to the third order. -/
theorem IsMesonLink.exists_band_second_order (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ}
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ}
    (hB : 0 < B) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      2 * (K * plaquetteSum D D * x₀ ^ 2) ≤ min g (2 * ρ + fundamentalCasimir (Fin N)) ∧
      ∀ {L : ℕ} [NeZero L], 3 ≤ L →
      ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {s : (Fin D → ZMod L) → Bool}
        {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ},
      0 < a → 0 < θ → θ ≤ x₀ * a →
      (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
      (∀ p, ‖β p‖ ≤ B * (θ ^ 2 / a)) → (∀ e, ‖t e‖ = θ) →
      ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
          ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
        (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ)
        (Φ : (Fin D → ZMod L) × Fin D →
          ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
        (t' : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ),
        IsIsolatedBand (neutralSubspace b (hypercubicTorus L D) o s)
          (quarkHoleTotal N ev o u₀ s ρ a)
          (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ t'
          (E 0 + bareMesonMass N ρ a + g * a) ∧
        (∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ e e', ‖⟪Φ e, unitHop b r e' (Ψ 0)⟫_ℂ -
          if e = e' then ζ * ((Real.sqrt N : ℝ) : ℂ) else 0‖ ≤
            K * (θ / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4))) ∧
        (∀ e e', ‖t' e e' - if e = e' then ((E 0 + bareMesonMass N ρ a : ℝ) : ℂ) else 0‖ ≤
          K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4))) ∧
        ∀ e e', ‖t' e e' - (((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
            (starMatrix (hopAmplitude (hypercubicTorus L D) s t) *
              (starMatrix (hopAmplitude (hypercubicTorus L D) s t))ᴴ) e e' +
            if e = e' then ((E 0 + mesonMass N D ρ a θ : ℝ) : ℂ) else 0)‖ ≤
          K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := by
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := hl.exists_band hN hT hD hρ hρ'
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hN₁ : 0 < plaquetteSum D D := one_pos.trans_le (one_le_plaquetteSum D D)
  obtain ⟨x₁, hx₁, hx₁₀, hx₁K⟩ := exists_small_bound (x₀ := min x₀ (1 / B))
    (K := (K + 3 * K * B) * plaquetteSum D D) (by positivity) (by positivity)
    (lt_min hg (by positivity : 0 < 2 * ρ + fundamentalCasimir (Fin N)))
  refine ⟨x₁, K + 3 * K * B, g, hx₁, by positivity, hg, hx₁K, ?_⟩
  intro L _ hL r a θ s β t ha hθ hle hs hβ ht
  replace hle := hle.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)
  have hle₁ : θ ≤ x₀ * a := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have hle₂ : B * θ ≤ a := by
    have h1 := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    rwa [← mul_assoc, mul_one_div_cancel hB.ne', one_mul] at h2
  have hβθ : ∀ p, ‖β p‖ ≤ θ := fun p ↦ (hβ p).trans (by
    calc B * (θ ^ 2 / a) = θ * (B * θ / a) := by ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left ((div_le_one ha).2 hle₂) hθ.le
      _ = θ := mul_one θ)
  obtain ⟨hm, hgap, Ψ, E, Φ, t', hI, -, ⟨ζ, hζ, hζ', hcr⟩, ht'⟩ := H hL r ha hθ hle₁ hs hβθ
    fun e ↦ (ht e).le
  have hbare : bareMesonMass N ρ a = (2 * ρ + fundamentalCasimir (Fin N)) * a := by
    rw [bareMesonMass]; ring
  refine ⟨Ψ, E, Φ, t', by rwa [hbare], ⟨ζ, hζ, hζ', fun e e' ↦ (hcr e e').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity)) (Real.exp_pos _).le)⟩, fun e e' ↦ ?_, fun e e' ↦ ?_⟩
  · rw [hbare]
    refine (ht' e e').1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (Real.exp_pos _).le)
  -- the plaquettes
  set S : ℝ := a / (B * θ) with hS
  have hS1 : 1 ≤ S := (one_le_div (by positivity)).2 hle₂
  set δ := Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hbd : ∀ x : ℝ, |x| ≤ S →
      ‖mesonSecondForm b ev o u₀ r s ρ a (fun p ↦ (x : ℂ) * β p) t e e'‖ ≤
        K * (θ ^ 2 / a) * δ := fun x hx ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := H (β := fun p ↦ (x : ℂ) * β p) (t := t) hL r ha
      hθ hle₁ hs (fun p ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |x| * ‖β p‖ ≤ S * (B * (θ ^ 2 / a)) :=
              mul_le_mul hx (hβ p) (norm_nonneg _) (by positivity)
          _ = θ := by rw [hS]; field_simp) fun e ↦ (ht e).le
    exact (h2 e e').2.1
  have h4 := hl.norm_mesonSecondForm_sub_le r ha hg hm hgap hS1 β t e e' hbd
  rw [hl.mesonSecondForm_zero hN hT hL r hm (doublePairEnergy_pos hN ha hρ) β e e'
    fun g _ ↦ ht g] at h4
  have h7 := (ht' e e').2.2
  rw [← hδ] at h7
  have h8 : t' e e' - (((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
      (starMatrix (hopAmplitude (hypercubicTorus L D) s t) *
        (starMatrix (hopAmplitude (hypercubicTorus L D) s t))ᴴ) e e' +
      if e = e' then ((E 0 + mesonMass N D ρ a θ : ℝ) : ℂ) else 0) =
      (t' e e' - (if e = e' then
        ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) else 0) -
          mesonSecondForm b ev o u₀ r s ρ a β t e e') +
      (mesonSecondForm b ev o u₀ r s ρ a β t e e' -
        (((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
          (starMatrix (hopAmplitude (hypercubicTorus L D) s t) *
            (starMatrix (hopAmplitude (hypercubicTorus L D) s t))ᴴ) e e' +
          if e = e' then ((mesonShift N D ρ a θ : ℝ) : ℂ) else 0)) := by
    rw [mesonMass, ← hbare]
    split_ifs
    · push_cast
      ring
    · ring
  rw [h8]
  refine (norm_add_le _ _).trans ((add_le_add h7 h4).trans (le_of_eq ?_))
  rw [hS]
  field_simp

end Matrix

/-- **The mesons of the second order.** Let `N ≥ 2`, `D ≥ 1`,
`(N + 1) / (4 N) < ρ < (3 / 2) C_F` and `B > 0`. There are an orthonormal basis `b` of the functions
of a link with the electric energies `ev` and numbers `x₀, K, g > 0`, which depend on `N`, `D`, `ρ`
and `B` only, with the following property. On the hypercubic torus of a period `L ≥ 3` with the
staggered mass `m_x = ± ρ a` let `0 < a`, `0 < θ ≤ x₀ a`, let the hopping amplitudes have the
absolute value `|t_e| = θ` with any phases, and let `|β_p| ≤ B θ² / a`. On the gauge-invariant
states with `Q = N L^D / 2` quarks the Hamiltonian

`H = a Σ_e E_e² + Σ_x m_x ψ†_x ψ_x + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

has above the simple ground state, with the energy `E_0`, an isolated band of `D L^D` mesons
(`LGT.PatternGap.IsIsolatedBand`). It has an orthonormal basis of eigenvectors `Φ_{k, μ}`,
`k ∈ (ℤ_L)^D`, `μ = 0, …, D - 1`, with energies `e_{k, μ}` such that, up to `K θ³ / a²`,

* `e_{k, 0} = E_0 + m + (θ² / ε) ∑_ν (2 + 2 cos (2 π k_ν / L))`;
* `e_{k, μ} = E_0 + m` for `μ ≠ 0`,

with the mass `m` of `LGT.YangMills.mesonMass` and `ε = (2 ρ + C_F) a`. So `(D - 1) L^D` energies
are equal up to `2 K θ³ / a²`, and none is lower than these by more. There is no gap between them
and the band `μ = 0`, whose energy reaches `E_0 + m` at `k = (L/2, …, L/2)`. All `e_{k, μ}` are
between `E_0 + ε / 2` and `E_0 + ε + g a / 2`, and all other gauge-invariant states have at
least the energy `E_0 + ε + g a`. -/
theorem exists_meson_flat_band {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) (D : ℕ) [NeZero D] {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ} (hB : 0 < B) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
        ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {m : (Fin D → ZMod L) → ℝ}
          {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ} {Q : ℕ},
        0 < a → 0 < θ → θ ≤ x₀ * a → IsStaggeredMass L D (ρ * a) m →
        (∀ p, ‖β p‖ ≤ B * (θ ^ 2 / a)) → (∀ e, ‖t e‖ = θ) →
        2 * Q = N * Fintype.card (Fin D → ZMod L) →
        ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ)
          (Φ : (Fin D → ZMod L) × Fin D →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (e : (Fin D → ZMod L) × Fin D → ℝ),
          IsIsolatedBand (physicalSubspace b (basis (Fin N)) (hypercubicTorus L D)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
                numberSubspace κ (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)
                  (Finset.card : Finset (Fin N) → ℕ) Q)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ
            (Matrix.diagonal fun i ↦ (e i : ℂ)) (E 0 + bareMesonMass N ρ a + g * a) ∧
          (∀ i, E 0 + bareMesonMass N ρ a / 2 ≤ e i ∧
            e i ≤ E 0 + bareMesonMass N ρ a + g / 2 * a) ∧
          ∀ k ν, |e (k, ν) - (E 0 + mesonMass N D ρ a θ +
            if ν = 0 then starEnergy (θ ^ 2 / bareMesonMass N ρ a) k else 0)| ≤
              K * (θ ^ 3 / a ^ 2) := by
  classical
  obtain ⟨κ, b, ev, o, u₀, f, hl⟩ := exists_isMesonLink μ hN hT
  obtain ⟨x₀, K, g, hx₀, hK, hg, hxK, H⟩ := hl.exists_band_second_order hN hT
    (NeZero.one_le (n := D)) hρ hρ' hB
  set N₁ := plaquetteSum D D with hN₁
  have hN₁0 : 0 < N₁ := one_pos.trans_le (one_le_plaquetteSum D D)
  refine ⟨κ, b, ev, o, hl.basis, x₀, K * N₁, g, hx₀, by positivity, hg, ?_⟩
  intro L _ hL r a θ m β t Q ha hθ hle hm hβ ht hQ
  have : Fact (1 < L) := ⟨by omega⟩
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  obtain ⟨s, hms, hs, hB'⟩ := hm.exists_colour (N := N) (by omega) (mul_pos hρ0 ha) NeZero.one_le
  obtain rfl := vacuumQuarks_of_half hB' hQ
  obtain ⟨Ψ, E, Φ, t', hI, -, ht₂, ht'⟩ := H hL r ha hθ hle hs hβ ht
  have hI' := isIsolatedBand_staggered hms hI
  set z : ℝ := -(ρ * a * vacuumQuarks (Fin N) s) with hz
  have hε : 0 < bareMesonMass N ρ a := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    exact add_pos (by positivity) (mul_pos ha fundamentalCasimir_pos)
  set ε := bareMesonMass N ρ a with hεdef
  -- the matrix of the second order
  set τ : (Fin D → ZMod L) × Fin D → ℂ := fun e ↦
    (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * hopAmplitude (hypercubicTorus L D) s t e with hτ
  have hτn : ∀ e, ‖τ e‖ ^ 2 = θ ^ 2 / ε := fun e ↦ by
    rw [hτ, norm_mul, norm_hopAmplitude, ht, mul_pow, Complex.norm_real, norm_inv, inv_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hε.le]
    ring
  set w : ℝ := E 0 + z + mesonMass N D ρ a θ with hw
  set M := starMatrix τ * (starMatrix τ)ᴴ + ((w : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) with hM
  have hMh : M.IsHermitian := by
    refine (Matrix.isHermitian_mul_conjTranspose_self _).add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have hχ : M.charpoly = ∏ i : (Fin D → ZMod L) × Fin D,
      (X - C (((((if i.2 = 0 then starEnergy (θ ^ 2 / ε) i.1 else 0) + w : ℝ)) : ℂ))) := by
    rw [hM, charpoly_add_smul_one (charpoly_starMatrix hτn)]
    simp only [Complex.ofReal_add]
  have hent : ∀ e e' : (Fin D → ZMod L) × Fin D,
      ‖(t' + (z : ℂ) • (1 : Matrix _ _ ℂ) - M : Matrix _ _ ℂ) e e'‖ ≤ K * (θ ^ 3 / a ^ 2) *
      Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) := fun e e' ↦ by
    have h1 := ht' e e'
    rw [show -(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ)) =
      -((hypercubicNeighbours L D).dist e.1 e'.1 / 4) by ring]
    refine le_of_eq_of_le (congrArg _ ?_) h1
    have h2 : (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) = (ε : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hε.le, Complex.ofReal_inv]
    rw [hM, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.one_apply, starMatrix_mul_apply_eq hs, starMatrix_mul_apply_eq hs,
      hτ, ← h2, star_mul', Complex.star_def, Complex.conj_ofReal, hw]
    split_ifs
    · push_cast
      simp only [smul_eq_mul]
      ring
    · simp only [smul_eq_mul]
      ring
  have hsum : ∀ e : (Fin D → ZMod L) × Fin D, ∑ e' : (Fin D → ZMod L) × Fin D,
      Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) ≤ N₁ := fun e ↦ by
    have h1 := sum_exp_dist_plaquette_le (L := L) (Q := Fin D) e.1
    rwa [Fintype.card_fin] at h1
  have hη : 0 ≤ K * N₁ * (θ ^ 3 / a ^ 2) := by positivity
  obtain ⟨v, e, hv, he, -⟩ := exists_eigenbasis_near hI'.isHermitian hMh hχ
    (norm_toLp_mulVec_le hη
      (fun e ↦ (Finset.sum_le_sum fun e' _ ↦ hent e e').trans (by
        rw [← Finset.mul_sum]
        calc _ ≤ K * (θ ^ 3 / a ^ 2) * N₁ := mul_le_mul_of_nonneg_left (hsum e) (by positivity)
          _ = _ := by ring))
      (fun e' ↦ (Finset.sum_le_sum fun e _ ↦ hent e e').trans (by
        rw [← Finset.mul_sum]
        simp only [SimpleGraph.dist_comm (v := e'.1)]
        calc _ ≤ K * (θ ^ 3 / a ^ 2) * N₁ := mul_le_mul_of_nonneg_left (hsum e') (by positivity)
          _ = _ := by ring)))
  obtain ⟨Φ', h1, h2, h3⟩ := exists_eigenstates hI'.frame_orthonormal hI'.hopping v hv
  refine ⟨Ψ, fun k ↦ E k + z, Φ', e,
    { mem := hI'.mem
      orthonormal := hI'.orthonormal
      eigen := hI'.eigen
      gap := fun w hw hwΨ y hy ↦ (mul_le_mul_of_nonneg_right (le_of_eq (by ring))
        (sq_nonneg _)).trans (hI'.gap w hw hwΨ y hy)
      frame_mem := fun i ↦ ?_
      frame_orthonormal := h1
      span_eq := h2.trans hI'.span_eq
      hopping := fun j x ↦ ?_
      isHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _
        (funext fun i ↦ Complex.conj_ofReal _) }, fun i ↦ ?_, fun k ν ↦ ?_⟩
  · have h4 : Φ' i ∈ Submodule.span ℂ (Set.range Φ) := h2 ▸ Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ h4
    rintro _ ⟨j, rfl⟩
    exact hI'.frame_mem j
  · rw [h3, Finset.sum_eq_single j (fun i _ hi ↦ by
      rw [Matrix.diagonal_apply_ne _ hi, zero_mul]) fun h ↦ absurd (Finset.mem_univ j) h,
      Matrix.diagonal_apply_eq]
  · have h4 := abs_eigenvalue_sub_le hI'.frame_orthonormal hI'.hopping
      (ε := E 0 + z + ε) (r := K * N₁ * (θ ^ 2 / a)) (fun e ↦ ?_)
      (h2 ▸ Submodule.subset_span ⟨i, rfl⟩ : Φ' i ∈ Submodule.span ℂ (Set.range Φ))
      (h1.ne_zero i) (h3 i)
    · have h5 := abs_le.1 (h4.trans (second_order_error_le (by positivity) ha hθ hle hxK))
      have h6 := mul_le_mul_of_nonneg_right (min_le_left g (2 * ρ + fundamentalCasimir (Fin N)))
        ha.le
      have h7 := mul_le_mul_of_nonneg_right (min_le_right g (2 * ρ + fundamentalCasimir (Fin N)))
        ha.le
      have h8 : ε = (2 * ρ + fundamentalCasimir (Fin N)) * a := by
        rw [hεdef, bareMesonMass]; ring
      constructor <;> linarith [h5.1, h5.2]
    · calc _ ≤ ∑ e' : (Fin D → ZMod L) × Fin D, K * (θ ^ 2 / a) *
            Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) :=
            Finset.sum_le_sum fun e' _ ↦ by
              rw [show -(1 / 2 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ)) =
                -((hypercubicNeighbours L D).dist e.1 e'.1 / 4) by ring]
              refine le_of_eq_of_le (congrArg _ ?_) (ht₂ e e')
              rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
              split_ifs
              · push_cast
                rw [smul_eq_mul]
                ring
              · rw [smul_zero, add_zero]
        _ ≤ K * (θ ^ 2 / a) * N₁ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hsum e) (by positivity)
        _ = _ := by ring
  · refine le_of_eq_of_le (congrArg _ ?_) (he (k, ν))
    rw [hw]
    ring

end YangMills

end LGT

end
