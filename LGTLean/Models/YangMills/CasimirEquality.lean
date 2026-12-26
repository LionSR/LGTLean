/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.RepresentationLabels
import LGTLean.Models.YangMills.StringFlux
import LGTLean.Models.YangMills.VertexLegs
import LGTLean.Realization.FundamentalUniqueness

/-!
# The irreducible representations of `SU(N)` with the least Casimir number

The least Casimir number of a nontrivial irreducible representation of `SU(N)` is
`C_F = (N² - 1)/(2N)` (`LGT.SpecialLinear.IsUnits.eigenvalue_eq_zero_or_le`). It
belongs to the defining representation and its complex conjugate only
(`LGT.YangMills.eq_or_eq_of_casimir_eq`).

*Proof.* For the weight `r` of a highest weight vector `C = ½ (Σ_i r_i² + ½ Σ_{ij} |r_i - r_j|)`,
and equality forces the numbers `r_i` to take two values that differ by one, one of them once. Since
their sum is zero, one of them is `1/N` or `-1/N`
(`LGT.SpecialLinear.exists_eq_of_sum_sq_add_sum_abs_le`). The weights determine the action of the
centre: `e^{2πi/N}` acts by `e^{±2πi/N}`. With the sign `+` the representation is the defining one
(`LGT.RepFunctions.eq_fundamental_of_casimir_eq`), and with `-` its complex conjugate has the sign
`+`.

The file mentions no gauge theory except for its names, and belongs in QICLean.
-/

open Matrix ManyBody MeasureTheory Module LGT.CompactGroup
open scoped TensorProduct

noncomputable section

namespace LGT

namespace SpecialLinear

/-- **The case of equality** of `LGT.SpecialLinear.le_sum_sq_add_sum_abs`: one of the numbers is
`1/N` or `-1/N`. -/
theorem exists_eq_of_sum_sq_add_sum_abs_le {n : Type*} [Fintype n] {r : n → ℝ}
    (h0 : ∑ i, r i = 0) (hint : ∀ i j, ∃ k : ℤ, r i - r j = k) (hne : ∃ i j, r i ≠ r j)
    (hle : ∑ i, r i ^ 2 + (∑ i, ∑ j, |r i - r j|) / 2 ≤
      ((Fintype.card n : ℝ) ^ 2 - 1) / Fintype.card n) :
    ∃ i, r i = 1 / Fintype.card n ∨ r i = -(1 / Fintype.card n) := by
  classical
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, r j < r i := by
    obtain ⟨i, j, h⟩ := hne
    rcases lt_or_gt_of_ne h with h | h
    exacts [⟨j, i, h⟩, ⟨i, j, h⟩]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  let p : n → Prop := fun i ↦ r i₀ ≤ r i
  let t : n → n → ℝ := fun i j ↦ (if p i then (1 : ℝ) else 0) * (if ¬ p j then 1 else 0) +
    (if ¬ p i then 1 else 0) * if p j then 1 else 0
  have hstep : ∀ i j, p i → ¬ p j → 1 ≤ r i - r j := fun i j hi hj ↦ by
    obtain ⟨k, hk⟩ := hint i j
    have hk0 : (0 : ℝ) < k := by
      rw [← hk, sub_pos]
      exact (not_le.1 hj).trans_le hi
    rw [hk]
    exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hk0 : (0 : ℤ) < k)
  have htle : ∀ i j, t i j ≤ |r i - r j| := fun i j ↦ by
    by_cases hi : p i <;> by_cases hj : p j
    · simp [t, hi, hj]
    · simpa [t, hi, hj] using (hstep i j hi hj).trans (le_abs_self _)
    · simpa [t, hi, hj, abs_sub_comm (r i)] using (hstep j i hj hi).trans (le_abs_self _)
    · simp [t, hi, hj]
  set α : ℝ := ((Finset.univ.filter p).card : ℝ) with hα
  set γ : ℝ := ((Finset.univ.filter fun i ↦ ¬ p i).card : ℝ) with hγ
  have hα1 : 1 ≤ α := by
    rw [hα]
    exact_mod_cast Finset.card_pos.2 ⟨i₀, by simp [p]⟩
  have hγ1 : 1 ≤ γ := by
    rw [hγ]
    exact_mod_cast Finset.card_pos.2 ⟨j₀, by simp [p, hij]⟩
  have hαγ : α + γ = N := by
    rw [hα, hγ, hNdef]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  have ht : ∑ i, ∑ j, t i j = 2 * (α * γ) := by
    simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
    rw [hα, hγ]
    ring
  set Δ := ∑ i, ∑ j, |r i - r j| with hΔ
  have htΔ : ∑ i, ∑ j, t i j ≤ Δ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ htle i j
  have hsq : Δ ≤ ∑ i, ∑ j, (r i - r j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨k, hk⟩ := hint i j
    rw [hk, ← sq_abs (k : ℝ)]
    exact_mod_cast Int.le_self_sq |k|
  have hsum : ∑ i, ∑ j, (r i - r j) ^ 2 = 2 * (N * ∑ i, r i ^ 2) := by
    have : ∀ i, ∑ j, (r i - r j) ^ 2 = N * r i ^ 2 + ∑ j, r j ^ 2 := fun i ↦ by
      have h1 : ∀ j, (r i - r j) ^ 2 = r i ^ 2 + r j ^ 2 - 2 * r i * r j := fun j ↦ by ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hNdef]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hNdef]
    ring
  -- the differences add up to `2 (N - 1)`
  have hΔle : Δ ≤ 2 * (N - 1) := by
    rw [le_div_iff₀ hN] at hle
    have h1 : Δ ≤ 2 * (N * ∑ i, r i ^ 2) := hsum ▸ hsq
    have h2 : Δ * (N + 1) ≤ 2 * (N - 1) * (N + 1) := by nlinarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hprod : α * γ ≤ N - 1 := by linarith
  have hone : α = 1 ∨ γ = 1 := by
    have h1 : (α - 1) * (γ - 1) ≤ 0 := by nlinarith
    rcases hα1.eq_or_lt with h | h
    · exact .inl h.symm
    · refine .inr (le_antisymm ?_ hγ1)
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 (not_le.1 hc))]
  have hprod' : N - 1 ≤ α * γ := by rcases hone with h | h <;> rw [h] at hαγ ⊢ <;> linarith
  -- so every difference is `t`
  have heq : ∀ i j, |r i - r j| = t i j := by
    have h1 : ∑ i, ∑ j, (|r i - r j| - t i j) = 0 := by
      simp only [Finset.sum_sub_distrib]
      linarith
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (htle i j)).1 h1
    intro i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2 (htle i j)).1
      (h2 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    linarith
  have hval : ∀ j, N * r j = ∑ i, (r j - r i) := fun j ↦ by
    rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero]
  rcases hone with h | h
  · refine ⟨j₀, .inr ?_⟩
    have hj : ¬ p j₀ := not_le.2 hij
    have h1 : ∀ i, r j₀ - r i = -(if p i then 1 else 0) := fun i ↦ by
      have h2 := heq i j₀
      by_cases hi : p i
      · have h3 := hstep i j₀ hi hj
        rw [abs_of_nonneg (by linarith)] at h2
        simp only [t, hi, hj, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h2 ⊢
        linarith
      · simp only [t, hi, hj, not_false_eq_true, ite_true, ite_false, zero_mul, mul_zero,
          add_zero, abs_eq_zero] at h2 ⊢
        linarith
    have h2 := hval j₀
    simp only [h1, Finset.sum_neg_distrib, Finset.sum_boole] at h2
    rw [← hα, h] at h2
    field_simp
    linarith
  · refine ⟨i₀, .inl ?_⟩
    have hi₀ : p i₀ := le_refl (r i₀)
    have h1 : ∀ j, r i₀ - r j = if ¬ p j then 1 else 0 := fun j ↦ by
      have h2 := heq i₀ j
      by_cases hj : p j
      · simp only [t, hi₀, hj, not_true_eq_false, ite_true, ite_false, zero_mul, mul_zero,
          add_zero, abs_eq_zero] at h2 ⊢
        linarith
      · have h3 := hstep i₀ j hi₀ hj
        rw [abs_of_nonneg (by linarith)] at h2
        simp only [t, hi₀, hj, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h2 ⊢
        linarith
    have h2 := hval i₀
    simp only [h1, Finset.sum_boole] at h2
    rw [← hγ, h] at h2
    field_simp
    linarith

end SpecialLinear

namespace YangMills

open MatterSites RepFunctions

private theorem eq_of_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {v : M} (hv : v ≠ 0)
    {a b : ℂ} (h : a • v = b • v) : a = b := smul_left_injective ℂ hv h

section Conjugation

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}

/-- The basis of the matrix elements of a family is unique. -/
theorem eq_repBasis (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
    (hb : IsIrrepBasis R b) : b = repBasis μ hD R hU hinj :=
  Module.Basis.eq_of_apply_eq fun ⟨J, i, j⟩ ↦ RepFunctions.ext fun g ↦ by
    rw [hb.val_eq, (isIrrepBasis_repBasis μ hD R hU hinj).val_eq]

/-- A central element is a number in every irreducible representation, and it acts by this number on
the matrix elements. -/
theorem exists_centre_scalar (hb : IsIrrepBasis R b) {z : G} (hz : ∀ g, z * g = g * z) (J : ι) :
    ∃ ζ : ℂ, R.rep J z = ζ • 1 ∧ ∀ f ∈ isotypic b J, leftHom D z f = ζ • f := by
  have := R.irreducible J
  obtain ⟨ζ, hζ⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep J) (X := R.rep J z)
    fun g ↦ by rw [← map_mul, ← map_mul, hz]
  have h0 : R.rep J z = ζ • 1 := by
    rw [← hζ, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  refine ⟨ζ, h0, fun f hf ↦ ?_⟩
  have h1 : isotypic b J ≤ (leftHom D z).eigenspace ζ := Submodule.span_le.2 (by
    rintro _ ⟨⟨J', a, c⟩, hk, rfl⟩
    obtain rfl : J' = J := hk
    refine Module.End.mem_eigenspace_iff.2 ?_
    rw [hb.leftHom_apply, h0]
    simp [Matrix.one_apply, ite_smul])
  exact Module.End.mem_eigenspace_iff.1 (h1 hf)

/-- The space of the matrix elements of a representation is not zero. -/
theorem isotypic_ne_bot (R : IrrepFamily G d) (b : Module.Basis (Σ J, d J × d J) ℂ (Space D))
    (J : ι) : isotypic b J ≠ ⊥ := fun h ↦ by
  obtain ⟨x₀⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
  have h1 : b ⟨J, x₀, x₀⟩ ∈ isotypic b J :=
    basis_mem_isotypic (⟨J, x₀, x₀⟩ : Σ J, d J × d J)
  rw [h, Submodule.mem_bot] at h1
  exact b.ne_zero _ h1

/-- **The conjugate of a representation**: let the exchange `f ↦ f ∘ θ` map the matrix elements of
`K` to those of `L`. Then `K` and `L` have the same Casimir number, and a central element `z` acts
on `L` as `θ z` on `K`. -/
theorem casimir_and_centre_of_dualLink (hb : IsIrrepBasis R b) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra D} (hT : IsColourBasis T) {C : ι → ℝ}
    (hC : ∀ k, casimir T (b k) = (C k.1 : ℂ) • b k) {θ : G →* G} (h : IsDualHom D θ) {K L : ι}
    (hKL : ∀ k l, b.repr (dualLink h (b l)) k ≠ 0 → l.1 = K → k.1 = L) :
    C L = C K ∧ ∀ z : G, (∀ g, z * g = g * z) → (∀ g, θ z * g = g * θ z) → ∀ ξ : ℂ,
      R.rep K (θ z) = ξ • 1 → R.rep L z = ξ • 1 := by
  obtain ⟨x₀⟩ := nonempty_of_isIrreducible _ (R.irreducible K)
  set f := b ⟨K, x₀, x₀⟩ with hf
  have hfm : f ∈ isotypic b K := basis_mem_isotypic (⟨K, x₀, x₀⟩ : Σ J, d J × d J)
  have hdf : dualLink h f ∈ isotypic b L := mem_isotypic_iff.2 fun k hk ↦ hKL k _ hk rfl
  have hdf0 : dualLink h f ≠ 0 := fun h0 ↦ b.ne_zero ⟨K, x₀, x₀⟩ (by
    have h1 := LinearMap.congr_fun (dualLink_mul_self h) f
    rw [mul_apply_eq_comp, h0, map_zero] at h1
    exact h1.symm)
  refine ⟨?_, fun z hz hθz ξ hξ ↦ ?_⟩
  · have h1 : casimir T (dualLink h f) = (C L : ℂ) • dualLink h f := by
      have h2 : isotypic b L ≤ (casimir T).eigenspace (C L : ℂ) := Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        refine Module.End.mem_eigenspace_iff.2 ?_
        rw [hC, show k.1 = L from hk])
      exact Module.End.mem_eigenspace_iff.1 (h2 hdf)
    have h2 := LinearMap.congr_fun (commute_dualLink_casimir h hT).eq f
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, hC, map_smul] at h2
    exact Complex.ofReal_injective (eq_of_smul_eq hdf0 h2.symm)
  · obtain ⟨ζ, hζ, hζf⟩ := exists_centre_scalar hb hz L
    obtain ⟨ξ', hξ', hξf⟩ := exists_centre_scalar hb hθz K
    have h3 : ξ' = ξ := by
      have h2 := congrFun (congrFun (hξ'.symm.trans hξ) x₀) x₀
      simpa [Matrix.smul_apply] using h2
    have h1 := LinearMap.congr_fun (dualLink_mul_leftHom h z) f
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hξf f hfm, hζf _ hdf,
      map_smul] at h1
    rw [hζ, ← h3, eq_of_smul_eq hdf0 h1]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- The electric energy of a representation equivalent to the complex conjugate of the defining
one. -/
theorem casimir_eq_of_conjRep_equiv {κ : Type*} [Fintype κ] {T : κ → lieAlgebra D} {c₀ : ℂ}
    (hC : ∑ e, (T e).val * (T e).val = c₀ • 1) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hb : IsIrrepBasis R b) {A : ι}
    (φ : (mulVecRepresentation (conjRep D)).Equiv (mulVecRepresentation (R.rep A))) (a c : d A) :
    casimir T (b ⟨A, a, c⟩) = c₀ • b ⟨A, a, c⟩ := by
  set w := φ.toLinearEquiv.symm (Pi.single a 1) with hw
  have h1 : b ⟨A, a, c⟩ = ∑ i, ∑ j,
      (sqrtDim d A * φ.toLinearEquiv (Pi.single i 1) c * w j) • coeff D j i := by
    refine ext fun g ↦ ?_
    have h2 : star (R.rep A g a c) = R.rep A g⁻¹ c a := by
      rw [← R.star_rep_inv A g⁻¹ a c, inv_inv]
      rfl
    have h3 : R.rep A g⁻¹ c a = φ.toLinearEquiv (conjRep D g⁻¹ *ᵥ w) c := by
      have h4 := LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g⁻¹) w
      change φ.toLinearEquiv (conjRep D g⁻¹ *ᵥ w) = R.rep A g⁻¹ *ᵥ φ.toLinearEquiv w at h4
      rw [h4, hw, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
      rfl
    have h5 : conjRep D g⁻¹ *ᵥ w = ∑ i, (conjRep D g⁻¹ *ᵥ w) i • Pi.single i 1 := by
      simpa using (pi_eq_sum_univ' (conjRep D g⁻¹ *ᵥ w))
    rw [hb.val_eq, h2, h3, h5, map_sum, Finset.sum_apply, Finset.mul_sum, RepFunctions.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, RepFunctions.sum_smul_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_apply, conjRep_apply, map_inv_apply_eq_star _ (hU g), star_star]
    ring
  rw [h1]
  simp only [map_sum, map_smul, casimir_coeff_of_eq_smul hC, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

end Conjugation

section SpecialUnitary

variable {N : ℕ} [NeZero N]

local notation "D₀" => specialUnitaryHom (Fin N)

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}

/-- The element `e^{2πi/N} 1` of `SU(N)`. -/
theorem exists_centre_rootN : ∃ z₀ : specialUnitaryGroup (Fin N) ℂ,
    specialUnitaryHom (Fin N) z₀ = rootN N • 1 ∧ ∀ g, z₀ * g = g * z₀ := by
  have h1 : rootN N ^ N = 1 := isPrimitiveRoot_rootN.pow_eq_one
  have h2 : rootN N * star (rootN N) = 1 := by
    have h3 := Complex.norm_eq_one_of_pow_eq_one h1 (NeZero.ne N)
    have h4 := Complex.mul_conj' (rootN N)
    rw [h3] at h4
    simpa using h4
  refine ⟨⟨rootN N • 1, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩⟩, rfl,
    fun g ↦ Subtype.ext ?_⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, h2, one_mul, one_smul]
  · rw [det_smul, det_one, Fintype.card_fin, h1, mul_one]
  · change (rootN N • (1 : Matrix (Fin N) (Fin N) ℂ)) * g.val = g.val * (rootN N • 1)
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

omit [NeZero N] in
/-- The weights of a highest weight vector with the least Casimir number: one of them is `1/N` or
`-1/N`. -/
theorem exists_weight_eq (hN : 2 ≤ N) {m : Fin N → ℂ} {k : Fin N → ℤ}
    (hk : ∀ i, m i = (k i : ℂ) / N) (hsum : ∑ i, m i = 0)
    (hdiff : ∀ i j, ∃ l : ℤ, m i - m j = l)
    (hcval : ((fundamentalCasimir (Fin N) : ℝ) : ℂ) =
      (∑ i, m i ^ 2 + (((∑ i, ∑ j, |(m i).re - (m j).re|) / 2 : ℝ) : ℂ)) / 2) :
    ∃ i, k i = 1 ∨ k i = -1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hre : ∀ i, (m i).re = k i / N := fun i ↦ by
    have h1 : m i = ((k i / N : ℝ) : ℂ) := by rw [hk]; push_cast; rfl
    rw [h1, Complex.ofReal_re]
  have hsum' : ∑ i, (m i).re = 0 := by simpa using congrArg Complex.re hsum
  have hval : ∑ i, (m i).re ^ 2 + (∑ i, ∑ j, |(m i).re - (m j).re|) / 2 =
      ((N : ℝ) ^ 2 - 1) / N := by
    have h1 : ∀ i, m i ^ 2 = (((m i).re ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [hre, hk]; push_cast; rfl
    simp only [h1] at hcval
    have h2 : fundamentalCasimir (Fin N) =
        (∑ i, (m i).re ^ 2 + (∑ i, ∑ j, |(m i).re - (m j).re|) / 2) / 2 := by exact_mod_cast hcval
    rw [fundamentalCasimir, Fintype.card_fin] at h2
    have h3 : ((N : ℝ) ^ 2 - 1) / N = 2 * (((N : ℝ) ^ 2 - 1) / (2 * N)) := by field_simp
    rw [h3, h2]
    ring
  have hne : ∃ i j, (m i).re ≠ (m j).re := by
    by_contra! h
    have h1 : ∀ i, (m i).re = 0 := fun i ↦ by
      have h2 : (N : ℝ) * (m i).re = 0 := by
        rw [← hsum', Finset.sum_congr rfl fun j _ ↦ h j i]
        simp
      exact (mul_eq_zero.1 h2).resolve_left hNr.ne'
    simp only [h1] at hval
    have h2 : 0 < ((N : ℝ) ^ 2 - 1) / N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact div_pos (by nlinarith) hNr
    simp at hval
    linarith
  obtain ⟨i, hi⟩ := SpecialLinear.exists_eq_of_sum_sq_add_sum_abs_le hsum' (fun i j ↦ by
    obtain ⟨l, hl⟩ := hdiff i j
    exact ⟨l, by simpa using congrArg Complex.re hl⟩) hne (by rw [Fintype.card_fin]; exact hval.le)
  rw [Fintype.card_fin, hre] at hi
  refine ⟨i, hi.imp (fun h ↦ ?_) fun h ↦ ?_⟩
  · have h1 : (k i : ℝ) = 1 := by field_simp at h; linarith
    exact_mod_cast h1
  · have h1 : (k i : ℝ) = -1 := by field_simp at h; linarith
    exact_mod_cast h1

/-- **The least Casimir number and the centre**, for operators `e_{ij}` with the relations of the
matrix units, `∑ e_{ii} = 0`, and an operator `Z` that is `e^{-2πi k/N}` where `e_{ii}` is `k/N`. -/
theorem eq_rootN_of_casimir_eq (hN : 2 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {e : Fin N → Fin N → Module.End ℂ M} (he : SpecialLinear.IsUnits e) (htr : ∑ i, e i i = 0)
    {Z : Module.End ℂ M} (hZ : ∀ i, ⨆ k : ℤ, (e i i).eigenspace ((k : ℂ) / N) ⊓
      Z.eigenspace (rootN N ^ (-k)) = ⊤) {p : Submodule ℂ M} [FiniteDimensional ℂ p] (hp : p ≠ ⊥)
    (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p) (hc : ∀ f ∈ p, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) =
      ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f) {ζ : ℂ} (hζ : ∀ f ∈ p, Z f = ζ • f) :
    ζ = rootN N ∨ ζ = (rootN N)⁻¹ := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨f, hfp, hf, m, hm, hdiff, -, hcval⟩ := he.exists_weight hp hinv hc
  have hk : ∀ i, ∃ k : ℤ, m i = (k : ℂ) / N ∧ ζ = rootN N ^ (-k) := fun i ↦
    exists_joint_eigenvalue (p := fun k : ℤ ↦ (k : ℂ) / N) (q := fun k : ℤ ↦ rootN N ^ (-k))
      (fun k l h ↦ by
        have h2 := (div_left_inj₀ hNc).1 h
        exact_mod_cast h2) (hZ i) hf (hm i) (hζ f hfp)
  choose k hk hkζ using hk
  have hsum : ∑ i, m i = 0 := by
    have h := LinearMap.congr_fun htr f
    simp only [LinearMap.sum_apply, hm, ← Finset.sum_smul, LinearMap.zero_apply] at h
    exact (smul_eq_zero.1 h).resolve_right hf
  obtain ⟨i, hi⟩ := exists_weight_eq hN hk hsum hdiff hcval
  rw [hkζ i]
  rcases hi with h | h
  · exact .inr (by rw [h, _root_.zpow_neg, zpow_one])
  · exact .inl (by rw [h, neg_neg, zpow_one])

/-- **The centre on a representation with the least Casimir number** acts by `e^{±2πi/N}`. -/
theorem centre_of_casimir_eq (hN : 2 ≤ N) (hb : IsIrrepBasis R b) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {C : ι → ℝ} (hC : ∀ k, casimir T (b k) = (C k.1 : ℂ) • b k) {J : ι}
    (hJ : C J = fundamentalCasimir (Fin N)) {z₀ : specialUnitaryGroup (Fin N) ℂ}
    (hz₀ : specialUnitaryHom (Fin N) z₀ = rootN N • 1) (hz : ∀ g, z₀ * g = g * z₀) :
    R.rep J z₀ = rootN N • 1 ∨ R.rep J z₀ = (rootN N)⁻¹ • 1 := by
  obtain ⟨ζ, hζ, hζf⟩ := exists_centre_scalar hb hz J
  have hp := isotypic_ne_bot R b J
  have h1 := eq_rootN_of_casimir_eq hN (isUnits_tracelessUnit (n := Fin N))
    (sum_leftGen_tracelessUnit (n := Fin N)) (iSup_weight_inf_centre hz₀) hp
    (fun i j f hf ↦ leftGen_mem_isotypic hb _ hf)
    (fun f hf ↦ by rw [← casimir_eq_units hT, casimir_of_mem_isotypic hC hJ f hf]) hζf
  exact h1.imp (fun h ↦ by rw [hζ, h]) fun h ↦ by rw [hζ, h]

/-- The centre on the conjugate of the defining representation. -/
theorem centre_conjugate (hb : IsIrrepBasis R b) {A' : ι}
    (φ' : (mulVecRepresentation (conjRep (specialUnitaryHom (Fin N)))).Equiv
      (mulVecRepresentation (R.rep A'))) {z₀ : specialUnitaryGroup (Fin N) ℂ}
    (hz₀ : specialUnitaryHom (Fin N) z₀ = rootN N • 1) (hz : ∀ g, z₀ * g = g * z₀) :
    R.rep A' z₀ = (rootN N)⁻¹ • 1 := by
  obtain ⟨x₀⟩ := nonempty_of_isIrreducible _ (R.irreducible A')
  obtain ⟨ζ, hζ, -⟩ := exists_centre_scalar hb hz A'
  set w := φ'.toLinearEquiv.symm (Pi.single x₀ 1) with hw
  have hw0 : φ'.toLinearEquiv w ≠ 0 := by
    rw [hw, LinearEquiv.apply_symm_apply]
    exact fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h x₀)
  have h4 := LinearMap.congr_fun (φ'.toIntertwiningMap.isIntertwining' z₀) w
  change φ'.toLinearEquiv (conjRep (specialUnitaryHom (Fin N)) z₀ *ᵥ w) =
    R.rep A' z₀ *ᵥ φ'.toLinearEquiv w at h4
  have h5 : conjRep (specialUnitaryHom (Fin N)) z₀ = (rootN N)⁻¹ • 1 := by
    have h6 : star (rootN N) = (rootN N)⁻¹ := by
      have h7 := Complex.norm_eq_one_of_pow_eq_one
        (isPrimitiveRoot_rootN (N := N)).pow_eq_one (NeZero.ne N)
      exact (Complex.inv_eq_conj h7).symm
    ext i j
    rw [conjRep_apply, hz₀, Matrix.smul_apply, Matrix.smul_apply, star_smul, h6,
      Matrix.one_apply]
    split_ifs <;> simp
  rw [h5, hζ, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul] at h4
  have h8 := eq_of_smul_eq hw0 h4
  rw [hζ, ← h8]

/-- **The least Casimir number belongs to the defining representation and its conjugate only.** Let
`N ≥ 2`, and let `A` and `A'` be the members of a complete family of irreducible representations of
`SU(N)` that are equivalent to the defining representation and to its complex conjugate. A member
`J` with the electric energy `C_F = (N² - 1)/(2N)` is `A` or `A'`. For `N = 2` these are equal. -/
theorem eq_or_eq_of_casimir_eq [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hN : 2 ≤ N)
    (hb : IsIrrepBasis R b) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {C : ι → ℝ} (hC : ∀ k, casimir T (b k) = (C k.1 : ℂ) • b k) {A A' J : ι}
    (φ : (mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv (mulVecRepresentation (R.rep A)))
    (φ' : (mulVecRepresentation (conjRep (specialUnitaryHom (Fin N)))).Equiv
      (mulVecRepresentation (R.rep A')))
    (hJ : C J = fundamentalCasimir (Fin N)) : J = A ∨ J = A' := by
  classical
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  obtain ⟨z₀, hz₀, hz⟩ := exists_centre_rootN (N := N)
  have hdual := isDualHom_specialUnitaryConj (n := Fin N)
  obtain ⟨σ, hσσ, hσ⟩ := exists_conjugate_class μ continuous_specialUnitaryHom hU
    specialUnitaryHom_injective R hdual continuous_specialUnitaryConj surjective_specialUnitaryConj
  rw [← eq_repBasis μ continuous_specialUnitaryHom hU specialUnitaryHom_injective hb] at hσ
  have hθz : specialUnitaryConj (Fin N) z₀ = z₀⁻¹ := by
    refine specialUnitaryHom_injective ?_
    rw [hdual, apply_centre_inv hz₀, transpose_smul, transpose_one]
  have hz' : ∀ g, z₀⁻¹ * g = g * z₀⁻¹ := fun g ↦ by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz g, mul_inv_cancel_right]
  -- the conjugate of a representation with the sign `-` is the defining one
  have key : ∀ K, C K = fundamentalCasimir (Fin N) → R.rep K z₀ = (rootN N)⁻¹ • 1 → σ K = A := by
    intro K hK hKz
    obtain ⟨h1, h2⟩ := casimir_and_centre_of_dualLink hb hT hC hdual (K := K) (L := σ K)
      fun k l hkl hl ↦ hl ▸ hσ k l hkl
    refine eq_fundamental_of_casimir_eq hN hb hT hC φ (h1.trans hK) hz₀
      (h2 z₀ hz (by rw [hθz]; exact hz') _ ?_)
    have h3 : R.rep K z₀⁻¹ * R.rep K z₀ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hKz, mul_smul_comm, mul_one] at h3
    rw [hθz, ← h3, smul_smul, mul_inv_cancel₀ rootN_ne_zero, one_smul]
  rcases centre_of_casimir_eq hN hb hT hC hJ hz₀ hz with h | h
  · exact .inl (eq_fundamental_of_casimir_eq hN hb hT hC φ hJ hz₀ h)
  · refine .inr ?_
    obtain ⟨x₀⟩ := nonempty_of_isIrreducible _ (R.irreducible A')
    have hA' : C A' = fundamentalCasimir (Fin N) := by
      have h1 := casimir_eq_of_conjRep_equiv hT.sum_mul_self_eq_fundamentalCasimir hU hb φ' x₀ x₀
      rw [hC] at h1
      exact Complex.ofReal_injective (eq_of_smul_eq (b.ne_zero ⟨A', x₀, x₀⟩) h1)
    have h1 := (key J hJ h).trans (key A' hA' (centre_conjugate hb φ' hz₀ hz)).symm
    rw [← hσσ J, h1, hσσ]

end SpecialUnitary

end YangMills

end LGT

end
