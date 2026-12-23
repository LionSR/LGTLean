/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsSpectrum
import LGTLean.Realization.SpecialLinearCasimir
import LGTLean.Realization.UnitaryLinkHaar

/-!
# The gap of the electric energy of an `SU(N)` link

On the link space of `SU(N)`, all representative functions without truncation, the electric energy
`E² = Σ_a E_a²` has the eigenvalue zero on the constants and **every other eigenvalue is at least
`C_F = (N² - 1)/(2N)`**, the quadratic Casimir of the defining representation
(`LGT.RepFunctions.casimir_eigenvalue_specialUnitary`). The bound is sharp: the matrix entries
`U_{ab}` are eigenfunctions with the eigenvalue `C_F`. As an inequality of quadratic forms in
`L²(SU(N))`,

`⟨f, E² f⟩ ≥ C_F ‖f - ∫ f‖²`

(`LGT.RepFunctions.fundamentalCasimir_mul_le`), a Poincaré inequality on `SU(N)` with the sharp
constant.

The proof is algebraic: `E²` is the quadratic Casimir `½ Σ_{ij} e_{ij} e_{ji}` of the traceless
matrix units (`LGT.RepFunctions.casimir_eq_units`), its eigenspaces are locally finite
representations of `sl_N`, and the least nonzero Casimir is computed on a highest weight vector
(`LGTLean/Realization/SpecialLinearCasimir.lean`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1095–1157, where the least excitation
of a link at strong coupling is the one by `U` in the defining representation. The source does not
prove that no representation has a smaller Casimir.

## Main definitions

* `LGT.RepFunctions.fundamentalCasimir` — `C_F = (N² - 1)/(2N)`.

## Main results

* `LGT.RepFunctions.casimir_eigenvalue_specialUnitary`,
  `LGT.RepFunctions.isLeast_casimir_eigenvalue_specialUnitary` — the gap of a link.
* `LGT.RepFunctions.exists_eigenbasis_specialUnitary` — the spectral decomposition.
* `LGT.RepFunctions.fundamentalCasimir_mul_le` — the Poincaré inequality.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The quadratic Casimir of the defining representation of `SU(N)`**, `C_F = (N² - 1)/(2N)`. -/
def fundamentalCasimir : ℝ :=
  ((Fintype.card n : ℝ) ^ 2 - 1) / (2 * Fintype.card n)

omit [DecidableEq n] in
theorem fundamentalCasimir_nonneg : 0 ≤ fundamentalCasimir n := by
  unfold fundamentalCasimir
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast h
    have : 0 ≤ (Fintype.card n : ℝ) ^ 2 - 1 := by nlinarith
    positivity

omit [DecidableEq n] in
theorem fundamentalCasimir_pos [Nontrivial n] : 0 < fundamentalCasimir n := by
  unfold fundamentalCasimir
  have h : (1 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.one_lt_card
  have : 0 < (Fintype.card n : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-! ### The traceless matrix units -/

/-- **The traceless matrix unit** `E_{ij} - δ_{ij}/N` in the Lie algebra of `SU(N)`. -/
def tracelessUnit (i j : n) : lieAlgebra (specialUnitaryHom n) :=
  ⟨Matrix.single i j 1 - (if i = j then (Fintype.card n : ℂ)⁻¹ else 0) • 1, by
    rw [mem_lieAlgebra_specialUnitary, trace_sub, trace_smul, trace_one]
    by_cases h : i = j
    · subst h
      have : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
      simp [this]
    · simp [h, Matrix.trace_single_eq_of_ne]⟩

/-- The left electric fields of the traceless matrix units have their commutation relations. -/
theorem isUnits_tracelessUnit :
    SpecialLinear.IsUnits fun i j : n ↦ leftGen (specialUnitaryHom n) (tracelessUnit i j) where
  comm i j k l := by
    have h : ⁅tracelessUnit i j, tracelessUnit k l⁆ =
        (if j = k then tracelessUnit i l else 0) - if l = i then tracelessUnit k j else 0 := by
      refine Subtype.ext ?_
      have h1 : (⁅tracelessUnit i j, tracelessUnit k l⁆ : lieAlgebra (specialUnitaryHom n)).1 =
          Matrix.single i j (1 : ℂ) * Matrix.single k l 1 -
            Matrix.single k l 1 * Matrix.single i j 1 := by
        rw [LieSubalgebra.coe_bracket, Ring.lie_def, tracelessUnit, tracelessUnit]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      rw [h1]
      by_cases hjk : j = k <;> by_cases hli : l = i
      · subst hjk hli
        simp [tracelessUnit]
      · subst hjk
        simp [tracelessUnit, hli, Ne.symm hli]
      · subst hli
        simp [tracelessUnit, hjk, Ne.symm hjk]
      · simp [hjk, hli]
    rw [leftGen_lie, h]
    simp only [← leftGenₗ_apply]
    rw [map_sub, apply_ite (leftGenₗ _), apply_ite (leftGenₗ _), map_zero]
  trace := by
    have h : ∑ i : n, tracelessUnit i i = 0 := by
      refine Subtype.ext ((map_sum (lieAlgebra (specialUnitaryHom n)).toSubmodule.subtype
        _ _).trans ?_)
      change ∑ i : n, (Matrix.single i i (1 : ℂ) -
        (if i = i then (Fintype.card n : ℂ)⁻¹ else 0) • 1) = 0
      rcases isEmpty_or_nonempty n with hn | hn
      · simp
      · simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Matrix.diagonal_one (n := n), ← Matrix.sum_single_eq_diagonal]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀
          (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul, sub_self]
    simp only [← leftGenₗ_apply]
    rw [← map_sum, h, map_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The electric energy in terms of the traceless matrix units**:
`Σ_a E_a² = ½ Σ_{ij} e_{ij} e_{ji}`. -/
theorem casimir_eq_units (hT : IsColourBasis T) (f : Space (specialUnitaryHom n)) :
    casimir T f = (1 / 2 : ℂ) • ∑ i, ∑ j, leftGen _ (tracelessUnit i j)
      (leftGen _ (tracelessUnit j i) f) := by
  have hexp : ∀ i j : n, tracelessUnit i j = ∑ a, (2 * (T a).1 j i) • T a := fun i j ↦ by
    refine (hT.eq_sum _).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    have h0 : (T a).1.trace = 0 := (mem_lieAlgebra_specialUnitary _).1 (T a).2
    congr 2
    rw [tracelessUnit, sub_mul, trace_sub, smul_mul_assoc, trace_smul, one_mul, h0, smul_zero,
      sub_zero, Matrix.trace_single_mul]
    exact one_mul _
  have hE : ∀ (i j : n) f, leftGen (specialUnitaryHom n) (tracelessUnit i j) f =
      ∑ a, (2 * (T a).1 j i) • leftGen _ (T a) f := fun i j f ↦ by
    rw [hexp, ← leftGenₗ_apply, map_sum, LinearMap.sum_apply]
    simp
  have hterm : ∀ i j : n, leftGen _ (tracelessUnit i j) (leftGen _ (tracelessUnit j i) f) =
      ∑ a, ∑ b, (4 * ((T a).1 j i * (T b).1 i j)) • leftGen _ (T a) (leftGen _ (T b) f) :=
    fun i j ↦ by
      rw [hE]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hE, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_smul]
      congr 1
      ring
  have hswap : ∑ i, ∑ j, leftGen _ (tracelessUnit i j) (leftGen _ (tracelessUnit j i) f) =
      ∑ a, ∑ b, (4 * ((T a).1 * (T b).1).trace) • leftGen _ (T a) (leftGen _ (T b) f) := by
    simp only [hterm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset ι))]
  rw [hswap, casimir_apply]
  simp [hT.trace_mul, Finset.smul_sum, smul_smul]
  norm_num

/-- **The gap of the electric energy of an `SU(N)` link**: an eigenvalue of `E²` is real, and zero
or at least `C_F = (N² - 1)/(2N)`. The value `C_F` is attained by the matrix entries `U_{ab}`. -/
theorem casimir_eigenvalue_specialUnitary (hT : IsColourBasis T)
    {f : Space (specialUnitaryHom n)} (hf : f ≠ 0) {c : ℂ} (hc : casimir T f = c • f) :
    c = 0 ∨ ∃ t : ℝ, c = t ∧ fundamentalCasimir n ≤ t := by
  obtain ⟨W, hW, hfW, hWi⟩ := exists_finiteDimensional_leftGen f
  let p := W ⊓ Module.End.eigenspace (casimir T) c
  have hp : FiniteDimensional ℂ p := Submodule.finiteDimensional_of_le inf_le_left
  refine isUnits_tracelessUnit.eigenvalue_eq_zero_or_le (p := p) ?_ ?_ ?_
  · exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hfW, Module.End.mem_eigenspace_iff.2 hc⟩, hf⟩
  · rintro i j g ⟨hgW, hg⟩
    refine ⟨hWi _ _ hgW, Module.End.mem_eigenspace_iff.2 ?_⟩
    rw [← Module.End.mul_apply, (commute_casimir_leftGen hT _).eq, Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.1 hg, map_smul]
  · rintro g ⟨-, hg⟩
    rw [← casimir_eq_units hT]
    exact Module.End.mem_eigenspace_iff.1 hg

/-- **The least nonzero eigenvalue of the electric energy of an `SU(N)` link**, `N ≥ 2`, is
`C_F = (N² - 1)/(2N)`. Source: arXiv:1503.02312v2, lines 1106–1127. -/
theorem isLeast_casimir_eigenvalue_specialUnitary [Nontrivial n] (hT : IsColourBasis T) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ f : Space (specialUnitaryHom n), f ≠ 0 ∧
      casimir T f = (t : ℂ) • f} (fundamentalCasimir n) := by
  constructor
  · obtain ⟨i⟩ := (inferInstance : Nonempty n)
    refine ⟨fundamentalCasimir_pos.ne', coeff _ i i, fun h ↦ ?_, ?_⟩
    · have := congrArg (fun f : Space (specialUnitaryHom n) ↦ f.1 1) h
      simp at this
    · rw [casimir_coeff_of_eq_smul hT.sum_mul_self_specialUnitary]
      simp [fundamentalCasimir]
  · rintro t ⟨ht, f, hf, h⟩
    rcases casimir_eigenvalue_specialUnitary hT hf h with h | ⟨t', h, ht'⟩
    · exact absurd (by exact_mod_cast h) ht
    · rwa [Complex.ofReal_inj.1 h]

/-! ### The eigenbasis and the Poincaré inequality -/

/-- The eigenvalues of `E²` in an eigenbasis of the representative functions of `SU(N)`: they vanish
exactly for the constant functions and are otherwise at least `C_F`. -/
theorem eigenvalue_eigenbasis_specialUnitary (hT : IsColourBasis T) {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    (∀ k, ev k = 0 ↔ ∃ c, b k = algebraMap ℂ _ c) ∧
      ∀ k, ev k = 0 ∨ fundamentalCasimir n ≤ ev k := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← casimir_eq_zero_iff_specialUnitary hT' hTh, casimir_eq_casimir hT hT', hev]
    simp [b.ne_zero k]
  · rcases casimir_eigenvalue_specialUnitary hT (b.ne_zero k) (hev k) with h | ⟨t, h, ht⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by rwa [Complex.ofReal_inj.1 h])

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

/-- **The spectrum of the electric energy of an `SU(N)` link**: an algebraic basis of
representative functions, orthonormal in `L²(SU(N))`, of eigenfunctions of `E²`; the eigenvalue
vanishes exactly for the constant functions and is otherwise at least `C_F`. -/
theorem exists_eigenbasis_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ),
      (∀ f f', haarInner μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup f f' =
        basisInner b f f') ∧
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧
      (∀ k, ev k = 0 ↔ ∃ c, b k = algebraMap ℂ _ c) ∧
      ∀ k, ev k = 0 ∨ fundamentalCasimir n ≤ ev k := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  rw [← casimir_eq_casimir hT hT']
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hTh fun a ↦ exists_isOneParameter_specialUnitary (hTh a)
      ((mem_lieAlgebra_specialUnitary _).1 (T' a).2)
  exact ⟨κ, b, ev, hb, hev, eigenvalue_eigenbasis_specialUnitary hT' hev⟩

/-- **The Poincaré inequality on `SU(N)` with the sharp constant**: for the normalized Haar measure
and a representative function `f`, `⟨f, E² f⟩ ≥ C_F ‖f - ∫ f‖²`. -/
theorem fundamentalCasimir_mul_le [IsProbabilityMeasure μ] (hT : IsColourBasis T)
    (f : Space (specialUnitaryHom n)) :
    fundamentalCasimir n * ∫ g, ‖f.1 g - ∫ h, f.1 h ∂μ‖ ^ 2 ∂μ ≤
      (haarInner μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup f
        (casimir T f)).re := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  rw [← casimir_eq_casimir hT hT']
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := exists_eigenbasis_specialUnitary μ hT'
  set I := haarInner μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup with hI
  have hsym : ∀ f f', I (casimir T' f) f' = I f (casimir T' f') := haarInner_casimir_comm μ _ _ hTh
    fun a ↦ exists_isOneParameter_specialUnitary (hTh a)
      ((mem_lieAlgebra_specialUnitary _).1 (T' a).2)
  set c := ∫ h, f.1 h ∂μ with hc
  set g : Space (specialUnitaryHom n) := f - algebraMap ℂ _ c with hg
  have hCg : casimir T' g = casimir T' f := by rw [hg, map_sub, casimir_algebraMap, sub_zero]
  have h1 : I f (casimir T' f) = I g (casimir T' g) := by
    have hf : f = g + algebraMap ℂ _ c := by rw [hg, sub_add_cancel]
    have h0 : I (algebraMap ℂ _ c) (casimir T' g) = 0 := by
      rw [← hsym, casimir_algebraMap, hb, map_zero, LinearMap.zero_apply]
    rw [← hCg]
    conv_lhs => rw [hf]
    rw [hb, map_add, LinearMap.add_apply, ← hb, ← hb, h0, add_zero]
  have h2 : ((∫ x, ‖f.1 x - c‖ ^ 2 ∂μ : ℝ) : ℂ) = I g g := by
    rw [hI, haarInner_self]
    rfl
  -- the coefficients of `g` on the constants vanish
  have h3 : ∀ k, ev k = 0 → b.repr g k = 0 := fun k hk ↦ by
    classical
    obtain ⟨r, hr⟩ := (hev0 k).1 hk
    have h4 : b.repr g k = I (b k) g := by
      rw [hb, basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp)]
      simp
    have h5 : ∫ x, g.1 x ∂μ = 0 := by
      have h6 := integral_sub (integrable μ continuous_specialUnitaryHom f)
        (integrable_const (μ := μ) c)
      rw [integral_const, probReal_univ, one_smul, ← hc, sub_self] at h6
      exact h6
    rw [h4, hr, hI, haarInner_eq]
    refine (integral_const_mul (star r) g.1).trans ?_
    rw [h5, mul_zero]
  have h4 : (∫ x, ‖f.1 x - c‖ ^ 2 ∂μ : ℝ) = ∑ k ∈ (b.repr g).support, ‖b.repr g k‖ ^ 2 := by
    rw [hb, basisInner_self_eq_sum] at h2
    exact_mod_cast h2
  rw [h1, h4, hb, basisInner_apply_of_eigenbasis b hev, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (hgap k).resolve_left fun h ↦ Finsupp.mem_support_iff.1 hk (h3 k h)

end RepFunctions

end LGT

end
