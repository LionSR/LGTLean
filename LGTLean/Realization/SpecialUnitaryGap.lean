/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.LinkGap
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
      have h1 : (⁅tracelessUnit i j, tracelessUnit k l⁆ : lieAlgebra (specialUnitaryHom n)).val =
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

/-- The left electric fields of the diagonal traceless matrix units add up to zero. -/
theorem sum_leftGen_tracelessUnit :
    ∑ i : n, leftGen (specialUnitaryHom n) (tracelessUnit i i) = 0 := by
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
  refine hT.casimir_eq_units (fun i j a ↦ ?_) f
  have h0 : (T a).val.trace = 0 := (mem_lieAlgebra_specialUnitary _).1 (T a).property
  rw [tracelessUnit, sub_mul, trace_sub, smul_mul_assoc, trace_smul, one_mul, h0, smul_zero,
    sub_zero, Matrix.trace_single_mul]
  exact one_mul _

/-- **The gap of the electric energy of an `SU(N)` link**: an eigenvalue of `E²` is real, and zero
or at least `C_F = (N² - 1)/(2N)`. The value `C_F` is attained by the matrix entries `U_{ab}`. -/
theorem casimir_eigenvalue_specialUnitary (hT : IsColourBasis T)
    {f : Space (specialUnitaryHom n)} (hf : f ≠ 0) {c : ℂ} (hc : casimir T f = c • f) :
    c = 0 ∨ ∃ t : ℝ, c = t ∧ fundamentalCasimir n ≤ t := by
  obtain ⟨p, hp, hp0, hinv, hpc⟩ := exists_invariant_of_casimir_eq hT hf hc
  refine isUnits_tracelessUnit.eigenvalue_eq_zero_or_le sum_leftGen_tracelessUnit hp0
    (fun i j ↦ hinv _) fun g hg ↦ ?_
  rw [← casimir_eq_units hT]
  exact hpc g hg

/-- **The least nonzero eigenvalue of the electric energy of an `SU(N)` link**, `N ≥ 2`, is
`C_F = (N² - 1)/(2N)`. Source: arXiv:1503.02312v2, lines 1106–1127. -/
theorem isLeast_casimir_eigenvalue_specialUnitary [Nontrivial n] (hT : IsColourBasis T) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ f : Space (specialUnitaryHom n), f ≠ 0 ∧
      casimir T f = (t : ℂ) • f} (fundamentalCasimir n) := by
  constructor
  · obtain ⟨i⟩ := (inferInstance : Nonempty n)
    refine ⟨fundamentalCasimir_pos.ne', coeff _ i i, fun h ↦ ?_, ?_⟩
    · have := congrArg (fun f : Space (specialUnitaryHom n) ↦ f.val 1) h
      simp at this
    · rw [casimir_coeff_of_eq_smul hT.sum_mul_self_specialUnitary]
      simp [fundamentalCasimir]
  · rintro t ⟨ht, f, hf, h⟩
    rcases casimir_eigenvalue_specialUnitary hT hf h with h | ⟨t', h, ht'⟩
    · exact absurd (by exact_mod_cast h) ht
    · rwa [Complex.ofReal_inj.1 h]

/-- **The gap of the electric energy of an `SU(N)` link**, `N ≥ 2`, is `C_F = (N² - 1)/(2N)`. -/
theorem hasLinkGap_specialUnitary [Nontrivial n] (hT : IsColourBasis T) :
    HasLinkGap T (fundamentalCasimir n) :=
  .of_eigenvalue fundamentalCasimir_pos (fun f hf ↦ by
    obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
    rw [casimir_eq_casimir hT' hT] at hf
    exact (casimir_eq_zero_iff_specialUnitary hT' hTh f).1 hf) fun f hf t h ↦ by
      rcases casimir_eigenvalue_specialUnitary hT hf h with h0 | ⟨t', ht', h'⟩
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by rwa [Complex.ofReal_inj.1 ht'])

/-- The Casimir number `Σ_a T_a T_a` of the defining representation of `SU(N)` is `C_F`. -/
theorem IsColourBasis.sum_mul_self_eq_fundamentalCasimir [Nonempty n] (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = ((fundamentalCasimir n : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [hT.sum_mul_self_specialUnitary]
  simp [fundamentalCasimir]

/-- For every `N` the `SU(N)` link has a gap that is at least `C_F`; for `N ≤ 1`, where `C_F` is
zero, only the constants are functions on the group. -/
theorem exists_hasLinkGap_specialUnitary (hT : IsColourBasis T) :
    ∃ c, fundamentalCasimir n ≤ c ∧ HasLinkGap T c := by
  rcases subsingleton_or_nontrivial n with hn | hn
  · have hN : (Fintype.card n : ℝ) ≤ 1 := by
      exact_mod_cast Fintype.card_le_one_iff_subsingleton.2 hn
    refine ⟨1, ?_, zero_lt_one, fun f _ _ ↦ Or.inl ⟨f.val 1, ext fun g ↦ ?_⟩⟩
    · have h1 : (Fintype.card n : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _) hN
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans zero_le_one
    · have hg : g = 1 := Subtype.ext (by
        ext i j
        have h1 := (mem_specialUnitaryGroup_iff.1 g.property).2
        have : Unique n := ⟨⟨i⟩, fun _ ↦ Subsingleton.elim _ _⟩
        rw [det_unique] at h1
        rw [Subsingleton.elim i default, Subsingleton.elim j default, h1]
        simp)
      rw [hg]
      rfl
  · exact ⟨_, le_rfl, hasLinkGap_specialUnitary hT⟩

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
    specialUnitaryHom_mem_unitaryGroup hTh
  exact ⟨κ, b, ev, hb, hev, eigenvalue_eigenbasis_specialUnitary hT' hev⟩

/-- **The Poincaré inequality on `SU(N)` with the sharp constant**: for the normalized Haar measure
and a representative function `f`, `⟨f, E² f⟩ ≥ C_F ‖f - ∫ f‖²`. -/
theorem fundamentalCasimir_mul_le [IsProbabilityMeasure μ] (hT : IsColourBasis T)
    (f : Space (specialUnitaryHom n)) :
    fundamentalCasimir n * ∫ g, ‖f.val g - ∫ h, f.val h ∂μ‖ ^ 2 ∂μ ≤
      (haarInner μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup f
        (casimir T f)).re := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  rw [← casimir_eq_casimir hT hT']
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := exists_eigenbasis_specialUnitary μ hT'
  exact mul_integral_le_of_eigenbasis μ _ _ hTh hb hev (fun k ↦ (hev0 k).1) hgap f

end RepFunctions

end LGT

end
