/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.LinkGap
import LGTLean.Realization.SpecialLinearCasimir
import LGTLean.Realization.UnitaryLinkHaar

/-!
# The gap of the electric energy of a `U(N)` link

On the link space of `U(N)`, `N ≥ 1`, all representative functions without truncation, the electric
energy `E² = Σ_a E_a²` with generators in the normalization `tr(T_a T_b) = δ_{ab}/2` has the
eigenvalue zero on the constants and **every other eigenvalue is at least `N/2`**
(`LGT.RepFunctions.hasLinkGap_unitary`). The bound is sharp
(`LGT.RepFunctions.isLeast_casimir_eigenvalue_unitary`): the matrix entries `U_{ab}` have the
eigenvalue `N/2`, and so has the determinant (`LGT.RepFunctions.casimir_det_unitary`), a state
without `SU(N)` charge. For `N = 1` this is `U(1)`, where the generator is `T = 1/√2`, the electric
energy is half the square of the integer flux, and the gap is `1/2`.

The proof is algebraic, that of `SU(N)` with the matrix units in place of the traceless ones
(`LGTLean/Realization/SpecialLinearCasimir.lean`): the eigenspaces of `E² = ½ Σ_{ij} e_{ij} e_{ji}`
are locally finite representations of `gl_N`, and the eigenvalue is computed on a highest weight
vector. The new ingredient is that the weights are integers
(`LGT.RepFunctions.exists_int_of_leftGen_matrixUnit`): every representative function is a sum of
products of matrix entries of `U` and `U⁻¹`, on which `e_{ii}` has integral eigenvalues. For the
universal cover of `U(N)`, where the weights only have integral differences, there is no gap.

## Main definitions

* `LGT.RepFunctions.matrixUnit` — the matrix unit in the Lie algebra of `U(N)`.

## Main results

* `LGT.RepFunctions.casimir_eigenvalue_unitary`, `LGT.RepFunctions.hasLinkGap_unitary`,
  `LGT.RepFunctions.isLeast_casimir_eigenvalue_unitary` — the gap of a link. The spectral
  decomposition and the Poincaré inequality with the constant `N/2` are
  `LGT.RepFunctions.HasLinkGap.exists_eigenbasis` and
  `LGT.RepFunctions.HasLinkGap.mul_integral_le`.
-/

open Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The matrix units -/

/-- **The matrix unit** `E_{ij}` in the Lie algebra of `U(N)`. -/
def matrixUnit (i j : n) : lieAlgebra (unitaryHom n) :=
  ⟨Matrix.single i j 1, mem_lieAlgebra_unitary _⟩

/-- The left electric fields of the matrix units have their commutation relations. -/
theorem isUnits_matrixUnit :
    SpecialLinear.IsUnits fun i j : n ↦ leftGen (unitaryHom n) (matrixUnit i j) where
  comm i j k l := by
    have h : ⁅matrixUnit i j, matrixUnit k l⁆ =
        (if j = k then matrixUnit i l else 0) - if l = i then matrixUnit k j else 0 := by
      refine Subtype.ext ?_
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
      by_cases hjk : j = k <;> by_cases hli : l = i
      · subst hjk hli
        simp [matrixUnit]
      · subst hjk
        simp [matrixUnit, hli]
      · subst hli
        simp [matrixUnit, hjk]
      · simp [matrixUnit, hjk, hli]
    rw [leftGen_lie, h]
    simp only [← leftGenₗ_apply]
    rw [map_sub, apply_ite (leftGenₗ _), apply_ite (leftGenₗ _), map_zero]

/-- The representative functions of `U(N)` are sums of eigenfunctions of `e_{ii}` with integral
eigenvalues. -/
theorem iSup_eigenspace_matrixUnit (i : n) :
    ⨆ k : ℤ, Module.End.eigenspace (leftGen (unitaryHom n) (matrixUnit i i)) (k : ℂ) = ⊤ := by
  set A := leftGen (unitaryHom n) (matrixUnit i i) with hA
  have hle : ∀ k : ℤ, Module.End.eigenspace A (k : ℂ) ≤
      ⨆ k : ℤ, Module.End.eigenspace A (k : ℂ) :=
    fun k ↦ le_iSup (fun k : ℤ ↦ Module.End.eigenspace A (k : ℂ)) k
  refine eq_top_iff.2 fun f _ ↦ ?_
  induction f using induction with
  | coeff a b =>
    refine hle (if a = i then -1 else 0) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [hA, leftGen_coeff]
    by_cases h : a = i
    · subst h
      simp [matrixUnit, Matrix.single_apply, ite_smul]
    · simp [matrixUnit, h, Ne.symm h]
  | coeffInv a b =>
    refine hle (if b = i then 1 else 0) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [hA, leftGen_coeffInv]
    by_cases h : b = i
    · subst h
      simp [matrixUnit, Matrix.single_apply, ite_smul]
    · simp [matrixUnit, h, Ne.symm h]
  | algebraMap r =>
    refine hle 0 (Module.End.mem_eigenspace_iff.2 ?_)
    rw [hA, leftGen_algebraMap]
    simp
  | add f f' hf hf' => exact add_mem (hf trivial) (hf' trivial)
  | mul f f' hf hf' =>
    refine (?_ : (⨆ k : ℤ, Module.End.eigenspace A (k : ℂ)) *
      (⨆ k : ℤ, Module.End.eigenspace A (k : ℂ)) ≤ _)
      (Submodule.mul_mem_mul (hf trivial) (hf' trivial))
    rw [Submodule.iSup_mul]
    refine iSup_le fun k ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun l ↦ Submodule.mul_le.2 fun x hx y hy ↦
      hle (k + l) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [Module.End.mem_eigenspace_iff] at hx hy
    rw [hA, leftGen_mul, ← hA, hx, hy, mul_smul_comm, mul_smul_comm, mul_comm y, ← add_smul]
    push_cast
    rw [add_comm]

/-- **The weights of `U(N)` are integers**: the eigenvalues of `e_{ii}` on the representative
functions. -/
theorem exists_int_of_leftGen_matrixUnit (i : n) {f : Space (unitaryHom n)} (hf : f ≠ 0) {z : ℂ}
    (hz : leftGen (unitaryHom n) (matrixUnit i i) f = z • f) : ∃ k : ℤ, z = k := by
  by_contra! h
  have h1 := (Module.End.eigenspaces_iSupIndep (leftGen (unitaryHom n) (matrixUnit i i))) z
  have h2 : (⊤ : Submodule ℂ (Space (unitaryHom n))) ≤
      ⨆ w, ⨆ _ : w ≠ z, Module.End.eigenspace (leftGen (unitaryHom n) (matrixUnit i i)) w := by
    rw [← iSup_eigenspace_matrixUnit i]
    exact iSup_le fun k ↦ le_iSup₂_of_le (k : ℂ) (h k).symm le_rfl
  exact hf (Submodule.disjoint_def.1 h1 f (Module.End.mem_eigenspace_iff.2 hz) (h2 trivial))

/-! ### The gap -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (unitaryHom n)}

/-- **The gap of the electric energy of a `U(N)` link**: an eigenvalue of `E²` is real, and zero or
at least `N/2`. -/
theorem casimir_eigenvalue_unitary (hT : IsColourBasis T) {f : Space (unitaryHom n)} (hf : f ≠ 0)
    {c : ℂ} (hc : casimir T f = c • f) :
    c = 0 ∨ ∃ t : ℝ, c = t ∧ (Fintype.card n : ℝ) / 2 ≤ t := by
  obtain ⟨p, hp, hp0, hinv, hpc⟩ := exists_invariant_of_casimir_eq hT hf hc
  refine isUnits_matrixUnit.eigenvalue_eq_zero_or_le_of_int hp0 (fun i j ↦ hinv _)
    (fun i f _ hf z hz ↦ exists_int_of_leftGen_matrixUnit i hf hz) fun g hg ↦ ?_
  rw [← hT.casimir_eq_units (u := matrixUnit) fun i j a ↦ ?_]
  · exact hpc g hg
  · rw [matrixUnit, Matrix.trace_single_mul]
    exact one_mul _

/-- **The gap of the electric energy of a `U(N)` link**, `N ≥ 1`, is `N/2`. -/
theorem hasLinkGap_unitary [Nonempty n] (hT : IsColourBasis T) :
    HasLinkGap T ((Fintype.card n : ℝ) / 2) :=
  .of_eigenvalue (by have := Fintype.card_pos (α := n); positivity) (fun f hf ↦ by
    obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_unitary (n := n)
    rw [casimir_eq_casimir hT' hT] at hf
    exact (casimir_eq_zero_iff_unitary hT' hTh f).1 hf) fun f hf t h ↦ by
      rcases casimir_eigenvalue_unitary hT hf h with h0 | ⟨t', ht', h'⟩
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by rwa [Complex.ofReal_inj.1 ht'])

/-- **The least nonzero eigenvalue of the electric energy of a `U(N)` link**, `N ≥ 1`, is `N/2`. -/
theorem isLeast_casimir_eigenvalue_unitary [Nonempty n] (hT : IsColourBasis T) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ f : Space (unitaryHom n), f ≠ 0 ∧ casimir T f = (t : ℂ) • f}
      ((Fintype.card n : ℝ) / 2) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  refine (hasLinkGap_unitary hT).isLeast (f := coeff _ i i) (fun h ↦ ?_) ?_
  · have := congrArg (fun f : Space (unitaryHom n) ↦ f.val 1) h
    simp at this
  · rw [casimir_coeff_of_eq_smul hT.sum_mul_self_unitary]
    simp

/-- **The determinant of a `U(N)` link costs as much electric energy as a matrix entry**:
`E² det = (N/2) det`. -/
theorem casimir_det_unitary (hT : IsColourBasis T) :
    casimir T (Matrix.of (coeff (unitaryHom n))).det =
      ((Fintype.card n : ℂ) / 2) • (Matrix.of (coeff (unitaryHom n))).det := by
  rw [casimir_det]
  congr 1
  have h := congrArg
    (Matrix.traceLinearMap n ℂ ℂ ∘ₗ (lieAlgebra (unitaryHom n)).toSubmodule.subtype)
    (hT.eq_sum ⟨1, mem_lieAlgebra_unitary 1⟩)
  rw [map_sum] at h
  simp only [map_smul] at h
  change (1 : Matrix n n ℂ).trace =
    ∑ a, 2 * ((1 : Matrix n n ℂ) * (T a).val).trace * (T a).val.trace
    at h
  simp only [trace_one, one_mul, mul_assoc, ← Finset.mul_sum, ← pow_two] at h
  rw [h, mul_div_cancel_left₀ _ two_ne_zero]

end RepFunctions

end LGT

end
