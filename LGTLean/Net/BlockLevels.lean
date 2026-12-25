/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The lowest levels of the blocks of conserved numbers, and their crossings

An operator `W + Σ_a ν_a N_a` with commuting numbers `N_a` is, on the block where every `N_a` has a
value `n_a`, the operator `W` shifted by the constant `Σ_a ν_a n_a`. The lowest level of the block
is an affine function of the potentials `ν`, and one value of it determines all others. For two
potentials and blocks with the same `n₀ + n₁` the lowest levels are straight lines in `ν₁ - ν₀`,
which cross at one point; a ground state changes from one block to the other there.

Source: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, supplement, lines 172–201.
The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.levels` — the real eigenvalues of an operator with an eigenvector in a subspace.
* `ManyBody.numberBlock` — the common eigenspace of a family of numbers.
* `ManyBody.crossing` — the crossing point of two blocks.

## Main results

* `ManyBody.exists_isLeast_levels` — a symmetric operator has a lowest level in every nonzero
  invariant subspace.
* `ManyBody.isLeast_levels_add_smul_iff` — **the lowest level of a block**.
* `ManyBody.crossing_eq`, `ManyBody.lt_iff_lt_crossing` — **the crossing point**.
* `ManyBody.crossing_of_values` — the crossing point from one value in each block.
* `ManyBody.abs_crossing_sub_le`, `ManyBody.exists_abs_crossing_sub_eq` — the error.
-/

namespace ManyBody

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The real eigenvalues of `T` with an eigenvector in the subspace `K`. -/
def levels (T : Module.End ℂ M) (K : Submodule ℂ M) : Set ℝ :=
  {r | ∃ v ∈ K, v ≠ 0 ∧ T v = (r : ℂ) • v}

/-- **A symmetric operator has a lowest level in every nonzero invariant subspace.** -/
theorem exists_isLeast_levels {κ : Type*} [Finite κ] (b : Module.Basis κ ℂ M) {T : Module.End ℂ M}
    (hT : IsAdjoint b T T) {K : Submodule ℂ M} (hK : ∀ v ∈ K, T v ∈ K) (h0 : K ≠ ⊥) :
    ∃ r, IsLeast (levels T K) r := by
  have := Module.Finite.of_basis b
  have : FiniteDimensional ℂ K := FiniteDimensional.finiteDimensional_submodule K
  have hK0 : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr h0
  have hreal : ∀ (z : ℂ) (v : M), v ≠ 0 → T v = z • v → ((z.re : ℝ) : ℂ) = z := by
    intro z v hv h
    have h1 := hT v v
    simp only [h, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h1
    exact Complex.conj_eq_iff_re.mp
      (mul_right_cancel₀ (mt (basisInner_self_eq_zero_iff b).mp hv) h1)
  have hmem : ∀ r, r ∈ levels T K ↔ ((r : ℂ)) ∈ spectrum ℂ (T.restrict hK) := by
    intro r
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · rintro ⟨v, hv, hv0, h⟩
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩)
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),
          fun h ↦ hv0 (congrArg Subtype.val h)⟩)
    · intro h
      obtain ⟨v, hv⟩ := h.exists_hasEigenvector
      exact ⟨v, v.property, fun h ↦ hv.2 (Subtype.ext h), congrArg Subtype.val hv.apply_eq_smul⟩
  have hfin : (levels T K).Finite := by
    have h1 : (spectrum ℂ (T.restrict hK)).Finite := Module.End.finite_spectrum _
    exact (h1.preimage (f := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_injective.injOn).subset
      fun r hr ↦ (hmem r).mp hr
  have hne : (levels T K).Nonempty := by
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (T.restrict hK)
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have h1 : T v = z • (v : M) := congrArg Subtype.val hv.apply_eq_smul
    have h2 : (v : M) ≠ 0 := fun h ↦ hv.2 (Subtype.ext h)
    exact ⟨z.re, v, v.property, h2, by rw [hreal z v h2 h1, h1]⟩
  obtain ⟨r, hr, h1⟩ := Set.exists_min_image _ id hfin hne
  exact ⟨r, hr, h1⟩

variable {Φ : Type*} (n : Φ → Module.End ℂ M)

/-- The block where every number `N_a` has the value `q_a`. -/
def numberBlock (q : Φ → ℕ) : Submodule ℂ M :=
  ⨅ a, (n a).eigenspace (q a)

variable {n}

theorem mem_numberBlock {q : Φ → ℕ} {v : M} :
    v ∈ numberBlock n q ↔ ∀ a, n a v = (q a : ℂ) • v := by
  simp only [numberBlock, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- An operator that commutes with the numbers preserves the blocks. -/
theorem map_mem_numberBlock {T : Module.End ℂ M} (hT : ∀ a, Commute (n a) T) {q : Φ → ℕ} {v : M}
    (hv : v ∈ numberBlock n q) : T v ∈ numberBlock n q := by
  rw [mem_numberBlock] at hv ⊢
  intro a
  rw [← mul_apply_eq_comp, (hT a).eq, mul_apply_eq_comp, hv, map_smul]

variable [Fintype Φ]

/-- **Inside a block the potentials shift the levels by a constant.** Source: arXiv:1611.00705,
supplement, equation `Eblock`. -/
theorem levels_add_smul (T : Module.End ℂ M) (ν : Φ → ℝ) (q : Φ → ℕ) (r : ℝ) :
    r + ∑ a, ν a * q a ∈ levels (T + ∑ a, (ν a : ℂ) • n a) (numberBlock n q) ↔
      r ∈ levels T (numberBlock n q) := by
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ ?_
  have h1 : (∑ a, (ν a : ℂ) • n a) v = ((∑ a, ν a * q a : ℝ) : ℂ) • v := by
    rw [LinearMap.sum_apply]
    push_cast
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [LinearMap.smul_apply, mem_numberBlock.mp hv, smul_smul]
  rw [LinearMap.add_apply, h1, Complex.ofReal_add, add_smul]
  exact add_left_inj _

/-- **The lowest level of a block** is that of `W` plus `Σ_a ν_a q_a`. Source: arXiv:1611.00705,
supplement, equation `Eblock`. -/
theorem isLeast_levels_add_smul_iff (T : Module.End ℂ M) (ν : Φ → ℝ) (q : Φ → ℕ) (r : ℝ) :
    IsLeast (levels (T + ∑ a, (ν a : ℂ) • n a) (numberBlock n q)) (r + ∑ a, ν a * q a) ↔
      IsLeast (levels T (numberBlock n q)) r := by
  refine and_congr (levels_add_smul T ν q r) ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have := h ((levels_add_smul T ν q s).mpr hs)
    linarith
  · have h1 := (levels_add_smul (n := n) T ν q (s - ∑ a, ν a * q a)).mp (by rwa [sub_add_cancel])
    have := h h1
    linarith

/-! ### Two blocks -/

/-- The crossing point of two blocks with the constants `e`, `e'` and the numbers `n₀`, `n₀'` of
the first flavour: `(e' - e)/(n₀' - n₀)`. Source: arXiv:1611.00705, supplement, equation
`jumplocs_emin`, with `p = ΔN/2`. -/
noncomputable def crossing (e e' : ℝ) (n₀ n₀' : ℕ) : ℝ :=
  (e' - e) / (n₀' - n₀)

/-- The energy of a block of two flavours as a function of the two potentials. -/
def blockEnergy (e : ℝ) (q : Fin 2 → ℕ) (ν : Fin 2 → ℝ) : ℝ :=
  e + ∑ a, ν a * q a

/-- **The slope is half the difference of the numbers.** Source: arXiv:1611.00705, supplement,
equation `Eblockscaling`. -/
theorem blockEnergy_eq (e : ℝ) (q : Fin 2 → ℕ) (ν : Fin 2 → ℝ) :
    blockEnergy e q ν = ((q 0 + q 1 : ℕ) : ℝ) / 2 * (ν 0 + ν 1) -
      ((q 0 : ℝ) - q 1) / 2 * (ν 1 - ν 0) + e := by
  rw [blockEnergy, Fin.sum_univ_two]
  push_cast
  ring

variable {e e' : ℝ} {q q' : Fin 2 → ℕ}

/-- `n₀' - n₀` is the difference of the slopes. -/
theorem slope_sub_slope (hN : q 0 + q 1 = q' 0 + q' 1) :
    ((q' 0 : ℝ) - q' 1) / 2 - ((q 0 : ℝ) - q 1) / 2 = q' 0 - q 0 := by
  have h : (q 0 : ℝ) + q 1 = q' 0 + q' 1 := by exact_mod_cast hN
  linarith

theorem blockEnergy_sub (hN : q 0 + q 1 = q' 0 + q' 1) (ν : Fin 2 → ℝ) :
    blockEnergy e' q' ν - blockEnergy e q ν = e' - e - (q' 0 - q 0 : ℝ) * (ν 1 - ν 0) := by
  have h : (q 0 : ℝ) + q 1 = q' 0 + q' 1 := by exact_mod_cast hN
  rw [blockEnergy, blockEnergy, Fin.sum_univ_two, Fin.sum_univ_two]
  linear_combination -(ν 1) * h

/-- **The crossing point**: two blocks with the same total number have equal energies exactly at
`ν₁ - ν₀ = (e' - e)/(n₀' - n₀)`. Source: arXiv:1611.00705, supplement, equation
`jumplocs_emin`. -/
theorem blockEnergy_eq_iff (hN : q 0 + q 1 = q' 0 + q' 1) (hq : q 0 ≠ q' 0) (ν : Fin 2 → ℝ) :
    blockEnergy e q ν = blockEnergy e' q' ν ↔ ν 1 - ν 0 = crossing e e' (q 0) (q' 0) := by
  have h0 : (q' 0 : ℝ) - q 0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.symm)
  rw [crossing, eq_div_iff h0, eq_comm, ← sub_eq_zero, blockEnergy_sub hN]
  constructor <;> intro h <;> linarith

/-- **Before the crossing the block with the smaller `n₀` is lower, after it the other one.** -/
theorem blockEnergy_lt_iff (hN : q 0 + q 1 = q' 0 + q' 1) (hq : q 0 < q' 0) (ν : Fin 2 → ℝ) :
    blockEnergy e q ν < blockEnergy e' q' ν ↔ ν 1 - ν 0 < crossing e e' (q 0) (q' 0) := by
  have h0 : 0 < (q' 0 : ℝ) - q 0 := sub_pos.mpr (by exact_mod_cast hq)
  rw [crossing, lt_div_iff₀ h0, ← sub_pos, blockEnergy_sub hN]
  constructor <;> intro h <;> linarith

/-- **The crossing point from one energy in each block**, `E` at the potentials `ν` in the block
`q` and `E'` at `ν'` in the block `q'`:
`(E' - ν'₀ q'₀ - ν'₁ q'₁ - E + ν₀ q₀ + ν₁ q₁)/(q'₀ - q₀)`. Source: arXiv:1611.00705, supplement,
equation `jumplocs`, with the numbers of the block `q'` in the first two products. -/
theorem crossing_of_values (ν ν' : Fin 2 → ℝ) :
    crossing e e' (q 0) (q' 0) =
      (blockEnergy e' q' ν' - ν' 0 * q' 0 - ν' 1 * q' 1 -
        blockEnergy e q ν + ν 0 * q 0 + ν 1 * q 1) / (q' 0 - q 0) := by
  rw [crossing, blockEnergy, blockEnergy, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  ring

/-- **The printed form of the crossing point**, with the numbers of the block `q` in all products,
is off by `ν'₀ - ν'₁`, and right only when the energy of the block `q'` is taken at equal
potentials. Source: arXiv:1611.00705, supplement, equation `jumplocs`. -/
theorem printed_crossing_eq (hN : q 0 + q 1 = q' 0 + q' 1) (hq : q 0 ≠ q' 0) (ν ν' : Fin 2 → ℝ) :
    (blockEnergy e' q' ν' - ν' 0 * q 0 - ν' 1 * q 1 -
        blockEnergy e q ν + ν 0 * q 0 + ν 1 * q 1) / (q' 0 - q 0) =
      crossing e e' (q 0) (q' 0) + (ν' 0 - ν' 1) := by
  have h0 : (q' 0 : ℝ) - q 0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.symm)
  have h : (q 0 : ℝ) + q 1 = q' 0 + q' 1 := by exact_mod_cast hN
  rw [crossing, div_add' _ _ _ h0, blockEnergy, blockEnergy, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  linear_combination -(ν' 1) * h

/-- **The error of the crossing point** when the energies of the two blocks are known up to `δ`
and `δ'`. Source: arXiv:1611.00705, supplement, equation `jumplocs_error`. -/
theorem abs_crossing_sub_le {f f' δ δ' : ℝ} (n₀ n₀' : ℕ) (h : |f - e| ≤ δ) (h' : |f' - e'| ≤ δ') :
    |crossing f f' n₀ n₀' - crossing e e' n₀ n₀'| ≤ 1 / |(n₀' - n₀ : ℝ)| * (δ' + δ) := by
  rw [crossing, crossing, ← sub_div, abs_div, div_eq_inv_mul, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |f' - f - (e' - e)| = |(f' - e') - (f - e)| := by ring_nf
    _ ≤ |f' - e'| + |f - e| := abs_sub _ _
    _ ≤ δ' + δ := add_le_add h' h

/-- The bound on the error is attained. -/
theorem exists_abs_crossing_sub_eq {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (e e' : ℝ) (n₀ n₀' : ℕ) :
    ∃ f f', |f - e| ≤ δ ∧ |f' - e'| ≤ δ' ∧
      |crossing f f' n₀ n₀' - crossing e e' n₀ n₀'| = 1 / |(n₀' - n₀ : ℝ)| * (δ' + δ) := by
  refine ⟨e - δ, e' + δ', by simp [abs_of_nonneg hδ], by simp [abs_of_nonneg hδ'], ?_⟩
  rw [crossing, crossing, ← sub_div, abs_div, div_eq_inv_mul, one_div]
  congr 1
  rw [show e' + δ' - (e - δ) - (e' - e) = δ' + δ by ring, abs_of_nonneg (by positivity)]

end ManyBody
