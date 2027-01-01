/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Uniqueness
import LGTLean.Realization.ExteriorFlux.Excess
import LGTLean.Models.YangMills.ExteriorFlux.Minor
import LGTLean.Models.YangMills.CasimirEquality

/-!
# The irreducible electric minimum in every central character of SU(N)

The matrix element basis, the fundamental group homomorphism, and the
normalization are those of LGTLean. The electric minimum is the antisymmetric Casimir of
arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59). Its quantitative
separation from the other irreducibles also gives an estimate on cuts.
-/

open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)


open YangMills

/-- An eigenvector can only have nonzero coordinates at its own eigenvalue. -/
theorem eq_diagonal_of_support {M : Type*} [AddCommGroup M] [Module ℂ M]
    {I : Type*} (B : Module.Basis I ℂ M) {A : Module.End ℂ M} {c : I → ℂ}
    (hA : ∀ i, A (B i) = c i • B i)
    {f : M} {a : ℂ} (ha : A f = a • f) {i : I} (hi : B.repr f i ≠ 0) : c i = a := by
  classical
  have hc : (B.coord i) ∘ₗ A = c i • B.coord i := by
    refine B.ext fun j ↦ ?_
    by_cases h : j = i
    · simp [h, hA]
    · simp [hA, Module.Basis.coord_apply, Module.Basis.repr_self, h]
  have h := LinearMap.congr_fun hc f
  simp only [LinearMap.comp_apply, ha, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h
  exact (mul_left_inj' hi).mp h.symm

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}

variable [NeZero N] {z₀ : specialUnitaryGroup (Fin N) ℂ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} {C : ι → ℝ}

omit [NeZero N] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq κ] in
theorem casimir_on_block (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i) (J : ι) :
    ∀ f ∈ isotypic b J, casimir T f = (C J : ℂ) • f := by
  have h : isotypic b J ≤ (casimir T).eigenspace (C J : ℂ) :=
    Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [hC, show i.1 = J from hi]))
  exact fun _ hf ↦ Module.End.mem_eigenspace_iff.mp (h hf)

omit [NeZero N] in
theorem central_on_block (hb : IsIrrepBasis R b) {J : ι}
    {a : ℂ} (hz : R.rep J z₀ = a • 1) :
    ∀ f ∈ isotypic b J, leftHom D₀ z₀ f = a • f := by
  have h : isotypic b J ≤ (leftHom D₀ z₀).eigenspace a :=
    Submodule.span_le.2 (by
      rintro _ ⟨⟨J', i, j⟩, hJ, rfl⟩
      obtain rfl : J' = J := hJ
      refine Module.End.mem_eigenspace_iff.mpr ?_
      rw [hb.leftHom_apply, hz]
      simp [Matrix.one_apply, ite_smul])
  exact fun _ hf ↦ Module.End.mem_eigenspace_iff.mp (h hf)

omit [NeZero N] in
theorem commute_of_rootN (hz₀ : D₀ z₀ = rootN N • 1) :
    ∀ g, z₀ * g = g * z₀ := fun g ↦ by
  apply Subtype.ext
  change D₀ (z₀ * g) = D₀ (g * z₀)
  rw [map_mul, map_mul, hz₀, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]

/-- In an irreducible matrix element basis, the eigenvector constructed
from a minor gives a label attaining both the energy and the character. -/
theorem exists_exterior_label (hk : k ≤ N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i) :
    ∃ J, R.rep J z₀ = rootN N ^ k • 1 ∧ C J = exteriorCasimir N k := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have hz := commute_of_rootN hz₀
  choose a ha he using fun J ↦ exists_centre_scalar hb hz J
  obtain ⟨f, hf, he₁, he₂⟩ := exists_casimir_centre hk hz₀ hT
  obtain ⟨i, hi⟩ : ∃ i, b.repr f i ≠ 0 := by
    by_contra! h
    exact hf (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  have ha' : ∀ j, leftHom D₀ z₀ (b j) = a j.1 • b j :=
    fun j ↦ he _ _ (basis_mem_isotypic j)
  exact ⟨i.1, by rw [ha, eq_diagonal_of_support b ha' he₂ hi],
    Complex.ofReal_injective (eq_diagonal_of_support b hC he₁ hi)⟩

/-- The irreducible lower bound in each central character. -/
theorem exterior_label_bound (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    {J : ι} (hJ : R.rep J z₀ = rootN N ^ k • 1) :
    exteriorCasimir N k ≤ C J ∧ (C J ≤ exteriorCasimir N k →
      ∃ f ∈ isotypic b J, f ≠ 0 ∧ IsHighest f (exteriorWeight k)) := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  exact exteriorCasimir_le_of_invariant hk hz₀ (isotypic_ne_bot R b J)
    (fun _ _ _ hf ↦ leftGen_mem_isotypic hb _ hf) (central_on_block hb hJ) hT
    (casimir_on_block hC J)

/-- The irreducible label of the least electric energy at fixed action of
the centre exists and is unique. This includes the trivial character. -/
theorem existsUnique_exterior_minimizer (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i) :
    (∀ J, R.rep J z₀ = rootN N ^ k • 1 → exteriorCasimir N k ≤ C J) ∧
      ∃! J, R.rep J z₀ = rootN N ^ k • 1 ∧ C J = exteriorCasimir N k := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  obtain ⟨J, hJ, h₁⟩ := exists_exterior_label hk.le hz₀ hb hT hC
  refine ⟨fun _ h ↦ (exterior_label_bound hk hz₀ hb hT hC h).1, J, ⟨hJ, h₁⟩, ?_⟩
  rintro K ⟨hK, h₂⟩
  obtain ⟨f, hf, hf', hu⟩ := (exterior_label_bound hk hz₀ hb hT hC hK).2 h₂.le
  obtain ⟨g, hg, hg', hv⟩ := (exterior_label_bound hk hz₀ hb hT hC hJ).2 h₁.le
  exact eq_label_of_highest hb hf hg hf' hg' hu hv

/-- The gap to every other irreducible label in the same character. -/
theorem exterior_label_separation (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    {A J : ι} (hA : R.rep A z₀ = rootN N ^ k • 1) (hmin : C A = exteriorCasimir N k)
    (hJ : R.rep J z₀ = rootN N ^ k • 1) (hne : J ≠ A) :
    exteriorCasimir N k + exteriorSeparation N k ≤ C J := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  obtain ⟨f, hf, hf', z, hz, hs, hi, hfh⟩ :=
    exists_highest_residue hz₀ (isotypic_ne_bot R b J)
      (fun _ _ _ hu ↦ leftGen_mem_isotypic hb _ hu) (central_on_block hb hJ)
  have he := hfh.casimir_eq (fun _ _ h ↦ sub_le_sub (hz h) le_rfl) hT
  rw [casimir_on_block hC J f hf] at he
  rw [Complex.ofReal_injective (smul_left_injective ℂ hf' he)]
  refine exteriorCasimir_gap hk hz hs hi fun heq ↦ ?_
  obtain ⟨g, hg, hg', hgh⟩ := (exterior_label_bound hk hz₀ hb hT hC hA).2 hmin.le
  rw [heq] at hfh
  exact hne (eq_label_of_highest hb hf hg hf' hg' hfh hgh)

end LGT.RepFunctions

end
