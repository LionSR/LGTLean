/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirDegree
import LGTLean.Models.SU3Vertex.CubicSpectrum

/-!
# A uniform bound on every multiplicity of the seventh Casimir

Kadam, Naskar, Raychowdhury and Stryker, arXiv:2407.19181v2, Eq. (67) and
the conjecture immediately before Eq. (76), ask whether the multiplicity
is always one. Here we prove a bound of **four in every sector**, with no
cutoff on the six irrep labels. Simplicity of the positive eigenvalues is
a stronger question.

The first `dim - 4` ket images under `C_T - μ` have strictly decreasing orders
in the reverse-link filtration. Hence they are independent at *every* shift
`μ`. The calculation needs only the extreme term, even for large sectors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

section Coordinates

variable {ι : Type*} [Fintype ι] {d e f : ι → ℕ} {x : ι → Fock}
  (hx : ∀ i, HasReverseTerm (d i) (e i) (f i) (x i))
  (hdeg : Function.Injective fun i ↦ d i + e i + f i)
include hx hdeg

/-- In a sum of terms of distinct degrees, every nonzero coefficient has
degree at least that of the sum. -/
theorem HasReverseTerm.degree_le {g : ι → ℂ} {k : ℕ}
    (hs : ∑ i, g i • x i ∈ reverseDegree k) (i : ι) (hi : g i ≠ 0) :
    k ≤ d i + e i + f i := by
  classical
  let S := Finset.univ.filter fun j ↦ g j ≠ 0
  have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun l ↦ d l + e l + f l) ⟨i, him⟩
  refine le_trans ?_ (hmin i him)
  by_contra! hlt
  apply smul_notMem_ideal (hx j).notMem (Finset.mem_filter.mp hj).2
  have he : ∑ l ∈ Finset.univ.erase j, g l • x l ∈ reverseDegree (d j + e j + f j + 1) := by
    refine sum_mem fun l hl ↦ ?_
    by_cases h : g l = 0
    · rw [h, zero_smul]
      exact zero_mem _
    have hle := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne := hdeg.ne (Finset.mem_erase.mp hl).1.symm
    exact Submodule.smul_of_tower_mem _ _
      (reverseDegree_anti (lt_of_le_of_ne hle hne) (hx l).mem)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  simpa only [add_sub_cancel_right] using sub_mem (reverseDegree_anti hlt hs) he

/-- The coefficient at the degree of the sum cannot vanish. -/
theorem HasReverseTerm.coeff_ne_zero {g : ι → ℂ} (i : ι)
    (hs : HasReverseTerm (d i) (e i) (f i) (∑ l, g l • x l)) : g i ≠ 0 := by
  intro hi
  apply hs.notMem
  refine sum_mem fun l _ ↦ ?_
  by_cases hl : g l = 0
  · rw [hl, zero_smul]
    exact zero_mem _
  have hle := HasReverseTerm.degree_le hx hdeg hs.mem l hl
  have hne := hdeg.ne (show i ≠ l from fun h ↦ hl (h ▸ hi))
  exact Submodule.smul_of_tower_mem _ _ (reverseDegree_anti (lt_of_le_of_ne hle hne) (hx l).mem)

end Coordinates

theorem HasReverseTerm.independent {n : ℕ} {d e f : Fin n → ℕ} {x : Fin n → Fock}
    (hx : ∀ i, HasReverseTerm (d i) (e i) (f i) (x i))
    (hdeg : StrictAnti fun i ↦ d i + e i + f i) : LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  have hs : ∑ l, g l • x l ∈ reverseDegree (d i + e i + f i + 1) := by
    rw [hg]
    exact zero_mem _
  exact Nat.not_succ_le_self _ (HasReverseTerm.degree_le hx hdeg.injective hs i hi)

theorem HasReverseTerm.sub_smul {d e f : ℕ} {x y : Fock}
    (h : HasReverseTerm d e f x) (hy : y ∈ reverseDegree (d + e + f + 1)) (μ : ℂ) :
    HasReverseTerm d e f (x - μ • y) := by
  obtain ⟨a, p, ha, hp, h0, he⟩ := h
  refine ⟨a, p, ha, hp, h0, ?_⟩
  rw [sub_right_comm]
  exact sub_mem he (Submodule.smul_of_tower_mem _ _ hy)

/-- The outer coefficient survives subtracting any multiple of the identity. -/
theorem HasReverseTerm.casimir_sub {d e f : ℕ} {x : Fock}
    (h : HasReverseTerm (d + 4) (e + 4) (f + 4) x) (μ : ℂ) :
    HasReverseTerm d e f (seventhCasimir x - μ • x) := by
  have ht : HasReverseTerm d e f (seventhCasimir x) := by
    simp only [seventhCasimir, mul_apply_eq_comp]
    exact (((h.lower true).lower false).create false).create true
  exact ht.sub_smul (reverseDegree_anti (by omega) h.mem) μ

/-- The first `dim - 4` columns are independent for every spectral parameter. -/
theorem linearIndependent_seventhCasimir_sub (s : Bool) (t a b c d e f : ℕ) (μ : ℂ) :
    LinearIndependent ℂ (fun i : Fin (chainLength d e f + 1 - 4) ↦
      seventhCasimir (chainKet s t a b c d e f i) - μ • chainKet s t a b c d e f i) := by
  refine HasReverseTerm.independent (d := fun i ↦ d - i.val - 4)
    (e := fun i ↦ e - i.val - 4) (f := fun i ↦ f - i.val - 4) (fun i ↦ ?_) ?_
  · apply HasReverseTerm.casimir_sub
    have hi := i.isLt
    unfold chainLength at hi
    rw [Nat.sub_add_cancel (by omega : 4 ≤ d - i.val),
      Nat.sub_add_cancel (by omega : 4 ≤ e - i.val),
      Nat.sub_add_cancel (by omega : 4 ≤ f - i.val)]
    exact hasReverseTerm_ket _ _ _ _ _ _ _ _
  · intro i j hij
    have hj := j.isLt
    unfold chainLength at hj
    dsimp only
    omega

/-- **Multiplicity at most four for `C_T` in every irrep sector** of a trivalent
SU(3) vertex. There is no bound on the dimension of the sector. -/
theorem finrank_sector_inf_eigenspace_le_four (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 4 := by
  by_cases hw : sector w = ⊥
  · have he : sector w ⊓ Module.End.eigenspace seventhCasimir μ = ⊥ := by rw [hw, bot_inf_eq]
    rw [he, finrank_bot]
    decide
  obtain ⟨s, t, a, b, c, d, e, f, h0, rfl⟩ := exists_chain hw
  let W := sector (label (quanta a b c d e f) s t)
  let T : W →ₗ[ℂ] Fock := (seventhCasimir - μ • LinearMap.id).comp W.subtype
  have hk : T.ker = (Module.End.eigenspace seventhCasimir μ).comap W.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Module.End.mem_eigenspace_iff]
    exact sub_eq_zero
  have hw' : Module.finrank ℂ W = chainLength d e f + 1 := finrank_sector s t d e f h0
  let x := fun i : Fin (chainLength d e f + 1 - 4) ↦
    seventhCasimir (chainKet s t a b c d e f i) - μ • chainKet s t a b c d e f i
  have hle : Submodule.span ℂ (Set.range x) ≤ T.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, chainKet_mem_sector s t a b c d e f (i := i.val) (by omega)⟩, rfl⟩
  have hl := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (linearIndependent_seventhCasimir_sub s t a b c d e f μ),
    Fintype.card_fin] at hl
  have hr := T.finrank_range_add_finrank_ker
  rw [hk, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hw'] at hr
  change Module.finrank ℂ ↥(W ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 4
  omega

end LGT.SU3Vertex

end
