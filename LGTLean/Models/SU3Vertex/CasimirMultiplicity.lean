/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirDegree
import LGTLean.Models.SU3Vertex.CubicSpectrum

/-!
# Every eigenvalue of the seventh Casimir operator has multiplicity at most four

The naive ket `ket k s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ k_IJ * T_s ^ t`. It has `k_IJ` directed links `I → J` and `t` unpaired
determinants of species `s`. The sector `sector w` is the span of the kets with `w (false, I)`
bosons `a` and `w (true, I)` bosons `b` on each leg `I`. The seventh Casimir operator of a trivalent
`SU(3)` vertex is `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`).

Kadam, Naskar, Raychowdhury and Stryker, arXiv:2407.19181v2, Eq. (67) and the conjecture immediately
before Eq. (76), ask whether the multiplicity is always one. This file proves the bound of four in
every sector, with no restriction on the six labels, by a short argument. Multiplicity one is proved
in `SeventhSpectrum.lean` by other means.

The kets of a sector of dimension `n` form a chain (`chainKet`), in which the numbers of the links
`N_10`, `N_21`, `N_02` decrease by one in each step. For each of the first `n - 4` kets, `C_T`
lowers these three numbers by four in the lowest term, with a nonzero coefficient, where the order
is given by the filtration `reverseDegree` by the total number of these links (`HasReverseTerm`). So
for every `μ` the images of the first `n - 4` kets under `C_T - μ` have lowest terms of distinct
orders, and are linearly independent. Hence `C_T - μ` has rank at least `n - 4` on the sector.

## Main results

* `LGT.SU3Vertex.linearIndependent_seventhCasimir_sub`: the images of the first `n - 4` kets are
  independent.
* `LGT.SU3Vertex.finrank_sector_inf_eigenspace_le_four`: every eigenspace in a sector has dimension
  at most four.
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

/-- If a combination of polynomials with lowest terms of distinct total exponents lies in
`reverseDegree k`, then each polynomial with a nonzero coefficient has total exponent at least `k`.
-/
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

/-- If a combination of polynomials with lowest terms of distinct total exponents has the same
lowest exponents as its `i`-th member, then the coefficient of this member is not zero. -/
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

/-- Polynomials whose lowest terms have strictly decreasing total exponents are linearly
independent. -/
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

/-- Subtracting an element of higher order does not change the lowest term. -/
theorem HasReverseTerm.sub_smul {d e f : ℕ} {x y : Fock}
    (h : HasReverseTerm d e f x) (hy : y ∈ reverseDegree (d + e + f + 1)) (μ : ℂ) :
    HasReverseTerm d e f (x - μ • y) := by
  obtain ⟨a, p, ha, hp, h0, he⟩ := h
  refine ⟨a, p, ha, hp, h0, ?_⟩
  rw [sub_right_comm]
  exact sub_mem he (Submodule.smul_of_tower_mem _ _ hy)

/-- For every `μ`, the operator `C_T - μ` lowers the three exponents of the lowest term by four, if
they are at least four. -/
theorem HasReverseTerm.casimir_sub {d e f : ℕ} {x : Fock}
    (h : HasReverseTerm (d + 4) (e + 4) (f + 4) x) (μ : ℂ) :
    HasReverseTerm d e f (seventhCasimir x - μ • x) := by
  have ht : HasReverseTerm d e f (seventhCasimir x) := by
    simp only [seventhCasimir, mul_apply_eq_comp]
    exact (((h.lower true).lower false).create false).create true
  exact ht.sub_smul (reverseDegree_anti (by omega) h.mem) μ

/-- The images under `C_T - μ` of all kets of a chain except the last four are linearly independent,
for every `μ`. -/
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

/-- **Every eigenspace of the seventh Casimir operator in a sector has dimension at most four**,
without a restriction on the labels of the sector. -/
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
