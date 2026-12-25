/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SeventhCasimir
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The seventh Casimir operator preserves the sectors

The operator `C_T` of `LGTLean/Models/SU3Vertex/SeventhCasimir.lean` maps the span of the naive kets
with given labels to itself. The operator `T_s` lowers the power of the determinant of its species
in `T_s^{k+1} F(N)`: by normal ordering, as in Capelli's identity, the product of the determinant
and of `T_s` is a combination of products of the derivations that replace one leg by another, which
preserve these functions, and the determinant can be cancelled.

As a consequence the spectrum of `C_T` is nondegenerate in the sectors of dimension two. In a
sector of dimension at least three this is the open part of the statement of arXiv:2407.19181v2,
lines 883–885.

## Main results

* `LGT.SU3Vertex.seventhCasimir_mem_sector` — **`C_T` preserves every sector.**
* `LGT.SU3Vertex.finrank_sector_inf_eigenspace_lt` — a nonzero eigenvalue is not the only one.
* `LGT.SU3Vertex.finrank_sector_inf_eigenspace_le_one` — nondegeneracy in dimension two.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### Normal ordering -/

/-- `Σ_{d,e} x_{J₁d} x_{J₂e} ∂_{1d} ∂_{2e}`. -/
def replaceTwo (s : Bool) (J₁ J₂ : Fin 3) (p : Fock) : Fock :=
  ∑ d, ∑ e, X (s, J₁, d) * (X (s, J₂, e) * pderiv (s, 1, d) (pderiv (s, 2, e) p))

/-- `Σ_{c,d,e} x_{J₀c} x_{J₁d} x_{J₂e} ∂_{0c} ∂_{1d} ∂_{2e}`. -/
def replaceThree (s : Bool) (J₀ J₁ J₂ : Fin 3) (p : Fock) : Fock :=
  ∑ c, ∑ d, ∑ e, X (s, J₀, c) * (X (s, J₁, d) * (X (s, J₂, e) *
    pderiv (s, 0, c) (pderiv (s, 1, d) (pderiv (s, 2, e) p))))

theorem replaceLeg_X_mul (s : Bool) (J I K d : Fin 3) (q : Fock) :
    replaceLeg s J I (X (s, K, d) * q) =
      (if K = I then X (s, J, d) * q else 0) + X (s, K, d) * replaceLeg s J I q := by
  have h : replaceLeg s J I (X (s, K, d)) = if K = I then X (s, J, d) else 0 := by
    rw [replaceLeg_apply]
    by_cases h : K = I
    · subst h
      simp [-pderiv_X, pderiv_X_eq, Prod.ext_iff]
    · simp [Prod.ext_iff, h]
  rw [Derivation.leibniz, h, smul_eq_mul, smul_eq_mul, add_comm]
  split_ifs
  · rw [mul_comm q]
  · rw [mul_zero]

theorem replaceTwo_eq (s : Bool) (J₁ J₂ : Fin 3) (p : Fock) :
    replaceTwo s J₁ J₂ p = replaceLeg s J₁ 1 (replaceLeg s J₂ 2 p) -
      if J₂ = 1 then replaceLeg s J₁ 2 p else 0 := by
  rw [eq_sub_iff_add_eq, replaceLeg_apply s J₂, map_sum]
  simp only [replaceLeg_X_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · split_ifs
    · rw [replaceLeg_apply]
    · simp
  · rw [replaceTwo, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [replaceLeg_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ mul_left_comm _ _ _

theorem replaceThree_eq (s : Bool) (J₀ J₁ J₂ : Fin 3) (p : Fock) :
    replaceThree s J₀ J₁ J₂ p = replaceLeg s J₀ 0 (replaceTwo s J₁ J₂ p) -
      ((if J₁ = 0 then replaceTwo s J₀ J₂ p else 0) +
        if J₂ = 0 then replaceTwo s J₁ J₀ p else 0) := by
  have h : replaceLeg s J₀ 0 (replaceTwo s J₁ J₂ p) =
      (if J₁ = 0 then replaceTwo s J₀ J₂ p else 0) +
        ((if J₂ = 0 then replaceTwo s J₁ J₀ p else 0) + replaceThree s J₀ J₁ J₂ p) := by
    rw [replaceTwo]
    simp only [map_sum, replaceLeg_X_mul, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
    · split_ifs
      · rfl
      · simp
    · split_ifs
      · rfl
      · simp
    · simp only [replaceLeg_apply, Finset.mul_sum, replaceThree]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      generalize pderiv (s, 0, c) (pderiv (s, 1, d) (pderiv (s, 2, e) p)) = Y
      ring
  rw [h]
  ring

theorem replaceTwo_mem {s : Bool} {k : ℕ} (J₁ J₂ : Fin 3) {p : Fock}
    (hp : p ∈ pairFunctions s k) : replaceTwo s J₁ J₂ p ∈ pairFunctions s k := by
  rw [replaceTwo_eq]
  refine sub_mem (replaceLeg_mem_pairFunctions _ _ (replaceLeg_mem_pairFunctions _ _ hp)) ?_
  split_ifs
  · exact replaceLeg_mem_pairFunctions _ _ hp
  · exact zero_mem _

theorem replaceThree_mem {s : Bool} {k : ℕ} (J₀ J₁ J₂ : Fin 3) {p : Fock}
    (hp : p ∈ pairFunctions s k) : replaceThree s J₀ J₁ J₂ p ∈ pairFunctions s k := by
  rw [replaceThree_eq]
  refine sub_mem (replaceLeg_mem_pairFunctions _ _ (replaceTwo_mem _ _ hp)) (add_mem ?_ ?_)
  · split_ifs
    · exact replaceTwo_mem _ _ hp
    · exact zero_mem _
  · split_ifs
    · exact replaceTwo_mem _ _ hp
    · exact zero_mem _

/-! ### The operator `T_s` lowers the power of its determinant -/

theorem triple_ne_zero (s : Bool) : triple s ≠ 0 := fun h ↦ by
  have := evalPoint_triple s
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- An antisymmetric sum over the colours of the derivatives, times the determinant, is a sum over
the permutations of the legs of the variables. -/
theorem triple_mul_tripleDeriv (s : Bool) (p : Fock) :
    triple s * tripleDeriv s p = ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) •
      replaceThree s (π 0) (π 1) (π 2) p := by
  have h : ∀ c d e : Fin 3, ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) •
      (X (s, π 0, c) * (X (s, π 1, d) * X (s, π 2, e)) : Fock) =
      if h : Function.Bijective ![c, d, e] then
        ((Equiv.Perm.sign (Equiv.ofBijective _ h) : ℤ) : ℂ) • triple s else 0 := by
    intro c d e
    let M : Matrix (Fin 3) (Fin 3) Fock := Matrix.of fun I c ↦ X (s, I, c)
    have h1 : triple s = M.det := by
      rw [triple_eq, Matrix.det_fin_three]
      rfl
    have h2 : ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) •
        (X (s, π 0, c) * (X (s, π 1, d) * X (s, π 2, e)) : Fock) =
        (M.submatrix id ![c, d, e]).det := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Fin.prod_univ_three, smul_eq_C_mul, map_intCast, mul_assoc (Matrix.submatrix _ _ _ _ _)]
      rfl
    rw [h2]
    split_ifs with hb
    · have := Matrix.det_permute' (Equiv.ofBijective _ hb) M
      rw [h1, smul_eq_C_mul, map_intCast, ← this]
      rfl
    · rw [← Finite.injective_iff_bijective, Function.Injective] at hb
      push Not at hb
      obtain ⟨i, j, hij, hne⟩ := hb
      exact Matrix.det_zero_of_column_eq hne (fun I ↦ by simp [hij])
  let Y : Fin 3 × Fin 3 × Fin 3 → Fock := fun x ↦
    pderiv (s, 0, x.1) (pderiv (s, 1, x.2.1) (pderiv (s, 2, x.2.2) p))
  have hR : ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) •
      replaceThree s (π 0) (π 1) (π 2) p = ∑ x : Fin 3 × Fin 3 × Fin 3,
        (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) •
          (X (s, π 0, x.1) * (X (s, π 1, x.2.1) * X (s, π 2, x.2.2)) : Fock)) * Y x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [replaceThree, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rw [smul_mul_assoc, mul_assoc, mul_assoc]
  rw [hR, tripleDeriv, Finset.mul_sum]
  refine Finset.sum_of_injOn (fun ρ : Equiv.Perm (Fin 3) ↦ (ρ 0, ρ 1, ρ 2)) ?_ (by simp) ?_ ?_
  · intro ρ _ ρ' _ hρ
    simp only [Prod.mk.injEq] at hρ
    ext i : 1
    fin_cases i
    exacts [hρ.1, hρ.2.1, hρ.2.2]
  · intro x _ hx
    rw [h, dite_eq_right, zero_mul]
    intro hb
    exact hx ⟨Equiv.ofBijective _ hb, by simp, rfl⟩
  · intro ρ _
    have hv : ![ρ 0, ρ 1, ρ 2] = ρ := by
      funext i
      fin_cases i <;> rfl
    have hb : Function.Bijective ![ρ 0, ρ 1, ρ 2] := hv ▸ ρ.bijective
    have he : Equiv.ofBijective _ hb = ρ := Equiv.ext fun i ↦ congrFun hv i
    simp only [h]
    rw [dite_eq_left hb, he, smul_mul_assoc, mul_smul_comm]

theorem tripleDeriv_mem_of_succ {s : Bool} {k : ℕ} {p : Fock} (hp : p ∈ pairFunctions s (k + 1)) :
    tripleDeriv s p ∈ pairFunctions s k := by
  have h : triple s * tripleDeriv s p ∈ pairFunctions s (k + 1) := by
    rw [triple_mul_tripleDeriv]
    exact sum_mem fun π _ ↦ Submodule.smul_mem _ _ (replaceThree_mem _ _ _ hp)
  obtain ⟨F, hF⟩ := mem_pairFunctions.mp h
  refine mem_pairFunctions.mpr ⟨F, mul_left_cancel₀ (triple_ne_zero s) ?_⟩
  rw [← hF, pow_succ']
  ring

/-! ### Invariance -/

theorem triple_mul_mem_succ {s : Bool} {k : ℕ} {p : Fock} (hp : p ∈ pairFunctions s k) :
    triple s * p ∈ pairFunctions s (k + 1) := by
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hp
  exact mem_pairFunctions.mpr ⟨F, by rw [pow_succ', mul_assoc]⟩

theorem label_of_label_eq {n n' : Fin 3 → Fin 3 → ℕ} {s s' : Bool} {t t' : ℕ}
    (hl : label n s t = label n' s' t') : t = t' ∧ (s = s' ∨ t = 0) := by
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  have l1 := congrFun hl (false, 0)
  have l2 := congrFun hl (false, 1)
  have l3 := congrFun hl (false, 2)
  have l4 := congrFun hl (true, 0)
  have l5 := congrFun hl (true, 1)
  have l6 := congrFun hl (true, 2)
  cases s <;> cases s' <;> simp [label, he] at l1 l2 l3 l4 l5 l6 ⊢ <;> omega

/-- A nonzero sector consists of the harmonic functions `T_s^t F(N)` of its weight. -/
theorem sector_label_eq (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    sector (label n s t) = harmonicFunctions s t (label n s t) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (harmonicFunctions_le_sector _ _ _)
  rintro _ ⟨n', s', t', hl, rfl⟩
  obtain ⟨rfl, hs⟩ := label_of_label_eq hl
  have hk : ket n' s' t' = ket n' s t' := by
    rcases hs with rfl | rfl
    · rfl
    · simp [ket]
  have hl' : label n' s t' = label n s t' := by
    rw [← hl]
    rcases hs with rfl | rfl
    · rfl
    · funext ⟨r, I⟩
      cases r <;> simp [label]
  rw [hk, ← hl']
  exact ket_mem_harmonicFunctions n' s t'

theorem tripleDeriv_not_triple_mul (s : Bool) (p : Fock) :
    tripleDeriv (!s) (triple s * p) = triple s * tripleDeriv (!s) p := by
  have h : ∀ J c q, pderiv (!s, J, c) (triple s * q) = triple s * pderiv (!s, J, c) q :=
    fun J c q ↦ by rw [Derivation.leibniz, pderiv_not_triple, smul_zero, add_zero, smul_eq_mul]
  simp only [tripleDeriv, h, Finset.mul_sum, mul_smul_comm]

theorem triple_mul_triple_mul (s : Bool) (q : Fock) :
    triple true * (triple false * q) = triple (!s) * (triple s * q) := by
  cases s
  · rw [Bool.not_false]
  · rw [Bool.not_true, mul_left_comm]

theorem tripleDeriv_comm (s : Bool) {u : Fock} (hu : u ∈ harmonic) :
    tripleDeriv s (tripleDeriv (!s) u) = tripleDeriv (!s) (tripleDeriv s u) := by
  have h := tripleAnnihilate_comm s hu
  rwa [tripleAnnihilate_eq _ (tripleAnnihilate_mem_harmonic _ hu),
    tripleAnnihilate_eq _ (tripleAnnihilate_mem_harmonic _ hu), tripleAnnihilate_eq _ hu,
    tripleAnnihilate_eq _ hu] at h

theorem tripleAnnihilate_false_true (s : Bool) {u : Fock} (hu : u ∈ harmonic) :
    tripleAnnihilate false (tripleAnnihilate true u) = tripleDeriv s (tripleDeriv (!s) u) := by
  rw [tripleAnnihilate_eq _ (tripleAnnihilate_mem_harmonic _ hu), tripleAnnihilate_eq _ hu]
  cases s
  · rw [Bool.not_false]
  · have h := tripleDeriv_comm false hu
    rwa [Bool.not_false] at h

theorem seventhCasimir_mem_harmonicFunctions {s : Bool} {t : ℕ} {w : Bool × Fin 3 → ℕ} {u : Fock}
    (hu : u ∈ harmonicFunctions s t w) : seventhCasimir u ∈ harmonicFunctions s t w := by
  have hh := hu.2.2
  have hT := tripleAnnihilate_mem_harmonic false (tripleAnnihilate_mem_harmonic true hh)
  have hC : seventhCasimir u = tripleCreate true (tripleCreate false
      (tripleAnnihilate false (tripleAnnihilate true u))) := by
    simp only [seventhCasimir, mul_apply_eq_comp]
  have hq := tripleAnnihilate_false_true s hh
  rw [hC]
  generalize tripleAnnihilate false (tripleAnnihilate true u) = q at hT hq ⊢
  refine mem_harmonicFunctions_of_sub_mem
    (tripleCreate_mem_harmonic _ (tripleCreate_mem_harmonic _ hT)) ?_ ?_
    (tripleCreate_sub_mem_of_sub_mem _ (tripleCreate_sub_mem _ _))
  · rw [triple_mul_triple_mul s, hq]
    exact triple_mul_mem_pairFunctions (triple_mul_mem_succ
      (tripleDeriv_mem_of_succ (tripleDeriv_mem_pairFunctions hu.2.1)))
  · rw [triple_mul_triple_mul s, hq, tripleDeriv_comm s hh, ← tripleDeriv_not_triple_mul]
    exact isWeightedHomogeneous_triple_mul_tripleDeriv _
      (isWeightedHomogeneous_triple_mul_tripleDeriv _ hu.1)

/-- **The seventh Casimir operator preserves every sector.** -/
theorem seventhCasimir_mem_sector {w : Bool × Fin 3 → ℕ} {v : Fock} (hv : v ∈ sector w) :
    seventhCasimir v ∈ sector w := by
  by_cases hw : sector w = ⊥
  · rw [hw, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  · obtain ⟨n, s, t, rfl⟩ := exists_label_of_sector_ne_bot hw
    rw [sector_label_eq] at hv ⊢
    exact seventhCasimir_mem_harmonicFunctions hv

/-! ### Sectors of dimension two -/

instance finiteDimensional_sector (w : Bool × Fin 3 → ℕ) : FiniteDimensional ℂ (sector w) := by
  by_cases hw : sector w = ⊥
  · rw [hw]
    infer_instance
  · obtain ⟨n, s, t, rfl⟩ := exists_label_of_sector_ne_bot hw
    rw [sector_label_eq]
    infer_instance

/-- The eigenvectors of a nonzero eigenvalue do not span the sector. -/
theorem finrank_sector_inf_eigenspace_lt {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) {μ : ℂ}
    (hμ : μ ≠ 0) : Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) <
      Module.finrank ℂ (sector w) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h ↦ ?_)
  obtain ⟨v, hv, h0, hC⟩ := exists_seventhCasimir_eq_zero hw
  have h1 : v ∈ sector w ⊓ Module.End.eigenspace seventhCasimir μ := h.symm ▸ hv
  have h2 := Module.End.mem_eigenspace_iff.mp h1.2
  rw [hC] at h2
  exact h0 ((smul_eq_zero.mp h2.symm).resolve_left hμ)

/-- **In a sector of dimension at most two the spectrum of the seventh Casimir operator is
nondegenerate.** -/
theorem finrank_sector_inf_eigenspace_le_one {w : Bool × Fin 3 → ℕ}
    (h2 : Module.finrank ℂ (sector w) ≤ 2) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  by_cases hw : sector w = ⊥
  · have h : sector w ⊓ Module.End.eigenspace seventhCasimir μ = ⊥ := by rw [hw, bot_inf_eq]
    rw [h, finrank_bot]
    exact zero_le_one
  by_cases hμ : μ = 0
  · subst hμ
    rw [Module.End.eigenspace_zero]
    exact (finrank_sector_inf_ker hw).le
  · have := finrank_sector_inf_eigenspace_lt hw hμ
    omega

end SU3Vertex

end LGT
