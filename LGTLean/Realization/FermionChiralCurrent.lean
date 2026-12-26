/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChiralCurrent
import LGTLean.Net.CyclicLieAlgebra
import LGTLean.Realization.FermionCharge

/-!
# The Lie algebra of a hopping term and a staggered term of free fermions

Let the sites `n` be divided into the set `O` of odd sites and its complement, let `h` be a
hopping matrix between the two, and let `P` be the sign `-1` on `O` and `1` elsewhere. The
one-body operators of `h` and `P` on the Fock space generate, on the subspace of the state `|O⟩`
in which the odd sites are occupied, a faithful image of the sum of copies of `su(2)` of
`LGTLean.Net.ChiralCurrent`, one for each eigenvalue of `h²`.

Faithfulness is read off the state `|O⟩` itself: the one-body operator of `M` moves a particle
from the odd site `o` to the even site `e` with amplitude `±M_{eo}`, and the resulting states are
different.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `LGT.FermionFock.apply_eq_zero_of_oneBody_basis` — the entries of `M` between `O` and its
  complement are determined by the one-body operator on `|O⟩`.
* `LGT.FermionFock.eq_zero_of_oneBody_lieHom` — faithfulness.
-/

open Matrix ManyBody ManyBody.ChiralCurrent

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LGT.FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The coefficient of `|(O ∖ o) ∪ e⟩` in `ψ†Mψ |O⟩` is `±M_{eo}`. -/
theorem apply_eq_zero_of_oneBody_basis {M : Matrix n n ℂ} {O : Finset n}
    (hM : oneBody M (basis n O) = 0) {e o : n} (he : e ∉ O) (ho : o ∈ O) : M e o = 0 := by
  have hne : e ≠ o := fun h ↦ he (h ▸ ho)
  have he' : e ∉ O.erase o := fun h ↦ he (Finset.mem_of_mem_erase h)
  set T := insert e (O.erase o) with hT
  have hoT : o ∉ T := by simp [hT, hne.symm]
  have h1 := congrArg (fun v ↦ (basis n).repr v T) hM
  simp only [oneBody_apply, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply,
    LinearMap.smul_apply, map_smul, Finsupp.smul_apply, map_zero, Finsupp.zero_apply] at h1
  have h2 : ∀ a b, (basis n).repr ((cdag a * c b) (basis n O)) T =
      if a = e ∧ b = o then insertSign e (O.erase o) * insertSign o (O.erase o) else 0 := by
    intro a b
    rw [mul_apply_eq_comp]
    by_cases hb : b ∈ O
    · rw [c_basis_of_mem hb, map_smul]
      by_cases ha : a ∈ O.erase b
      · rw [cdag_basis_of_mem ha, smul_zero, map_zero, Finsupp.zero_apply, ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact he' ha
      · rw [cdag_basis_of_notMem ha, map_smul, map_smul, Module.Basis.repr_self,
          Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply]
        by_cases hab : a = e ∧ b = o
        · obtain ⟨rfl, rfl⟩ := hab
          simp [hT, mul_comm]
        · rw [ite_eq_right hab, ite_eq_right, smul_zero, smul_zero]
          intro h
          apply hab
          have hbo : b = o := by
            by_contra hbo
            exact hoT (h ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hbo, ho⟩))
          subst hbo
          refine ⟨?_, rfl⟩
          have h3 : e ∈ insert a (O.erase b) := h ▸ Finset.mem_insert_self _ _
          exact ((Finset.mem_insert.1 h3).resolve_right he').symm
    · rw [c_basis_of_notMem hb, map_zero, map_zero, Finsupp.zero_apply, ite_eq_right]
      rintro ⟨-, rfl⟩
      exact hb ho
  simp only [h2, ite_and, smul_eq_mul] at h1
  rw [Finset.sum_eq_single e (fun a _ ha ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single o (fun b _ hb ↦ by simp [hb]) (by simp)] at h1
  simp only [ite_true] at h1
  have h3 : insertSign e (O.erase o) ≠ 0 := fun h ↦ by
    simpa [h] using insertSign_mul_self he'
  have h4 : insertSign o (O.erase o) ≠ 0 := fun h ↦ by
    simpa [h] using insertSign_mul_self (Finset.notMem_erase o O)
  exact (mul_eq_zero.1 h1).resolve_right (mul_ne_zero h3 h4)

/-- `M ↦ ψ†Mψ` as a homomorphism of real Lie algebras. -/
def oneBodyLie : Matrix n n ℂ →ₗ⁅ℝ⁆ Module.End ℂ (Fock n) where
  toFun M := oneBody M
  map_add' := map_add _
  map_smul' r M := map_smul oneBody (r : ℂ) M
  map_lie' {M N} := by
    rw [Ring.lie_def, Ring.lie_def]
    exact (oneBody_mul_oneBody_sub M N).symm

/-- The sign `-1` on the sites of `O` and `1` elsewhere. -/
def staggering (O : Finset n) : Matrix n n ℂ :=
  diagonal fun a ↦ if a ∈ O then -1 else 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Matrix n n ℂ} {lam : ι → ℝ} {O : Finset n}

omit [Fintype n] in
theorem half_staggering (a : Fin 2) :
    half (staggering O) a = diagonal fun x ↦ if (x ∈ O ↔ a = 1) then 1 else 0 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    fin_cases a <;> by_cases hx : x ∈ O <;> simp [half, staggering, hx] <;> norm_num
  · fin_cases a <;> simp [half, staggering, hxy]

/-- The representation of the sum of copies of `su(2)` on the Fock space. -/
def currentRep (D : Data (staggering O) h lam) : (ι → su2) →ₗ⁅ℝ⁆ Module.End ℂ (Fock n) :=
  oneBodyLie.comp D.lieHom

theorem currentRep_apply (D : Data (staggering O) h lam) (x : ι → su2) :
    currentRep D x = oneBody (D.lieHom x) :=
  rfl

theorem coord_eq_zero (D : Data (staggering O) h lam)
    (hne : ∀ j, proj h lam j * half (staggering O) 1 ≠ 0) {a b c : ι → ℝ}
    (hx : currentRep D (su2.ofFun a b c) (basis n O) = 0) : b = 0 ∧ c = 0 := by
  refine D.eq_zero_of_half_mul_lieHom (a := a) hne ?_
  ext x y
  rw [half_staggering, half_staggering, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx' : x ∈ O
  · simp [hx']
  · by_cases hy : y ∈ O
    · rw [currentRep_apply] at hx
      simp [apply_eq_zero_of_oneBody_basis hx hx' hy]
    · simp [hy]

/-- **Faithfulness.** An element of the sum of copies of `su(2)` that annihilates the subspace of
the state `|O⟩` is zero, provided that no projection `e_j` vanishes on the odd sites. -/
theorem eq_zero_of_oneBody_lieHom (D : Data (staggering O) h lam)
    (hne : ∀ j, proj h lam j * half (staggering O) 1 ≠ 0) {W : Submodule ℂ (Fock n)}
    (hO : basis n O ∈ W) (hW : ∀ v ∈ W, oneBody h v ∈ W) (x : ι → su2)
    (hx : ∀ v ∈ W, currentRep D x v = 0) : x = 0 := by
  obtain ⟨a, b, c, rfl⟩ := su2.exists_ofFun x
  obtain ⟨rfl, rfl⟩ := coord_eq_zero D hne (hx _ hO)
  have h1 : currentRep D ⁅su2.ofFun a 0 0, su2.ofFun 0 lam 0⁆ (basis n O) = 0 := by
    rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hx _ hO, map_zero, sub_zero, currentRep_apply D (su2.ofFun 0 lam 0),
      D.lieHom_odd, map_smul]
    exact hx _ (W.smul_mem _ (hW _ hO))
  rw [su2.lie_ofFun] at h1
  have h2 := (coord_eq_zero D hne h1).2
  have h3 : a = 0 := funext fun j ↦ by
    have h4 := congrFun h2 j
    simpa [(D.pos j).ne'] using h4
  subst h3
  refine funext fun j ↦ Subtype.ext ?_
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [su2.ofFun, su2.ofCoord, su2.coordMatrix]

end LGT.FermionFock
