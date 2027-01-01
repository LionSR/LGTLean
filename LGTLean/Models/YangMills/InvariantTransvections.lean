/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Fermions
import LGTLean.Models.YangMills.GaugeReduction
import LGTLean.Realization.FermionFockModes
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# States of fermions with two colours without charge are gauge invariant

For fermions in the defining representation of a group of matrices of determinant one, two rows and
two columns, a state that is annihilated by the total charges `Σ_v ψ†_{v0} ψ_{v1}` and
`Σ_v ψ†_{v1} ψ_{v0}` is invariant under the constant gauge transformations
(`LGT.YangMills.mem_matterInvariants_of_charge`). The converse for all charges of the Lie algebra is
`LGT.YangMills.sum_charge_apply_eq_zero`.

Every matrix of determinant one is a product of transvections `1 + z e_{ij}`, and a transvection
acts on the fermions as the exponential of `z Σ_v ψ†_{vi} ψ_{vj}`. No property of the topology of
the group is used.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

/-- **A product of commuting operators `1 + N_v` with `N_v² = 0`** fixes every vector that the sum
of the `N_v` annihilates. -/
theorem noncommProd_one_add_apply {S M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Finset S) (N : S → Module.End ℂ M) (hN : ∀ v, N v * N v = 0)
    (hc : ∀ v w, Commute (N v) (N w)) {χ : M} (hχ : (∑ v ∈ s, N v) χ = 0)
    (hs : (s : Set S).Pairwise (Function.onFun Commute fun v ↦ 1 + N v)) :
    s.noncommProd (fun v ↦ 1 + N v) hs χ = χ := by
  classical
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ ℂ)
  let _ : Module ℚ (Module.End ℂ M) := Module.compHom _ (algebraMap ℚ ℂ)
  have hnil : ∀ v, IsNilpotent (N v) := fun v ↦ ⟨2, by rw [pow_two, hN]⟩
  have hsum : ∀ s : Finset S, IsNilpotent (∑ v ∈ s, N v) := fun s ↦
    Commute.isNilpotent_sum (fun v _ ↦ hnil v) fun v w _ _ ↦ hc v w
  have h1 : ∀ v, IsNilpotent.exp (N v) = 1 + N v := fun v ↦ by
    rw [IsNilpotent.exp_eq_sum (k := 2) (by rw [pow_two, hN])]
    simp [Finset.sum_range_succ]
  have h2 : s.noncommProd (fun v ↦ 1 + N v) hs = IsNilpotent.exp (∑ v ∈ s, N v) := by
    clear hχ
    induction s using Finset.induction_on with
    | empty => rw [Finset.noncommProd_empty, Finset.sum_empty, IsNilpotent.exp_zero]
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, Finset.sum_insert ha,
        IsNilpotent.exp_add_of_commute (Commute.sum_right _ _ _ fun w _ ↦ hc a w) (hnil a) (hsum s),
        h1]
  rw [h2]
  obtain ⟨k, hk⟩ := hsum s
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le k.le_succ hk), LinearMap.sum_apply,
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ ↦ ?_]
  · simp
  · rw [LinearMap.smul_apply, pow_succ, mul_apply_eq_comp, hχ, map_zero, smul_zero]

variable {V : Type*}

/-- The matrices `M` for which the product of the operators `Λ(M)` of all vertices fixes a state. -/
private theorem map_secondQ_mul {M M' : Matrix (Fin 2) (Fin 2) ℂ}
    {χ : ⨂[ℂ] _ : V, FermionFock.Fock (Fin 2)}
    (h : PiTensorProduct.map (fun _ ↦ FermionFock.secondQ M) χ = χ)
    (h' : PiTensorProduct.map (fun _ ↦ FermionFock.secondQ M') χ = χ) :
    PiTensorProduct.map (fun _ ↦ FermionFock.secondQ (M * M')) χ = χ := by
  have h1 : (PiTensorProduct.map fun _ : V ↦ FermionFock.secondQ (M * M')) =
      PiTensorProduct.map (fun _ ↦ FermionFock.secondQ M) *
        PiTensorProduct.map fun _ ↦ FermionFock.secondQ M' := by
    rw [← PiTensorProduct.map_mul]
    simp only [FermionFock.secondQ_mul]
  rw [h1, mul_apply_eq_comp, h', h]

variable [Fintype V] [DecidableEq V]

/-- A transvection fixes the states that the corresponding charge annihilates. -/
theorem map_secondQ_transvection {i j : Fin 2} (hij : j ≠ i) (z : ℂ)
    {χ : ⨂[ℂ] _ : V, FermionFock.Fock (Fin 2)}
    (hχ : (∑ v : V, siteEnd v (FermionFock.cdag i * FermionFock.c j)) χ = 0) :
    PiTensorProduct.map (fun _ ↦ FermionFock.secondQ (1 + Matrix.single i j z)) χ = χ := by
  have h1 := noncommProd_one_add_apply Finset.univ
    (fun v : V ↦ siteEnd (M := fun _ : V ↦ FermionFock.Fock (Fin 2)) v
      (z • (FermionFock.cdag i * FermionFock.c j)))
    (fun v ↦ by rw [← map_mul, smul_mul_smul_comm, FermionFock.hop_mul_self hij, smul_zero,
      map_zero])
    (fun v w ↦ by
      rcases eq_or_ne v w with rfl | hvw
      · exact Commute.refl _
      · exact commute_siteEnd hvw _ _)
    (χ := χ) (by simp only [map_smul, ← Finset.smul_sum, LinearMap.smul_apply, hχ, smul_zero])
  have h3 : ∀ v : V, siteEnd (M := fun _ : V ↦ FermionFock.Fock (Fin 2)) v
      (FermionFock.secondQ (1 + Matrix.single i j z)) =
        1 + siteEnd v (z • (FermionFock.cdag i * FermionFock.c j)) := fun v ↦ by
    rw [FermionFock.secondQ_one_add_single, map_add, map_one]
  have h2 := noncommProd_siteEnd (V := V) (MM := fun _ ↦ FermionFock.Fock (Fin 2))
    (fun _ ↦ FermionFock.secondQ (1 + Matrix.single i j z)) Finset.univ
  simp only [Finset.mem_univ, ite_true] at h2
  rw [← h2]
  simp only [h3]
  exact h1 _

/-- **A matrix of determinant one with two rows is a product of transvections.** -/
theorem det_one_induction {P : Matrix (Fin 2) (Fin 2) ℂ → Prop}
    (h1 : ∀ z, P (1 + Matrix.single 0 1 z)) (h2 : ∀ z, P (1 + Matrix.single 1 0 z))
    (hmul : ∀ M M', P M → P M' → P (M * M')) (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det = 1) :
    P M := by
  have h3 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → M 1 0 ≠ 0 → P M := fun M hM hc ↦ by
    have h4 : M = (1 + Matrix.single 0 1 ((M 0 0 - 1) / M 1 0)) * (1 + Matrix.single 1 0 (M 1 0)) *
        (1 + Matrix.single 0 1 ((M 1 1 - 1) / M 1 0)) := by
      rw [Matrix.det_fin_two] at hM
      have h5 : M 0 1 = (M 1 1 - 1) / M 1 0 * M 0 0 + (M 0 0 - 1) / M 1 0 := by
        field_simp
        linear_combination -hM
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply, h5] <;>
        field_simp <;> ring
    rw [h4]
    exact hmul _ _ (hmul _ _ (h1 _) (h2 _)) (h1 _)
  by_cases hc : M 1 0 = 0
  · have h5 : M = (1 + Matrix.single 1 0 (-1)) *
        ((1 + Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) * M) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]
    rw [h5]
    refine hmul _ _ (h2 _) (h3 _ ?_ ?_)
    · rw [Matrix.det_mul, hM, mul_one, Matrix.det_fin_two]
      simp
    · rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hM
      have h7 : M 0 0 ≠ 0 := left_ne_zero_of_mul (hM ▸ one_ne_zero)
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply, hc] using h7
  · exact h3 M hM hc

/-- **States without charge are gauge invariant**, for fermions with two colours in a representation
by matrices of determinant one. -/
theorem mem_matterInvariants_of_charge [LinearOrder V] {G : Type*} [Group G]
    {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
    {χ : ⨂[ℂ] _ : V, FermionFock.Fock (Fin 2)}
    (h01 : (∑ v : V, siteEnd v (FermionFock.cdag (0 : Fin 2) * FermionFock.c 1)) χ = 0)
    (h10 : (∑ v : V, siteEnd v (FermionFock.cdag (1 : Fin 2) * FermionFock.c 0)) χ = 0) :
    χ ∈ matterInvariants (fermions V D) := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 →
      PiTensorProduct.map (fun _ : V ↦ FermionFock.secondQ M) χ = χ :=
    det_one_induction (fun z ↦ map_secondQ_transvection (by decide) z h01)
      (fun z ↦ map_secondQ_transvection (by decide) z h10) fun _ _ ↦ map_secondQ_mul
  refine (mem_sector_one_iff _ _).2 fun g ↦ ?_
  rw [MonoidHom.comp_apply, coe_gauge_matterSystem]
  exact key (D g) (hD g)

end YangMills

end LGT

end
