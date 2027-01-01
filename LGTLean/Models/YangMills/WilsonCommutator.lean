/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.WilsonInsertion

/-!
# The Hamiltonian on a locally modified state

For a Wilson polynomial supported on `S` the magnetic term and every electric
term outside `S` commute through the insertion. If the incoming links in `S`
are constant, the commutator is exactly the electric energy on `S` acting on
the outgoing state. This is the operator identity used for the screening
question of arXiv:1701.06941, §4.2, lines 1757–1768.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {d : E → ℕ} {S : Finset E}
  {A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  {φ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}

omit [Fintype V] [Fintype E] in
theorem commute_magnetic_of_wilsonDegree (hA : (system Λ (noMatter V D)).WilsonDegree d A)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    Commute (magnetic Λ (noMatter V D) β plaq) A := by
  have hc : ∀ {x : V} (p : Λ.Path x x), Commute ((system Λ (noMatter V D)).wilsonLoop p) A :=
    fun p ↦ Commute.sum_left _ _ _ fun i _ ↦
      hA.commute_of_forall_line fun q j k ↦
        commute_wilsonLine_wilsonLine Λ (noMatter V D) p q i i j k
  exact Commute.sum_left _ _ _ fun p _ ↦
    ((hc (plaq p).2).smul_left _).add_left ((hc (plaq p).2.reverse).smul_left _)

omit [Fintype V] [DecidableEq ι] in
private theorem electric_apply_of_wilsonDegree (T : ι → lieAlgebra D) (a : E → ℝ)
    (hA : (system Λ (noMatter V D)).WilsonDegree d A)
    (hd : ∀ e ∉ S, d e = 0) (hφ : φ ∈ constantOnLinks D Λ S) :
    (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) (A φ) =
      A ((system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) φ) +
      (system Λ (noMatter V D)).electric
        (fun e ↦ (((if e ∈ S then a e else 0) : ℝ) : ℂ) • casimir T) (A φ) := by
  simp only [GaugeSystem.electric, LinearMap.sum_apply, map_sum, map_smul,
    LinearMap.smul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases he : e ∈ S
    · rw [ite_eq_left he, linkEmb_casimir_eq_zero_of_mem_constantOnLinks T hφ he, map_zero,
        smul_zero, zero_add]
    · rw [ite_eq_right he, Complex.ofReal_zero, zero_smul, add_zero, ← mul_apply_eq_comp,
        (hA.commute_linkEmb (hd e he) _).eq, mul_apply_eq_comp]

omit [Fintype V] [DecidableEq ι] in
/-- The extra term after a Wilson insertion is the electric energy on the modified
links, provided the initial state there was constant. -/
theorem couplingHamiltonian_apply_of_wilsonDegree (T : ι → lieAlgebra D) (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    (hA : (system Λ (noMatter V D)).WilsonDegree d A)
    (hd : ∀ e ∉ S, d e = 0) (hφ : φ ∈ constantOnLinks D Λ S) :
    couplingHamiltonian Λ (noMatter V D) T a β plaq (A φ) =
      A (couplingHamiltonian Λ (noMatter V D) T a β plaq φ) +
        (system Λ (noMatter V D)).electric
          (fun e ↦ (((if e ∈ S then a e else 0) : ℝ) : ℂ) • casimir T) (A φ) := by
  rw [couplingHamiltonian, LinearMap.add_apply, LinearMap.add_apply, map_add,
    electric_apply_of_wilsonDegree T a hA hd hφ, add_right_comm]
  exact congrArg (· + _) (congrArg (_ + ·)
    (DFunLike.congr_fun (commute_magnetic_of_wilsonDegree hA β plaq).eq φ))

end LGT.YangMills
