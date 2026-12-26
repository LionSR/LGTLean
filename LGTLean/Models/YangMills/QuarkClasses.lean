/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VertexLegs
import LGTLean.Realization.StaggeredFermion

/-!
# The states with one quark and with one hole

At a vertex with fermions of `N` colours, let the matrices of the gauge group have determinant one.
The states with one fermion transform by the defining representation `D`
(`LGT.YangMills.MatterSites.isMatterClass_quark`). The states with one hole transform by
`LGT.YangMills.MatterSites.holeRep`, which is the complex conjugate of `D` up to the signs of the
basis of the Fock space (`LGT.YangMills.MatterSites.isMatterClass_hole`,
`LGT.YangMills.MatterSites.nonempty_equiv_conjRep_quarkRep`).
-/

open Matrix ManyBody Module LGT.CompactGroup

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}

theorem isMatterClass_quark :
    IsMatterClass (FermionFock.basis n) (FermionFock.matter D) (fun a ↦ {a}) D := by
  intro h a
  have h1 := FermionFock.staggeredMatter_charge_cdag_one D 0 h a
  rw [FermionFock.staggeredMatter_charge, pow_zero, one_smul, one_smul] at h1
  have h2 : ∀ a : n, FermionFock.basis n {a} = FermionFock.cdag a 1 := fun a ↦ by
    rw [FermionFock.cdag_apply, mul_one, FermionFock.basis_singleton]
  simp only [h2]
  exact h1

variable (n) in
/-- The sign of `ψ_a |full⟩` in the basis of the Fock space. -/
def fullSign (a : n) : ℂ := FermionFock.insertSign a (Finset.univ.erase a)

theorem fullSign_mul_self (a : n) : fullSign n a * fullSign n a = 1 :=
  FermionFock.insertSign_mul_self (Finset.notMem_erase a _)

theorem star_fullSign (a : n) : star (fullSign n a) = fullSign n a :=
  FermionFock.star_insertSign _ _

/-- The state with one hole. -/
theorem basis_erase_eq (a : n) : FermionFock.basis n (Finset.univ.erase a) =
    fullSign n a • FermionFock.c a (FermionFock.basis n Finset.univ) := by
  rw [FermionFock.c_basis_of_mem (Finset.mem_univ a), smul_smul]
  change _ = (fullSign n a * fullSign n a) • _
  rw [fullSign_mul_self, one_smul]

private theorem signs_mul_self :
    diagonal (fullSign n) * diagonal (fullSign n) = (1 : Matrix n n ℂ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fullSign_mul_self)

variable (D) in
/-- **The representation of the states with one hole.** -/
def holeRep : G →* Matrix n n ℂ where
  toFun g := diagonal (fullSign n) * conjRep D g * diagonal (fullSign n)
  map_one' := by rw [map_one, Matrix.mul_one, signs_mul_self]
  map_mul' g h := by
    calc _ = diagonal (fullSign n) * conjRep D g * 1 * conjRep D h * diagonal (fullSign n) := by
          rw [map_mul, Matrix.mul_one, Matrix.mul_assoc (diagonal _) (conjRep D g)]
      _ = _ := by rw [← signs_mul_self]; simp only [Matrix.mul_assoc]

theorem holeRep_apply (g : G) (a a' : n) :
    holeRep D g a' a = fullSign n a' * star (D g a' a) * fullSign n a := by
  change (diagonal (fullSign n) * conjRep D g * diagonal (fullSign n)) a' a = _
  rw [mul_diagonal, diagonal_mul, conjRep_apply]

/-- **The states with one hole** transform by `holeRep D`. -/
theorem isMatterClass_hole (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1) :
    IsMatterClass (FermionFock.basis n) (FermionFock.matter D) (fun a ↦ Finset.univ.erase a)
      (holeRep D) := by
  intro h a
  have h1 := FermionFock.staggeredMatter_charge_c_basis_univ_of_unitary D 0 hU h a
  rw [FermionFock.staggeredMatter_charge, pow_zero, one_smul, hdet, _root_.one_zpow, one_smul] at h1
  change FermionFock.secondQ (D h) (FermionFock.basis n (Finset.univ.erase a)) = _
  rw [basis_erase_eq, map_smul, h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [holeRep_apply, basis_erase_eq, smul_smul, smul_smul]
  congr 1
  linear_combination (-fullSign n a * star (D h a' a)) * fullSign_mul_self a'

theorem holeRep_mem_unitaryGroup (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (g : G) :
    holeRep D g ∈ unitaryGroup n ℂ := by
  have h1 : diagonal (fullSign n) ∈ unitaryGroup n ℂ := by
    refine Matrix.mem_unitaryGroup_iff.2 ?_
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    refine Eq.trans ?_ signs_mul_self
    congr 2
    exact funext star_fullSign
  exact mul_mem (mul_mem h1 (conjRep_mem_unitaryGroup hU g)) h1

/-- An intertwiner of the hole and the complex conjugate of `D`. -/
theorem holeRep_mul_diagonal (g : G) :
    holeRep D g * diagonal (fullSign n) = diagonal (fullSign n) * conjRep D g := by
  change diagonal (fullSign n) * conjRep D g * diagonal (fullSign n) * _ = _
  rw [Matrix.mul_assoc _ (diagonal _) (diagonal _), signs_mul_self, Matrix.mul_one]

theorem isIrreducible_holeRep [Nonempty n] (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (h : (mulVecRepresentation D).IsIrreducible) :
    (mulVecRepresentation (holeRep D)).IsIrreducible := by
  have := isIrreducible_conjRep hU h
  refine isIrreducible_of_forall_commute _ (holeRep_mem_unitaryGroup hU) fun X hX ↦ ?_
  set S : Matrix n n ℂ := diagonal (fullSign n) with hS
  have hSS : S * S = 1 := signs_mul_self
  obtain ⟨c, hc⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (conjRep D) (X := S * X * S)
    fun g ↦ by
      have h1 : S * holeRep D g * S = conjRep D g := by
        change S * (S * conjRep D g * S) * S = _
        calc _ = (S * S) * conjRep D g * (S * S) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hSS, Matrix.one_mul, Matrix.mul_one]
      calc _ = S * holeRep D g * (S * S) * X * S := by rw [← h1]; simp only [Matrix.mul_assoc]
        _ = S * (holeRep D g * X) * S := by rw [hSS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * X * (S * S) * holeRep D g * S := by
          rw [hX, hSS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← h1]; simp only [Matrix.mul_assoc]
  refine ⟨c, ?_⟩
  have h1 : (Matrix.scalar n c : Matrix n n ℂ) = S * (Matrix.scalar n c : Matrix n n ℂ) * S := by
    rw [scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hSS]
  calc (Matrix.scalar n c : Matrix n n ℂ) = S * (S * X * S) * S := by rw [h1, hc]
    _ = (S * S) * X * (S * S) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hSS, Matrix.one_mul, Matrix.mul_one]

/-! ### One quark at a vertex -/

/-- The states with one quark: a fermion at an empty vertex, and a hole at a full one. -/
def quarkState (full : Bool) (a : n) : Finset n := if full then Finset.univ.erase a else {a}

variable (D) in
/-- The representation of the states with one quark. -/
def quarkRep (full : Bool) : G →* Matrix n n ℂ := if full then holeRep D else D

theorem isMatterClass_quarkState (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
    (full : Bool) : IsMatterClass (FermionFock.basis n) (FermionFock.matter D) (quarkState full)
      (quarkRep D full) := by
  cases full
  · exact isMatterClass_quark
  · exact isMatterClass_hole hU hdet

theorem quarkRep_mem_unitaryGroup (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (full : Bool) (g : G) :
    quarkRep D full g ∈ unitaryGroup n ℂ := by
  cases full
  exacts [hU g, holeRep_mem_unitaryGroup hU g]

theorem isIrreducible_quarkRep [Nonempty n] (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (h : (mulVecRepresentation D).IsIrreducible) (full : Bool) :
    (mulVecRepresentation (quarkRep D full)).IsIrreducible := by
  cases full
  exacts [h, isIrreducible_holeRep hU h]

/-- **A quark and a hole have complex conjugate representations.** -/
theorem nonempty_equiv_conjRep_quarkRep [Nonempty n] (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (h : (mulVecRepresentation D).IsIrreducible) (full : Bool) :
    Nonempty ((mulVecRepresentation (conjRep (quarkRep D full))).Equiv
      (mulVecRepresentation (quarkRep D (!full)))) := by
  have hS : diagonal (fullSign n) ≠ (0 : Matrix n n ℂ) := fun h0 ↦ by
    have h1 := signs_mul_self (n := n)
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  refine nonempty_equiv_of_mul_eq (isIrreducible_conjRep (quarkRep_mem_unitaryGroup hU full)
    (isIrreducible_quarkRep hU h full)) (isIrreducible_quarkRep hU h _)
    (F := diagonal (fullSign n)) (fun g ↦ ?_) hS
  cases full
  · exact holeRep_mul_diagonal g
  · change D g * _ = _ * conjRep (holeRep D) g
    ext a a'
    rw [mul_diagonal, diagonal_mul, conjRep_apply, holeRep_apply, star_mul', star_mul', star_star,
      star_fullSign, star_fullSign]
    linear_combination (-D g a a' * fullSign n a') * fullSign_mul_self a

theorem quarkState_injective (full : Bool) : Function.Injective (quarkState (n := n) full) := by
  intro a a' h
  cases full
  · exact Finset.singleton_injective h
  · by_contra hne
    have h1 : a' ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
    change Finset.univ.erase a = Finset.univ.erase a' at h
    rw [h] at h1
    exact Finset.notMem_erase a' _ h1

end MatterSites

end YangMills

end LGT

end
