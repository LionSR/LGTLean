/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldHamiltonian
import LGTLean.Net.Syndrome.Energy

/-!
# Commuting checks for the full quantum double Hamiltonian

The link basis is unchanged and both averages and plaquette terms
are the ones used in `twoFieldHamiltonian`. Distinct vertex gauges
commute even for a nonabelian group.
-/

open Matrix Finset LGT.GroupElement ManyBody.Syndrome

noncomputable section

namespace LGT.QuantumDouble

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {D : Finset V}
  {z : EuclideanSpace ℂ (E → G)}

local notation "ℋ" => EuclideanSpace ℂ (E → G)

/-- The checks at vertices and faces of a lattice. -/
def check (G : Type*) [Group G] [Fintype G] [DecidableEq G] (plaq : P → Σ v : V, Λ.Path v v) :
    V ⊕ P → Module.End ℂ (EuclideanSpace ℂ (E → G))
  | .inl i => vertexAverage Λ i
  | .inr i => flatPart Λ (plaq i).2

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq G] in
theorem stars (v w : V) : Commute (vertexAverage (G := G) Λ v) (vertexAverage Λ w) := by
  by_cases h : w = v
  · subst w
    exact Commute.refl _
  apply LinearMap.ext
  intro z
  ext x
  change vertexAverage Λ v (vertexAverage Λ w z) x =
    vertexAverage Λ w (vertexAverage Λ v z) x
  simp only [vertexAverage_apply, ← mul_sum, gaugeAct_gaugeAct]
  rw [sum_comm]
  simp only [(Pi.mulSingle_commute (f := fun _ : V ↦ G) h _ _).eq]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem face_star (p : Λ.Path w w) (v : V) :
    Commute (flatPart (G := G) Λ p) (vertexAverage Λ v) := by
  apply LinearMap.ext
  intro z
  ext x
  change flatPart Λ p (vertexAverage Λ v z) x = vertexAverage Λ v (flatPart Λ p z) x
  have he (k : V → G) : p.holonomy (gaugeAct (Λ := Λ) k x) = 1 ↔ p.holonomy x = 1 := by
    rw [holonomy_gaugeAct, mul_inv_eq_one, mul_eq_left]
  simp only [flatPart_apply, vertexAverage_apply, he]
  split <;> simp_all

omit [Fintype V] [Fintype E] [Fintype G] [DecidableEq V] [DecidableEq E] in
theorem flat_commute (p : Λ.Path w w) (q : Λ.Path v v) :
    Commute (flatPart (G := G) Λ p) (flatPart Λ q) := by
  apply LinearMap.ext
  intro z
  ext x
  change flatPart Λ p (flatPart Λ q z) x = flatPart Λ q (flatPart Λ p z) x
  simp only [flatPart_apply]
  split_ifs <;> rfl

omit [Fintype V] in
theorem checks [Finite V] (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (plaq : P → Σ v : V, Λ.Path v v) : Checks (check G plaq) := by
  let := Fintype.ofFinite V
  constructor
  · rintro (v | p)
    · rw [check]
      exact ⟨LinearMap.ext (vertexAverage_vertexAverage (G := G) Λ v), isSymmetric_vertexAverage Λ v⟩
    rw [check]
    exact ⟨LinearMap.ext (flatPart_flatPart Λ _), isSymmetric_flatPart _ _⟩
  rintro (v | p) (w | q)
  all_goals rw [check, check]
  · exact stars v w
  · exact (face_star _ _).symm
  · exact face_star _ _
  exact flat_commute _ _

/-- Exact unit penalties on the unconstrained link Hilbert space. -/
theorem hamiltonian_eq_count [Fintype P] :
    twoFieldHamiltonian (G := G) Λ plaq 0 1 1 0 = count (check G plaq) := by
  rw [twoFieldHamiltonian, waveHamiltonian, count, Fintype.sum_sum_type]
  simp only [check, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul,
    add_zero]
  rw [add_comm]
  rfl

end LGT.QuantumDouble

end
