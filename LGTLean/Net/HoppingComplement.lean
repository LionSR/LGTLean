/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingBranch

/-!
# Hopping on a bipartite graph commutes with a particle–hole transformation

Let `G` be a graph on a finite set `V` with a proper two-colouring `f`. On the configurations
`S ⊆ V` of particles consider the linear map `C` with `C e_S = (-1)^{#{x ∈ S : f x}} e_{Sᶜ}`, which
exchanges particles and holes. The hopping matrices `T_{ij} = σ⁺_i σ⁻_j - σ⁻_i σ⁺_j` on the edges of
`G` commute with `C`, hence so does every element `A` of the real Lie algebra `algebra G` that they
generate. If `V` has at least three elements, then also `∑_S (-1)^{#{x ∈ S : f x}} A_{S, Sᶜ} = 0`,
which is the trace of `A` against `C`. The square of `C` is the sign `(-1)^{#{x : f x}}`. If it is
`-1`, then `C` acts as an imaginary unit, and the condition on the trace excludes a central element.

`LGTLean/Net/HoppingClassification.lean` shows that for connected graphs with a vertex of degree at
least three these conditions, together with antisymmetry and the conservation of the particle
number, characterize the algebra.

## Main definitions

* `ManyBody.Hopping.Respects`: commutation with `C`.
* `ManyBody.Hopping.twist`: the trace against `C`.

## Main results

* `ManyBody.Hopping.respects_pair`: a hopping matrix between two colours commutes with `C`.
* `ManyBody.Hopping.upper`: both conditions hold on the hopping algebra of a bipartite graph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

open LGT (oddSign oddSign_xor oddSign_true)

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {i j : V} {f : V → Bool}
  {A B : Matrix (Finset V) (Finset V) ℝ}

omit [Fintype V] [DecidableEq V] in
theorem phase_ne_zero (f : V → Bool) (S : Finset V) : phase f S ≠ 0 :=
  fun h ↦ by simpa [h] using phase_sq f S

/-- The product of the signs of a configuration and of its complement is the sign of the full set.
-/
theorem phase_compl (f : V → Bool) (S : Finset V) :
    phase f S * phase f Sᶜ = phase f Finset.univ := Finset.prod_mul_prod_compl _ _

omit [DecidableEq V] in
/-- The sign of the full set is `(-1)` to the number of sites with `f i = true`. -/
theorem phase_univ (f : V → Bool) :
    phase f Finset.univ = (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ f i).card := by
  simp [phase, oddSign, ← Finset.prod_filter]

/-- The matrix `A` commutes with the map `C : e_S ↦ phase f S • e_{Sᶜ}`; in terms of entries,
`A_{Sᶜ, Tᶜ} = phase f S * phase f T * A_{S, T}`. -/
def Respects (f : V → Bool) (A : Matrix (Finset V) (Finset V) ℝ) : Prop :=
  ∀ S T, A Sᶜ Tᶜ = phase f S * phase f T * A S T

/-- The trace `∑ S, phase f S * A_{S, Sᶜ}` of `A` against the particle–hole map. -/
def twist (f : V → Bool) (A : Matrix (Finset V) (Finset V) ℝ) : ℝ :=
  ∑ S, phase f S * A S Sᶜ

/-- The map `S ↦ Sᶜ` as a permutation of the configurations. -/
def holes (V : Type*) [Fintype V] [DecidableEq V] : Equiv.Perm (Finset V) :=
  ⟨fun S ↦ Sᶜ, fun S ↦ Sᶜ, compl_compl, compl_compl⟩

/-- The matrices that commute with the particle–hole map are closed under multiplication. -/
theorem Respects.mul (hA : Respects f A) (hB : Respects f B) : Respects f (A * B) := by
  intro S T
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Equiv.sum_comp (holes V)
    (fun U ↦ A Sᶜ U * B U Tᶜ)]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  change A Sᶜ Uᶜ * B Uᶜ Tᶜ = _
  rw [hA, hB]
  calc
    _ = phase f U * phase f U * (phase f S * phase f T * (A S U * B U T)) := by ring
    _ = _ := by rw [phase_sq, one_mul]

/-- If `A` commutes with the particle–hole map, then `twist f (A B) = twist f (B A)` for every `B`.
-/
theorem Respects.cyclic (hA : Respects f A) (B : Matrix (Finset V) (Finset V) ℝ) :
    twist f (A * B) = twist f (B * A) := by
  simp only [twist, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Equiv.sum_comp (holes V) (fun U ↦ phase f T * (B T U * A U Tᶜ))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change _ = phase f T * (B T Sᶜ * A Sᶜ Tᶜ)
  rw [hA]
  calc
    _ = phase f T * phase f T * (phase f S * (A S T * B T Sᶜ)) := by rw [phase_sq, one_mul]
    _ = _ := by ring

/-- If `f i ≠ f j` and the hopping matrix `T_{ij}` has a nonzero entry at `(S, T)`, then the signs
of `S` and `T` are opposite. -/
theorem phase_pair {S T : Finset V} (h : f i ≠ f j) (p : pairRot i j S T ≠ 0) :
    phase f S * phase f T = -1 := by
  have hij : i ≠ j := fun e ↦ h (congrArg f e)
  rw [← dressed_zero hij, dressed, Matrix.sub_apply, move, move] at p
  have aux {a b : V} (hab : f a ≠ f b) (ha : a ∈ S) (hb : b ∉ S)
      (e : T = insert b (S.erase a)) : phase f S * phase f T = -1 := by
    have e₁ : phase f S = oddSign (f a) * phase f (S.erase a) := by
      simpa [ha] using phase_insert f (Finset.notMem_erase a S)
    have e₂ : oddSign (f a) * oddSign (f b) = -1 := by
      rw [← oddSign_xor, show (f a ^^ f b) = true by grind, oddSign_true]
    rw [e₁, e, phase_insert _ (by grind), mul_mul_mul_comm, e₂, phase_sq, mul_one]
  split at p
  · exact aux h (by grind) (by grind) (by grind)
  split at p
  · exact aux h.symm (by grind) (by grind) (by grind)
  simp at p

/-- If `f i ≠ f j`, the hopping matrix `T_{ij}` commutes with the particle–hole map. -/
theorem respects_pair (h : f i ≠ f j) : Respects f (pairRot i j) := by
  have hij : i ≠ j := fun e ↦ h (congrArg f e)
  intro S T
  have e : Sᶜ \ {i, j} = Tᶜ \ {i, j} ↔ S \ {i, j} = T \ {i, j} := by
    simp only [Finset.ext_iff, Finset.mem_sdiff, Finset.mem_compl]
    grind
  have c : pairRot i j Sᶜ Tᶜ = -pairRot i j S T := by
    rw [pairRot_apply hij, pairRot_apply hij, neg_sub]
    simp only [e, Finset.mem_compl, not_not]
    congr 1 <;> refine if_congr ?_ rfl rfl <;> tauto
  rw [c]
  by_cases p : pairRot i j S T = 0
  · rw [p, neg_zero, mul_zero]
  rw [phase_pair h p, neg_one_mul]

/-- For at least three sites, the hopping matrix `T_{ij}` has no nonzero entry between a
configuration and its complement. -/
theorem pair_compl_zero (hn : 3 ≤ Fintype.card V) (hij : i ≠ j) (S : Finset V) :
    pairRot i j S Sᶜ = 0 := by
  have h : ¬ (Finset.univ : Finset V) ⊆ {i, j} := by
    intro he
    have := Finset.card_le_card he
    rw [Finset.card_univ, Finset.card_pair hij] at this
    lia
  obtain ⟨k, _, hk⟩ := Finset.not_subset.mp h
  have ne : S \ {i, j} ≠ Sᶜ \ {i, j} := by
    intro e
    have := Finset.ext_iff.mp e k
    simp [Finset.mem_sdiff, hk] at this
  simp [pairRot_apply hij, ne]

/-- Let `f` be a proper two-colouring of `G` and let `V` have at least three elements. Every element
of the hopping algebra of `G` commutes with the particle–hole map and has trace zero against it. -/
theorem upper (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (h : A ∈ algebra G) : Respects f A ∧ twist f A = 0 := by
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, j, h, rfl⟩ := hx
    exact ⟨respects_pair (hf h), by simp [twist, pair_compl_zero hn h.ne]⟩
  | zero => exact ⟨by simp [Respects], by simp [twist]⟩
  | add x y _ _ hx hy =>
    refine ⟨fun S T ↦ by simp [hx.1 S T, hy.1 S T, mul_add], ?_⟩
    simpa [twist, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) hx.2 hy.2
  | smul r x _ hx =>
    refine ⟨fun S T ↦ ?_, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, hx.1 S T]
      ring
    · simp only [twist, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]
      exact mul_eq_zero_of_right r hx.2
  | lie x y _ _ hx hy =>
    rw [LieRing.of_associative_ring_bracket]
    refine ⟨fun S T ↦ ?_, ?_⟩
    · rw [Matrix.sub_apply, hx.1.mul hy.1 S T, hy.1.mul hx.1 S T, Matrix.sub_apply, mul_sub]
    · simp only [twist, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hx.1.cyclic y)

end ManyBody.Hopping
