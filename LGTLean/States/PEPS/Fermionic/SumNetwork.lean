/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.TensorNetwork

/-!
# Sums of fermionic projected entangled pair states over bits at the vertices

Let `T ε` be fermionic projected entangled pair states with the same pairing of the virtual modes,
labelled by a bit `ε_i` for every `i` in a finite set, where `i` sits at the vertex `s i`, and let
the tensor of the vertex `v` depend on the bits at `v` only. Then **the sum of the states over all
bits is the fermionic projected entangled pair state whose tensors are the sums over the bits at
the vertex** (`LGT.FermionicPEPS.projectedState_sumNetwork`), with the same virtual modes.

The reason is that the state is multilinear in the tensors. The tensors at different vertices
commute, those at one vertex need not.
-/

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {n : V → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] {M : Type*} [Fintype M]
  [DecidableEq M] {I : Type*} [Fintype I] [DecidableEq I] {s : I → V}

/-- **A product of sums** in which the factors of different indices commute. -/
theorem noncommProd_univ_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
    {J : ι → Type*} [∀ i, Fintype (J i)] (B : ∀ i, J i → R)
    (h : ((Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute fun i ↦ ∑ k, B i k))
    (h' : ∀ f : ∀ i, J i, ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ B i (f i))) :
    Finset.univ.noncommProd (fun i ↦ ∑ k, B i k) h =
      ∑ f : ∀ i, J i, Finset.univ.noncommProd (fun i ↦ B i (f i)) (h' f) := by
  have h1 (g : ι → R) (hg : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute g)) :
      Finset.univ.noncommProd g hg = ((Finset.univ : Finset ι).toList.map g).prod := by
    rw [← Finset.noncommProd_toFinset _ g (by rwa [Finset.toList_toFinset])
      (Finset.nodup_toList _)]
    congr 1
    exact (Finset.toList_toFinset _).symm
  rw [h1, list_prod_map_sum (Finset.nodup_toList _) (fun i ↦ Finset.mem_toList.2
    (Finset.mem_univ i)) (fun _ ↦ Finset.univ) B, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun f _ ↦ (h1 _ _).symm

/-- The bits at the vertex `v`, with `false` at the other vertices. -/
def extendBits {v : V} (δ : {i // s i = v} → Bool) : I → Bool := fun i ↦
  if h : s i = v then δ ⟨i, h⟩ else false

variable (s) in
/-- **The network of the sum over the bits**: the tensor of a vertex is the sum over the bits at
this vertex. -/
def sumNetwork (T : (I → Bool) → FermionicNetwork Λ n M) : FermionicNetwork Λ n M where
  A v := ∑ δ : {i // s i = v} → Bool, (T (extendBits δ)).A v
  A_mem v := sum_mem fun δ _ ↦ (T (extendBits δ)).A_mem v
  A_invariant v g := Commute.sum_right _ _ _ fun δ _ ↦ (T (extendBits δ)).A_invariant v g
  ω := (T fun _ ↦ false).ω
  ω_mem := (T fun _ ↦ false).ω_mem
  ω_mul_linkAct := (T fun _ ↦ false).ω_mul_linkAct

theorem vertexProduct_sumNetwork {T : (I → Bool) → FermionicNetwork Λ n M}
    (hA : ∀ ε ε' v, (∀ i, s i = v → ε i = ε' i) → (T ε).A v = (T ε').A v) :
    (sumNetwork s T).vertexProduct = ∑ ε, (T ε).vertexProduct := by
  -- the bits are the families of the bits at the vertices
  let e : (I → Bool) ≃ ∀ v, {i // s i = v} → Bool :=
    { toFun ε v i := ε i
      invFun f i := f (s i) ⟨i, rfl⟩
      left_inv _ := rfl
      right_inv f := funext fun v ↦ funext fun ⟨i, hi⟩ ↦ by subst hi; rfl }
  have h1 (ε : I → Bool) (v : V) : (T (extendBits (e ε v))).A v = (T ε).A v :=
    hA _ _ v fun i hi ↦ by simp only [extendBits, dite_eq_left hi]; rfl
  have h2 (f : ∀ v, {i // s i = v} → Bool) :
      (fun v ↦ (T (extendBits (f v))).A v) = (T (e.symm f)).A := funext fun v ↦ by
    rw [← h1 (e.symm f) v, e.apply_symm_apply]
  have h3 (f : ∀ v, {i // s i = v} → Bool) : ((Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun Commute fun v ↦ (T (extendBits (f v))).A v) := by
    rw [h2]
    exact fun x _ y _ h ↦ commute_of_mem_evenModeAlgebra (disjoint_vertexModes Λ h)
      ((T _).A_mem x) (mem_evenModeAlgebra_iff.mp ((T _).A_mem y)).1
  refine (noncommProd_univ_sum (fun v δ ↦ (T (extendBits δ)).A v) _ h3).trans ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ε _ ↦ Finset.noncommProd_congr rfl (fun v _ ↦ h1 ε v) _

/-- **The sum of the states over the bits** is the state of the network with the sums over the bits
at the vertices as tensors. -/
theorem projectedState_sumNetwork {T : (I → Bool) → FermionicNetwork Λ n M}
    (hA : ∀ ε ε' v, (∀ i, s i = v → ε i = ε' i) → (T ε).A v = (T ε').A v)
    (hω : ∀ ε ε', (T ε).ω = (T ε').ω) (g : E → Unit) :
    (sumNetwork s T).projectedState g = ∑ ε, (T ε).projectedState g := by
  have h1 (ε : I → Bool) : (T ε).linkProduct = (sumNetwork s T).linkProduct :=
    Finset.noncommProd_congr rfl (fun e _ ↦ congrFun (hω ε _) e) _
  simp only [projectedState, backgroundState, h1, vertexProduct_sumNetwork hA,
    LinearMap.sum_apply, map_sum]

end FermionicPEPS

end LGT

end
