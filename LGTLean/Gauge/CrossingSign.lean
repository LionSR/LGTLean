/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ContractionSign

/-!
# The sign of the interlaced links of two sets of links without a common vertex

Let `q` and `q'` be parities of the links of a finite lattice with an ordered set of vertices, and
let no link with `q ≠ 0` have a common vertex with a link with `q' ≠ 0`. Let
`p_v = Σ_{e ∋ v} q_e` and `p'_v = Σ_{e ∋ v} q'_e` be the parities that they leave at the vertices.
The number of interlaced pairs of a link of `q` and one of `q'` is, modulo two, the number of pairs
`u < v` of vertices with `p_v ≠ 0` and `p'_u ≠ 0` (`LGT.Lattice.sum_interlaced_eq`). So the sign
`W` of the interlaced pairs of `q + q'` is the product of those of `q` and `q'` and of the sign that
orders the fermions at the vertices (`LGT.Lattice.pairSignValue_add`).

In a fermionic tensor network that is a sum over sets of disjoint clusters, this is the sign between
two clusters: the interlaced bonds of two clusters give the exchange factor of their fermions.

*Proof.* For a link `e`, the links that interlace with `e` have one end in the interval of `e`, so
their number is `Σ_{u ∈ interval e} p'_u = c(src e) + c(dst e)` with `c(v) = Σ_{u < v} p'_u`. The
sum over the links `e` of `q` is `Σ_v p_v c(v)`.
-/

noncomputable section

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E) [Fintype E]

section Parity

variable [DecidableEq V]

/-- **The parity that the links leave at a vertex.** -/
def linkParity (q : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ a, if Λ.endVertex a = v then q a.1 else 0

variable {Λ} in
theorem linkParity_add (q q' : E → ZMod 2) (v : V) :
    Λ.linkParity (q + q') v = Λ.linkParity q v + Λ.linkParity q' v := by
  simp only [linkParity, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

end Parity

variable {Λ} [LinearOrder V] [Fintype V]

theorem sum_linkParity_mul (q : E → ZMod 2) (c : V → ZMod 2) :
    ∑ v, Λ.linkParity q v * c v = ∑ e, q e * (c (Λ.src e) + c (Λ.dst e)) := by
  simp only [linkParity, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, endVertex,
    Bool.false_eq_true, ite_false]
  ring

/-- The links with one end in the interval of `e`. -/
theorem sum_interval_linkParity (q : E → ZMod 2) (e : E) :
    ∑ u ∈ Λ.interval e, Λ.linkParity q u =
      ∑ f, if ¬(Λ.src f ∈ Λ.interval e ↔ Λ.dst f ∈ Λ.interval e) then q f else 0 := by
  have h1 := sum_linkParity_mul (Λ := Λ) q fun v ↦ if v ∈ Λ.interval e then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  by_cases h3 : Λ.src f ∈ Λ.interval e <;> by_cases h4 : Λ.dst f ∈ Λ.interval e <;>
    simp [h3, h4, h2]

/-- The sum over the interval as a difference of sums over initial segments. -/
theorem sum_interval_eq (p : V → ZMod 2) (e : E) :
    ∑ u ∈ Λ.interval e, p u =
      (∑ u, if u < Λ.src e then p u else 0) + ∑ u, if u < Λ.dst e then p u else 0 := by
  rw [← Finset.sum_add_distrib, interval, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h2 : p u + p u = 0 := CharTwo.add_self_eq_zero _
  rcases le_total (Λ.src e) (Λ.dst e) with h | h
  · rw [min_eq_left h, max_eq_right h]
    by_cases h3 : u < Λ.src e
    · simp [h3, h3.trans_le h, not_le.2 h3, h2]
    · simp [h3, not_lt.1 h3]
  · rw [min_eq_right h, max_eq_left h]
    by_cases h3 : u < Λ.dst e
    · simp [h3, h3.trans_le h, not_le.2 h3, h2]
    · simp [h3, not_lt.1 h3]

/-- **The interlaced pairs of two sets of links without a common vertex.** -/
theorem sum_interlaced_eq [DecidableEq E] {q q' : E → ZMod 2}
    (h : ∀ e f, q e ≠ 0 → q' f ≠ 0 → ¬Λ.Touches e f) :
    (∑ e, ∑ f, if f ∈ Λ.interlaced e then q e * q' f else 0) =
      ∑ v, ∑ u, if u < v then Λ.linkParity q v * Λ.linkParity q' u else 0 := by
  have h1 : ∀ v, (∑ u, if u < v then Λ.linkParity q v * Λ.linkParity q' u else 0) =
      Λ.linkParity q v * ∑ u, if u < v then Λ.linkParity q' u else 0 := fun v ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  simp only [h1]
  rw [sum_linkParity_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← sum_interval_eq, sum_interval_linkParity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h2 : q e = 0
  · simp [h2]
  by_cases h3 : q' f = 0
  · simp [h3]
  have h4 : f ∈ Λ.interlaced e ↔ ¬(Λ.src f ∈ Λ.interval e ↔ Λ.dst f ∈ Λ.interval e) := by
    rw [mem_interlaced, and_iff_left (h e f h2 h3)]
  rw [mul_ite, mul_zero]
  exact if_congr h4 rfl rfl

/-! ### The sign -/

/-- The product of two parities as a function of an unordered pair. -/
def pairProduct (q : E → ZMod 2) : Sym2 E → ZMod 2 :=
  Sym2.lift ⟨fun e f ↦ q e * q f, fun _ _ ↦ mul_comm _ _⟩

omit [Fintype E] in
/-- The sign of a set of pairs as the sign of one parity. -/
theorem pairSignValue_paritySign (S : Finset (Sym2 E)) (q : E → ZMod 2) :
    ManyBody.pairSignValue S (fun e ↦ paritySign (q e)) =
      paritySign (∑ p ∈ S, pairProduct q p) := by
  rw [ManyBody.pairSignValue, paritySign_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  induction p with
  | _ e f => exact controlledValue_paritySign _ _

/-- A sum over the interlaced pairs as a sum over ordered pairs. -/
theorem sum_interlacedPairs_add [DecidableEq E] (g : E → E → ZMod 2) :
    ∑ p ∈ Λ.interlacedPairs, Sym2.lift ⟨fun e f ↦ g e f + g f e, fun _ _ ↦ add_comm _ _⟩ p =
      ∑ e, ∑ f, if f ∈ Λ.interlaced e then g e f else 0 := by
  set P := Finset.univ.filter fun p : E × E ↦ p.2 ∈ Λ.interlaced p.1 with hP
  have h1 : ∀ p ∈ P, s(p.1, p.2) ∈ Λ.interlacedPairs := fun p hp ↦
    mem_interlacedPairs.2 (Finset.mem_filter.1 hp).2
  have h2 : (∑ e, ∑ f, if f ∈ Λ.interlaced e then g e f else 0) = ∑ p ∈ P, g p.1 p.2 := by
    rw [hP, Finset.sum_filter, Fintype.sum_prod_type]
  rw [h2, ← Finset.sum_fiberwise_of_maps_to h1]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  induction p with
  | _ e f =>
    have h3 := mem_interlacedPairs.1 hp
    have hne : e ≠ f := fun h ↦ self_notMem_interlaced e (by rwa [← h] at h3)
    have h4 : P.filter (fun p : E × E ↦ s(p.1, p.2) = s(e, f)) = {(e, f), (f, e)} := by
      ext ⟨a, b⟩
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h3, mem_interlaced_comm.1 h3]
    rw [h4, Finset.sum_pair fun h ↦ hne (congrArg Prod.fst h)]
    rfl

/-- **The sign of the interlaced pairs for two sets of links without a common vertex**: the product
of the two signs and of the sign that orders the parities at the vertices. -/
theorem pairSignValue_add [DecidableEq E] {q q' : E → ZMod 2}
    (h : ∀ e f, q e ≠ 0 → q' f ≠ 0 → ¬Λ.Touches e f) :
    ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign ((q + q') e)) =
      ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (q e)) *
        ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (q' e)) *
          paritySign (∑ v, ∑ u, if u < v then Λ.linkParity q v * Λ.linkParity q' u else 0) := by
  classical
  rw [pairSignValue_paritySign, pairSignValue_paritySign, pairSignValue_paritySign,
    ← sum_interlaced_eq h, ← sum_interlacedPairs_add fun e f ↦ q e * q' f, ← paritySign_add,
    ← paritySign_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p with
  | _ e f =>
    change (q e + q' e) * (q f + q' f) = q e * q f + q' e * q' f + (q e * q' f + q f * q' e)
    ring

end Lattice

end LGT

end
