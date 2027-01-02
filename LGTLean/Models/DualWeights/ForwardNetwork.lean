/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.WilsonFields
import LGTLean.Net.GraphCauchySchwarz

/-!
# The terms of the strong coupling expansion as a network with one edge per plaquette

Setting: `SU(N)` link variables `U` on the torus `(ℤ/L)^d`, and a finite family `f` of oriented
plaquettes. In the trace around an oriented plaquette two consecutive factors are link variables
and the other two are conjugates. The first two are the *forward strands*, at two different links.
For an element `p_e` of the group algebra of the permutations of the forward strands at every link
`e`, let `resolvedIntegrand f p U` be the product of the traces of the plaquettes with `p_e`
acting on the row indices of the forward strands at `e`.

The file writes this number as the contraction of a graph. The vertices are the links `e`, and
every plaquette is an edge between the links of its two forward strands. The edge carries a pair
of colours, the row indices of its two forward strands, which sit at two consecutive corners of
the plaquette:

`resolvedIntegrand f p U = ∑_x ∏_e T_e((x_i)_{i at e})`, `x_i ∈ {1, …, N}²`.

*Idea of the proof.* The two conjugate factors are multiplied into the second forward factor
(`segment`), and the sum over the other two corners of every plaquette is carried out. The
identity holds for every `U`. The graph has no loops also for `L = 1`, so the Cauchy–Schwarz
inequality for graphs applies.

## Main definitions

* `LGT.DualWeights.ForwardNetwork.ends`, `LGT.DualWeights.ForwardNetwork.segment`,
  `LGT.DualWeights.ForwardNetwork.tensor`

## Main results

* `LGT.DualWeights.ForwardNetwork.twoEnds`, `LGT.DualWeights.ForwardNetwork.resolvedIntegrand_eq`
-/

open Finset

noncomputable section

namespace LGT.DualWeights.ForwardNetwork

variable {N d L : ℕ} {ι : Type}

/-- A pair of colours, the label of an edge of the network. -/
abbrev Colors (N : ℕ) := Fin N × Fin N

/-- The side of a plaquette with the orientation `b` that is its first (`a = true`) or second
(`a = false`) forward strand. -/
def index (b a : Bool) : Fin 4 :=
  if b then if a then 0 else 1 else if a then 3 else 2

/-- Whether the side `k`, if it is a forward strand, is the first one of its plaquette. -/
def first (k : Fin 4) : Bool := k == 0 || k == 3

private theorem index_first (b : Bool) (k : Fin 4) (h : isForward b k = true) :
    index b (first k) = k := by
  cases b <;> fin_cases k <;> first | rfl | contradiction

/-- The bijection between the pairs (plaquette, first or second) and the forward strands of all
links. -/
def ends (f : ι → Oriented d L) : ι × Bool ≃ Σ e, Forward f e where
  toFun z := ⟨side (f z.1).1 (index (f z.1).2 z.2),
    ⟨(z.1, index (f z.1).2 z.2), by cases (f z.1).2 <;> cases z.2 <;> rfl, rfl⟩⟩
  invFun z := (z.2.val.1, first z.2.val.2)
  left_inv := by rintro ⟨i, a⟩; dsimp; cases (f i).2 <;> cases a <;> rfl
  right_inv := by
    rintro ⟨e, ⟨⟨i, k⟩, h, he⟩⟩
    dsimp only at h he ⊢
    subst e
    have hk := index_first _ _ h
    refine Sigma.ext (congrArg (side (f i).1) hk) ?_
    apply (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hk])).mpr
    exact Prod.ext rfl hk

/-- Every plaquette is an edge of the graph: it has forward strands at exactly two links, and
these are different, also for the period `L = 1`. -/
theorem twoEnds (f : ι → Oriented d L) :
    GraphCauchySchwarz.TwoEnds (P := Forward f) (fun _ s ↦ s.val.1) := by
  intro i
  refine ⟨(ends f (i, true)).1, (ends f (i, true)).2,
    (ends f (i, false)).1, (ends f (i, false)).2, ?_, ?_⟩
  · have h := (f i).1.2.property.ne
    intro he
    have ha := congrArg Prod.snd he
    simp only [ends, Equiv.coe_fn_mk] at ha
    cases hb : (f i).2 <;> rw [hb] at ha
    · exact h ha.symm
    · exact h ha
  · intro w s
    change ((ends f).symm ⟨w, s⟩).1 = i ↔ (⟨w, s⟩ : Σ e, Forward f e) =
      ends f (i, true) ∨ (⟨w, s⟩ : Σ e, Forward f e) = ends f (i, false)
    rw [← Equiv.symm_apply_eq, ← Equiv.symm_apply_eq]
    generalize (ends f).symm ⟨w, s⟩ = z
    rcases z with ⟨j, _ | _⟩ <;> simp

variable [Fintype ι] [DecidableEq ι] [NeZero L]

omit [DecidableEq ι] in
private theorem prod_ends (f : ι → Oriented d L)
    (g : ∀ e, Forward f e → ℂ) :
    (∏ e, ∏ s, g e s) =
      ∏ i, g (ends f (i, true)).1 (ends f (i, true)).2 *
        g (ends f (i, false)).1 (ends f (i, false)).2 := by
  rw [← Fintype.prod_sigma', ← (ends f).prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]

/-- The two factors of the trace around an oriented plaquette: the first forward variable
(`a = true`), and the second one times the two conjugate variables (`a = false`). -/
def segment (U : Link d L → SU N) (q : Oriented d L) (a : Bool) : SU N :=
  if a then U (side q.1 (index q.2 true))
  else if q.2 then U (side q.1 1) * (U (side q.1 2))⁻¹ * (U (side q.1 3))⁻¹
  else U (side q.1 2) * (U (side q.1 1))⁻¹ * (U (side q.1 0))⁻¹

/-- The pair of colours of an edge as seen from one of its ends: at the second end the order is
exchanged. -/
def atEnd (k : Fin 4) (x : Colors N) : Colors N :=
  if first k then x else x.swap

private def corners (b : Bool) (x y : Colors N) : Fin 4 → Fin N :=
  if b then ![x.1, x.2, y.1, y.2] else ![x.1, y.2, y.1, x.2]

private def split (f : ι → Oriented d L) :
    ((ι → Colors N) × (ι → Colors N)) ≃ (ι → Fin 4 → Fin N) where
  toFun z i := corners (f i).2 (z.1 i) (z.2 i)
  invFun c := (fun i ↦ (c i 0, if (f i).2 then c i 1 else c i 3),
    fun i ↦ (c i 2, if (f i).2 then c i 3 else c i 1))
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> funext i <;> dsimp only <;> cases (f i).2 <;> rfl
  right_inv := by
    intro c
    funext i k
    dsimp only
    cases (f i).2 <;> fin_cases k <;> rfl

omit [DecidableEq ι] [Fintype ι] [NeZero L] in
private theorem row (f : ι → Oriented d L) (x y : ι → Colors N)
    {e : Link d L} (s : Forward f e) :
    split f (x, y) s.val.1 (rowCorner s.val.2) = (atEnd s.val.2 (x s.val.1)).1 := by
  obtain ⟨⟨i, k⟩, h, _⟩ := s
  dsimp only [split, Equiv.coe_fn_mk] at h ⊢
  cases he : (f i).2 <;> rw [he] at h <;> fin_cases k <;> first | rfl | contradiction

omit [NeZero L] in
private theorem contract (U : Link d L → SU N) (q : Oriented d L) (x : Colors N)
    (a b : Fin N) :
    (∑ y : Colors N, (entry (U (side q.1 (index q.2 true))) a
        (corners q.2 x y (colCorner (index q.2 true))) *
      entry (U (side q.1 (index q.2 false))) b
        (corners q.2 x y (colCorner (index q.2 false)))) *
      ∏ k, if isForward q.2 k then 1 else
        star (entry (U (side q.1 k)) (corners q.2 x y (rowCorner k))
          (corners q.2 x y (colCorner k)))) =
      entry (segment U q true) a x.2 * entry (segment U q false) b x.1 := by
  have hm (A B : SU N) (i j : Fin N) :
      entry (A * B⁻¹) i j = ∑ k, entry A i k * star (entry B j k) := rfl
  obtain ⟨p, _ | _⟩ := q <;>
    simp only [Fintype.sum_prod_type, Fin.prod_univ_four, segment, ite_true, Bool.false_eq_true,
      ite_false, hm, sum_mul, mul_sum] <;>
    rw [sum_comm] <;> refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_ <;>
    simp [index, isForward, rowCorner, colCorner, corners] <;> ring

/-- The tensor `T_e` of the link `e`: the product of the entries of the segments of its forward
strands, with the element `p` of the group algebra acting on the row indices. -/
def tensor (f : ι → Oriented d L) (U : Link d L → SU N) (e : Link d L)
    (p : MonoidAlgebra ℂ (Equiv.Perm (Forward f e))) (x : Forward f e → Colors N) : ℂ :=
  ∑ π : Equiv.Perm (Forward f e), p.coeff π *
    ∏ s, entry (segment U (f s.val.1) (first s.val.2))
      (atEnd (π s).val.2 (x (π s))).1 (atEnd s.val.2 (x s)).2

private theorem eliminate (f : ι → Oriented d L) (U : Link d L → SU N)
    (x : ι → Colors N) (r : ∀ e, Forward f e → Fin N) :
    (∑ y : ι → Colors N, (∏ e, ∏ s : Forward f e, entry (U e) (r e s)
        (split f (x, y) s.val.1 (colCorner s.val.2))) *
          backward f (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) (split f (x, y))) =
      ∏ e, ∏ s : Forward f e, entry (segment U (f s.val.1) (first s.val.2))
        (r e s) (atEnd s.val.2 (x s.val.1)).2 := by
  have ha (b a : Bool) : first (index b a) = a := by cases b <;> cases a <;> rfl
  simp only [prod_ends f, ends, Equiv.coe_fn_mk, atEnd, ha, ite_true, Bool.false_eq_true,
    ite_false, Prod.snd_swap, backward, split, ← prod_mul_distrib, ← contract]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  rfl

/-- **The integrand as a network**: for every configuration `U` and all elements `p_e` of the
group algebras, the integrand is the sum over a pair of colours for every plaquette of the product
over the links of the tensors `T_e`. -/
theorem resolvedIntegrand_eq (f : ι → Oriented d L) (U : Link d L → SU N)
    (p : ∀ e, MonoidAlgebra ℂ (Equiv.Perm (Forward f e))) :
    resolvedIntegrand f p (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) =
      ∑ x : ι → Colors N, ∏ e, tensor f U e (p e) (fun s ↦ x s.val.1) := by
  rw [resolvedIntegrand, ← (split f).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [insertion, tensor, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib,
    sum_mul, row]
  rw [sum_comm]
  refine sum_congr rfl fun π _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  exact eliminate f U x (fun e s ↦ (atEnd (π e s).val.2 (x (π e s).val.1)).1)

end LGT.DualWeights.ForwardNetwork
