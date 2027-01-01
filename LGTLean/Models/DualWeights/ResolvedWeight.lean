/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.Blocks
import LGTLean.Models.DualWeights.NegativeWeight

/-!
# The dual weights resolved by irreducible representations

arXiv:1811.02817, equation `final_form` (TeX line 189), writes the weight `W(n, n̄)` of the strong
coupling expansion as a sum over an irreducible representation `λ_ℓ` of the symmetric group for
every link, and states over the brace `W({n_p, n̄_p}, {λ_ℓ}) ≥ 0`. Line 197: "Therefore, by adding
partitions `λ_ℓ` as an auxiliary degree of freedom, we end up with a partition function that
contains only positive terms." This file defines these terms and proves that they sum to `W(n, n̄)`
(`sum_resolvedWeight`). So a negative `W(n, n̄)` has a negative term (`exists_resolvedWeight_neg`).

**The definition.** Expand every trace in color indices. A copy of a plaquette has an index at each
of its four corners, and each of its four sides gives a matrix entry `U_ℓ` (a *forward* strand of
the link `ℓ`) or a conjugate entry (a *backward* strand). The source decomposes the integral over a
link as

`∫ U^{⊗n} ⊗ Ū^{⊗n} dU = ∑_λ (1/D_λ) ∑_{a,b} P_λ^{ab} ⊗ P_λ^{ba}`.

The term of `λ` is the image of the left side under the central projector
`p_λ = ∑_a P_λ^{aa} = (f_λ / n!) ∑_π χ_λ(π) π` acting on the row indices of the forward strands. The
term `W(n, n̄, {λ_ℓ})` is therefore the integral of the color sum with `p_{λ_ℓ}` inserted at every
link (`resolvedIntegrand`). The label `λ_ℓ` is a block of the group algebra of the permutations of
the forward strands of `ℓ` (`Block`). The source restricts to `λ` with at most `N` rows. The other
blocks act as zero on the color indices and contribute zero terms.

**Scope restriction (definition of the terms):** that the inserted projector gives the printed sum
over `a_ℓ, b_ℓ` is shown on paper in `docs/paper-gaps/dual_weights_resolved_terms.tex` only.
-/

open MeasureTheory Finset

namespace LGT.DualWeights

section Strands

variable {N d L : ℕ} {ι : Type*}

/-- The link on a side of a plaquette, in the order `U_μ(x)`, `U_ν(x + μ)`, `U_μ(x + ν)†`,
`U_ν(x)†`. -/
def side (p : Plaquette d L) : Fin 4 → Link d L :=
  ![(p.1, p.2.1.1), (p.1 + Pi.single p.2.1.1 1, p.2.1.2), (p.1 + Pi.single p.2.1.2 1, p.2.1.1),
    (p.1, p.2.1.2)]

/-- The corner at which the row index of the link variable on a side sits: the site of the link. -/
def rowCorner : Fin 4 → Fin 4 := ![0, 1, 3, 0]

/-- The corner at which the column index of the link variable on a side sits: the far end of the
link. -/
def colCorner : Fin 4 → Fin 4 := ![1, 2, 2, 3]

/-- Whether a side carries `U` rather than its conjugate, in `tr U_p` (`b = true`) and in `tr U_p†`
(`b = false`). -/
def isForward (b : Bool) (k : Fin 4) : Bool := decide (k.val < 2) == b

/-- The forward strands of a link: the sides of the plaquettes `f i` that carry the variable `U` of
this link. -/
abbrev Forward (f : ι → Plaquette d L × Bool) (e : Link d L) : Type _ :=
  {s : ι × Fin 4 // isForward (f s.1).2 s.2 = true ∧ side (f s.1).1 s.2 = e}

variable [Fintype ι] [DecidableEq ι]

/-- The product of the entries of the variable of a link over its forward strands, with an element
`a = ∑_π a(π) π` of the group algebra acting on the row indices. -/
noncomputable def insertion (f : ι → Plaquette d L × Bool) (e : Link d L)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Forward f e))) (U : Matrix (Fin N) (Fin N) ℂ)
    (c : ι → Fin 4 → Fin N) : ℂ :=
  ∑ π : Equiv.Perm (Forward f e), a.coeff π *
    ∏ s : Forward f e, U (c (π s).1.1 (rowCorner (π s).1.2)) (c s.1.1 (colCorner s.1.2))

/-- The product of the conjugate entries over the backward strands of all links. -/
noncomputable def backward (f : ι → Plaquette d L × Bool)
    (U : Link d L → Matrix (Fin N) (Fin N) ℂ) (c : ι → Fin 4 → Fin N) : ℂ :=
  ∏ i, ∏ k, if isForward (f i).2 k then 1 else
    star (U (side (f i).1 k) (c i (rowCorner k)) (c i (colCorner k)))

variable [NeZero L]

/-- The sum over the colors at the corners of the plaquettes `f i`, with an element of the group
algebra of the permutations of the forward strands inserted at every link. -/
noncomputable def resolvedIntegrand (f : ι → Plaquette d L × Bool)
    (a : ∀ e, MonoidAlgebra ℂ (Equiv.Perm (Forward f e)))
    (U : Link d L → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ c : ι → Fin 4 → Fin N, (∏ e, insertion f e (a e) (U e) c) * backward f U c

/-- The trace around a plaquette (`b = true`), or its conjugate (`b = false`), with separate
matrices for the forward and the backward strands. -/
noncomputable def faceTrace (q : Plaquette d L × Bool)
    (X Y : Link d L → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if q.2 then (X (side q.1 0) * X (side q.1 1) * (Y (side q.1 2)).conjTranspose *
      (Y (side q.1 3)).conjTranspose).trace
  else (X (side q.1 3) * X (side q.1 2) * (Y (side q.1 1)).conjTranspose *
      (Y (side q.1 0)).conjTranspose).trace

omit [NeZero L] in
theorem sum_corners (q : Plaquette d L × Bool) (X Y : Link d L → Matrix (Fin N) (Fin N) ℂ) :
    ∑ c : Fin 4 → Fin N, ∏ k, (if isForward q.2 k
      then X (side q.1 k) (c (rowCorner k)) (c (colCorner k))
      else star (Y (side q.1 k) (c (rowCorner k)) (c (colCorner k)))) = faceTrace q X Y := by
  have h (F : (Fin 4 → Fin N) → ℂ) :
      ∑ c, F c = ∑ c0, ∑ c1, ∑ c2, ∑ c3, F ![c0, c1, c2, c3] := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 4 ↦ Fin N), Fintype.sum_prod_type]
    refine sum_congr rfl fun c0 _ ↦ ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 3 ↦ Fin N), Fintype.sum_prod_type]
    refine sum_congr rfl fun c1 _ ↦ ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 ↦ Fin N), Fintype.sum_prod_type]
    refine sum_congr rfl fun c2 _ ↦ ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 1 ↦ Fin N), Fintype.sum_prod_type]
    refine sum_congr rfl fun c3 _ ↦ ?_
    rw [Fintype.sum_unique]
    congr 1
  rw [h]
  obtain ⟨p, b⟩ := q
  cases b
  · simp only [Fin.prod_univ_four, isForward, faceTrace, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.conjTranspose_apply, rowCorner, colCorner]
    simp only [Finset.sum_mul]
    refine sum_congr rfl fun c0 _ ↦ sum_congr rfl fun c1 _ ↦ sum_congr rfl fun c2 _ ↦
      sum_congr rfl fun c3 _ ↦ ?_
    simp
    ring
  · simp only [Fin.prod_univ_four, isForward, faceTrace, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.conjTranspose_apply, rowCorner, colCorner]
    simp only [Finset.sum_mul]
    refine sum_congr rfl fun c0 _ ↦ ?_
    have hcomm (g : Fin N → Fin N → Fin N → ℂ) :
        ∑ c1, ∑ c2, ∑ c3, g c1 c2 c3 = ∑ c3, ∑ c2, ∑ c1, g c1 c2 c3 := by
      calc _ = ∑ c1, ∑ c3, ∑ c2, g c1 c2 c3 := sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ c3, ∑ c1, ∑ c2, g c1 c2 c3 := sum_comm
        _ = _ := sum_congr rfl fun _ _ ↦ sum_comm
    rw [hcomm]
    refine sum_congr rfl fun c3 _ ↦ sum_congr rfl fun c2 _ ↦ sum_congr rfl fun c1 _ ↦ ?_
    simp

/-- The color sum without insertions is the product of the traces. -/
theorem sum_forward_mul_backward (f : ι → Plaquette d L × Bool)
    (X Y : Link d L → Matrix (Fin N) (Fin N) ℂ) :
    ∑ c : ι → Fin 4 → Fin N, (∏ e, ∏ s : Forward f e,
        X e (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2))) * backward f Y c =
      ∏ i, faceTrace (f i) X Y := by
  have h (c : ι → Fin 4 → Fin N) : (∏ e, ∏ s : Forward f e,
      X e (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2))) =
      ∏ i, ∏ k, if isForward (f i).2 k then
        X (side (f i).1 k) (c i (rowCorner k)) (c i (colCorner k)) else 1 := by
    have h1 (e : Link d L) : (∏ s : Forward f e,
        X e (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2))) =
        ∏ s : ι × Fin 4, if side (f s.1).1 s.2 = e then (if isForward (f s.1).2 s.2 then
          X (side (f s.1).1 s.2) (c s.1 (rowCorner s.2)) (c s.1 (colCorner s.2)) else 1)
          else 1 := by
      rw [← prod_filter, ← prod_filter, filter_filter]
      have h2 : ∏ s : ι × Fin 4 with side (f s.1).1 s.2 = e ∧ isForward (f s.1).2 s.2 = true,
          X (side (f s.1).1 s.2) (c s.1 (rowCorner s.2)) (c s.1 (colCorner s.2)) =
          ∏ s : Forward f e, X (side (f s.1.1).1 s.1.2) (c s.1.1 (rowCorner s.1.2))
            (c s.1.1 (colCorner s.1.2)) :=
        prod_subtype _ (fun s ↦ by simp [and_comm]) _
      rw [h2]
      exact prod_congr rfl fun s _ ↦ by rw [s.2.2]
    simp only [h1]
    rw [prod_comm, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun k _ ↦ ?_
    simp
  simp only [h, backward, ← prod_mul_distrib, ← sum_corners]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun c _ ↦ prod_congr rfl fun i _ ↦ prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

omit [NeZero L] in
theorem insertion_one (f : ι → Plaquette d L × Bool) (e : Link d L)
    (U : Matrix (Fin N) (Fin N) ℂ) (c : ι → Fin 4 → Fin N) :
    insertion f e 1 U c =
      ∏ s : Forward f e, U (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2)) := by
  unfold insertion
  rw [Fintype.sum_eq_single 1 fun π hπ ↦ by
    simp [MonoidAlgebra.one_def, Ne.symm hπ]]
  simp [MonoidAlgebra.one_def]

/-- Without insertions the color sum is the product of the traces. -/
theorem resolvedIntegrand_one (f : ι → Plaquette d L × Bool)
    (U : Link d L → Matrix (Fin N) (Fin N) ℂ) :
    resolvedIntegrand f (fun _ ↦ 1) U = ∏ i, faceTrace (f i) U U := by
  simp only [resolvedIntegrand, insertion_one]
  exact sum_forward_mul_backward f U U

omit [NeZero L] in
theorem insertion_sum {κ : Type*} (s : Finset κ) (f : ι → Plaquette d L × Bool) (e : Link d L)
    (a : κ → MonoidAlgebra ℂ (Equiv.Perm (Forward f e))) (U : Matrix (Fin N) (Fin N) ℂ)
    (c : ι → Fin 4 → Fin N) :
    insertion f e (∑ i ∈ s, a i) U c = ∑ i ∈ s, insertion f e (a i) U c := by
  unfold insertion
  rw [sum_comm]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_mul]

/-- The terms for all choices of a representation at every link sum to the color sum without
insertions. -/
theorem sum_resolvedIntegrand (f : ι → Plaquette d L × Bool)
    (U : Link d L → Matrix (Fin N) (Fin N) ℂ) :
    ∑ r : ∀ e, Block (Equiv.Perm (Forward f e)), resolvedIntegrand f (fun e ↦ (r e).1) U =
      ∏ i, faceTrace (f i) U U := by
  rw [← resolvedIntegrand_one]
  unfold resolvedIntegrand
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← sum_mul]
  congr 1
  simp only [← sum_block, insertion_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end Strands

/-! ### The weights -/

section Weight

variable {d L : ℕ} [NeZero L]

/-- The copies of the plaquettes in `∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p}`. The Boolean is `true` for
a factor `tr U_p` and `false` for a factor `tr U_p†`. -/
def Copies (n nbar : Plaquette d L → ℕ) : Type :=
  Σ q : Plaquette d L × Bool, Fin (if q.2 then n q.1 else nbar q.1)

instance (n nbar : Plaquette d L → ℕ) : Fintype (Copies n nbar) :=
  inferInstanceAs (Fintype (Σ q : Plaquette d L × Bool, Fin (if q.2 then n q.1 else nbar q.1)))

instance (n nbar : Plaquette d L → ℕ) : DecidableEq (Copies n nbar) :=
  inferInstanceAs (DecidableEq (Σ q : Plaquette d L × Bool, Fin (if q.2 then n q.1 else nbar q.1)))

/-- The plaquette of a copy, and whether the copy is a factor `tr U_p` or `tr U_p†`. -/
def Copies.face {n nbar : Plaquette d L → ℕ} (s : Copies n nbar) : Plaquette d L × Bool :=
  Sigma.fst s

/-- The labels `{λ_ℓ}`: at every link an irreducible representation of the permutations of its
forward strands, given by its block. -/
abbrev Labels (n nbar : Plaquette d L → ℕ) : Type _ :=
  ∀ e : Link d L, Block (Equiv.Perm (Forward (Copies.face (n := n) (nbar := nbar)) e))

/-- **The term `W(n, n̄, {λ_ℓ})`** of arXiv:1811.02817, equation `final_form`, for the group
`SU(N)`. -/
noncomputable def resolvedWeight (N : ℕ) (n nbar : Plaquette d L → ℕ) (r : Labels n nbar) : ℂ :=
  ∫ U : Link d L → SU N, resolvedIntegrand (Copies.face (n := n) (nbar := nbar)) (fun e ↦ (r e).1)
    (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) ∂linkMeasure N (Link d L)

/-! ### The sum over the representations -/

variable {N : ℕ}

theorem trace_word (A B C D : SU N) : ((A : Matrix (Fin N) (Fin N) ℂ) * (B : Matrix _ _ ℂ) *
    (C : Matrix (Fin N) (Fin N) ℂ).conjTranspose *
      (D : Matrix (Fin N) (Fin N) ℂ).conjTranspose).trace = tr (A * B * C⁻¹ * D⁻¹) := rfl

omit [NeZero L] in
theorem faceTrace_coe (q : Plaquette d L × Bool) (U : Link d L → SU N) :
    faceTrace q (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) (fun e ↦ (U e : Matrix _ _ ℂ)) =
      if q.2 then tr (plaquetteVariable U q.1) else tr (plaquetteVariable U q.1)⁻¹ := by
  obtain ⟨p, b⟩ := q
  simp only [faceTrace, trace_word]
  cases b
  · simp only [Bool.false_eq_true, ite_false, plaquetteVariable, mul_inv_rev, inv_inv, side,
      Matrix.cons_val, ← mul_assoc]
  · simp only [ite_true, plaquetteVariable, side, Matrix.cons_val]

theorem prod_copies {M : Type*} [CommMonoid M] (n nbar : Plaquette d L → ℕ)
    (F : Plaquette d L × Bool → M) :
    ∏ s : Copies n nbar, F s.face = ∏ p, F (p, true) ^ n p * F (p, false) ^ nbar p := by
  refine (Fintype.prod_sigma _).trans ?_
  rw [Fintype.prod_prod_type]
  simp [Copies.face]

theorem integrable_resolvedIntegrand (n nbar : Plaquette d L → ℕ) (r : Labels n nbar) :
    Integrable (fun U : Link d L → SU N ↦ resolvedIntegrand (Copies.face (n := n) (nbar := nbar))
      (fun e ↦ (r e).1) (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))) (linkMeasure N (Link d L)) := by
  refine integrable_link ?_
  have h (e : Link d L) (a b : Fin N) : Continuous fun U : Link d L → SU N ↦
      (U e : Matrix (Fin N) (Fin N) ℂ) a b := (continuous_entry a b).comp (continuous_apply e)
  unfold resolvedIntegrand insertion backward
  refine continuous_finsetSum _ fun c _ ↦ Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun e _ ↦ continuous_finsetSum _ fun π _ ↦
      continuous_const.mul (continuous_finsetProd _ fun s _ ↦ h _ _ _)
  · refine continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun k _ ↦ ?_
    split_ifs
    · exact continuous_const
    · exact continuous_star.comp (h _ _ _)

/-- **The terms sum to the weight**: `W(n, n̄) = ∑_λ W(n, n̄, λ)`. -/
theorem sum_resolvedWeight (n nbar : Plaquette d L → ℕ) :
    ∑ r : Labels n nbar, resolvedWeight N n nbar r = weight N n nbar := by
  unfold resolvedWeight
  rw [← integral_finsetSum _ fun r _ ↦ integrable_resolvedIntegrand n nbar r]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [sum_resolvedIntegrand, faceTrace_coe]
  rw [prod_copies n nbar fun q ↦
    if q.2 then tr (plaquetteVariable U q.1) else tr (plaquetteVariable U q.1)⁻¹]
  simp

/-- **A negative term for every `SU(N)`, `N ≥ 2`, and `d ≥ 4`.** This contradicts
`W({n_p, n̄_p}, {λ_ℓ}) ≥ 0` in arXiv:1811.02817, equation `final_form`. -/
theorem exists_resolvedWeight_neg (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette d L → ℕ) (r : Labels n nbar), (resolvedWeight N n nbar r).re < 0 := by
  by_contra h
  push Not at h
  refine not_weight_nonneg hN hd hL fun n nbar ↦ ?_
  rw [← sum_resolvedWeight, Complex.re_sum]
  exact sum_nonneg fun r _ ↦ h n nbar r

end Weight

end LGT.DualWeights
