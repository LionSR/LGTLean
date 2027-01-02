/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators

/-!
# Cauchy–Schwarz for the contraction of tensors on a graph

Let `V` be a finite set of vertices and `E` a finite set of edges. Every vertex `v` has a finite set
`P v` of ports and a real tensor `f v : (P v → X) → ℝ` with one index in the finite set `X` for each
port. The map `p v : P v → E` gives the edge at each port. Assume that every edge is at exactly two
ports, and that these belong to different vertices (`LGT.GraphCauchySchwarz.TwoEnds p`). Then

`|∑_{y : E → X} ∏_v f v (y ∘ p v)| ≤ ∏_v (∑_z f v z²)^{1/2}`

(`LGT.GraphCauchySchwarz.abs_sum_prod_le`). The graph may have parallel edges and odd cycles. One
sums over the index of one edge at a time and applies the inequality of Cauchy and Schwarz to the
two tensors at its ends, while the partial norms of the other tensors do not depend on this index.
-/

open Finset

namespace LGT.GraphCauchySchwarz

variable {V E X : Type*} {P : V → Type*} [Fintype V] [Fintype E] [∀ v, Fintype (P v)]
  [Fintype X] [DecidableEq E] [∀ v, DecidableEq (P v)] [DecidableEq X]

/-- Every edge is at exactly two ports, which belong to different vertices. -/
def TwoEnds (p : (v : V) → P v → E) : Prop :=
  ∀ e, ∃ u i v j, u ≠ v ∧ ∀ w a, p w a = e ↔
    (⟨w, a⟩ : Σ v, P v) = ⟨u, i⟩ ∨ (⟨w, a⟩ : Σ v, P v) = ⟨v, j⟩

/-- Sum over the coordinates in `s`, holding the others fixed at `x`. -/
private noncomputable def partialSum (s : Finset E) (f : (E → X) → ℝ) (x : E → X) : ℝ :=
  ∑ y, if ∀ e ∉ s, y e = x e then f y else 0

private theorem partialSum_empty (f : (E → X) → ℝ) (x : E → X) : partialSum ∅ f x = f x := by
  simp [partialSum, ← funext_iff]

private theorem partialSum_univ (f : (E → X) → ℝ) (x : E → X) :
    partialSum univ f x = ∑ y, f y := by simp [partialSum]

private theorem partialSum_nonneg (s : Finset E) (f : (E → X) → ℝ) (x : E → X) :
    0 ≤ partialSum s (fun y ↦ f y ^ 2) x :=
  sum_nonneg fun _ _ ↦ by split <;> positivity

private theorem partialSum_insert (s : Finset E) {e : E} (he : e ∉ s)
    (f : (E → X) → ℝ) (x : E → X) :
    partialSum (insert e s) f x = ∑ t : X, partialSum s f (Function.update x e t) := by
  unfold partialSum
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have h (t : X) : (∀ i ∉ s, y i = Function.update x e t i) ↔
      y e = t ∧ ∀ i ∉ insert e s, y i = x i := by
    constructor
    · intro hy
      refine ⟨by simpa using hy e he, fun i hi ↦ ?_⟩
      rw [mem_insert, not_or] at hi
      rw [hy i hi.2, Function.update_of_ne hi.1]
    · rintro ⟨hy, hx⟩ i hi
      by_cases hie : i = e
      · subst i; rw [Function.update_self, hy]
      · rw [Function.update_of_ne hie, hx i (by simp [hie, hi])]
  simp only [h, ite_and, Fintype.sum_ite_eq]

omit [DecidableEq X] in
private theorem sum_prod_two {u v : V} (huv : u ≠ v) (H : V → X → ℝ) (K : V → ℝ)
    (hk : ∀ w, 0 ≤ K w) (hu : ∑ t, H u t ^ 2 = K u ^ 2) (hv : ∑ t, H v t ^ 2 = K v ^ 2)
    (hr : ∀ w, w ≠ u → w ≠ v → ∀ t, H w t = K w) :
    ∑ t, ∏ w, H w t ≤ ∏ w, K w := by
  classical
  let R := (univ.erase u).erase v
  have h (t : X) : ∏ w, H w t = H u t * H v t * ∏ w ∈ R, K w := by
    rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ _
      (mem_erase.mpr ⟨huv.symm, mem_univ v⟩), ← mul_assoc]
    exact congrArg (_ * ·) (prod_congr rfl fun w hw ↦
      hr w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1 t)
  simp_rw [h]
  rw [← sum_mul]
  have hs := Real.sum_mul_le_sqrt_mul_sqrt univ (H u) (H v)
  rw [hu, hv, Real.sqrt_sq (hk u), Real.sqrt_sq (hk v)] at hs
  refine (mul_le_mul_of_nonneg_right hs (prod_nonneg fun _ _ ↦ hk _)).trans_eq ?_
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
    mul_prod_erase _ _ (mem_univ u)]

section OneVertex

variable {A : Type*} [Fintype A] [DecidableEq A]

private def ports (s : Finset E) (q : A → E) := univ.filter (fun i ↦ q i ∈ s)

private noncomputable def localNorm (q : A → E) (f : (A → X) → ℝ)
    (s : Finset E) (x : E → X) : ℝ :=
  Real.sqrt (partialSum (ports s q) (fun z ↦ f z ^ 2) (x ∘ q))

omit [Fintype E] in
private theorem localNorm_end (q : A → E) (f : (A → X) → ℝ) {e : E} {i : A}
    (hq : ∀ a, q a = e ↔ a = i) (s : Finset E) (he : e ∉ s) (x : E → X) :
    ∑ t, localNorm q f s (Function.update x e t) ^ 2 = localNorm q f (insert e s) x ^ 2 := by
  have hs : ports (insert e s) q = insert i (ports s q) := by
    ext a
    simp [ports, hq]
  have hi : i ∉ ports s q := by simp [ports, (hq i).mpr rfl, he]
  have hx (t : X) : Function.update x e t ∘ q = Function.update (x ∘ q) i t := by
    funext a
    simp only [Function.comp_apply, Function.update_apply, hq]
  simp only [localNorm, Real.sq_sqrt (partialSum_nonneg _ _ _)]
  simp only [hs, partialSum_insert _ hi, hx]

omit [Fintype E] in
private theorem localNorm_other (q : A → E) (f : (A → X) → ℝ) {e : E} (hq : ∀ a, q a ≠ e)
    (s : Finset E) (x : E → X) (t : X) :
    localNorm q f s (Function.update x e t) = localNorm q f (insert e s) x := by
  have hs : ports (insert e s) q = ports s q := by ext a; simp [ports, hq]
  have hx : Function.update x e t ∘ q = x ∘ q := by
    funext a
    exact Function.update_of_ne (hq a) t x
  rw [localNorm, localNorm, hs, hx]

end OneVertex

private theorem partial_bound (p : (v : V) → P v → E) (hp : TwoEnds p)
    (f : (v : V) → (P v → X) → ℝ) (s : Finset E) (x : E → X) :
    partialSum s (fun y ↦ ∏ w, f w (y ∘ p w)) x ≤ ∏ w, localNorm (p w) (f w) s x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he (v : V) : ports ∅ (p v) = ∅ := by simp [ports]
    simp only [localNorm, he, partialSum_empty, Real.sqrt_sq_eq_abs, ← abs_prod]
    exact le_abs_self _
  | @insert e s he ih =>
    rw [partialSum_insert s he]
    refine (sum_le_sum fun t _ ↦ ih (Function.update x e t)).trans ?_
    obtain ⟨u, i, v, j, huv, h⟩ := hp e
    refine sum_prod_two huv (fun w t ↦ localNorm (p w) (f w) s (Function.update x e t))
      _ (fun _ ↦ Real.sqrt_nonneg _) ?_ ?_ ?_
    · exact localNorm_end _ _ (i := i) (fun a ↦ by simp [h, Sigma.mk.injEq, huv]) _ he _
    · exact localNorm_end _ _ (i := j) (fun a ↦ by simp [h, Sigma.mk.injEq, huv.symm]) _ he _
    · intro w hu hv t
      exact localNorm_other _ _ (fun a ↦ by simp [h, Sigma.mk.injEq, hu, hv]) _ _ t

omit [DecidableEq X] in
/-- **Cauchy–Schwarz on a graph**: if every edge joins two different vertices, the absolute value
of the contraction of the tensors `f v` over all edges is at most the product of their Euclidean
norms. -/
theorem abs_sum_prod_le (p : (v : V) → P v → E) (hp : TwoEnds p)
    (f : (v : V) → (P v → X) → ℝ) :
    |∑ y : E → X, ∏ w, f w (y ∘ p w)| ≤
      ∏ w, Real.sqrt (∑ z : P w → X, f w z ^ 2) := by
  classical
  by_cases hx : Nonempty (E → X)
  case neg =>
    have : IsEmpty (E → X) := not_nonempty_iff.mp hx
    rw [Fintype.sum_empty, abs_zero]
    exact prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h := partial_bound p hp (fun w z ↦ |f w z|) univ hx.some
  have he (v : V) : ports univ (p v) = univ := by simp [ports]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [localNorm, he, partialSum_univ, sq_abs, abs_prod] using h

end LGT.GraphCauchySchwarz
