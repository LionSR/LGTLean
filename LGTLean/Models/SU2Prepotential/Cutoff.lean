/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Prepotential.Defs
import LGTLean.Net.Leakage.Window

/-!
# The prepotential bosons of one end of a link, with and without a cutoff

In the prepotential formulation of an `SU(2)` lattice gauge theory each end of a link carries two
bosons `a₁`, `a₂`, and the link operator of the simulation is the product `W_L W_R` of two matrices,
one for each end, `W_L = [[a†₁, -a₂], [a†₂, a₁]]` and `W_R` the transpose of the same matrix in the
bosons of the other end. Their rows and columns satisfy
```
W_L W_L† = N_L + 1,    W_R† W_R = N_R + 1,
```
with `N` the number of bosons at the end (`LGT.Boson.sum_doublet_mul_doubletDag`,
`LGT.Boson.sum_doubletDag_mul_doublet`, `LGT.PrepotentialLattice.WL_mul_WLdag`,
`LGT.PrepotentialLattice.WRdag_mul_WR`).

The operators are unbounded. With the cutoff `N ≤ M` the two bosons have finitely many states, and
an operator is replaced by its matrix elements between them (`LGT.Boson.trunc`). The cutoff is
invariant under the rotations of the two bosons. Since `W` changes the number of bosons by one, both
identities hold after the truncation on the states with `N < M`
(`LGT.Boson.sum_truncDoublet_mul_truncDoubletDag`,
`LGT.Boson.sum_truncDoubletDag_mul_truncDoublet`), where the truncated operators agree with the
untruncated ones (`LGT.Boson.truncDoublet_single`).

Source: arXiv:1211.2241, `YM1d.tex`, lines 150–167 (the prepotential representation of the link
variable) and 291 (`W_L = √(N_L + 1) U_L` and `W_R = U_R √(N_R + 1)`). The cutoff is ours.

## Main definitions

* `LGT.Boson.doublet`, `LGT.Boson.doubletDag` — the matrix `W` of two bosons and its adjoint.
* `LGT.Boson.trunc` — the truncation to `N ≤ M`.
* `LGT.Boson.belowProj` — the projection onto `N < M`.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

namespace Boson

/-! ### The matrix of two bosons -/

section Doublet

variable {ι : Type*} [DecidableEq ι] (m : Fin 2 → ι)

/-- `W = [[a†₁, -a₂], [a†₂, a₁]]` for the bosons `a₁`, `a₂` of the modes `m 0`, `m 1`. -/
def doublet : Matrix (Fin 2) (Fin 2) (Module.End ℂ (Fock ι)) :=
  !![cr (m 0), -an (m 1); cr (m 1), an (m 0)]

/-- `W† = [[a₁, a₂], [-a†₂, a†₁]]`. -/
def doubletDag : Matrix (Fin 2) (Fin 2) (Module.End ℂ (Fock ι)) :=
  !![an (m 0), an (m 1); -cr (m 1), cr (m 0)]

omit [DecidableEq ι] in
/-- The number of bosons plus one. -/
private theorem num_add_diagEnd (i j : ι) :
    num i + diagEnd (fun n ↦ (n j : ℂ) + 1) = diagEnd fun n ↦ (n i : ℂ) + n j + 1 := by
  rw [num, ← diagEnd_add]
  congr 1
  funext n
  exact (add_assoc _ _ _).symm

variable {m}

/-- **`W W† = N + 1`** for two different modes. -/
theorem sum_doublet_mul_doubletDag (hm : m 0 ≠ m 1) (i j : Fin 2) :
    ∑ k, doublet m i k * doubletDag m k j =
      if i = j then diagEnd fun n ↦ (n (m 0) : ℂ) + n (m 1) + 1 else 0 := by
  have h1 := num_add_diagEnd (m 0) (m 1)
  have h2 := num_add_diagEnd (m 1) (m 0)
  have h3 : (fun n : ι → ℕ ↦ (n (m 1) : ℂ) + n (m 0) + 1) = fun n ↦ (n (m 0) : ℂ) + n (m 1) + 1 :=
    funext fun n ↦ by ring
  rw [h3] at h2
  fin_cases i <;> fin_cases j <;>
    simp [doublet, doubletDag, Fin.sum_univ_two, cr_mul_an, an_mul_cr, h1, h2,
      an_mul_cr_of_ne hm, an_mul_cr_of_ne hm.symm]

/-- **`Σ_k W†_{ki} W_{jk} = (N + 1) δ_{ij}`** for two different modes: `W_R† W_R = N_R + 1` for the
transposed matrix `W_R`. -/
theorem sum_doubletDag_mul_doublet (hm : m 0 ≠ m 1) (i j : Fin 2) :
    ∑ k, doubletDag m k i * doublet m j k =
      if i = j then diagEnd fun n ↦ (n (m 0) : ℂ) + n (m 1) + 1 else 0 := by
  have h1 := num_add_diagEnd (m 0) (m 1)
  have h2 := num_add_diagEnd (m 1) (m 0)
  have h3 : (fun n : ι → ℕ ↦ (n (m 1) : ℂ) + n (m 0) + 1) = fun n ↦ (n (m 0) : ℂ) + n (m 1) + 1 :=
    funext fun n ↦ by ring
  rw [h3] at h2
  rw [add_comm] at h1 h2
  fin_cases i <;> fin_cases j <;>
    simp [doublet, doubletDag, Fin.sum_univ_two, cr_mul_an, an_mul_cr, h1, h2,
      an_mul_cr_of_ne hm, an_mul_cr_of_ne hm.symm]

end Doublet

/-! ### The cutoff -/

section Cutoff

/-- The occupation numbers of two bosons with at most `M` bosons in total. -/
abbrev BelowCutoff (M : ℕ) : Type := {n : Fin 2 → ℕ // n 0 + n 1 ≤ M}

instance (M : ℕ) : Fintype (BelowCutoff M) :=
  Fintype.ofInjective
    (fun n i ↦ ⟨n.val i, by
      have := n.property
      fin_cases i <;> simp <;> omega⟩ : BelowCutoff M → Fin 2 → Fin (M + 1))
    fun n n' h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))

instance (M : ℕ) : Inhabited (BelowCutoff M) := ⟨⟨0, M.zero_le⟩⟩

/-- **The truncation of an operator of two bosons to at most `M` bosons**: its matrix elements
between the states with `N ≤ M`. -/
def trunc (M : ℕ) (X : Module.End ℂ (Fock (Fin 2))) : Module.End ℂ (BelowCutoff M →₀ ℂ) :=
  windowEnd Finsupp.basisSingleOne (fun n ↦ n 0 + n 1 ≤ M) X

theorem trunc_single_apply (M : ℕ) (X : Module.End ℂ (Fock (Fin 2))) (y x : BelowCutoff M) :
    trunc M X (Finsupp.single y 1) x = X (Finsupp.single y.val 1) x.val := by
  simpa [trunc] using windowEnd_apply (b := Finsupp.basisSingleOne) X y x

theorem trunc_diagEnd (M : ℕ) (f : (Fin 2 → ℕ) → ℂ) :
    trunc M (diagEnd f) = diagEnd fun n ↦ f n.val := by
  refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring (Finsupp.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, trunc_single_apply, diagEnd_single,
    Finsupp.single_apply, Subtype.ext_iff]

theorem trunc_mul {M : ℕ} {X Y : Module.End ℂ (Fock (Fin 2))}
    (h : ∀ y : Fin 2 → ℕ, y 0 + y 1 ≤ M → ∀ x, Y (Finsupp.single y 1) x ≠ 0 → x 0 + x 1 ≤ M) :
    trunc M (X * Y) = trunc M X * trunc M Y :=
  windowEnd_mul fun q i _ hq _ hi hY ↦ absurd (h q hq i (by simpa using hY)) hi

/-- **The projection onto the states with less than `M` bosons.** -/
def belowProj (M : ℕ) : Module.End ℂ (Fock (Fin 2)) :=
  diagEnd fun n ↦ if n 0 + n 1 < M then 1 else 0

/-- **On the states with less than `M` bosons a truncated operator that adds at most one boson
composes as the untruncated one.** -/
theorem trunc_mul_trunc_mul_belowProj {M : ℕ} {X Y : Module.End ℂ (Fock (Fin 2))}
    (h : ∀ y x : Fin 2 → ℕ, Y (Finsupp.single y 1) x ≠ 0 → x 0 + x 1 ≤ y 0 + y 1 + 1) :
    trunc M X * trunc M Y * trunc M (belowProj M) = trunc M (X * Y * belowProj M) := by
  have h1 : ∀ y x : Fin 2 → ℕ, belowProj M (Finsupp.single y 1) x ≠ 0 →
      x = y ∧ y 0 + y 1 < M := fun y x hx ↦ by
    rw [belowProj, diagEnd_single, Finsupp.single_apply] at hx
    split_ifs at hx with h2 h3
    · exact ⟨h2.symm, h3⟩
    · simp at hx
    · simp at hx
  rw [mul_assoc, mul_assoc, ← trunc_mul fun y hy x hx ↦ (h1 y x hx).1 ▸ hy]
  refine (trunc_mul ?_).symm
  intro y _ x hx
  rw [mul_apply_eq_comp, belowProj, diagEnd_single, mul_one] at hx
  by_cases h3 : y 0 + y 1 < M
  · rw [ite_eq_left h3] at hx
    exact (h y x hx).trans h3
  · rw [ite_eq_right h3, Finsupp.single_zero, map_zero] at hx
    exact absurd rfl hx

private theorem add_e_sum (i : Fin 2) (n : Fin 2 → ℕ) :
    (n + e i) 0 + (n + e i) 1 = n 0 + n 1 + 1 := by
  fin_cases i <;> simp [e] <;> omega

private theorem sub_e_sum (i : Fin 2) (n : Fin 2 → ℕ) :
    (n - e i) 0 + (n - e i) 1 ≤ n 0 + n 1 :=
  add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)

private theorem cr_raise (i : Fin 2) (y x : Fin 2 → ℕ) (h : cr i (Finsupp.single y 1) x ≠ 0) :
    x 0 + x 1 ≤ y 0 + y 1 + 1 := by
  rw [cr_single, Finsupp.single_apply] at h
  split_ifs at h with h1
  · rw [← h1, add_e_sum]
  · exact absurd rfl h

private theorem an_raise (i : Fin 2) (y x : Fin 2 → ℕ) (h : an i (Finsupp.single y 1) x ≠ 0) :
    x 0 + x 1 ≤ y 0 + y 1 := by
  rw [an_single, Finsupp.single_apply] at h
  split_ifs at h with h1
  · rw [← h1]
    exact sub_e_sum i y
  · exact absurd rfl h

private theorem doublet_raise (i k : Fin 2) (y x : Fin 2 → ℕ)
    (h : doublet id i k (Finsupp.single y 1) x ≠ 0) : x 0 + x 1 ≤ y 0 + y 1 + 1 := by
  fin_cases i <;> fin_cases k <;>
    simp only [doublet, id, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, LinearMap.neg_apply,
      Finsupp.neg_apply, ne_eq, neg_eq_zero] at h
  exacts [cr_raise _ _ _ h, (an_raise _ _ _ h).trans (Nat.le_succ _), cr_raise _ _ _ h,
    (an_raise _ _ _ h).trans (Nat.le_succ _)]

private theorem doubletDag_raise (i k : Fin 2) (y x : Fin 2 → ℕ)
    (h : doubletDag id i k (Finsupp.single y 1) x ≠ 0) : x 0 + x 1 ≤ y 0 + y 1 + 1 := by
  fin_cases i <;> fin_cases k <;>
    simp only [doubletDag, id, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, LinearMap.neg_apply,
      Finsupp.neg_apply, ne_eq, neg_eq_zero] at h
  exacts [(an_raise _ _ _ h).trans (Nat.le_succ _), (an_raise _ _ _ h).trans (Nat.le_succ _),
    cr_raise _ _ _ h, cr_raise _ _ _ h]

/-- The truncated `W`. -/
def truncDoublet (M : ℕ) : Matrix (Fin 2) (Fin 2) (Module.End ℂ (BelowCutoff M →₀ ℂ)) :=
  (doublet id).map (trunc M)

/-- The truncated `W†`. -/
def truncDoubletDag (M : ℕ) : Matrix (Fin 2) (Fin 2) (Module.End ℂ (BelowCutoff M →₀ ℂ)) :=
  (doubletDag id).map (trunc M)

/-- The projection onto the states with less than `M` bosons among those with at most `M`. -/
def truncBelowProj (M : ℕ) : Module.End ℂ (BelowCutoff M →₀ ℂ) :=
  diagEnd fun n ↦ if n.val 0 + n.val 1 < M then 1 else 0

/-- **On the states with less than `M` bosons the truncated `W` is `W`.** -/
theorem truncDoublet_single {M : ℕ} (i k : Fin 2) (y : BelowCutoff M) (hy : y.val 0 + y.val 1 < M) :
    (truncDoublet M i k (Finsupp.single y 1)).mapDomain Subtype.val =
      doublet id i k (Finsupp.single y.val 1) := by
  refine Finsupp.ext fun x ↦ ?_
  by_cases hx : x 0 + x 1 ≤ M
  · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨x, hx⟩).trans
      (trunc_single_apply M _ y ⟨x, hx⟩)
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨z, rfl⟩; exact hx z.property)]
    by_contra h
    exact hx ((doublet_raise i k y.val x (Ne.symm h)).trans hy)

private theorem trunc_sum_mul {M : ℕ} {X Y : Fin 2 → Module.End ℂ (Fock (Fin 2))} {p : Prop}
    [Decidable p]
    (hY : ∀ k, ∀ y x : Fin 2 → ℕ, Y k (Finsupp.single y 1) x ≠ 0 → x 0 + x 1 ≤ y 0 + y 1 + 1)
    (h : ∑ k, X k * Y k = if p then diagEnd fun n ↦ (n 0 : ℂ) + n 1 + 1 else 0) :
    (∑ k, trunc M (X k) * trunc M (Y k)) * truncBelowProj M =
      if p then (diagEnd fun n ↦ (n.val 0 : ℂ) + n.val 1 + 1) * truncBelowProj M else 0 := by
  have h0 : truncBelowProj M = trunc M (belowProj M) :=
    (trunc_diagEnd M fun n ↦ if n 0 + n 1 < M then 1 else 0).symm
  rw [h0, sum_mul, sum_congr rfl fun k _ ↦ trunc_mul_trunc_mul_belowProj (X := X k) (hY k)]
  have h1 : ∑ k, trunc M (X k * Y k * belowProj M) =
      trunc M ((∑ k, X k * Y k) * belowProj M) := by
    rw [sum_mul]
    exact (windowEnd_sum _ _).symm
  rw [h1, h]
  split_ifs
  · rw [belowProj, diagEnd_mul, trunc_diagEnd, trunc_diagEnd, diagEnd_mul]
    rfl
  · rw [zero_mul]
    exact Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring (Finsupp.ext fun x ↦ by
      simp [trunc_single_apply])

/-- **`W W† = N + 1` below the cutoff.** -/
theorem sum_truncDoublet_mul_truncDoubletDag (M : ℕ) (i j : Fin 2) :
    (∑ k, truncDoublet M i k * truncDoubletDag M k j) * truncBelowProj M =
      if i = j then (diagEnd fun n ↦ (n.val 0 : ℂ) + n.val 1 + 1) * truncBelowProj M else 0 :=
  trunc_sum_mul (fun k ↦ doubletDag_raise k j)
    (sum_doublet_mul_doubletDag (m := id) (by decide) i j)

/-- **`Σ_k W†_{ki} W_{jk} = (N + 1) δ_{ij}` below the cutoff.** -/
theorem sum_truncDoubletDag_mul_truncDoublet (M : ℕ) (i j : Fin 2) :
    (∑ k, truncDoubletDag M k i * truncDoublet M j k) * truncBelowProj M =
      if i = j then (diagEnd fun n ↦ (n.val 0 : ℂ) + n.val 1 + 1) * truncBelowProj M else 0 :=
  trunc_sum_mul (fun k ↦ doublet_raise j k)
    (sum_doubletDag_mul_doublet (m := id) (by decide) i j)

private theorem star_sq (x : ℕ) : star (sq x) = sq x :=
  Complex.conj_ofReal _

private theorem cr_single_apply_eq_star (i : Fin 2) (x y : Fin 2 → ℕ) :
    cr i (Finsupp.single y 1) x = star (an i (Finsupp.single x 1) y) := by
  rw [cr_apply, an_single, Finsupp.single_apply, Finsupp.single_apply, mul_one]
  by_cases h0 : x i = 0
  · simp [h0]
  · by_cases h : y = x - e i
    · simp [h, star_sq]
    · simp [h, Ne.symm h]

/-- **`W†` is the adjoint of `W`** in the basis of the occupation numbers, also truncated. -/
theorem truncDoubletDag_single_apply (M : ℕ) (i k : Fin 2) (x y : BelowCutoff M) :
    truncDoubletDag M k i (Finsupp.single y 1) x =
      star (truncDoublet M i k (Finsupp.single x 1) y) := by
  change trunc M _ _ _ = star (trunc M _ _ _)
  rw [trunc_single_apply, trunc_single_apply]
  fin_cases i <;> fin_cases k <;>
    simp [doublet, doubletDag, cr_single_apply_eq_star]

theorem trunc_neg (M : ℕ) (X : Module.End ℂ (Fock (Fin 2))) : trunc M (-X) = -trunc M X := by
  rw [← neg_one_smul ℂ X, ← neg_one_smul ℂ (trunc M X)]
  exact windowEnd_smul _ _

/-- The truncated `a†_i` is the adjoint of the truncated `a_i`. -/
theorem trunc_cr_single_apply (M : ℕ) (i : Fin 2) (x y : BelowCutoff M) :
    trunc M (cr i) (Finsupp.single y 1) x = star (trunc M (an i) (Finsupp.single x 1) y) := by
  rw [trunc_single_apply, trunc_single_apply, cr_single_apply_eq_star]

/-- `a†_i a_i = n_i` after the truncation. -/
theorem trunc_cr_mul_trunc_an (M : ℕ) (i : Fin 2) :
    trunc M (cr i) * trunc M (an i) = diagEnd fun n ↦ (n.val i : ℂ) := by
  rw [← trunc_mul fun y hy x hx ↦ (an_raise i y x hx).trans hy, cr_mul_an, num, trunc_diagEnd]

end Cutoff

end Boson

namespace PrepotentialLattice

variable {E : Type*} [DecidableEq E]

theorem WL_eq_doublet (f : E) : WL f = Boson.doublet fun i ↦ (f, false, i) := rfl

theorem WR_eq_doublet (f : E) : WR f = (Boson.doublet fun i ↦ (f, true, i))ᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- **`W_L W_L† = N_L + 1`.** -/
theorem WL_mul_WLdag (f : E) :
    WL f * WLdag f = diagonal fun _ ↦ weight (fun N ↦ (N : ℂ) + 1) f false := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, diagonal_apply]
  refine (Boson.sum_doublet_mul_doubletDag (m := fun i ↦ ((f, false, i) : Mode E))
    (by simp) i j).trans ?_
  simp [weight, endNumber]

/-- **`W_R† W_R = N_R + 1`.** -/
theorem WRdag_mul_WR (f : E) :
    WRdag f * WR f = diagonal fun _ ↦ weight (fun N ↦ (N : ℂ) + 1) f true := by
  have h : WRdag f = (Boson.doubletDag fun i ↦ ((f, true, i) : Mode E))ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, diagonal_apply, h, WR_eq_doublet]
  refine (Boson.sum_doubletDag_mul_doublet (m := fun i ↦ ((f, true, i) : Mode E))
    (by simp) i j).trans ?_
  simp [weight, endNumber]

end PrepotentialLattice

end LGT
