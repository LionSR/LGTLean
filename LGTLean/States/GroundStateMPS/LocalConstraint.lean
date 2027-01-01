/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Local constraints on matrix product states

The restriction of a matrix product state to the configurations that satisfy a family of local
constraints is again a matrix product state. The constraints are given by their indicator `W`, a
function on the configurations of the chain, and the bond dimension is multiplied by the number `F`
of messages that the sites to the left of a cut have to send to the sites to its right for the
constraints to be checked:

* if across every cut `W(x) = a(x_<) b(σ(x_<), x_>)` with a label `σ(x_<) ∈ {1, …, F}` of the
  configuration `x_<` to the left of the cut, then `W` is a matrix product state of bond dimension
  `F` (`LGT.GroundStateMPS.isOpenMPS_of_cut_label`);
* the pointwise product of matrix product states of bond dimensions `F` and `D` is one of bond
  dimension `F D` (`TNLean.MPS.AreaLaw.IsOpenMPS.mul`), since across each cut its coefficient matrix
  is a submatrix of the Kronecker product of the two coefficient matrices.

For Gauss' law of a one-dimensional lattice gauge theory the label is the flux on the link that has
just been passed, so that the projection to the gauge-invariant subspace multiplies the bond
dimension by the number of values of the flux. The projection preserves the matrix product form
exactly.

The statements mention no gauge theory; they move to TNLean.

## Main results

* `TNLean.MPS.AreaLaw.IsOpenMPS.mul` — **the pointwise product of matrix product states**.
* `TNLean.MPS.AreaLaw.IsOpenMPS.comp_site` — relabelling the basis at every site.
* `LGT.GroundStateMPS.isOpenMPS_of_cut_label` — a function whose cuts are labelled by `F` messages.
* `LGT.GroundStateMPS.isOpenMPS_of_prevLabel` — products of local weights that read one label of the
  preceding site.
-/

open Matrix
open ManyBody (cutMatrix interval mem_interval cutEquiv)
open scoped Kronecker

namespace TNLean.MPS.AreaLaw

variable {N q q' D F : ℕ}

/-- **The pointwise product of two matrix product states** of bond dimensions `F` and `D` is a
matrix product state of bond dimension `F D`. -/
theorem IsOpenMPS.mul {φ ψ : (Fin N → Fin q) → ℂ} (hφ : IsOpenMPS N q F φ)
    (hψ : IsOpenMPS N q D ψ) : IsOpenMPS N q (F * D) fun x ↦ φ x * ψ x := by
  refine isOpenMPS_of_internal_cutMatrix_rank_le (WithLp.toLp 2 fun x ↦ φ x * ψ x)
    fun k hk0 hkN ↦ ?_
  have h : cutMatrix (interval N 0 k) (WithLp.toLp 2 fun x ↦ φ x * ψ x).ofLp =
      (cutMatrix (interval N 0 k) φ ⊗ₖ cutMatrix (interval N 0 k) ψ).submatrix
        (fun a ↦ (a, a)) fun b ↦ (b, b) := rfl
  rw [h]
  refine (rank_submatrix_le_of_finite_width _ _ _).trans ?_
  rw [rank_kronecker]
  exact Nat.mul_le_mul (hφ.rank_cutMatrix_le (ψ := WithLp.toLp 2 φ) hk0 hkN)
    (hψ.rank_cutMatrix_le (ψ := WithLp.toLp 2 ψ) hk0 hkN)

/-- **Reading a matrix product state through maps of the local basis**, one map at every site, gives
a matrix product state with the same bond dimension. -/
theorem IsOpenMPS.comp_site {ψ : (Fin N → Fin q') → ℂ} (hψ : IsOpenMPS N q' D ψ)
    (g : Fin N → Fin q → Fin q') : IsOpenMPS N q D fun x ↦ ψ fun v ↦ g v (x v) := by
  refine isOpenMPS_of_internal_cutMatrix_rank_le (WithLp.toLp 2 fun x ↦ ψ fun v ↦ g v (x v))
    fun k hk0 hkN ↦ ?_
  have h : cutMatrix (interval N 0 k) (WithLp.toLp 2 fun x ↦ ψ fun v ↦ g v (x v)).ofLp =
      (cutMatrix (interval N 0 k) ψ).submatrix (fun a v ↦ g v (a v)) fun b v ↦ g v (b v) := by
    ext a b
    rw [submatrix_apply, ManyBody.cutMatrix_apply, ManyBody.cutMatrix_apply]
    refine congrArg ψ (funext fun v ↦ ?_)
    by_cases hv : v ∈ interval N 0 k
    · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hv, ManyBody.cutEquiv_symm_apply_mem _ _ hv]
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hv,
        ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]
  rw [h]
  exact (rank_submatrix_le_of_finite_width _ _ _).trans
    (hψ.rank_cutMatrix_le (ψ := WithLp.toLp 2 ψ) hk0 hkN)

end TNLean.MPS.AreaLaw

namespace LGT

namespace GroundStateMPS

open TNLean.MPS.AreaLaw

variable {N q F : ℕ}

/-- **A function whose cuts are labelled by `F` messages is a matrix product state** of bond
dimension `F`. For the cut after the first `k` sites, `0 < k < N`, let
`W(x) = a(x) b(σ(x), x)`, where `a(x)` and the label `σ(x) ∈ {1, …, F}` read the first `k` sites
only, and `b(f, x)` reads the other sites only. Then `W` is a matrix product state of bond dimension
`F`. For the indicator of a family of local constraints, `a` checks the constraints on the left of
the cut and `b` those that remain, given the label. -/
theorem isOpenMPS_of_cut_label {W : (Fin N → Fin q) → ℂ}
    (h : ∀ k, 0 < k → k < N → ∃ (σ : (Fin N → Fin q) → Fin F) (a : (Fin N → Fin q) → ℂ)
      (b : Fin F → (Fin N → Fin q) → ℂ),
      (∀ x y, (∀ v : Fin N, v.val < k → x v = y v) → σ x = σ y ∧ a x = a y) ∧
      (∀ f x y, (∀ v : Fin N, k ≤ v.val → x v = y v) → b f x = b f y) ∧
      ∀ x, W x = a x * b (σ x) x) :
    IsOpenMPS N q F W := by
  refine isOpenMPS_of_internal_cutMatrix_rank_le (WithLp.toLp 2 W) fun k hk0 hkN ↦ ?_
  obtain ⟨σ, a, b, hleft, hright, hW⟩ := h k hk0 hkN
  rcases isEmpty_or_nonempty (Fin N → Fin q) with hemp | ⟨⟨x₀⟩⟩
  · have hzero : cutMatrix (interval N 0 k) (WithLp.toLp 2 W).ofLp = 0 := by
      ext α β
      exact hemp.elim ((cutEquiv (fun _ ↦ Fin q) (interval N 0 k)).symm (α, β))
    rw [hzero, rank_zero]
    exact Nat.zero_le _
  · set E := cutEquiv (fun _ : Fin N ↦ Fin q) (interval N 0 k)
    -- the configurations that agree with `x₀` on one side of the cut
    set xl : ((v : {v : Fin N // v ∈ interval N 0 k}) → Fin q) → Fin N → Fin q :=
      fun α ↦ E.symm (α, (E x₀).2)
    set xr : ((v : {v : Fin N // v ∉ interval N 0 k}) → Fin q) → Fin N → Fin q :=
      fun β ↦ E.symm ((E x₀).1, β)
    have hagl (α β) (v : Fin N) (hv : v.val < k) : E.symm (α, β) v = xl α v := by
      have hv' : v ∈ interval N 0 k := mem_interval.2 ⟨Nat.zero_le _, hv⟩
      exact (ManyBody.cutEquiv_symm_apply_mem _ _ hv').trans
        (ManyBody.cutEquiv_symm_apply_mem _ _ hv').symm
    have hagr (α β) (v : Fin N) (hv : k ≤ v.val) : E.symm (α, β) v = xr β v := by
      have hv' : v ∉ interval N 0 k := fun h ↦ absurd (mem_interval.1 h).2 (not_lt.2 hv)
      exact (ManyBody.cutEquiv_symm_apply_not_mem _ _ hv').trans
        (ManyBody.cutEquiv_symm_apply_not_mem _ _ hv').symm
    have hfac : cutMatrix (interval N 0 k) (WithLp.toLp 2 W).ofLp =
        (Matrix.of fun α (f : Fin F) ↦ if σ (xl α) = f then a (xl α) else 0) *
          Matrix.of fun f β ↦ b f (xr β) := by
      ext α β
      rw [ManyBody.cutMatrix_apply, Matrix.mul_apply]
      simp only [of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change W (E.symm (α, β)) = _
      obtain ⟨h1, h2⟩ := hleft _ _ (hagl α β)
      rw [hW, h1, h2, hright _ _ _ (hagr α β)]
    rw [hfac]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    rw [Fintype.card_fin]

/-- The label written by the site to the left of `v`, none for the first site. -/
def prevLabel (label : Fin N → Fin q → Fin F) (x : Fin N → Fin q) (v : Fin N) : Option (Fin F) :=
  if h : 0 < v.val then some (label ⟨v.val - 1, by omega⟩ (x ⟨v.val - 1, by omega⟩)) else none

/-- **A product of local weights that read one label of the preceding site is a matrix product
state**, with a bond dimension equal to the number of labels. For the indicator of Gauss' law of a
chain the label is the flux on the link that enters the site. -/
theorem isOpenMPS_of_prevLabel {W : (Fin N → Fin q) → ℂ} (label : Fin N → Fin q → Fin F)
    (w : Fin N → Option (Fin F) → Fin q → ℂ)
    (hW : ∀ x, W x = ∏ v, w v (prevLabel label x v) (x v)) : IsOpenMPS N q F W := by
  refine isOpenMPS_of_cut_label fun k hk0 hkN ↦
    ⟨fun x ↦ label ⟨k - 1, by omega⟩ (x ⟨k - 1, by omega⟩),
      fun x ↦ ∏ v ∈ Finset.univ.filter (fun v : Fin N ↦ v.val < k), w v (prevLabel label x v) (x v),
      fun f x ↦ ∏ v ∈ Finset.univ.filter (fun v : Fin N ↦ ¬v.val < k),
        w v (if v.val = k then some f else prevLabel label x v) (x v), ?_, ?_, ?_⟩
  · intro x y h
    refine ⟨congrArg (label _) (h ⟨k - 1, by omega⟩ (Nat.sub_lt hk0 one_pos)),
      Finset.prod_congr rfl fun v hv ↦ ?_⟩
    have hv' : v.val < k := (Finset.mem_filter.1 hv).2
    rw [h v hv']
    congr 1
    rw [prevLabel, prevLabel]
    split_ifs with h0
    · rw [h ⟨v.val - 1, by omega⟩ (by simp only; omega)]
    · rfl
  · intro f x y h
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hv' : k ≤ v.val := not_lt.1 (Finset.mem_filter.1 hv).2
    rw [h v hv']
    congr 1
    split_ifs with hvk
    · rfl
    · rw [prevLabel, prevLabel]
      split_ifs with h0
      · rw [h ⟨v.val - 1, by omega⟩ (by simp only; omega)]
      · rfl
  · intro x
    rw [hW, ← Finset.prod_filter_mul_prod_filter_not Finset.univ fun v : Fin N ↦ v.val < k]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs with hvk
    · subst hvk
      rw [prevLabel, dite_eq_left hk0]
    · rfl

end GroundStateMPS

end LGT
