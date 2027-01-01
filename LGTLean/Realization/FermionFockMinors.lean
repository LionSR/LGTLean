/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis

/-!
# The matrix of a second quantized linear map

In the occupation basis the matrix entries of the second quantization `Λ(M)` of a matrix `M` are the
minors of `M`. Hence the matrix entries of `g ↦ Λ(D(g))` for a representation `D` are linear
combinations of the minors of `D(g)`. For `D(g) ∈ SL(2, ℂ)` these are `1` and the entries of `D(g)`:
a gauge field coupled to one doublet of virtual fermions occupies only the representations `j = 0`
and `j = 1/2` on a link.

Source: arXiv:1607.08115 (`SU2PEPS.tex`), lines 1034–1064 (the restriction to `j ≤ 1/2`); the
statement for matrices of any size is not in the source.

## Main results

* `LGT.FermionFock.secondQ_basis` — `Λ(M) |S⟩ = Σ_{|T| = |S|} det(M_{T,S}) |T⟩`.
* `LGT.FermionFock.secondQ_mem_span_minors` — every linear functional of `Λ(D(g))` is a linear
  combination of minors of `D(g)`.
* `LGT.FermionFock.secondQ_mem_span_coeff` — **for `D(g)` of size two and determinant one it is a
  linear combination of `1` and the entries of `D(g)`.**
-/

open Finset

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **`Λ(M) |S⟩ = Σ_{|T| = |S|} det(M_{T,S}) |T⟩`** in the occupation basis. -/
theorem secondQ_basis (M : Matrix n n ℂ) (S : Finset n) :
    secondQ M (basis n S) = ∑ T : Set.powersetCard n S.card,
      (M.submatrix (T.val.orderEmbOfFin T.property) (S.orderEmbOfFin rfl)).det • basis n T.val := by
  have h1 : basis n S = ExteriorAlgebra.ιMulti ℂ S.card
      fun i ↦ (Pi.single (S.orderEmbOfFin rfl i) 1 : n → ℂ) := by
    rw [basis_eq, ExteriorAlgebra.ιMulti_apply]
  have h2 : secondQ M (basis n S) = (exteriorPower.ιMulti ℂ S.card
      (fun i a ↦ M a (S.orderEmbOfFin rfl i)) : ExteriorAlgebra ℂ (n → ℂ)) := by
    rw [h1, secondQ_apply, ExteriorAlgebra.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe]
    congr 1
    funext i a
    simp
  rw [h2, ← ((Pi.basisFun ℂ n).exteriorPower S.card).sum_repr (exteriorPower.ιMulti ℂ S.card
    fun i a ↦ M a (S.orderEmbOfFin rfl i)), Submodule.coe_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [Submodule.coe_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    basis, ExteriorAlgebra.basis_eq_coe_basis]
  congr 1
  rw [← Matrix.det_transpose]
  rfl

variable {G : Type*} (D : G → Matrix n n ℂ)

/-- **Every linear functional of `Λ(D(g))` is a linear combination of minors of `D(g)`**, with rows
and columns in increasing order. -/
theorem secondQ_mem_span_minors (l : Module.End ℂ (Fock n) →ₗ[ℂ] ℂ) :
    (fun g ↦ l (secondQ (D g))) ∈ Submodule.span ℂ {f : G → ℂ | ∃ (S T : Finset n)
      (h : T.card = S.card),
        f = fun g ↦ ((D g).submatrix (T.orderEmbOfFin h) (S.orderEmbOfFin rfl)).det} := by
  have h (M : Matrix n n ℂ) : secondQ M = ∑ S : Finset n, ∑ T : Set.powersetCard n S.card,
      (M.submatrix (T.val.orderEmbOfFin T.property) (S.orderEmbOfFin rfl)).det •
        ((basis n).coord S).smulRight (basis n T.val) := by
    refine (basis n).ext fun S ↦ ?_
    rw [secondQ_basis, LinearMap.sum_apply, sum_eq_single S]
    · simp [LinearMap.sum_apply]
    · intro S' _ hS
      simp [LinearMap.sum_apply, hS.symm]
    · simp
  have h' : (fun g ↦ l (secondQ (D g))) = ∑ S : Finset n, ∑ T : Set.powersetCard n S.card,
      l (((basis n).coord S).smulRight (basis n T.val)) •
        fun g ↦ ((D g).submatrix (T.val.orderEmbOfFin T.property) (S.orderEmbOfFin rfl)).det := by
    funext g
    rw [h]
    simp [map_sum, Finset.sum_apply, mul_comm]
  rw [h']
  exact Submodule.sum_mem _ fun S _ ↦ Submodule.sum_mem _ fun T _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, T.val, T.property, rfl⟩)

/-- **For matrices `D(g)` of size two and determinant one every linear functional of `Λ(D(g))` is a
linear combination of `1` and the entries `D_{ab}(g)`**: only the representations `j = 0` and
`j = 1/2` occur. Source: arXiv:1607.08115, lines 1034–1064. -/
theorem secondQ_mem_span_coeff (D : G → Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
    (l : Module.End ℂ (Fock (Fin 2)) →ₗ[ℂ] ℂ) :
    (fun g ↦ l (secondQ (D g))) ∈
      Submodule.span ℂ (insert 1 (Set.range fun (p : Fin 2 × Fin 2) (g : G) ↦ D g p.1 p.2)) := by
  refine Submodule.span_le.mpr ?_ (secondQ_mem_span_minors D l)
  rintro _ ⟨S, T, h, rfl⟩
  refine Submodule.subset_span ?_
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨_, rfl⟩
  have key (hS : S.card = k) (hT : T.card = k) : (fun g ↦ ((D g).submatrix (T.orderEmbOfFin hT)
      (S.orderEmbOfFin hS)).det) ∈
        insert 1 (Set.range fun (p : Fin 2 × Fin 2) (g : G) ↦ D g p.1 p.2) := by
    have hk2 : k ≤ 2 := hk ▸ card_finset_fin_le S
    interval_cases k
    · exact Or.inl (funext fun g ↦ Matrix.det_isEmpty)
    · exact Or.inr ⟨(T.orderEmbOfFin hT 0, S.orderEmbOfFin hS 0),
        funext fun g ↦ by rw [Matrix.det_fin_one]; rfl⟩
    · refine Or.inl (funext fun g ↦ ?_)
      have h2 (R : Finset (Fin 2)) (hR : R.card = 2) : ⇑(R.orderEmbOfFin hR) = id :=
        (orderEmbOfFin_unique hR (fun x ↦ by
          rw [(card_eq_iff_eq_univ R).mp hR]; exact mem_univ _) strictMono_id).symm
      rw [h2, h2, Matrix.submatrix_id_id, hD]
      rfl
  subst hk
  exact key rfl h

end FermionFock

end LGT

end
