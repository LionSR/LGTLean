/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Twirl
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import TNLean.MPS.Tensor.OpenMPS.SupportedCutRank

/-!
# The projection of a matrix product state onto the vectors fixed by local symmetries

Let `U_{v,g}` be matrices on a chain, where `U_{v,g}` acts on the site `v` and on the site to its
left, the matrices for different `v` commute, and the adjoint of `U_{v,g}` is of the form
`U_{v,g'}`. An example is a lattice gauge theory in one space dimension, where a gauge
transformation at the vertex `v` acts on the matter at `v` and on the two links that end at `v`, and
the link to the right of a vertex belongs to its site.

The orthogonal projection `P` onto the vectors that all `U_{v,g}` fix is the product of the
projections for the vertices to the left of a cut, at the cut, and to the right of it. The first and
the last act on one side of the cut, and the second acts on the two sites next to it. Hence `P`
multiplies the Schmidt rank across a cut by at most `q²`, `q` the dimension of a site, and `P Ψ` is
a matrix product state of bond dimension `q² D` if `Ψ` is one of bond dimension `D`
(`LGT.GroundStateMPS.isOpenMPS_starProjection_fixedVectors`). The symmetries need not be a compact
group: only the commutant of a set of matrices is used.

The statements mention no gauge theory; they move to TNLean. They are the library's own.

## Main definitions

* `LGT.GroundStateMPS.fixedVectors` — the vectors fixed by a set of matrices.
* `LGT.GroundStateMPS.fixedProj` — the orthogonal projection onto them.

## Main results

* `LGT.GroundStateMPS.commute_fixedProj` — the projection is in the bicommutant.
* `LGT.GroundStateMPS.fixedProj_union` — the projection for two commuting sets is the product.
* `LGT.GroundStateMPS.isOpenMPS_starProjection_fixedVectors` — **the projection of a matrix product
  state onto the vectors fixed by local symmetries**.
-/

open Matrix ManyBody TNLean.MPS.AreaLaw
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace GroundStateMPS

/-! ### The vectors fixed by a set of matrices -/

section Fixed

variable {n : Type*} [Fintype n] [DecidableEq n] {𝒰 𝒱 : Set (Matrix n n ℂ)} {A : Matrix n n ℂ}

/-- The vectors that every matrix of a set fixes. -/
def fixedVectors (𝒰 : Set (Matrix n n ℂ)) : Submodule ℂ (EuclideanSpace ℂ n) where
  carrier := {φ | ∀ U ∈ 𝒰, toEuclideanLin U φ = φ}
  zero_mem' _ _ := map_zero _
  add_mem' h1 h2 U hU := by rw [map_add, h1 U hU, h2 U hU]
  smul_mem' c _ h U hU := by rw [map_smul, h U hU]

theorem mem_fixedVectors {φ : EuclideanSpace ℂ n} :
    φ ∈ fixedVectors 𝒰 ↔ ∀ U ∈ 𝒰, toEuclideanLin U φ = φ :=
  Iff.rfl

/-- The orthogonal projection onto the vectors fixed by a set of matrices, as a matrix. -/
def fixedProj (𝒰 : Set (Matrix n n ℂ)) : Matrix n n ℂ :=
  toEuclideanLin.symm ((fixedVectors 𝒰).starProjection : EuclideanSpace ℂ n →ₗ[ℂ] _)

theorem toEuclideanLin_fixedProj (φ : EuclideanSpace ℂ n) :
    toEuclideanLin (fixedProj 𝒰) φ = (fixedVectors 𝒰).starProjection φ := by
  rw [fixedProj, LinearEquiv.apply_symm_apply]
  rfl

theorem toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (φ : EuclideanSpace ℂ n) :
    toEuclideanLin (A * B) φ = toEuclideanLin A (toEuclideanLin B φ) := by
  rw [toLpLin_mul_same]
  rfl

theorem inner_toEuclideanLin (A : Matrix n n ℂ) (φ χ : EuclideanSpace ℂ n) :
    ⟪toEuclideanLin A φ, χ⟫_ℂ = ⟪φ, toEuclideanLin Aᴴ χ⟫_ℂ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- A matrix that commutes with a self-adjoint set commutes with the projection onto the fixed
vectors. -/
theorem commute_fixedProj (hs : ∀ U ∈ 𝒰, Uᴴ ∈ 𝒰) (hA : ∀ U ∈ 𝒰, Commute A U) :
    Commute A (fixedProj 𝒰) := by
  have h1 : ∀ B : Matrix n n ℂ, (∀ U ∈ 𝒰, Commute B U) → ∀ φ ∈ fixedVectors 𝒰,
      toEuclideanLin B φ ∈ fixedVectors 𝒰 := fun B hB φ hφ U hU ↦ by
    rw [← toEuclideanLin_mul_apply, ← (hB U hU).eq, toEuclideanLin_mul_apply, hφ U hU]
  have h2 : ∀ U ∈ 𝒰, Commute Aᴴ U := fun U hU ↦ by
    have h3 := congrArg conjTranspose (hA _ (hs U hU)).eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h3
    exact h3.symm
  refine toEuclideanLin.injective (LinearMap.ext fun φ ↦ ?_)
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_fixedProj,
    toEuclideanLin_fixedProj]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h1 A hA _ (Submodule.starProjection_apply_mem _ _)) fun w hw ↦ ?_).symm
  rw [← map_sub, inner_toEuclideanLin]
  exact Submodule.starProjection_inner_eq_zero _ _ (h1 _ h2 w hw)

theorem fixedVectors_union : fixedVectors (𝒰 ∪ 𝒱) = fixedVectors 𝒰 ⊓ fixedVectors 𝒱 := by
  ext φ
  simp only [mem_fixedVectors, Submodule.mem_inf, Set.mem_union, or_imp, forall_and]

/-- The projection onto the vectors fixed by two commuting self-adjoint sets is the product of the
projections. -/
theorem fixedProj_union (hs : ∀ U ∈ 𝒰, Uᴴ ∈ 𝒰) (hs' : ∀ V ∈ 𝒱, Vᴴ ∈ 𝒱)
    (h : ∀ U ∈ 𝒰, ∀ V ∈ 𝒱, Commute U V) :
    fixedProj (𝒰 ∪ 𝒱) = fixedProj 𝒰 * fixedProj 𝒱 := by
  have h1 : ∀ V ∈ 𝒱, Commute V (fixedProj 𝒰) := fun V hV ↦
    commute_fixedProj hs fun U hU ↦ (h U hU V hV).symm
  have h2 : Commute (fixedProj 𝒰) (fixedProj 𝒱) := commute_fixedProj hs' fun V hV ↦ (h1 V hV).symm
  refine toEuclideanLin.injective (LinearMap.ext fun φ ↦ ?_)
  rw [toEuclideanLin_fixedProj]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [fixedVectors_union]
    refine ⟨?_, ?_⟩
    · rw [toEuclideanLin_mul_apply, toEuclideanLin_fixedProj]
      exact Submodule.starProjection_apply_mem _ _
    · rw [h2.eq, toEuclideanLin_mul_apply, toEuclideanLin_fixedProj]
      exact Submodule.starProjection_apply_mem _ _
  · rw [fixedVectors_union] at hw
    rw [toEuclideanLin_mul_apply, toEuclideanLin_fixedProj, toEuclideanLin_fixedProj,
      ← sub_add_sub_cancel φ ((fixedVectors 𝒱).starProjection φ), inner_add_left,
      Submodule.starProjection_inner_eq_zero _ _ hw.2,
      Submodule.starProjection_inner_eq_zero _ _ hw.1, add_zero]

end Fixed

/-! ### Local symmetries of a chain -/

section Chain

variable {N q D : ℕ}

/-- The projection onto the vectors fixed by matrices that act on a region acts on this region. -/
theorem isSupportedOn_fixedProj {𝒰 : Set (Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)}
    (hs : ∀ U ∈ 𝒰, Uᴴ ∈ 𝒰) {S : Finset (Fin N)}
    (hS : ∀ U ∈ 𝒰, IsSupportedOn (X := fun _ ↦ Fin q) U S) :
    IsSupportedOn (X := fun _ ↦ Fin q) (fixedProj 𝒰) S := by
  refine mem_supportedOperators_iff.1 (mem_supportedOperators_iff_forall_commute.2 fun B hB ↦ ?_)
  exact (commute_fixedProj hs fun U hU ↦ (commute_of_mem_supportedOperators_of_disjoint
    (mem_supportedOperators_iff.2 (hS U hU)) hB disjoint_compl_right).symm).symm

/-- **The projection of a matrix product state onto the vectors fixed by local symmetries** is a
matrix product state with `q²` times the bond dimension. The symmetries `U_{v,g}` act on the site
`v` and on the site to its left, those for different `v` commute, and the adjoint of `U_{v,g}` is
one of the `U_{v,g'}`. -/
theorem isOpenMPS_starProjection_fixedVectors (hq : 1 ≤ q) {Γ : Type*}
    {U : Fin N → Γ → Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ}
    (hU : ∀ v g, IsSupportedOn (X := fun _ ↦ Fin q) (U v g) (interval N (v - 1) (v + 1)))
    (hs : ∀ v g, ∃ g', (U v g)ᴴ = U v g') (hc : ∀ v w, v ≠ w → ∀ g h, Commute (U v g) (U w h))
    {ψ : EuclideanSpace ℂ (Fin N → Fin q)} (hψ : IsOpenMPS N q D fun x ↦ ψ x) :
    IsOpenMPS N q (q ^ 2 * D) fun x ↦
      (fixedVectors (Set.range fun p : Fin N × Γ ↦ U p.1 p.2)).starProjection ψ x := by
  refine isOpenMPS_of_internal_cutMatrix_rank_le _ fun k hk0 hkN ↦ ?_
  set 𝒲 : Set (Fin N) → Set (Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) := fun I ↦
    {M | ∃ v ∈ I, ∃ g, M = U v g} with h𝒲
  have hs' : ∀ I, ∀ M ∈ 𝒲 I, Mᴴ ∈ 𝒲 I := by
    rintro I _ ⟨v, hv, g, rfl⟩
    obtain ⟨g', hg'⟩ := hs v g
    exact ⟨v, hv, g', hg'⟩
  have hc' : ∀ I J : Set (Fin N), Disjoint I J → ∀ M ∈ 𝒲 I, ∀ M' ∈ 𝒲 J, Commute M M' := by
    rintro I J hIJ _ ⟨v, hv, g, rfl⟩ _ ⟨w, hw, h, rfl⟩
    exact hc v w (fun hvw ↦ Set.disjoint_left.1 hIJ hv (hvw ▸ hw)) g h
  have hrange : Set.range (fun p : Fin N × Γ ↦ U p.1 p.2) =
      𝒲 {v | v.val < k} ∪ (𝒲 {v | k < v.val} ∪ 𝒲 {v | v.val = k}) := by
    ext M
    constructor
    · rintro ⟨⟨v, g⟩, rfl⟩
      rcases lt_trichotomy v.val k with h | h | h
      · exact Or.inl ⟨v, h, g, rfl⟩
      · exact Or.inr (Or.inr ⟨v, h, g, rfl⟩)
      · exact Or.inr (Or.inl ⟨v, h, g, rfl⟩)
    · rintro (⟨v, -, g, rfl⟩ | ⟨v, -, g, rfl⟩ | ⟨v, -, g, rfl⟩) <;> exact ⟨(v, g), rfl⟩
  have hun : ∀ I J, 𝒲 I ∪ 𝒲 J = 𝒲 (I ∪ J) := fun I J ↦ by
    ext M
    constructor
    · rintro (⟨v, hv, g, rfl⟩ | ⟨v, hv, g, rfl⟩)
      · exact ⟨v, Or.inl hv, g, rfl⟩
      · exact ⟨v, Or.inr hv, g, rfl⟩
    · rintro ⟨v, hv | hv, g, rfl⟩
      · exact Or.inl ⟨v, hv, g, rfl⟩
      · exact Or.inr ⟨v, hv, g, rfl⟩
  have hprod : fixedProj (Set.range fun p : Fin N × Γ ↦ U p.1 p.2) =
      fixedProj (𝒲 {v | v.val < k}) *
        (fixedProj (𝒲 {v | k < v.val}) * fixedProj (𝒲 {v | v.val = k})) := by
    rw [hrange, fixedProj_union (hs' _) (by rw [hun]; exact hs' _) (by
        rw [hun]
        refine hc' _ _ (Set.disjoint_left.2 fun v hv hv' ↦ ?_)
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hv hv'
        omega),
      fixedProj_union (hs' _) (hs' _) (hc' _ _ (Set.disjoint_left.2 fun v hv hv' ↦ by
        simp only [Set.mem_ofPred_eq] at hv hv'
        omega))]
  -- the supports of the three factors
  have h1 : IsSupportedOn (X := fun _ ↦ Fin q) (fixedProj (𝒲 {v | v.val < k}))
      (interval N 0 k) := isSupportedOn_fixedProj (hs' _) (by
    rintro _ ⟨v, hv, g, rfl⟩
    refine (hU v g).mono fun w hw ↦ ?_
    rw [mem_interval] at hw ⊢
    have : v.val < k := hv
    omega)
  have h2 : IsSupportedOn (X := fun _ ↦ Fin q) (fixedProj (𝒲 {v | k < v.val}))
      (interval N k N) := isSupportedOn_fixedProj (hs' _) (by
    rintro _ ⟨v, hv, g, rfl⟩
    refine (hU v g).mono fun w hw ↦ ?_
    rw [mem_interval] at hw ⊢
    have : k < v.val := hv
    omega)
  have h3 : IsSupportedOn (X := fun _ ↦ Fin q) (fixedProj (𝒲 {v | v.val = k}))
      (interval N (k - 1) (k + 1)) := isSupportedOn_fixedProj (hs' _) (by
    rintro _ ⟨v, hv, g, rfl⟩
    refine (hU v g).mono fun w hw ↦ ?_
    rw [mem_interval] at hw ⊢
    have : v.val = k := hv
    omega)
  rw [← toEuclideanLin_fixedProj, hprod, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  refine (rank_cutMatrix_toEuclideanLin_le_of_subset_interval hq h1 subset_rfl _).trans ?_
  refine (rank_cutMatrix_toEuclideanLin_le_of_disjoint_interval hq h2
    (Finset.disjoint_left.2 fun w hw hw' ↦ ?_) _).trans ?_
  · rw [mem_interval] at hw hw'
    omega
  · refine (rank_cutMatrix_toEuclideanLin_le_pow hq (m := 1) h3 (fun w hw ↦ ?_) hkN _).trans
      (Nat.mul_le_mul_left _ (hψ.rank_cutMatrix_le hk0 hkN))
    rw [mem_interval] at hw ⊢
    omega

end Chain

end GroundStateMPS

end LGT
