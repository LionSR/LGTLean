/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactConvolution
import LGTLean.Realization.CompactSchur

/-!
# The Peter–Weyl theorem for compact groups

Let `G` be a compact group with Haar measure `μ` of total mass one. "The irreducible
representations `j`" of the sources (arXiv:1409.3085v2, lines 76–101) are a family `D^j` of
continuous unitary irreducible matrix representations of `G`, pairwise inequivalent, such that
every continuous unitary irreducible matrix representation of `G` is equivalent to one of them
(`LGT.CompactGroup.IrrepFamily`). This file proves that such a family exists
(`LGT.CompactGroup.dualFamily`) and that **its matrix coefficients span a dense subspace of
`L²(G)`** (`LGT.CompactGroup.IrrepFamily.orthogonal_coeffSpanL2`). The orthonormal basis and the
unitary transform of the link space are in `LGTLean/Realization/CompactFourier.lean`.

The proof reduces to finite-dimensional right invariant subspaces of `L²(G)`
(`LGT.CompactGroup.orthogonal_eq_bot_of_forall`), the analytic step. A finite-dimensional invariant
subspace of any unitary representation splits into irreducible ones, by induction on the dimension
and orthogonal complements, and the matrix coefficients of an irreducible one are combinations of
those of the equivalent `D^j` (`LGT.CompactGroup.IrrepFamily.exists_mem_coeffSpan`).

Conversely, a family of continuous unitary irreducible pairwise inequivalent representations whose
matrix coefficients span a dense subspace is complete
(`LGT.CompactGroup.exists_equiv_of_orthogonal_eq_bot`), since the coefficients of a further
representation would be orthogonal to all of them. For `SU(2)` density is proved by the
Clebsch–Gordan series and the Stone–Weierstrass theorem
(`LGTLean/Realization/SU2PeterWeylDense.lean`), and gives completeness of the spins.

The group is an arbitrary compact topological group: it need not be a Lie group, have a faithful
representation of finite dimension, or be metrizable. Completeness is asked of unitary
representations only, and then holds for every continuous irreducible representation
(`LGT.CompactGroup.IrrepFamily.exists_equiv`).

This file mentions no gauge theory; it belongs in QICLean, with the orthogonality relations, and
moves there with them.

## Main definitions

* `LGT.CompactGroup.matrixCoeff` — the continuous function `g ↦ D(g)_{ij}`.
* `LGT.CompactGroup.IrrepFamily` — the irreducible representations of `G`.
* `LGT.CompactGroup.IrrepFamily.coeffSpan` — the span of the matrix coefficients.
* `LGT.CompactGroup.dualFamily` — a family of representatives of all classes of irreducible
  representations.

## Main results

* `LGT.CompactGroup.IrrepFamily.orthogonal_coeffSpanL2`,
  `LGT.CompactGroup.IrrepFamily.dense_coeffSpanL2` — the Peter–Weyl theorem.
* `LGT.CompactGroup.isIrreducible_of_forall_commute`,
  `LGT.CompactGroup.exists_equiv_of_orthogonal_eq_bot` — irreducibility from a scalar commutant,
  completeness from density: an explicit family is recognized as an `IrrepFamily`.
* `LGT.CompactGroup.IrrepFamily.exists_equiv` — completeness for all continuous irreducible
  representations.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 76–101.
* F. Peter, H. Weyl, Math. Ann. 97 (1927), 737–755.
-/

open Matrix MeasureTheory Module

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-! ### Matrix coefficients and irreducible representations -/

section Coeff

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The matrix coefficient** `g ↦ D(g)_{ij}` of a continuous matrix representation, as a
continuous function on `G`. -/
def matrixCoeff (D : G →* Matrix m m ℂ) (hD : Continuous D) (i j : m) : C(G, ℂ) :=
  ⟨fun g ↦ D g i j, hD.matrix_elem i j⟩

/-- The matrix coefficient at `g`, by definition. -/
@[simp]
theorem matrixCoeff_apply (D : G →* Matrix m m ℂ) (hD : Continuous D) (i j : m) (g : G) :
    matrixCoeff D hD i j g = D g i j :=
  rfl

end Coeff

/-- **The irreducible representations `j` of a compact group** (arXiv:1409.3085v2, lines 76–101):
a family of continuous unitary irreducible matrix representations `D^J` of dimensions `|d J|`,
pairwise inequivalent, such that every continuous unitary irreducible matrix representation is
equivalent to one of them. -/
structure IrrepFamily (G : Type*) [Group G] [TopologicalSpace G] {ι : Type*} (d : ι → Type*)
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] where
  /-- The matrices `D^J(g)`. -/
  rep : ∀ J, G →* Matrix (d J) (d J) ℂ
  continuous_rep : ∀ J, Continuous (rep J)
  unitary : ∀ J g, rep J g ∈ unitaryGroup (d J) ℂ
  irreducible : ∀ J, (mulVecRepresentation (rep J)).IsIrreducible
  inequivalent : Pairwise fun J K ↦
    IsEmpty ((mulVecRepresentation (rep J)).Equiv (mulVecRepresentation (rep K)))
  complete : ∀ (n : ℕ) (σ : G →* Matrix (Fin n) (Fin n) ℂ), Continuous σ →
    (∀ g, σ g ∈ unitaryGroup (Fin n) ℂ) → (mulVecRepresentation σ).IsIrreducible →
      ∃ J, Nonempty ((mulVecRepresentation σ).Equiv (mulVecRepresentation (rep J)))

omit [TopologicalSpace G] in
/-- An irreducible matrix representation has positive dimension. -/
theorem nonempty_of_isIrreducible {m : Type*} [Fintype m] [DecidableEq m]
    (D : G →* Matrix m m ℂ) (h : (mulVecRepresentation D).IsIrreducible) : Nonempty m := by
  by_contra hm
  rw [not_nonempty_iff] at hm
  refine bot_ne_top (α := Subrepresentation (mulVecRepresentation D))
    (Subrepresentation.ext (Submodule.ext fun w ↦ ?_))
  rw [Subsingleton.elim w 0]
  exact iff_of_true (zero_mem _) (zero_mem _)

omit [TopologicalSpace G] in
/-- A matrix representation without proper invariant subspaces is irreducible. -/
theorem isIrreducible_of_forall {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (D : G →* Matrix m m ℂ) (h : ∀ W : Submodule ℂ (m → ℂ), (∀ g, ∀ v ∈ W, D g *ᵥ v ∈ W) →
      W = ⊥ ∨ W = ⊤) : (mulVecRepresentation D).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  · exact (h W.toSubmodule fun g v hv ↦ W.apply_mem_toSubmodule g hv).imp
      (fun h ↦ Subrepresentation.ext h) fun h ↦ Subrepresentation.ext h

omit [TopologicalSpace G] in
/-- **A unitary matrix representation whose commutant is the scalars is irreducible**, the converse
of Schur's lemma: the orthogonal projection onto an invariant subspace commutes with the
representation, hence is zero or the identity. -/
theorem isIrreducible_of_forall_commute {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (D : G →* Matrix m m ℂ) (hU : ∀ g, D g ∈ unitaryGroup m ℂ)
    (hcomm : ∀ X : Matrix m m ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (scalar m)) :
    (mulVecRepresentation D).IsIrreducible := by
  refine isIrreducible_of_forall D fun W hW ↦ ?_
  let e := WithLp.linearEquiv 2 ℂ (m → ℂ)
  let V : Submodule ℂ (EuclideanSpace ℂ m) := W.comap e.toLinearMap
  let P : (m → ℂ) →ₗ[ℂ] (m → ℂ) := e.toLinearMap ∘ₗ V.starProjection.toLinearMap ∘ₗ
    e.symm.toLinearMap
  have hP : ∀ v, P v ∈ W := fun v ↦ V.starProjection_apply_mem (e.symm v)
  have hPW : ∀ v ∈ W, P v = v := fun v hv ↦
    congrArg e (V.starProjection_eq_self_iff.2 (show e.symm v ∈ V from hv))
  have hinner : ∀ (g : G) (u v : m → ℂ),
      inner ℂ (e.symm u) (e.symm (D g *ᵥ v)) = inner ℂ (e.symm (D g⁻¹ *ᵥ u)) (e.symm v) := by
    intro g u v
    have h : (D g⁻¹)ᴴ = D g := by
      ext x y
      rw [conjTranspose_apply, map_inv_apply_eq_star _ (hU _), star_star]
    change (D g *ᵥ v) ⬝ᵥ star u = v ⬝ᵥ star (D g⁻¹ *ᵥ u)
    rw [star_mulVec, h, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  have hPD : ∀ g v, D g *ᵥ P v = P (D g *ᵥ v) := by
    intro g v
    refine (congrArg e (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := V) (u := e.symm (D g *ᵥ v)) (v := e.symm (D g *ᵥ P v)) (hW g _ (hP v)) ?_)).symm
    intro w hw
    have h := V.starProjection_inner_eq_zero (e.symm v) (e.symm (D g⁻¹ *ᵥ e w)) (hW g⁻¹ _ hw)
    have h2 := hinner g (e w) (v - P v)
    rw [mulVec_sub, map_sub, map_sub] at h2
    rw [← inner_conj_symm] at h ⊢
    exact (congrArg _ h2).trans h
  obtain ⟨c, hc⟩ := hcomm (LinearMap.toMatrix' P) fun g ↦ by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
      Matrix.toLin'_apply', Matrix.mulVecLin_apply, hPD]
  have hcv : ∀ v, P v = c • v := fun v ↦ by
    rw [← LinearMap.toMatrix'_mulVec, ← hc]
    ext i
    simp [scalar_apply, mulVec_diagonal]
  rcases eq_or_ne c 0 with rfl | hc0
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun v hv ↦ ?_)
    rw [← hPW v hv, hcv, zero_smul]
  · refine Or.inr ((Submodule.eq_top_iff').2 fun v ↦ ?_)
    rw [← inv_smul_smul₀ hc0 v, ← hcv]
    exact W.smul_mem _ (hP v)
omit [TopologicalSpace G] in
/-- Two matrix representations are inequivalent when every intertwiner of the first with the second
vanishes and the first has positive dimension. -/
theorem isEmpty_equiv_of_forall_intertwine {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Nonempty m] (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)
    (h : ∀ T : Matrix n m ℂ, (∀ g, B g * T = T * A g) → T = 0) :
    IsEmpty ((mulVecRepresentation A).Equiv (mulVecRepresentation B)) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 := h (LinearMap.toMatrix' e.toLinearMap) fun g ↦ by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
      Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v).symm
  have h1 : e.toLinearMap = 0 := LinearMap.toMatrix'.injective (h0.trans (map_zero _).symm)
  obtain ⟨i⟩ := ‹Nonempty m›
  have h2 : e (Pi.single i 1) = e 0 := by
    rw [map_zero]
    exact LinearMap.congr_fun h1 _
  have h3 := congrFun (e.injective h2) i
  simp at h3

namespace IrrepFamily

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (D : IrrepFamily G d)

/-- The matrix coefficient `g ↦ D^J_{mn}(g)`. -/
def coeff (x : Σ J, d J × d J) : C(G, ℂ) :=
  matrixCoeff (D.rep x.1) (D.continuous_rep x.1) x.2.1 x.2.2

/-- The matrix coefficient at `g`, by definition. -/
@[simp]
theorem coeff_apply (x : Σ J, d J × d J) (g : G) : D.coeff x g = D.rep x.1 g x.2.1 x.2.2 :=
  rfl

/-- **The span of the matrix coefficients** `D^J_{mn}` in the continuous functions on `G`. -/
def coeffSpan : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (Set.range D.coeff)

/-- A linear functional of `D^J(h) y` is a combination of matrix coefficients. -/
theorem exists_mem_coeffSpan_of_functional (J : ι) (φ : (d J → ℂ) →ₗ[ℂ] ℂ) (y : d J → ℂ) :
    ∃ F ∈ D.coeffSpan, ∀ h, F h = φ (D.rep J h *ᵥ y) := by
  refine ⟨∑ i, ∑ j, (φ (Pi.single i 1) * y j) • D.coeff ⟨J, i, j⟩,
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun h ↦ ?_⟩
  have hφ : ∀ w : d J → ℂ, φ w = ∑ i, w i * φ (Pi.single i 1) := fun w ↦ by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hφ]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    coeff_apply, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Finite-dimensional unitary representations -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The matrix coefficients of an irreducible finite-dimensional invariant subspace of a unitary
representation. -/
theorem exists_mem_coeffSpan_of_irreducible (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (hρ : ∀ v, Continuous fun h ↦ ρ h v) (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hV : ∀ h, ∀ v ∈ V, ρ h v ∈ V) (hne : V ≠ ⊥)
    (hirr : ∀ W ≤ V, (∀ h, ∀ v ∈ W, ρ h v ∈ W) → W = ⊥ ∨ W = V) {u v : H} (hv : v ∈ V) :
    ∃ F ∈ D.coeffSpan, ∀ h, F h = inner ℂ u (ρ h v) := by
  let e := stdOrthonormalBasis ℂ V
  -- the representation on `V`
  let r : G →* Module.End ℂ V :=
    { toFun h := ((ρ h).toLinearEquiv.toLinearMap).restrict (hV h)
      map_one' := by
        ext v
        simp
      map_mul' h k := by
        ext v
        simp }
  have hr : ∀ h (v : V), (r h v : H) = ρ h v := fun h v ↦ rfl
  let σ : G →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    (LinearMap.toMatrixAlgEquiv e.toBasis).toMonoidHom.comp r
  have hσ : ∀ h i j, σ h i j = inner ℂ (e i : H) (ρ h (e j)) := fun h i j ↦ by
    change LinearMap.toMatrixAlgEquiv e.toBasis (r h) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    simp [e.repr_apply_apply, hr]
  -- the vector with coordinates `w`
  let P : (Fin (finrank ℂ V) → ℂ) ≃ₗ[ℂ] V := e.toBasis.equivFun.symm
  have hP : ∀ h w, P (σ h *ᵥ w) = r h (P w) := fun h w ↦ by
    apply e.toBasis.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have h1 := LinearMap.toMatrix_mulVec_repr e.toBasis e.toBasis (r h) (P w)
    have h2 : ⇑(e.toBasis.repr (P w)) = w := e.toBasis.equivFun.apply_symm_apply w
    rw [h2] at h1
    exact h1
  have hσc : Continuous σ := by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [hσ]
    exact continuous_const.inner (hρ _)
  have hσu : ∀ g, σ g ∈ unitaryGroup (Fin (finrank ℂ V)) ℂ := by
    intro g
    rw [mem_unitaryGroup_iff']
    ext i j
    have h1 : inner ℂ (r g (e i) : V) (r g (e j)) = (1 : Matrix _ _ ℂ) i j := by
      rw [Submodule.coe_inner, hr, hr, LinearIsometryEquiv.inner_map_map, ← Submodule.coe_inner,
        e.inner_eq_ite, Matrix.one_apply]
    rw [← h1, ← e.sum_inner_mul_inner, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.star_apply, hσ, hσ, Complex.star_def, inner_conj_symm]
    rfl
  have : Nonempty (Fin (finrank ℂ V)) := by
    rw [← Fin.pos_iff_nonempty]
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hne
    exact finrank_pos
  have hσi : (mulVecRepresentation σ).IsIrreducible := by
    refine isIrreducible_of_forall σ fun W hW ↦ ?_
    let Q : (Fin (finrank ℂ V) → ℂ) →ₗ[ℂ] H := V.subtype ∘ₗ P.toLinearMap
    have hQ : Function.Injective Q := V.subtype_injective.comp P.injective
    have hle : W.map Q ≤ V := by
      rintro _ ⟨w, -, rfl⟩
      exact (P w).property
    refine (hirr (W.map Q) hle ?_).imp (fun h ↦ ?_) fun h ↦ ?_
    · rintro h _ ⟨w, hw, rfl⟩
      exact ⟨_, hW h w hw, congrArg Subtype.val (hP h w)⟩
    · exact Submodule.map_injective_of_injective hQ (h.trans (Submodule.map_bot Q).symm)
    · refine eq_top_iff.2 fun w _ ↦ ?_
      have hw : Q w ∈ W.map Q := by
        rw [h]
        exact (P w).property
      obtain ⟨w', hw', he⟩ := hw
      exact hQ he ▸ hw'
  obtain ⟨J, ⟨φ⟩⟩ := D.complete _ σ hσc hσu hσi
  let ℓ : (d J → ℂ) →ₗ[ℂ] ℂ :=
    (innerₛₗ ℂ u) ∘ₗ V.subtype ∘ₗ P.toLinearMap ∘ₗ φ.toLinearEquiv.symm.toLinearMap
  obtain ⟨F, hF, hFh⟩ := D.exists_mem_coeffSpan_of_functional J ℓ (φ (P.symm ⟨v, hv⟩))
  refine ⟨F, hF, fun h ↦ ?_⟩
  have h1 : D.rep J h *ᵥ φ (P.symm ⟨v, hv⟩) = φ (σ h *ᵥ P.symm ⟨v, hv⟩) :=
    (Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap h _).symm
  rw [hFh, h1]
  change inner ℂ u
    ((P (φ.toLinearEquiv.symm (φ.toLinearEquiv (σ h *ᵥ P.symm ⟨v, hv⟩))) : V) : H) = _
  rw [LinearEquiv.symm_apply_apply, hP, LinearEquiv.apply_symm_apply]
  rfl

/-- **The matrix coefficients `h ↦ ⟨u, ρ_h v⟩` of a finite-dimensional invariant subspace `V ∋ v`
of a strongly continuous unitary representation are combinations of the matrix coefficients
`D^J_{mn}`** (complete reducibility): if `V` has a proper invariant subspace `W`, then
`V = W ⊕ (V ∩ W^⊥)` with both summands invariant of smaller dimension; otherwise `V` is irreducible
and equivalent to some `D^J`. -/
theorem exists_mem_coeffSpan (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (hρ : ∀ v, Continuous fun h ↦ ρ h v)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (hV : ∀ h, ∀ v ∈ V, ρ h v ∈ V) (u : H) {v : H}
    (hv : v ∈ V) : ∃ F ∈ D.coeffSpan, ∀ h, F h = inner ℂ u (ρ h v) := by
  induction hn : finrank ℂ V using Nat.strong_induction_on generalizing V v with
  | _ n ih =>
    rcases eq_or_ne V ⊥ with rfl | hne
    · rw [Submodule.mem_bot] at hv
      exact ⟨0, zero_mem _, fun h ↦ by simp [hv]⟩
    by_cases hirr : ∀ W ≤ V, (∀ h, ∀ v ∈ W, ρ h v ∈ W) → W = ⊥ ∨ W = V
    · exact D.exists_mem_coeffSpan_of_irreducible ρ hρ V hV hne hirr hv
    · push Not at hirr
      obtain ⟨W, hWV, hW, hW0, hWne⟩ := hirr
      have hWfin : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWV
      have hW' : ∀ h, ∀ v ∈ Wᗮ ⊓ V, ρ h v ∈ Wᗮ ⊓ V := by
        rintro h v ⟨hv1, hv2⟩
        refine ⟨(Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_, hV h v hv2⟩
        have h1 : w = ρ h (ρ h⁻¹ w) := by
          change w = (ρ h * ρ h⁻¹) w
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [h1, LinearIsometryEquiv.inner_map_map]
        exact (Submodule.mem_orthogonal _ _).1 hv1 _ (hW _ w hw)
      have hfin' : FiniteDimensional ℂ (Wᗮ ⊓ V : Submodule ℂ H) :=
        Submodule.finiteDimensional_of_le inf_le_right
      have hlt : finrank ℂ W < n := hn ▸ Submodule.finrank_lt_finrank_of_lt (hWV.lt_of_ne hWne)
      have hlt' : finrank ℂ (Wᗮ ⊓ V : Submodule ℂ H) < n := by
        have h1 := Submodule.finrank_add_inf_finrank_orthogonal hWV
        have h2 : finrank ℂ W ≠ 0 := fun h ↦ hW0 (Submodule.finrank_eq_zero.1 h)
        omega
      obtain ⟨w, hw, w', hw', rfl⟩ : ∃ w ∈ W, ∃ w' ∈ Wᗮ ⊓ V, w + w' = v := by
        refine Submodule.mem_sup.1 ?_
        rwa [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWV]
      obtain ⟨F, hF, hFh⟩ := ih _ hlt W hW hw rfl
      obtain ⟨F', hF', hFh'⟩ := ih _ hlt' _ hW' hw' rfl
      exact ⟨F + F', add_mem hF hF', fun h ↦ by simp [hFh, hFh', inner_add_right]⟩

/-! ### The Peter–Weyl theorem -/

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The span of the matrix coefficients as a subspace of `L²(G)`. -/
def coeffSpanL2 : Submodule ℂ (Lp ℂ 2 μ) :=
  D.coeffSpan.map (ContinuousMap.toLp 2 μ ℂ : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ).toLinearMap

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- The span in `L²(G)` is the span of the classes of the matrix coefficients. -/
theorem coeffSpanL2_eq_span : D.coeffSpanL2 μ =
    Submodule.span ℂ (Set.range fun x ↦ ContinuousMap.toLp 2 μ ℂ (D.coeff x)) := by
  rw [coeffSpanL2, coeffSpan, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **The Peter–Weyl theorem**: a square-integrable function on a compact group orthogonal to
every matrix coefficient `D^J_{mn}` of the irreducible representations vanishes. This is the
completeness of the representation states `|j m n⟩` in the link space of a compact group
(arXiv:1409.3085v2, equation `Fourier`, lines 76–101). -/
theorem orthogonal_coeffSpanL2 : (D.coeffSpanL2 μ)ᗮ = ⊥ := by
  refine orthogonal_eq_bot_of_forall μ _ fun V hfin hV u _ v hv ↦ ?_
  obtain ⟨F, hF, hFh⟩ := D.exists_mem_coeffSpan (rightRegular μ)
    (continuous_rightRegular_apply μ) V hV u hv
  exact ⟨F, Submodule.mem_map_of_mem hF, hFh⟩

/-- **The Peter–Weyl theorem**: the matrix coefficients of the irreducible representations of a
compact group span a dense subspace of `L²(G)`. -/
theorem dense_coeffSpanL2 : Dense (D.coeffSpanL2 μ : Set (Lp ℂ 2 μ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact Submodule.topologicalClosure_eq_top_iff.2 (D.orthogonal_coeffSpanL2 μ)

end IrrepFamily

/-! ### Completeness from density -/

section Complete

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **Completeness from density**: if only zero in `L²(G)` is orthogonal to the matrix coefficients
of the continuous unitary irreducible representations `D^J`, then every continuous irreducible
matrix representation `σ` is equivalent to some `D^J`: otherwise its matrix coefficients would be
orthogonal to all of them, by the great orthogonality theorem, and vanish. -/
theorem exists_equiv_of_orthogonal_eq_bot {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ) (hD : ∀ J, Continuous (D J))
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hirr : ∀ J, (mulVecRepresentation (D J)).IsIrreducible)
    (hdense : (Submodule.span ℂ (Set.range fun x : Σ J, d J × d J ↦
      ContinuousMap.toLp 2 μ ℂ (matrixCoeff (D x.1) (hD x.1) x.2.1 x.2.2)))ᗮ = ⊥)
    {n : Type*} [Fintype n] [DecidableEq n] (σ : G →* Matrix n n ℂ) (hσ : Continuous σ)
    (hσi : (mulVecRepresentation σ).IsIrreducible) :
    ∃ J, Nonempty ((mulVecRepresentation σ).Equiv (mulVecRepresentation (D J))) := by
  by_contra hcon
  obtain ⟨i⟩ := nonempty_of_isIrreducible σ hσi
  have h0 : ContinuousMap.toLp 2 μ ℂ (matrixCoeff σ hσ i i) = 0 := by
    rw [← Submodule.mem_bot ℂ, ← hdense, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨J, a, b⟩, rfl⟩ := hx
      have := hirr J
      have : IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation σ)) :=
        ⟨fun φ ↦ hcon ⟨J, ⟨φ.symm⟩⟩⟩
      rw [ContinuousMap.inner_toLp]
      exact integral_mul_star_of_isEmpty_equiv (hD J) hσ (hU J) i i a b
    | zero => rw [inner_zero_left]
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h1 : matrixCoeff σ hσ i i = 0 :=
    ContinuousMap.toLp_injective μ (𝕜 := ℂ) (p := 2) (by rw [h0, map_zero])
  have h2 := congrArg (fun F : C(G, ℂ) ↦ F 1) h1
  simp at h2

omit [MeasurableSpace G] [BorelSpace G] in
/-- **Every continuous irreducible matrix representation of a compact group, unitary or not, is
equivalent to one of the irreducible representations `D^J`.** In the definition of
`LGT.CompactGroup.IrrepFamily` completeness is asked of unitary representations only; this loses
nothing. -/
theorem IrrepFamily.exists_equiv {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] (D : IrrepFamily G d) {n : Type*} [Fintype n] [DecidableEq n]
    (σ : G →* Matrix n n ℂ) (hσ : Continuous σ) (hσi : (mulVecRepresentation σ).IsIrreducible) :
    ∃ J, Nonempty ((mulVecRepresentation σ).Equiv (mulVecRepresentation (D.rep J))) := by
  borelize G
  have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  refine exists_equiv_of_orthogonal_eq_bot (Measure.haarMeasure ⊤) D.rep D.continuous_rep
    D.unitary D.irreducible ?_ σ hσ hσi
  rw [← D.orthogonal_coeffSpanL2 (Measure.haarMeasure ⊤), D.coeffSpanL2_eq_span]
  rfl

end Complete

/-! ### Existence of the family of irreducible representations -/

section Dual

variable (G)

/-- The continuous unitary irreducible matrix representations of `G`. -/
abbrev UnitaryIrrep : Type _ :=
  Σ n : ℕ, {σ : G →* Matrix (Fin n) (Fin n) ℂ // Continuous σ ∧
    (∀ g, σ g ∈ unitaryGroup (Fin n) ℂ) ∧ (mulVecRepresentation σ).IsIrreducible}

/-- Equivalence of representations. -/
@[implicit_reducible]
def equivSetoid : Setoid (UnitaryIrrep G) where
  r x y := Nonempty ((mulVecRepresentation x.2.val).Equiv (mulVecRepresentation y.2.val))
  iseqv :=
    { refl := fun _ ↦ ⟨.refl _⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- **The dual of `G`**: the equivalence classes of continuous unitary irreducible matrix
representations, the labels `j` of the representation states (arXiv:1409.3085v2, lines 76–96). -/
def Dual : Type _ :=
  Quotient (equivSetoid G)

/-- **A complete family of irreducible representations exists for every group**: one
representative of every class. -/
def dualFamily : IrrepFamily G fun J : Dual G ↦ Fin (Quotient.out J).1 where
  rep J := (Quotient.out J).2.val
  continuous_rep J := (Quotient.out J).2.property.1
  unitary J := (Quotient.out J).2.property.2.1
  irreducible J := (Quotient.out J).2.property.2.2
  inequivalent J K hJK := ⟨fun φ ↦ hJK (Quotient.out_equiv_out.1 ⟨φ⟩)⟩
  complete n σ hσ hU hirr := by
    let x : UnitaryIrrep G := ⟨n, σ, hσ, hU, hirr⟩
    obtain ⟨φ⟩ := Quotient.mk_out (s := equivSetoid G) x
    exact ⟨Quotient.mk (equivSetoid G) x, ⟨φ.symm⟩⟩

end Dual

end CompactGroup

end LGT

end
