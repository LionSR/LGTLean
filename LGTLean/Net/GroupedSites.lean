/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CutNorm
import QICLean.Analysis.Norm.BipartiteDecomposition
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.ManyBody.Entropy.RegionEntropy
import QICLean.ManyBody.Sites.Support

/-!
# Grouping the sites of a finite system

Let `E` be the sites of a finite system with the states `X e` of the site `e`, and `pos : E → V` a
map to a finite set `V`. The sites with `pos e = v` together are one site `v`, with
`∏_{pos e = v} |X e|` states (`ManyBody.groupDim`). A configuration of `E` is one of `V`
(`ManyBody.groupEquiv`). The states of `v` are numbered, `Fin (groupDim X pos v)`.

* An operator on the sites in `S` is one on the positions of `S`
  (`ManyBody.reindex_groupEquiv_mem_supportedOperators`).
* **The entropy of a set `B` of positions is that of the sites with a position in `B`**
  (`ManyBody.regionEntropy_groupVector`), and the same holds for the mutual information
  (`ManyBody.regionMutualInformation_groupVector`).

In a lattice gauge theory `E` is the set of links, and `pos e` the vertex where the link `e` begins.
This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix Entropy

noncomputable section

namespace ManyBody

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (X : E → Type*)
  [∀ e, Fintype (X e)] (pos : E → V)

/-- The number of states of the sites at the position `v`. -/
def groupDim (v : V) : ℕ := Fintype.card (∀ e : {e // pos e = v}, X e)

/-- The states of the sites at the position `v`, numbered. -/
def groupState (v : V) : (∀ e : {e // pos e = v}, X e) ≃ Fin (groupDim X pos v) :=
  Fintype.equivFin _

section Fibers

variable {X pos} {P : E → Prop} {P' : V → Prop} (h : ∀ e, P e ↔ P' (pos e))

/-- The states of the sites with a position in a set. -/
def ungroup (c : ∀ v : {v // P' v}, Fin (groupDim X pos v.val)) : ∀ e : {e // P e}, X e.val :=
  fun e ↦ (groupState X pos (pos e.val)).symm (c ⟨_, (h _).1 e.property⟩) ⟨e.val, rfl⟩

theorem ungroup_apply_eq (c : ∀ v : {v // P' v}, Fin (groupDim X pos v.val)) {v : V} (hv : P' v)
    (e : {e // pos e = v}) (he : P e.val) :
    ungroup h c ⟨e.val, he⟩ = (groupState X pos v).symm (c ⟨v, hv⟩) e := by
  obtain ⟨e, rfl⟩ := e
  rfl

theorem ungroup_bijective : Function.Bijective (ungroup (X := X) h) := by
  constructor
  · intro c c' hc
    funext ⟨v, hv⟩
    refine (groupState X pos v).symm.injective (funext fun e ↦ ?_)
    have he : P e.val := (h _).2 (by rw [e.property]; exact hv)
    rw [← ungroup_apply_eq h c hv e he, ← ungroup_apply_eq h c' hv e he, hc]
  · intro a
    refine ⟨fun v ↦ groupState X pos v.val fun e ↦
      a ⟨e.val, (h _).2 (by rw [e.property]; exact v.property)⟩, funext fun e ↦ ?_⟩
    simp only [ungroup, Equiv.symm_apply_apply]

end Fibers

/-- **The configurations of the sites are those of the positions.** -/
def groupEquiv : Config X ≃ Config fun v ↦ Fin (groupDim X pos v) where
  toFun x v := groupState X pos v fun e ↦ x e
  invFun σ e := (groupState X pos (pos e)).symm (σ (pos e)) ⟨e, rfl⟩
  left_inv x := funext fun e ↦ by simp only [Equiv.symm_apply_apply]
  right_inv σ := funext fun v ↦ by
    refine (groupState X pos v).symm.injective (funext fun ⟨e, he⟩ ↦ ?_)
    subst he
    simp only [Equiv.symm_apply_apply]

variable {X pos}

theorem groupEquiv_symm_apply (σ : Config fun v ↦ Fin (groupDim X pos v)) (e : E) :
    (groupEquiv X pos).symm σ e = (groupState X pos (pos e)).symm (σ (pos e)) ⟨e, rfl⟩ := rfl

/-- Two configurations agree at a position if they agree at its sites. -/
theorem eq_iff_groupEquiv_symm {σ τ : Config fun v ↦ Fin (groupDim X pos v)} {v : V} :
    σ v = τ v ↔ ∀ e, pos e = v → (groupEquiv X pos).symm σ e = (groupEquiv X pos).symm τ e := by
  constructor
  · rintro h e rfl
    rw [groupEquiv_symm_apply, groupEquiv_symm_apply, h]
  · intro h
    refine (groupState X pos v).symm.injective (funext fun ⟨e, he⟩ ↦ ?_)
    subst he
    exact h e rfl

/-- The logarithm of the number of states at a position is at most the sum over the sites there. It
is equal, unless some site has no state. -/
theorem log_groupDim_le (v : V) : Real.log (groupDim X pos v) ≤
    ∑ e ∈ Finset.univ.filter (fun e ↦ pos e = v), Real.log (Fintype.card (X e)) := by
  have h0 : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ pos e = v), Real.log (Fintype.card (X e)) :=
    Finset.sum_nonneg fun e _ ↦ Real.log_natCast_nonneg _
  rw [groupDim, Fintype.card_pi, Nat.cast_prod]
  by_cases h : ∀ e ∈ (Finset.univ : Finset {e // pos e = v}), (Fintype.card (X e) : ℝ) ≠ 0
  · rw [Real.log_prod h]
    exact (Finset.sum_subtype _ (by simp) fun e ↦ Real.log (Fintype.card (X e))).symm.le
  · push Not at h
    obtain ⟨e, he, h⟩ := h
    rwa [Finset.prod_eq_zero he h, Real.log_zero]

variable [Fintype V] [∀ e, DecidableEq (X e)]

/-- **An operator on the sites in `S`** is an operator on their positions. -/
theorem reindex_groupEquiv_mem_supportedOperators {S : Finset E} {D : Finset V}
    (hD : ∀ e ∈ S, pos e ∈ D) {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) :
    reindex (groupEquiv X pos) (groupEquiv X pos) A ∈
      supportedOperators (fun v ↦ Fin (groupDim X pos v)) D := by
  rw [mem_supportedOperators_iff] at hA ⊢
  have hin {σ τ : Config fun v ↦ Fin (groupDim X pos v)} (h : ∀ v ∈ D, σ v = τ v) :
      ∀ e ∈ S, (groupEquiv X pos).symm σ e = (groupEquiv X pos).symm τ e := fun e he ↦
    eq_iff_groupEquiv_symm.1 (h _ (hD e he)) e rfl
  constructor
  · rintro σ τ ⟨v, hv, hne⟩
    rw [Ne, eq_iff_groupEquiv_symm] at hne
    push Not at hne
    obtain ⟨e, he, hne⟩ := hne
    exact hA.1 _ _ ⟨e, fun h ↦ hv (he ▸ hD e h), hne⟩
  · intro σ τ σ' τ' h1 h2 h3 h4
    rw [reindex_apply, submatrix_apply, submatrix_apply]
    -- the sites outside `S` with a position in `D`
    by_cases hne : ∃ e ∉ S, (groupEquiv X pos).symm σ e ≠ (groupEquiv X pos).symm τ e
    · have hne' : ∃ e ∉ S, (groupEquiv X pos).symm σ' e ≠ (groupEquiv X pos).symm τ' e := by
        obtain ⟨e, he, h⟩ := hne
        have heD : pos e ∈ D := by
          by_contra h0
          exact h (eq_iff_groupEquiv_symm.1 (h3 _ h0) e rfl)
        refine ⟨e, he, ?_⟩
        rwa [← eq_iff_groupEquiv_symm.1 (h1 _ heD) e rfl,
          ← eq_iff_groupEquiv_symm.1 (h2 _ heD) e rfl]
      rw [hA.1 _ _ hne, hA.1 _ _ hne']
    · push Not at hne
      refine hA.2 _ _ _ _ (hin h1) (hin h2) hne fun e he ↦ ?_
      by_cases heD : pos e ∈ D
      · rw [← eq_iff_groupEquiv_symm.1 (h1 _ heD) e rfl,
          ← eq_iff_groupEquiv_symm.1 (h2 _ heD) e rfl, hne e he]
      · exact eq_iff_groupEquiv_symm.1 (h4 _ heD) e rfl

/-! ### States and their entropies -/

/-- A state of the sites, as a state of the positions. -/
def groupVector (pos : E → V) (χ : EuclideanSpace ℂ (Config X)) :
    EuclideanSpace ℂ (Config fun v ↦ Fin (groupDim X pos v)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv X pos) χ

omit [∀ e, DecidableEq (X e)] in
theorem norm_groupVector (χ : EuclideanSpace ℂ (Config X)) : ‖groupVector pos χ‖ = ‖χ‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The sites with a position in `B`. -/
def sitesOver (pos : E → V) (B : Finset V) : Finset E := Finset.univ.filter fun e ↦ pos e ∈ B

omit [DecidableEq E] [Fintype V] in
@[simp] theorem mem_sitesOver {B : Finset V} {e : E} : e ∈ sitesOver pos B ↔ pos e ∈ B := by
  simp [sitesOver]

omit [Fintype V] in
theorem sitesOver_union (B B' : Finset V) :
    sitesOver pos (B ∪ B') = sitesOver pos B ∪ sitesOver pos B' := by ext e; simp

omit [DecidableEq E] [Fintype V] in
theorem sitesOver_disjoint {B B' : Finset V} (h : Disjoint B B') :
    Disjoint (sitesOver pos B) (sitesOver pos B') :=
  Finset.disjoint_left.2 fun _ he he' ↦
    Finset.disjoint_left.1 h (mem_sitesOver.1 he) (mem_sitesOver.1 he')

omit [Fintype V] [∀ e, DecidableEq (X e)] in
/-- The cut of a configuration of the positions is that of the sites. -/
theorem groupEquiv_symm_cutEquiv_symm (B : Finset V)
    (a : RegionConfig (fun v ↦ Fin (groupDim X pos v)) B)
    (b : ComplConfig (fun v ↦ Fin (groupDim X pos v)) B) :
    (groupEquiv X pos).symm ((cutEquiv _ B).symm (a, b)) = (cutEquiv X (sitesOver pos B)).symm
      (ungroup (P := fun e ↦ e ∈ sitesOver pos B) (P' := fun v ↦ v ∈ B) (fun _ ↦ mem_sitesOver) a,
        ungroup (P := fun e ↦ e ∉ sitesOver pos B) (P' := fun v ↦ v ∉ B)
          (fun _ ↦ not_congr mem_sitesOver) b) := by
  funext e
  rw [groupEquiv_symm_apply]
  by_cases he : e ∈ sitesOver pos B
  · have he' := mem_sitesOver.1 he
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, he, he', ↓reduceDIte]
    rfl
  · have he' : pos e ∉ B := fun h ↦ he (mem_sitesOver.2 h)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, he, he', ↓reduceDIte]
    rfl

/-- **The entropy of a set of positions** is that of the sites with these positions. -/
theorem regionEntropy_groupVector (χ : EuclideanSpace ℂ (Config X)) (B : Finset V) :
    regionEntropy (groupVector pos χ) B = regionEntropy χ (sitesOver pos B) := by
  classical
  have hB : ∀ e, e ∈ sitesOver pos B ↔ pos e ∈ B := fun e ↦ mem_sitesOver
  let eA := (Equiv.ofBijective _ (ungroup_bijective (X := X) hB)).symm
  let eC := (Equiv.ofBijective _ (ungroup_bijective (X := X) (P := fun e ↦ e ∉ sitesOver pos B)
    (P' := fun v ↦ v ∉ B) fun e ↦ not_congr (hB e))).symm
  have hM : LGT.ProductVacuum.cutMatrix B (WithLp.toLp 1 (WithLp.ofLp (groupVector pos χ))) =
      (LGT.ProductVacuum.cutMatrix (sitesOver pos B) (WithLp.toLp 1 (WithLp.ofLp χ))).submatrix
        eA.symm eC.symm := by
    ext a c
    exact congrArg (WithLp.ofLp χ) (groupEquiv_symm_cutEquiv_symm B a c)
  have hρ : regionState (groupVector pos χ) B =
      (regionState χ (sitesOver pos B)).submatrix eA.symm eA.symm := by
    rw [LGT.ProductVacuum.regionState_eq_cutMatrix, LGT.ProductVacuum.regionState_eq_cutMatrix, hM,
      conjTranspose_submatrix, submatrix_mul_equiv]
  rw [regionEntropy, regionEntropy]
  simp only [hρ]
  exact vonNeumannEntropy_submatrix_equiv eA.symm _ (regionState_isHermitian _ _)

theorem regionMutualInformation_groupVector (χ : EuclideanSpace ℂ (Config X)) (B B' : Finset V) :
    regionMutualInformation (groupVector pos χ) B B' =
      regionMutualInformation χ (sitesOver pos B) (sitesOver pos B') := by
  simp only [regionMutualInformation, regionEntropy_groupVector, sitesOver_union]

/-! ### Products across a cut -/

open scoped Kronecker Matrix.Norms.L2Operator in
/-- **A sum of few products across the cut of the sites over `B`** is one across the cut `B` of the
positions. -/
theorem hasProductDecomposition_reindex_groupEquiv {A : Matrix (Config X) (Config X) ℂ}
    {B : Finset V} {J : ℝ} {N : ℕ}
    (h : Matrix.HasProductDecomposition (cutOperator (sitesOver pos B) A) J N) :
    Matrix.HasProductDecomposition
      (cutOperator B (reindex (groupEquiv X pos) (groupEquiv X pos) A)) J N := by
  let eA := (Equiv.ofBijective _ (ungroup_bijective (X := X) (P := fun e ↦ e ∈ sitesOver pos B)
    (P' := fun v ↦ v ∈ B) fun _ ↦ mem_sitesOver)).symm
  let eC := (Equiv.ofBijective _ (ungroup_bijective (X := X) (P := fun e ↦ e ∉ sitesOver pos B)
    (P' := fun v ↦ v ∉ B) fun _ ↦ not_congr mem_sitesOver)).symm
  obtain ⟨M, c, d, hM, hA, hcd⟩ := h
  refine ⟨M, fun i ↦ reindex eA eA (c i), fun i ↦ reindex eC eC (d i), hM, ?_, fun i ↦ ?_⟩
  · ext ⟨a, b⟩ ⟨a', b'⟩
    have h1 := congrFun (congrFun hA (eA.symm a, eC.symm b)) (eA.symm a', eC.symm b')
    rw [Matrix.sum_apply] at h1 ⊢
    refine Eq.trans ?_ h1
    change A ((groupEquiv X pos).symm ((cutEquiv _ B).symm (a, b)))
      ((groupEquiv X pos).symm ((cutEquiv _ B).symm (a', b'))) = _
    rw [groupEquiv_symm_cutEquiv_symm, groupEquiv_symm_cutEquiv_symm]
    rfl
  · rw [Matrix.l2_opNorm_reindex_equiv, Matrix.l2_opNorm_reindex_equiv]
    exact hcd i

end ManyBody

end
