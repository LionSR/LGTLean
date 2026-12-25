/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupedSites
import LGTLean.Net.InvariantFilter.LocalSymmetry

/-!
# Local symmetries by products of unitary matrices, and their invariant ground states

A gauge transformation at a vertex is a product of unitary matrices of the links at this vertex.
Sets of such products, one for every vertex, form a local on-site symmetry
(`ManyBody.LocalSymmetry.ofProducts`). If the sites are grouped by a map `pos : E → V`, a local
symmetry of the sites is one of the positions (`ManyBody.LocalSymmetry.group`).

`ManyBody.IsInvariantGroundState L H Φ E δ` states that `Φ` is a normalized invariant eigenvector of
`H` with the eigenvalue `E` and with a gap `δ` **on the invariant vectors**. Nothing is said about
the energy of the other vectors. It is preserved when the sites are grouped
(`ManyBody.IsInvariantGroundState.group`), and a unique ground state with a gap on all vectors is
the case of the symmetry without members (`ManyBody.IsInvariantGroundState.of_isGapped`).

The statements mention no gauge theory and belong in QICLean.
-/

open Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace ManyBody

variable {E V W : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {X : E → Type*}
  [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]

namespace LocalSymmetry

/-- **The local symmetry given by products of unitary matrices of the sites.** -/
def ofProducts (𝒰 : W → Set (∀ e, Matrix (X e) (X e) ℂ)) (S : W → Finset E)
    (hu : ∀ w, ∀ m ∈ 𝒰 w, ∀ e, (m e)ᴴ * m e = 1)
    (hstar : ∀ w, ∀ m ∈ 𝒰 w, (fun e ↦ (m e)ᴴ) ∈ 𝒰 w)
    (hone : ∀ w, ∀ m ∈ 𝒰 w, ∀ e ∉ S w, m e = 1)
    (hcomm : ∀ w w', w ≠ w' → ∀ m ∈ 𝒰 w, ∀ m' ∈ 𝒰 w', ∀ e, Commute (m e) (m' e)) :
    LocalSymmetry X W where
  carrier w := piKronecker '' 𝒰 w
  region := S
  conjTranspose_mul_self := by
    rintro w _ ⟨m, hm, rfl⟩
    rw [conjTranspose_piKronecker, piKronecker_mul]
    simp only [hu w m hm, piKronecker_one]
  conjTranspose_mem := by
    rintro w _ ⟨m, hm, rfl⟩
    exact ⟨_, hstar w m hm, (conjTranspose_piKronecker m).symm⟩
  mem := by
    rintro w _ ⟨m, hm, rfl⟩
    exact piKronecker_mem_supportedOperators (hone w m hm)
  exists_factor := by
    rintro w _ ⟨m, hm, rfl⟩ D
    refine ⟨piKronecker fun e ↦ if e ∈ D then m e else 1,
      piKronecker_mem_supportedOperators fun e he ↦ ite_eq_right he,
      piKronecker fun e ↦ if e ∈ D then 1 else m e,
      piKronecker_mem_supportedOperators fun e he ↦ ite_eq_left (by simpa using he), ?_, ?_⟩
    · rw [piKronecker_mul]
      congr 1
      funext e
      split_ifs <;> simp
    · rw [conjTranspose_piKronecker, piKronecker_mul]
      have h1 : ∀ e, (if e ∈ D then 1 else m e) * (if e ∈ D then 1 else m e)ᴴ = 1 := fun e ↦ by
        split_ifs
        · simp
        · exact mul_eq_one_comm.1 (hu w m hm e)
      simp only [h1, piKronecker_one]
  commute := by
    rintro w w' hw _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩
    change piKronecker m * piKronecker m' = piKronecker m' * piKronecker m
    rw [piKronecker_mul, piKronecker_mul]
    congr 1
    funext e
    exact (hcomm w w' hw m hm m' hm' e).eq

/-- Commutation of matrices is preserved by a change of the index set. -/
theorem _root_.Matrix.commute_reindex_iff {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {A B : Matrix m m ℂ} : Commute (reindex e e A) (reindex e e B) ↔ Commute A B := by
  simp only [Commute, SemiconjBy, reindex_apply, submatrix_mul_equiv]
  exact ⟨fun h ↦ (reindex e e).injective h, fun h ↦ by rw [h]⟩

/-- **A local symmetry of the sites is one of their positions.** -/
def group (L : LocalSymmetry X W) (pos : E → V) :
    LocalSymmetry (fun v ↦ Fin (groupDim X pos v)) W where
  carrier w := reindex (groupEquiv X pos) (groupEquiv X pos) '' L.carrier w
  region w := (L.region w).image pos
  conjTranspose_mul_self := by
    rintro w _ ⟨u, hu, rfl⟩
    rw [conjTranspose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv,
      L.conjTranspose_mul_self w u hu, submatrix_one_equiv]
  conjTranspose_mem := by
    rintro w _ ⟨u, hu, rfl⟩
    exact ⟨_, L.conjTranspose_mem w u hu, (conjTranspose_reindex _ _ u).symm⟩
  mem := by
    rintro w _ ⟨u, hu, rfl⟩
    exact reindex_groupEquiv_mem_supportedOperators (fun e he ↦ Finset.mem_image_of_mem pos he)
      (L.mem w u hu)
  exists_factor := by
    rintro w _ ⟨u, hu, rfl⟩ D
    obtain ⟨a, ha, b, hb, rfl, hbb⟩ := L.exists_factor w u hu (sitesOver pos D)
    refine ⟨_, reindex_groupEquiv_mem_supportedOperators (fun e he ↦ mem_sitesOver.1 he) ha,
      _, reindex_groupEquiv_mem_supportedOperators (D := Dᶜ) (fun e he ↦ ?_) hb, ?_, ?_⟩
    · simpa using he
    · rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
    · rw [conjTranspose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, hbb,
        submatrix_one_equiv]
  commute := by
    rintro w w' hw _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    exact (commute_reindex_iff _).2 (L.commute w w' hw u hu u' hu')

/-- The action of a matrix of the sites, on the configurations of the positions. -/
theorem toEuclideanLin_reindex_groupVector (pos : E → V) (A : Matrix (Config X) (Config X) ℂ)
    (χ : EuclideanSpace ℂ (Config X)) :
    toEuclideanLin (reindex (groupEquiv X pos) (groupEquiv X pos) A) (groupVector pos χ) =
      groupVector pos (toEuclideanLin A χ) := by
  apply WithLp.ofLp_injective 2
  change (A.submatrix (groupEquiv X pos).symm (groupEquiv X pos).symm) *ᵥ
    (WithLp.ofLp χ ∘ (groupEquiv X pos).symm) = (A *ᵥ WithLp.ofLp χ) ∘ (groupEquiv X pos).symm
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
    Function.comp_id]

theorem isInvariantVector_group_iff {L : LocalSymmetry X W} {pos : E → V}
    {χ : EuclideanSpace ℂ (Config X)} :
    (L.group pos).toOnsite.IsInvariantVector (groupVector pos χ) ↔
      L.toOnsite.IsInvariantVector χ := by
  constructor
  · intro h u hu
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
    have h1 := h _ (Set.mem_iUnion.2 ⟨w, u, hw, rfl⟩)
    rw [toEuclideanLin_reindex_groupVector] at h1
    exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv X pos)).injective h1
  · intro h u hu
    obtain ⟨w, u, hw, rfl⟩ := Set.mem_iUnion.1 hu
    rw [toEuclideanLin_reindex_groupVector, h u (Set.mem_iUnion.2 ⟨w, hw⟩)]

theorem isInvariantVector_empty (χ : EuclideanSpace ℂ (Config X)) :
    (LocalSymmetry.empty X).toOnsite.IsInvariantVector χ := fun u hu ↦ by
  obtain ⟨w, -⟩ := Set.mem_iUnion.1 hu
  exact w.elim

end LocalSymmetry

/-! ### Invariant ground states -/

/-- **An invariant ground state with a gap on the invariant vectors**: `Φ` is normalized, invariant,
`H Φ = E Φ`, and `⟨v, H v⟩ ≥ E ‖v‖² + δ (‖v‖² - |⟨Φ, v⟩|²)` for the invariant vectors `v`. -/
structure IsInvariantGroundState (L : LocalSymmetry X W) (H : Matrix (Config X) (Config X) ℂ)
    (Φ : EuclideanSpace ℂ (Config X)) (E₀ δ : ℝ) : Prop where
  norm_eq_one : ‖Φ‖ = 1
  isInvariantVector : L.toOnsite.IsInvariantVector Φ
  eigen : toEuclideanLin H Φ = (E₀ : ℂ) • Φ
  gap : ∀ v, L.toOnsite.IsInvariantVector v → δ * (‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2) ≤
    (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2

namespace IsInvariantGroundState

variable {L : LocalSymmetry X W} {H : Matrix (Config X) (Config X) ℂ}
  {Φ : EuclideanSpace ℂ (Config X)} {E₀ δ : ℝ}

/-- A unique ground state with a gap on all vectors. -/
theorem of_isGapped (hH : H.IsHermitian) (hΦ : ‖Φ‖ = 1) (hgap : IsGapped H E₀ δ)
    (hspan : groundSpace H E₀ = Submodule.span ℂ {Φ}) :
    IsInvariantGroundState (LocalSymmetry.empty X) H Φ E₀ δ where
  norm_eq_one := hΦ
  isInvariantVector := LocalSymmetry.isInvariantVector_empty Φ
  eigen := mem_groundSpace_iff.1 (hspan ▸ Submodule.mem_span_singleton_self Φ)
  gap v _ := (hgap.posSemidef_sub_smul_one hH hΦ hspan).gap_le v

/-- **If all vectors are invariant**, the invariant ground state is the unique ground state, with a
gap on all vectors. -/
theorem isGapped (h : IsInvariantGroundState L H Φ E₀ δ) (hH : H.IsHermitian) (hδ : 0 < δ)
    (hL : ∀ v, L.toOnsite.IsInvariantVector v) :
    IsGapped H E₀ δ ∧ groundSpace H E₀ = Submodule.span ℂ {Φ} := by
  have hΦ0 : Φ ≠ 0 := norm_pos_iff.1 (by rw [h.norm_eq_one]; exact one_pos)
  have hΦm : Φ ∈ groundSpace H E₀ := mem_groundSpace_iff.2 h.eigen
  have hre : ∀ (v : EuclideanSpace ℂ (Config X)) (r : ℝ), toEuclideanLin H v = (r : ℂ) • v →
      (⟪v, toEuclideanLin H v⟫_ℂ).re = r * ‖v‖ ^ 2 := fun v r hv ↦ by
    rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  refine ⟨⟨fun h0 ↦ hΦ0 ((Submodule.mem_bot ℂ).1 (h0 ▸ hΦm)), fun μ hμ ↦ ?_⟩, le_antisymm
    (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hΦm)⟩
  · obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv
    have hsym := isSymmetric_toEuclideanLin_iff.2 hH
    have hμr : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.1 (hsym.conj_eigenvalue_eq_self hμ)
    by_cases hE : μ = E₀
    · exact Or.inl hE
    refine Or.inr ?_
    -- an eigenvector of another eigenvalue is orthogonal to `Φ`
    have h1 : ⟪Φ, v⟫_ℂ = 0 := by
      have h2 := hsym Φ v
      rw [hv, h.eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h2
      by_contra h3
      exact hE (mul_right_cancel₀ h3 h2).symm
    have h2 := h.gap v (hL v)
    rw [← hμr] at hv
    rw [h1, norm_zero, hre v _ hv] at h2
    have h3 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
    rw [← hμr]
    exact_mod_cast (by nlinarith : E₀ + δ ≤ μ.re)
  · have h1 := h.gap v (hL v)
    rw [hre v _ (mem_groundSpace_iff.1 hv), sub_self] at h1
    have h2 : ‖v - ⟪Φ, v⟫_ℂ • Φ‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, h.norm_eq_one, mul_one,
        ← inner_conj_symm v Φ, Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
      ring
    have h3 : ‖v - ⟪Φ, v⟫_ℂ • Φ‖ ^ 2 ≤ 0 := by rw [h2]; nlinarith
    have h4 : v - ⟪Φ, v⟫_ℂ • Φ = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
    exact Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 h4).symm⟩

/-- **The ground state on the positions of the sites.** -/
theorem group (h : IsInvariantGroundState L H Φ E₀ δ) (pos : E → V) :
    IsInvariantGroundState (L.group pos) (reindex (groupEquiv X pos) (groupEquiv X pos) H)
      (groupVector pos Φ) E₀ δ where
  norm_eq_one := (norm_groupVector Φ).trans h.norm_eq_one
  isInvariantVector := LocalSymmetry.isInvariantVector_group_iff.2 h.isInvariantVector
  eigen := by
    rw [LocalSymmetry.toEuclideanLin_reindex_groupVector, h.eigen]
    rfl
  gap v hv := by
    obtain ⟨v, rfl⟩ : ∃ v', groupVector pos v' = v :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv X pos)).surjective v
    have h1 := h.gap v (LocalSymmetry.isInvariantVector_group_iff.1 hv)
    have h2 (a b : EuclideanSpace ℂ (Config X)) :
        ⟪groupVector pos a, groupVector pos b⟫_ℂ = ⟪a, b⟫_ℂ :=
      LinearIsometryEquiv.inner_map_map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv X pos)) a b
    rw [LocalSymmetry.toEuclideanLin_reindex_groupVector, h2, h2, norm_groupVector]
    exact h1

end IsInvariantGroundState

end ManyBody

end
