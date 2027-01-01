/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Occupation numbers of fermionic modes and the spectrum of `Σ_k E_k ψ†_k ψ_k`

Let `ψ_k`, `ψ†_k` be finitely many fermionic modes (`ManyBody.IsFermionModes`) acting on a complex
vector space `M` of any dimension. The occupation numbers `ψ†_k ψ_k` are commuting idempotents, and
`M` is the direct sum over the sets `F` of modes of the spaces in which exactly the modes of `F` are
occupied (`ManyBody.occupationSpace`). The creation operators identify all of these with the space
without occupied modes, so `M` has a basis of vectors with definite occupation numbers, indexed by
a set `F` and an element of a basis of the space without occupied modes
(`ManyBody.IsFermionModes.exists_basis`). Hence for all numbers `E_k`

* the eigenvalues of `Σ_k E_k ψ†_k ψ_k` are exactly the sums `Σ_{k ∈ F} E_k`
  (`ManyBody.IsFermionModes.hasEigenvalue_iff`), and
* the multiplicity of `z` is the number of sets `F` with `Σ_{k ∈ F} E_k = z` times the dimension of
  the space without occupied modes (`ManyBody.IsFermionModes.finrank_eigenspace`).

The adjoint is not used: `ψ†_k` need not be the adjoint of `ψ_k`. The statements mention no gauge
theory and belong in QICLean. They are not taken from a source.
-/

open Module

noncomputable section

namespace ManyBody

/-- The eigenspace of an operator that is diagonal in a basis has the dimension given by the number
of basis vectors with that eigenvalue. -/
theorem finrank_eigenspace_of_basis {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Basis ι K M) {f : End K M} {a : ι → K} (h : ∀ i, f (b i) = a i • b i) (z : K) :
    finrank K (f.eigenspace z) = Nat.card {i // a i = z} := by
  have h1 : ∀ v i, b.repr (f v) i = a i * b.repr v i := fun v i ↦ by
    have h2 : (FunLike.evalLinearMap K (ι →₀ K) i ∘ₗ b.repr.toLinearMap) ∘ₗ f =
        a i • (FunLike.evalLinearMap K (ι →₀ K) i ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [h, FunLike.evalLinearMap_apply]
      · simp [h, Ne.symm hj, FunLike.evalLinearMap_apply]
    exact LinearMap.congr_fun h2 v
  have h2 : f.eigenspace z = Submodule.span K (Set.range fun i : {i // a i = z} ↦ b i) := by
    rw [show Set.range (fun i : {i // a i = z} ↦ b i) = b '' {i | a i = z} by ext; simp]
    ext v
    rw [End.mem_eigenspace_iff, b.mem_span_image, ← b.repr.injective.eq_iff, Finsupp.ext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [h1, map_smul, _root_.smul_apply, smul_eq_mul, Finset.mem_coe, Finsupp.mem_support_iff,
      ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero, or_iff_not_imp_right]
    rfl
  rw [h2]
  exact finrank_eq_nat_card_basis
    (Basis.span (b.linearIndependent.comp _ Subtype.val_injective))

section Modes

variable {𝒞 𝒜 X : Type*} [CommRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [Algebra ℂ 𝒜] [DecidableEq X]

/-- **Fermionic modes** `ψ†_x = cd x`, `ψ_x = c x` with the canonical anticommutation relations,
which commute with the image of `φ`. -/
structure IsFermionModes (φ : 𝒞 →ₐ[ℂ] 𝒜) (cd c : X → 𝒜) : Prop where
  commute_cd : ∀ z x, Commute (φ z) (cd x)
  commute_c : ∀ z x, Commute (φ z) (c x)
  c_cd : ∀ x y, c x * cd y + cd y * c x = if x = y then 1 else 0
  cd_cd : ∀ x y, cd x * cd y + cd y * cd x = 0
  c_c : ∀ x y, c x * c y + c y * c x = 0

/-- Modes in a complex algebra, with coefficients in `ℂ`. -/
theorem IsFermionModes.of_complex {cd c : X → 𝒜}
    (h1 : ∀ x y, c x * cd y + cd y * c x = if x = y then 1 else 0)
    (h2 : ∀ x y, cd x * cd y + cd y * cd x = 0) (h3 : ∀ x y, c x * c y + c y * c x = 0) :
    IsFermionModes (Algebra.ofId ℂ 𝒜) cd c :=
  ⟨fun z _ ↦ Algebra.commutes z _, fun z _ ↦ Algebra.commutes z _, h1, h2, h3⟩

end Modes

variable {κ M : Type*} [DecidableEq κ] [AddCommGroup M] [Module ℂ M]

/-- The vectors in which exactly the modes of `F` are occupied. -/
def occupationSpace (cd c : κ → End ℂ M) (F : Finset κ) : Submodule ℂ M :=
  ⨅ k, (cd k * c k).eigenspace (if k ∈ F then 1 else 0)

theorem mem_occupationSpace {cd c : κ → End ℂ M} {F : Finset κ} {v : M} :
    v ∈ occupationSpace cd c F ↔ ∀ k, cd k (c k v) = if k ∈ F then v else 0 := by
  simp only [occupationSpace, Submodule.mem_iInf, End.mem_eigenspace_iff, ite_smul, one_smul,
    zero_smul]
  rfl

private theorem eq_zero_of_eq_neg {v : M} (h : v = -v) : v = 0 := by
  have h1 : (2 : ℂ) • v = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact h
  exact (smul_eq_zero.mp h1).resolve_left two_ne_zero

namespace IsFermionModes

variable {φ : ℂ →ₐ[ℂ] End ℂ M} {cd c : κ → End ℂ M} (h : IsFermionModes φ cd c)
include h

theorem c_cd_apply (k l : κ) (v : M) : c k (cd l v) = (if k = l then v else 0) - cd l (c k v) := by
  have h1 := LinearMap.congr_fun (eq_sub_of_add_eq (h.c_cd k l)) v
  rw [LinearMap.sub_apply] at h1
  refine h1.trans ?_
  split_ifs <;> rfl

theorem cd_cd_apply (k l : κ) (v : M) : cd k (cd l v) = -cd l (cd k v) :=
  LinearMap.congr_fun (eq_neg_of_add_eq_zero_left (h.cd_cd k l)) v

theorem c_c_apply (k l : κ) (v : M) : c k (c l v) = -c l (c k v) :=
  LinearMap.congr_fun (eq_neg_of_add_eq_zero_left (h.c_c k l)) v

theorem cd_cd_self (k : κ) (v : M) : cd k (cd k v) = 0 :=
  eq_zero_of_eq_neg (h.cd_cd_apply k k v)

theorem c_c_self (k : κ) (v : M) : c k (c k v) = 0 :=
  eq_zero_of_eq_neg (h.c_c_apply k k v)

/-- An occupation number is not changed by the operators of another mode. -/
theorem number_cd_apply {k l : κ} (hkl : k ≠ l) (v : M) :
    cd k (c k (cd l v)) = cd l (cd k (c k v)) := by
  rw [h.c_cd_apply, ite_eq_right hkl, zero_sub, map_neg, h.cd_cd_apply k l, neg_neg]

theorem number_c_apply {k l : κ} (hkl : k ≠ l) (v : M) :
    cd k (c k (c l v)) = c l (cd k (c k v)) := by
  rw [h.c_c_apply k l, map_neg, h.c_cd_apply l k, ite_eq_right hkl.symm, zero_sub]

theorem number_apply_number (k : κ) (v : M) : cd k (c k (cd k (c k v))) = cd k (c k v) := by
  rw [h.c_cd_apply, ite_eq_left rfl, map_sub, h.cd_cd_self, sub_zero]

theorem commute_number (k l : κ) : Commute (cd k * c k) (cd l * c l) := by
  rcases eq_or_ne k l with rfl | hkl
  · exact Commute.refl _
  · refine LinearMap.ext fun v ↦ ?_
    change cd k (c k (cd l (c l v))) = cd l (c l (cd k (c k v)))
    rw [h.number_cd_apply hkl, h.number_c_apply hkl]

/-- A creation operator fills an empty mode, and the annihilation operator undoes this. -/
theorem nonempty_insert_equiv {F : Finset κ} {k : κ} (hk : k ∉ F) :
    Nonempty (occupationSpace cd c F ≃ₗ[ℂ] occupationSpace cd c (insert k F)) := by
  have h1 : ∀ v ∈ occupationSpace cd c F, cd k v ∈ occupationSpace cd c (insert k F) := by
    intro v hv
    rw [mem_occupationSpace] at hv ⊢
    intro l
    rcases eq_or_ne l k with rfl | hl
    · rw [h.c_cd_apply, ite_eq_left rfl, map_sub, h.cd_cd_self, sub_zero,
        ite_eq_left (Finset.mem_insert_self _ _)]
    · rw [h.number_cd_apply hl, hv l]
      simp only [Finset.mem_insert, hl, false_or]
      split_ifs <;> simp
  have h2 : ∀ v ∈ occupationSpace cd c (insert k F), c k v ∈ occupationSpace cd c F := by
    intro v hv
    rw [mem_occupationSpace] at hv ⊢
    intro l
    rcases eq_or_ne l k with rfl | hl
    · rw [h.c_c_self, map_zero, ite_eq_right hk]
    · rw [h.number_c_apply hl, hv l]
      simp only [Finset.mem_insert, hl, false_or]
      split_ifs <;> simp
  refine ⟨.ofLinearMap ((cd k).restrict h1) ((c k).restrict h2) ?_ ?_⟩
  · refine LinearMap.ext fun v ↦ Subtype.ext ((mem_occupationSpace.mp v.property k).trans ?_)
    exact ite_eq_left (Finset.mem_insert_self _ _)
  · refine LinearMap.ext fun v ↦ Subtype.ext ((h.c_cd_apply k k v).trans ?_)
    have h3 : c k (v : M) = 0 := by
      have h4 := h.c_cd_apply k k (c k (v : M))
      rwa [mem_occupationSpace.mp v.property k, ite_eq_right hk, map_zero, h.c_c_self, map_zero,
        sub_zero,
        ite_eq_left rfl, eq_comm] at h4
    rw [h3, map_zero, sub_zero, ite_eq_left rfl]
    rfl

theorem nonempty_equiv (F : Finset κ) :
    Nonempty (occupationSpace cd c ∅ ≃ₗ[ℂ] occupationSpace cd c F) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨.refl _ _⟩
  | insert k F hk ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := h.nonempty_insert_equiv hk
    exact ⟨e.trans e'⟩

theorem iSup_occupationSpace [Finite κ] : ⨆ F, occupationSpace cd c F = ⊤ := by
  have := Fintype.ofFinite κ
  have h1 : ∀ (s : Finset κ) (v : M), v ∈ ⨆ F : Finset κ,
      ⨅ k ∈ s, (cd k * c k).eigenspace (if k ∈ F then 1 else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      refine fun v ↦ (iSup_le (α := Submodule ℂ M) fun F w hw ↦ ?_) (ih v)
      have hw' : ∀ k ∈ s, cd k (c k w) = if k ∈ F then w else 0 := by
        intro k hk
        simp only [Submodule.mem_iInf] at hw
        have := End.mem_eigenspace_iff.mp (hw k hk)
        simpa only [mul_apply_eq_comp, ite_smul, one_smul, zero_smul] using this
      have h2 : ∀ k ∈ s, cd k (c k (cd j (c j w))) = if k ∈ F then cd j (c j w) else 0 := by
        intro k hk
        have hkj : k ≠ j := fun h' ↦ hj (h' ▸ hk)
        rw [h.number_cd_apply hkj, h.number_c_apply hkj, hw' k hk]
        split_ifs <;> simp
      rw [← add_sub_cancel (cd j (c j w)) w]
      refine add_mem (Submodule.mem_iSup_of_mem (insert j F) ?_)
        (Submodule.mem_iSup_of_mem (F.erase j) ?_) <;>
      · simp only [Submodule.mem_iInf]
        refine fun k hk ↦ End.mem_eigenspace_iff.mpr ?_
        simp only [mul_apply_eq_comp, ite_smul, one_smul, zero_smul, map_sub]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [h.number_apply_number]
        · have hkj : k ≠ j := fun h' ↦ hj (h' ▸ hk)
          by_cases hF : k ∈ F <;> simp [h2 k hk, hw' k hk, hkj, hF]
  refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
  simpa [occupationSpace] using h1 Finset.univ v

theorem iSupIndep_occupationSpace : iSupIndep (occupationSpace cd c) := by
  have h1 := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun k ↦ cd k * c k)
    fun k l z ↦ End.mapsTo_maxGenEigenspace_of_comm (h.commute_number l k) z
  have h2 : Function.Injective fun (F : Finset κ) (k : κ) ↦ if k ∈ F then (1 : ℂ) else 0 := by
    intro F G hFG
    ext k
    have := congrFun hFG k
    by_cases h3 : k ∈ F <;> by_cases h4 : k ∈ G <;> simp_all
  exact (h1.comp h2).mono fun F ↦ iInf_mono fun k ↦ End.genEigenspace_le_maximal _ _ _

/-- **A basis of vectors with definite occupation numbers**, indexed by the set of the occupied
modes and an element of a given basis of the space without occupied modes. -/
theorem exists_basis [Finite κ] {ι : Type*} (v : Basis ι ℂ (occupationSpace cd c ∅)) :
    ∃ b : Basis (Σ _ : Finset κ, ι) ℂ M, ∀ p, b p ∈ occupationSpace cd c p.1 := by
  have h1 : DirectSum.IsInternal (occupationSpace cd c) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.iSupIndep_occupationSpace
      h.iSup_occupationSpace
  exact ⟨h1.collectedBasis fun F ↦ v.map (h.nonempty_equiv F).some,
    fun p ↦ h1.collectedBasis_mem _ p⟩

variable [Fintype κ]

omit h in
theorem sum_number_apply {F : Finset κ} {v : M} (hv : v ∈ occupationSpace cd c F) (E : κ → ℂ) :
    (∑ k, E k • (cd k * c k)) v = (∑ k ∈ F, E k) • v := by
  simp [LinearMap.sum_apply, mem_occupationSpace.mp hv, Finset.sum_smul]

/-- **The dimension of the state space** is `2 ^ #κ` times that of the space without occupied
modes. -/
theorem finrank_eq :
    finrank ℂ M = 2 ^ Fintype.card κ * finrank ℂ (occupationSpace cd c ∅) := by
  obtain ⟨b, -⟩ := h.exists_basis (Free.chooseBasis ℂ _)
  rw [finrank_eq_nat_card_basis b, finrank_eq_nat_card_basis (Free.chooseBasis ℂ
    (occupationSpace cd c ∅)), Nat.card_congr (Equiv.sigmaEquivProd _ _), Nat.card_prod]
  simp

/-- **The multiplicity of an eigenvalue** of `Σ_k E_k ψ†_k ψ_k`. -/
theorem finrank_eigenspace (E : κ → ℂ) (z : ℂ) :
    finrank ℂ ((∑ k, E k • (cd k * c k)).eigenspace z) =
      Nat.card {F : Finset κ // ∑ k ∈ F, E k = z} * finrank ℂ (occupationSpace cd c ∅) := by
  obtain ⟨b, hb⟩ := h.exists_basis (Free.chooseBasis ℂ _)
  rw [finrank_eigenspace_of_basis b (fun p ↦ sum_number_apply (hb p) E),
    finrank_eq_nat_card_basis (Free.chooseBasis ℂ (occupationSpace cd c ∅)), ← Nat.card_prod]
  exact Nat.card_congr ⟨fun p ↦ (⟨p.val.1, p.property⟩, p.val.2),
    fun p ↦ ⟨⟨p.1.val, p.2⟩, p.1.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit h in
/-- If an eigenvector of `Σ_k E_k ψ†_k ψ_k` has a component along a basis vector in which the modes
of `F` are occupied, the eigenvalue is `Σ_{k ∈ F} E_k`. -/
theorem eq_sum_of_repr_ne_zero {ι : Type*} {b : Basis (Σ _ : Finset κ, ι) ℂ M}
    (hb : ∀ p, b p ∈ occupationSpace cd c p.1) {E : κ → ℂ} {z : ℂ} {v : M}
    (hv : (∑ k, E k • (cd k * c k)) v = z • v) {p : Σ _ : Finset κ, ι} (hp : b.repr v p ≠ 0) :
    z = ∑ k ∈ p.1, E k := by
  have h1 : (FunLike.evalLinearMap ℂ ((Σ _ : Finset κ, ι) →₀ ℂ) p ∘ₗ b.repr.toLinearMap) ∘ₗ
      (∑ k, E k • (cd k * c k)) = (∑ k ∈ p.1, E k) •
        (FunLike.evalLinearMap ℂ ((Σ _ : Finset κ, ι) →₀ ℂ) p ∘ₗ b.repr.toLinearMap) :=
      b.ext fun q ↦ by
    rw [LinearMap.comp_apply, sum_number_apply (hb q)]
    by_cases hq : q = p
    · subst hq; simp [FunLike.evalLinearMap_apply]
    · simp [Ne.symm hq, FunLike.evalLinearMap_apply]
  have h2 := LinearMap.congr_fun h1 v
  rw [LinearMap.comp_apply, hv] at h2
  simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  exact mul_right_cancel₀ hp h2

/-- For a vector `v ≠ 0` there is one set `F` such that, whenever `v` is an eigenvector of
`Σ_k E_k ψ†_k ψ_k`, for one or for several choices of `E`, the eigenvalue is `Σ_{k ∈ F} E_k`. -/
theorem exists_forall_eq_sum {v : M} (hv : v ≠ 0) :
    ∃ F : Finset κ, ∀ (E : κ → ℂ) (z : ℂ), (∑ k, E k • (cd k * c k)) v = z • v →
      z = ∑ k ∈ F, E k := by
  obtain ⟨b, hb⟩ := h.exists_basis (Free.chooseBasis ℂ _)
  obtain ⟨p, hp⟩ : ∃ p, b.repr v p ≠ 0 := by
    by_contra! h0
    exact hv (b.repr.map_eq_zero_iff.mp (Finsupp.ext h0))
  exact ⟨p.1, fun E z hz ↦ eq_sum_of_repr_ne_zero hb hz hp⟩

/-- An eigenvector has definite occupation numbers if its eigenvalue is `Σ_{k ∈ F} E_k` for one set
`F` only. -/
theorem mem_occupationSpace_of_apply_eq {E : κ → ℂ} {F : Finset κ} {z : ℂ}
    (hF : ∀ G : Finset κ, z = ∑ k ∈ G, E k → G = F) {v : M}
    (hv : (∑ k, E k • (cd k * c k)) v = z • v) : v ∈ occupationSpace cd c F := by
  obtain ⟨b, hb⟩ := h.exists_basis (Free.chooseBasis ℂ _)
  rw [← b.linearCombination_repr v]
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
  rw [← hF _ (eq_sum_of_repr_ne_zero hb hv (Finsupp.mem_support_iff.mp hp))]
  exact hb p

/-- **The eigenvalues of `Σ_k E_k ψ†_k ψ_k`** are the sums `Σ_{k ∈ F} E_k` over all sets `F`. -/
theorem hasEigenvalue_iff [Nontrivial M] (E : κ → ℂ) (z : ℂ) :
    (∑ k, E k • (cd k * c k)).HasEigenvalue z ↔ ∃ F : Finset κ, z = ∑ k ∈ F, E k := by
  constructor
  · intro h1
    obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
    obtain ⟨F, hF⟩ := h.exists_forall_eq_sum hv.2
    exact ⟨F, hF E z hv.apply_eq_smul⟩
  · rintro ⟨F, rfl⟩
    obtain ⟨b, hb⟩ := h.exists_basis (Free.chooseBasis ℂ _)
    obtain ⟨p⟩ := b.index_nonempty
    exact End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.mpr (sum_number_apply (hb ⟨F, p.2⟩) E), b.ne_zero _⟩

end IsFermionModes

end ManyBody

end
