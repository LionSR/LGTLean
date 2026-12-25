/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Penalty
import LGTLean.Net.ProductTerms.Padding

/-!
# Symmetries and idle factors

The sites of a system get idle factors, so that all sites have the same number of states
(`LGTLean/Net/ProductTerms/Padding.lean`). A local symmetry of the system acts as `u ⊗ 1`
(`LGT.ProductTerms.padSymmetry`). An invariant ground state `Φ` with a gap `Δ` on the invariant
vectors gives the invariant ground state `Φ ⊗ |0⟩` of the Hamiltonian with idle factors, with the
gap `Δ` on the invariant vectors (`LGT.ProductTerms.isInvariantGroundState_pad`).

*Proof.* With commuting local terms that vanish on the invariant vectors the gap is one on all
vectors (`ManyBody.IsInvariantGroundState.exists_penalty`), and the theorem for a gap on all vectors
applies (`LGT.ProductTerms.isGapped_padInteraction`).

The statements mention no gauge theory and belong in QICLean.
-/

open Matrix ManyBody
open scoped InnerProductSpace ComplexOrder Kronecker

noncomputable section

namespace LGT

namespace ProductTerms

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {n m : V → ℕ} {q : ℕ} (hq : ∀ v, n v * m v = q)

theorem padOp_mul (S T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) :
    padOp hq (S * T) = padOp hq S * padOp hq T := by
  classical
  rw [padOp, padOp, padOp, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq V] in
theorem padOp_one : padOp hq (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) = 1 := by
  rw [padOp, one_kronecker_one, reindex_apply, submatrix_one_equiv]

omit [DecidableEq V] in
theorem conjTranspose_padOp (T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) :
    (padOp hq T)ᴴ = padOp hq Tᴴ := by
  rw [padOp, padOp, conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one]

/-- The components of a vector for a state `b` of the idle factors. -/
def idleSlice (b : ∀ v, Fin (m v)) (φ : EuclideanSpace ℂ (V → Fin q)) :
    EuclideanSpace ℂ (∀ v, Fin (n v)) := WithLp.toLp 2 fun a ↦ φ (padEquiv hq (a, b))

/-- The operator `T ⊗ 1` acts on the components. -/
theorem idleSlice_padOp (T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) (b : ∀ v, Fin (m v))
    (φ : EuclideanSpace ℂ (V → Fin q)) :
    idleSlice hq b (toEuclideanLin (padOp hq T) φ) = toEuclideanLin T (idleSlice hq b φ) := by
  classical
  ext a
  change ∑ y, padOp hq T (padEquiv hq (a, b)) y * φ y = ∑ a', T a a' * φ (padEquiv hq (a', b))
  rw [← (padEquiv hq).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ ?_) (by simp)]
  · rw [padOp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp
  · rw [padOp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [Ne.symm hb']

omit [Fintype V] [DecidableEq V] in
theorem ext_idleSlice {φ χ : EuclideanSpace ℂ (V → Fin q)}
    (h : ∀ b, idleSlice hq b φ = idleSlice hq b χ) : φ = χ := by
  ext x
  have h1 := congrArg (fun ψ : EuclideanSpace ℂ (∀ v, Fin (n v)) ↦ ψ ((padEquiv hq).symm x).1)
    (h ((padEquiv hq).symm x).2)
  simpa [idleSlice] using h1

/-- **The local symmetry `u ⊗ 1`.** -/
def padSymmetry {W : Type*} (L : LocalSymmetry (fun v ↦ Fin (n v)) W) :
    LocalSymmetry (fun _ : V ↦ Fin q) W where
  carrier w := padOp hq '' L.carrier w
  region := L.region
  conjTranspose_mul_self := by
    rintro w _ ⟨u, hu, rfl⟩
    rw [conjTranspose_padOp, ← padOp_mul, L.conjTranspose_mul_self w u hu, padOp_one]
  conjTranspose_mem := by
    rintro w _ ⟨u, hu, rfl⟩
    exact ⟨uᴴ, L.conjTranspose_mem w u hu, (conjTranspose_padOp hq u).symm⟩
  mem := by
    rintro w _ ⟨u, hu, rfl⟩
    exact padOp_mem hq (L.mem w u hu)
  exists_factor := by
    rintro w _ ⟨u, hu, rfl⟩ D
    obtain ⟨a, ha, b, hb, rfl, hbb⟩ := L.exists_factor w u hu D
    exact ⟨_, padOp_mem hq ha, _, padOp_mem hq hb, padOp_mul hq a b, by
      rw [conjTranspose_padOp, ← padOp_mul, hbb, padOp_one]⟩
  commute := by
    rintro w w' hw _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    change _ * _ = _ * _
    rw [← padOp_mul, ← padOp_mul, (L.commute w w' hw u hu u' hu').eq]

theorem isInvariantVector_padSymmetry_iff {W : Type*} {L : LocalSymmetry (fun v ↦ Fin (n v)) W}
    {φ : EuclideanSpace ℂ (V → Fin q)} :
    (padSymmetry hq L).toOnsite.IsInvariantVector φ ↔
      ∀ b, L.toOnsite.IsInvariantVector (idleSlice hq b φ) := by
  constructor
  · intro h b u hu
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
    rw [← idleSlice_padOp, h _ (Set.mem_iUnion.2 ⟨w, u, hw, rfl⟩)]
  · intro h _ hu
    obtain ⟨w, u, hw, rfl⟩ := Set.mem_iUnion.1 hu
    exact ext_idleSlice hq fun b ↦ by rw [idleSlice_padOp, h b u (Set.mem_iUnion.2 ⟨w, hw⟩)]

end General

section Plane

variable {Λ : Finset (ℤ × ℤ)} {R : ℕ} {n m : ↥Λ → ℕ} {q : ℕ} (hq : ∀ v, n v * m v = q)
  [∀ v, NeZero (m v)]
  {h : Interaction (fun v ↦ Fin (n v)) fun X : AdmissibleSupport Λ R ↦ X.val} {Δ : ℝ}
  {W : Type*} [Finite W] {L : LocalSymmetry (fun v ↦ Fin (n v)) W}

omit [Finite W] in
/-- The symmetry `u ⊗ 1` commutes with the Hamiltonian with idle factors. -/
theorem commute_padInteraction (hcomm : ∀ w, ∀ u ∈ L.carrier w, Commute h.hamiltonian u) (w : W) :
    ∀ u ∈ (padSymmetry hq L).carrier w, Commute (padInteraction hq h Δ).hamiltonian u := by
  rintro _ ⟨u, hu, rfl⟩
  rw [hamiltonian_padInteraction, padOp]
  have h1 : Commute (h.hamiltonian ⊗ₖ (1 : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ) +
      (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) ⊗ₖ
        ((Δ : ℂ) • productBasisPenalty (0 : ∀ v, Fin (m v))))
      (u ⊗ₖ (1 : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ)) := by
    change _ * _ = _ * _
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, (hcomm w u hu).eq]
  exact h1.map (reindexRingEquiv ℂ (padEquiv hq))

/-- **An invariant ground state with idle factors**: the gap on the invariant vectors remains. -/
theorem isInvariantGroundState_pad (hh : ∀ X, (h.term X).IsHermitian) (hΔ : 0 < Δ)
    (hcomm : ∀ w, ∀ u ∈ L.carrier w, Commute h.hamiltonian u)
    (hL : ∀ w, IsAdmissibleSupport Λ R (L.region w)) {Φ : EuclideanSpace ℂ (∀ v, Fin (n v))} {E : ℝ}
    (hΦ : IsInvariantGroundState L h.hamiltonian Φ E Δ) :
    IsInvariantGroundState (padSymmetry hq L) (padInteraction hq h Δ).hamiltonian (padVector hq Φ) E
      Δ := by
  obtain ⟨𝒩, h𝒩, -, -, hkill, hgap, hspan⟩ :=
    hΦ.exists_penalty (Interaction.isHermitian_hamiltonian hh) hΔ hcomm hL
  let g : Interaction (fun v ↦ Fin (n v)) fun X : AdmissibleSupport Λ R ↦ X.val :=
    { term := fun X ↦ h.term X + 𝒩.term X
      mem := fun X ↦ add_mem (h.mem X) (𝒩.mem X) }
  have hg : g.hamiltonian = h.hamiltonian + 𝒩.hamiltonian := Finset.sum_add_distrib
  have hgh : ∀ X, (g.term X).IsHermitian := fun X ↦ (hh X).add (h𝒩 X)
  rw [← hg] at hgap hspan
  have h1 := isGapped_padInteraction hq hgh hΔ hgap
  have h2 := groundSpace_padInteraction hq hgh hΔ hgap hspan
  have hpad : (padInteraction hq g Δ).hamiltonian =
      (padInteraction hq h Δ).hamiltonian + padOp hq 𝒩.hamiltonian := by
    rw [hamiltonian_padInteraction, hamiltonian_padInteraction, hg, Matrix.add_kronecker]
    ext x y
    simp only [padOp, reindex_apply, submatrix_apply, Matrix.add_apply]
    ring
  have hzero (φ) (hφ : (padSymmetry hq L).toOnsite.IsInvariantVector φ) :
      toEuclideanLin (padInteraction hq g Δ).hamiltonian φ =
        toEuclideanLin (padInteraction hq h Δ).hamiltonian φ := by
    have h3 : toEuclideanLin (padOp hq 𝒩.hamiltonian) φ = 0 := ext_idleSlice hq fun b ↦ by
      rw [idleSlice_padOp, hkill _ ((isInvariantVector_padSymmetry_iff hq).1 hφ b)]
      rfl
    rw [hpad, map_add, LinearMap.add_apply, h3, add_zero]
  have hinv : (padSymmetry hq L).toOnsite.IsInvariantVector (padVector hq Φ) := by
    rw [isInvariantVector_padSymmetry_iff]
    intro b
    by_cases hb : b = 0
    · have h3 : idleSlice hq b (padVector hq Φ) = Φ := by
        ext a
        change padVector hq Φ (padEquiv hq (a, b)) = _
        rw [padVector_apply, Equiv.symm_apply_apply, ite_eq_left hb]
      rw [h3]
      exact hΦ.isInvariantVector
    · have h3 : idleSlice hq b (padVector hq Φ) = 0 := by
        ext a
        change padVector hq Φ (padEquiv hq (a, b)) = _
        rw [padVector_apply, Equiv.symm_apply_apply, ite_eq_right hb]
        rfl
      rw [h3]
      exact fun u _ ↦ map_zero _
  have hnorm : ‖padVector hq Φ‖ = 1 := (norm_padVector hq Φ).trans hΦ.norm_eq_one
  have hherm : (padInteraction hq g Δ).hamiltonian.IsHermitian := by
    rw [hamiltonian_padInteraction]
    refine IsHermitian.reindex (IsHermitian.add ?_ ?_) _
    · rw [IsHermitian, conjTranspose_kronecker, (Interaction.isHermitian_hamiltonian hgh).eq,
        conjTranspose_one]
    · rw [IsHermitian, conjTranspose_kronecker, (isHermitian_idleTotal Δ).eq, conjTranspose_one]
  refine ⟨hnorm, hinv, ?_, fun v hv ↦ ?_⟩
  · rw [← hzero _ hinv]
    exact mem_groundSpace_iff.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  · rw [← hzero v hv]
    exact (h1.posSemidef_sub_smul_one hherm hnorm h2).gap_le v

end Plane

end ProductTerms

end LGT

end
