/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Optimum
import LGTLean.Net.InvariantFilter.ProductSymmetry
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import QICLean.ManyBody.Sites.Lattice.SupportCounting

/-!
# A gap on the invariant vectors as a gap on all vectors, with commuting local terms

Let `H` commute with a local symmetry (`ManyBody.LocalSymmetry`), and let `P_w` be the projection
onto the vectors that are invariant under the member `w`. If `Φ` is an invariant ground state with a
gap `δ` on the invariant vectors, then for `lam` large enough `Φ` is the unique ground state of

`H + lam Σ_w (1 - P_w)`

with the gap `δ` **on all vectors** (`ManyBody.IsInvariantGroundState.exists_penalty`). The terms
`lam (1 - P_w)` are local, commute with each other and with `H`, and vanish on the invariant
vectors. Their norm is `lam`, which grows with the volume here. So the new Hamiltonian is useful
where the norm of the additional terms does not matter, as in
`LGTLean/States/PEPS/InformationReset.lean`.

The statements mention no gauge theory and belong in QICLean.
-/

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {Λ : Finset (ℤ × ℤ)} {R : ℕ} {n : ↥Λ → ℕ} {W : Type*} [Fintype W]

open Classical in
/-- The terms `lam (1 - P_w)` of the members of a local symmetry, collected by their sites. -/
def LocalSymmetry.penalty (L : LocalSymmetry (fun v ↦ Fin (n v)) W) (R : ℕ) (lam : ℝ) :
    Interaction (fun v ↦ Fin (n v)) fun Y : AdmissibleSupport Λ R ↦ Y.val where
  term Y := ∑ w with L.region w = Y.val, (lam : ℂ) • (1 - L.proj w)
  mem Y := sum_mem fun w hw ↦ by
    rw [← (Finset.mem_filter.1 hw).2]
    exact (supportedOperators _ _).smul_mem
      (sub_mem (one_mem _) (L.proj_mem_supportedOperators w)) _

theorem LocalSymmetry.hamiltonian_penalty (L : LocalSymmetry (fun v ↦ Fin (n v)) W) (lam : ℝ)
    (hL : ∀ w, IsAdmissibleSupport Λ R (L.region w)) :
    (L.penalty R lam).hamiltonian = (lam : ℂ) • ∑ w, (1 - L.proj w) := by
  classical
  change ∑ Y : AdmissibleSupport Λ R, ∑ w with L.region w = Y.val, (lam : ℂ) • (1 - L.proj w) = _
  rw [Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun w ↦ (⟨L.region w, hL w⟩ : AdmissibleSupport Λ R)) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]

omit [Fintype W] in
/-- **The penalty for the vectors that are not invariant.** -/
theorem IsInvariantGroundState.exists_penalty [Finite W] {L : LocalSymmetry (fun v ↦ Fin (n v)) W}
    {H : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {Φ : EuclideanSpace ℂ (∀ v, Fin (n v))}
    {E₀ δ : ℝ} (h : IsInvariantGroundState L H Φ E₀ δ) (hH : H.IsHermitian) (hδ : 0 < δ)
    (hcomm : ∀ w, ∀ u ∈ L.carrier w, Commute H u)
    (hL : ∀ w, IsAdmissibleSupport Λ R (L.region w)) :
    ∃ 𝒩 : Interaction (fun v ↦ Fin (n v)) fun Y : AdmissibleSupport Λ R ↦ Y.val,
      (∀ Y, (𝒩.term Y).IsHermitian) ∧ (∀ Y Z, Commute (𝒩.term Y) (𝒩.term Z)) ∧
      Commute H 𝒩.hamiltonian ∧
      (∀ φ, L.toOnsite.IsInvariantVector φ → toEuclideanLin 𝒩.hamiltonian φ = 0) ∧
      IsGapped (H + 𝒩.hamiltonian) E₀ δ ∧
      groundSpace (H + 𝒩.hamiltonian) E₀ = Submodule.span ℂ {Φ} := by
  classical
  have _ := Fintype.ofFinite W
  obtain ⟨P, hP, hP2, hPc, hPfix, hPrange, hPle⟩ := L.exists_projection
  set M := H - (E₀ : ℂ) • 1 - (δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)))
    with hM
  have hproj (w : W) : (1 - L.proj w).IsHermitian := isHermitian_one.sub isHermitian_fixedMatrix
  have hprojc (w w' : W) : Commute (1 - L.proj w) (1 - L.proj w') :=
    ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (L.commute_proj w w')))
  have hkill (φ) (hφ : L.toOnsite.IsInvariantVector φ) (w : W) :
      toEuclideanLin (1 - L.proj w) φ = 0 := by
    rw [map_sub, LinearMap.sub_apply, toLpLin_one, LinearMap.id_apply,
      LocalSymmetry.proj_apply hφ, sub_self]
  set 𝒩 := L.penalty R ‖M‖ with h𝒩
  have hham := L.hamiltonian_penalty ‖M‖ hL
  rw [← h𝒩] at hham
  have hterm (Y) : (𝒩.term Y).IsHermitian := by
    change (∑ w with L.region w = Y.val, ((‖M‖ : ℝ) : ℂ) • (1 - L.proj w)).IsHermitian
    exact isSelfAdjoint_sum _ fun w _ ↦ (hproj w).smul (Complex.conj_ofReal _)
  have hHN : (H + 𝒩.hamiltonian).IsHermitian := hH.add (Interaction.isHermitian_hamiltonian hterm)
  have hkill' (φ) (hφ : L.toOnsite.IsInvariantVector φ) : toEuclideanLin 𝒩.hamiltonian φ = 0 := by
    rw [hham, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_eq_zero fun w _ ↦ hkill φ hφ w, smul_zero]
  -- the operator inequality
  have hpos : (M + 𝒩.hamiltonian).PosSemidef := by
    have hMh : M.IsHermitian := hH.gap E₀ δ Φ
    have hPΦ : P *ᵥ WithLp.ofLp Φ = WithLp.ofLp Φ :=
      congrArg WithLp.ofLp (hPfix Φ h.isInvariantVector)
    have hproj1 : P * vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)) =
        vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)) := by rw [mul_vecMulVec, hPΦ]
    have hproj2 : vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)) * P =
        vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)) := by
      have h1 := congrArg conjTranspose hproj1
      rwa [conjTranspose_mul, conjTranspose_vecMulVec, star_star, hP.eq] at h1
    have hMP : Commute M P :=
      ((hPc H hcomm).sub_left ((Commute.one_left P).smul_left _)).sub_left
        (((Commute.one_left P).sub_left (hproj2.trans hproj1.symm)).smul_left _)
    have hgap : Entropy.HasInvariantGap L.toOnsite H Φ E₀ δ := h.gap
    have h1 := hgap.posSemidef hH hP hPrange
    rw [← hM] at h1
    have h2 : (M + (‖M‖ : ℝ) • (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)).PosSemidef := by
      have h3 := hMh.neg.le_norm_smul_one
      rw [norm_neg, Matrix.le_iff, sub_neg_eq_add, add_comm] at h3
      exact h3
    have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
    have h3 := h2.mul_mul_conjTranspose_same (1 - P)
    rw [hQ.eq] at h3
    have h4 := (Matrix.le_iff.1 hPle).smul (norm_nonneg M)
    have hQ2 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub P, hP2]; simp
    have h5 : M = P * M * P + (1 - P) * M * (1 - P) := by
      have e1 : P * M * P = M * P := by rw [← hMP.eq, Matrix.mul_assoc, hP2]
      have e2 : (1 - P) * M * (1 - P) = M * (1 - P) := by
        have h6 : Commute M (1 - P) := (Commute.one_right M).sub_right hMP
        rw [← h6.eq, Matrix.mul_assoc, hQ2]
      rw [e1, e2, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have h6 := (h1.add h3).add h4
    convert h6 using 1
    rw [hham, Complex.coe_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hQ2]
    nth_rewrite 1 [h5]
    simp only [smul_sub]
    abel
  refine ⟨𝒩, hterm, fun Y Z ↦ ?_, ?_, hkill', ?_⟩
  · exact Commute.sum_left _ _ _ fun w _ ↦ Commute.sum_right _ _ _ fun w' _ ↦
      ((hprojc w w').smul_left _).smul_right _
  · rw [hham]
    exact (Commute.sum_right _ _ _ fun w _ ↦ (Commute.one_right H).sub_right
      (commute_fixedMatrix (L.conjTranspose_mem w) (hcomm w))).smul_right _
  · have h1 : IsInvariantGroundState
        (LocalSymmetry.empty.{0, 0, 0} fun v : ↥Λ ↦ Fin (n v)) (H + 𝒩.hamiltonian) Φ E₀ δ := by
      refine ⟨h.norm_eq_one, LocalSymmetry.isInvariantVector_empty Φ, ?_, fun v _ ↦ ?_⟩
      · rw [map_add, LinearMap.add_apply, h.eigen, hkill' Φ h.isInvariantVector, add_zero]
      · refine Matrix.PosSemidef.gap_le (H := H + 𝒩.hamiltonian) (Ω := Φ) ?_ v
        convert hpos using 1
        rw [hM]
        abel
    exact h1.isGapped hHN hδ LocalSymmetry.isInvariantVector_empty

end ManyBody

end
