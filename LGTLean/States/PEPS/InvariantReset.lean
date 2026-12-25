/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Intertwiner
import LGTLean.Net.InvariantFilter.PairedCopies
import LGTLean.States.PEPS.InformationReset

/-!
# The information reset, with a gap on the invariant vectors

Let `Ω` be a state on at most `L²` sites of the plane that is invariant under a local symmetry of
the Hamiltonian, for instance under the gauge transformations. Let the gap `Δ` be known **on the
invariant vectors only** (`ManyBody.IsInvariantGroundState`). Then the information reset of
`LGTLean.States.PEPS.InformationReset` holds with the same width and the same threshold
(`LGT.ProductTerms.information_reset_invariant`): a bound `b` for the mutual information of `A` and
`C` improves to `L^(-p)` for the parts of `A` and `C` that are farther than `C_p (1 + b + log L)`
from their complements. Nothing is assumed about the energy of other vectors, for instance of those
with static charges. A gap on all vectors is the case of the symmetry without members.

**The difficulty.** The reset compares `Ω ⊗ Ω` on two copies with `F (Ω ⊗ Ω)`, where `F` exchanges
the copies on `A`. The second vector is not invariant under a member whose sites cross `A`, so the
gap does not apply to it directly.

**The proof.** Let `P` be the projection onto the invariant vectors, `Π = P ⊗ P`, and
`K = H ⊗ 1 + 1 ⊗ H`.

* `F (Ω ⊗ Ω)` is invariant under the exchanged symmetry, with the projection `F Π F`, and on the
  range of this projection `F K F` has the gap `Δ`
  (`LGT.ProductTerms.gap_pairHamiltonian`, `LGT.ProductTerms.gap_exchangeOp_conj`).
* There is an operator `W` on the buffer `(A ∪ C)ᶜ` with a matrix element of at least `e^{-2b}`
  between the two vectors (`LGT.ProductTerms.exists_buffer_operator`). It can be chosen with
  `F Π F W = W Π`, if it may also act on the sites of the members that meet the buffer or cross `A`
  (`LGT.ProductTerms.exists_intertwined_operator`).
* For such a `W` the Gaussian filter between `F K F` and `K` does not see a penalty `λ (1 - Π)`, so
  that the gaps on the two ranges are enough
  (`LGTLean.Net.InvariantFilter.Intertwiner`). The filter is that of the Hamiltonian without a
  penalty, and its localization has the constants of
  `LGT.ProductTerms.supported_gaussian_integral_onsite`.

**The gap is a hypothesis.** The statements mention no gauge theory and belong in TNLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Lemma 3.3, as formalized in TNLean, for a gap on all vectors. The manuscript was not consulted for
  this file; the number is that recorded in TNLean.
-/

open Matrix ManyBody TNLean.PEPS.Approximation
open GaussianFilter (resetCutoff resetVariance resetCutoff_pos resetVariance_pos)
open scoped InnerProductSpace Matrix.Norms.L2Operator Kronecker ComplexOrder NNReal

noncomputable section

namespace LGT

namespace ProductTerms

/-- The error of the Gaussian filter of the reset. -/
theorem reset_error_le {Δ r b L : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hL : 1 ≤ L) :
    let B := 1 + b + Real.log L
    let h := Real.toNNReal (resetVariance Δ r * B)
    let T := resetCutoff Δ r * B
    Real.exp (-(h : ℝ) * Δ ^ 2 / 2) + 2 * Real.exp (-T ^ 2 / (2 * (h : ℝ))) ≤
      3 * Real.exp (-10 * b) * L ^ (-r) := by
  intro B h T
  have hlog := Real.log_nonneg hL
  have hB : 0 < B := by positivity
  have hA := resetVariance_pos hΔ hr
  have hh : (h : ℝ) = resetVariance Δ r * B := Real.coe_toNNReal _ (by positivity)
  have h1 : -(h : ℝ) * Δ ^ 2 / 2 = -((30 + r) * B) := by
    rw [hh, resetVariance]
    field_simp
  have h2 : -T ^ 2 / (2 * (h : ℝ)) = -((30 + r) * B) := by
    have h3 : (30 + r) ≠ 0 := by positivity
    rw [hh]
    change -(resetCutoff Δ r * B) ^ 2 / _ = _
    rw [resetVariance, resetCutoff]
    field_simp
  have h3 : Real.exp (-((30 + r) * B)) ≤ Real.exp (-10 * b) * L ^ (-r) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    change -((30 + r) * (1 + b + Real.log L)) ≤ _
    nlinarith [mul_nonneg hr hb, mul_nonneg hr hlog]
  rw [h1, h2]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The vector `Ω ⊗ Ω` on the paired copies. -/
def pairVector (Ω : EuclideanSpace ℂ (V → Fin q)) : EuclideanSpace ℂ (V → Fin (q * q)) :=
  WithLp.toLp 2 fun c ↦ Ω ((pairCoords V q).symm c).1 * Ω ((pairCoords V q).symm c).2

/-- The Hamiltonian `H ⊗ 1 + 1 ⊗ H` on the paired copies. -/
def pairHamiltonian (H : Matrix (V → Fin q) (V → Fin q) ℂ) :
    Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ :=
  reindex (pairCoords V q) (pairCoords V q) (doubledHamiltonian H)

omit [DecidableEq V] in
theorem pairHamiltonian_eq (H : Matrix (V → Fin q) (V → Fin q) ℂ) :
    pairHamiltonian H = pairOp H 1 + pairOp 1 H := rfl

omit [DecidableEq V] in
theorem isHermitian_pairHamiltonian {H : Matrix (V → Fin q) (V → Fin q) ℂ} (hH : H.IsHermitian) :
    (pairHamiltonian H).IsHermitian :=
  (PlaneInteraction.doubledHamiltonian_isHermitian hH).reindex _

/-- The paired form of a vector equation. -/
theorem toEuclideanLin_pairOp (P P' : Matrix (V → Fin q) (V → Fin q) ℂ)
    (Ω : EuclideanSpace ℂ (V → Fin q)) (hP : toEuclideanLin P Ω = Ω)
    (hP' : toEuclideanLin P' Ω = Ω) :
    toEuclideanLin (pairOp P P') (pairVector Ω) = pairVector Ω := by
  have h1 : (P ⊗ₖ P') *ᵥ doubledVector (WithLp.ofLp Ω) = doubledVector (WithLp.ofLp Ω) := by
    have h2 : P *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω := congrArg WithLp.ofLp hP
    have h3 : P' *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω := congrArg WithLp.ofLp hP'
    funext ⟨i, j⟩
    have h4 : ((P ⊗ₖ P') *ᵥ doubledVector (WithLp.ofLp Ω)) (i, j) =
        (P *ᵥ WithLp.ofLp Ω) i * (P' *ᵥ WithLp.ofLp Ω) j := by
      simp only [mulVec, dotProduct, doubledVector, kroneckerMap_apply, Fintype.sum_prod_type,
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h4, h2, h3]
    rfl
  apply WithLp.ofLp_injective 2
  change (reindex (pairCoords V q) (pairCoords V q) (P ⊗ₖ P')) *ᵥ
    (doubledVector (WithLp.ofLp Ω) ∘ (pairCoords V q).symm) = _
  rw [Matrix.reindex_mulVec, h1]
  rfl

theorem norm_pairVector {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1) :
    ‖pairVector Ω‖ = 1 :=
  (EuclideanSpace.norm_toLp_comp_equiv (pairCoords V q).symm
    (doubledVector (WithLp.ofLp Ω))).trans
      (norm_doubledVector (by rw [← EuclideanSpace.norm_sq_eq, hΩ, one_pow]))

/-- **The gap of the doubled Hamiltonian on the invariant vectors.** -/
theorem gap_pairHamiltonian {H P : Matrix (V → Fin q) (V → Fin q) ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) {E₀ Δ : ℝ} (hΔ : 0 ≤ Δ)
    {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1) (hPΩ : toEuclideanLin P Ω = Ω)
    (hgap : ∀ v, toEuclideanLin P v = v → Δ * (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2) (v : EuclideanSpace ℂ (V → Fin (q * q)))
    (hv : toEuclideanLin (pairOp P P) v = v) :
    Δ * (‖v‖ ^ 2 - ‖⟪pairVector Ω, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin (pairHamiltonian H) v⟫_ℂ).re - (2 * E₀) * ‖v‖ ^ 2 := by
  obtain ⟨l, hl⟩ := GaussianFilter.exists_posSemidef_add_smul_one_sub hH hP hc hPΩ hgap
  have h1 := (hl l le_rfl).doubled_gap
    (by rw [← EuclideanSpace.norm_sq_eq, hΩ, one_pow]) hΔ
  have h2 : (pairHamiltonian (H + (l : ℂ) • (1 - P)) - ((2 * E₀ : ℝ) : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp (pairVector Ω))
        (star (WithLp.ofLp (pairVector Ω))))).PosSemidef := by
    convert h1.submatrix (pairCoords V q).symm using 1
    ext x y
    simp only [pairHamiltonian, reindex_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply, pairVector,
      doubledVector, (pairCoords V q).symm.injective.eq_iff]
  have h3 := h2.gap_le v
  have h4 : ∀ B : Matrix (V → Fin q) (V → Fin q) ℂ, B * P = 0 →
      toEuclideanLin (pairOp B 1) v = 0 ∧ toEuclideanLin (pairOp 1 B) v = 0 := fun B hB ↦ by
    constructor <;> rw [← hv, ← toEuclideanLin_mul_apply, ← pairOp_mul, hB, Matrix.one_mul]
    · simp [pairOp]
    · simp [pairOp]
  have h5 : toEuclideanLin (pairHamiltonian (H + (l : ℂ) • (1 - P))) v =
      toEuclideanLin (pairHamiltonian H) v := by
    have h6 : pairHamiltonian (H + (l : ℂ) • (1 - P)) =
        pairHamiltonian H + (pairOp ((l : ℂ) • (1 - P)) 1 + pairOp 1 ((l : ℂ) • (1 - P))) := by
      simp only [pairHamiltonian_eq, pairOp, add_kronecker, kronecker_add]
      ext x y
      simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
      ring
    obtain ⟨h7, h8⟩ := h4 ((l : ℂ) • (1 - P)) (by
      rw [Matrix.smul_mul, Matrix.sub_mul, hP.isIdempotentElem.eq, Matrix.one_mul, sub_self,
        smul_zero])
    rw [h6, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h7, h8, add_zero, add_zero]
  rwa [h5] at h3

/-- The exchange preserves the norm, and it is its own inverse. -/
theorem exchangeOp_apply_apply (A : Finset V) (v : EuclideanSpace ℂ (V → Fin (q * q))) :
    toEuclideanLin (exchangeOp A) (toEuclideanLin (exchangeOp A) v) = v := by
  rw [← toEuclideanLin_mul_apply, exchangeOp_mul_self, toLpLin_one, LinearMap.id_apply]

theorem inner_exchangeOp (A : Finset V) (v w : EuclideanSpace ℂ (V → Fin (q * q))) :
    ⟪toEuclideanLin (exchangeOp A) v, w⟫_ℂ = ⟪v, toEuclideanLin (exchangeOp A) w⟫_ℂ :=
  isSymmetric_toEuclideanLin_iff.2 (conjTranspose_exchangeOp A) v w

theorem norm_exchangeOp (A : Finset V) (v : EuclideanSpace ℂ (V → Fin (q * q))) :
    ‖toEuclideanLin (exchangeOp A) v‖ = ‖v‖ := by
  have h1 : ⟪toEuclideanLin (exchangeOp A) v, toEuclideanLin (exchangeOp A) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_exchangeOp, exchangeOp_apply_apply]
  rw [@norm_eq_sqrt_re_inner ℂ, h1, ← @norm_eq_sqrt_re_inner ℂ]

/-- The gap of `F K F` at `F ψ` on the range of `F Π F`. -/
theorem gap_exchangeOp_conj (A : Finset V) {K Q : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ}
    {E Δ : ℝ} {ψ : EuclideanSpace ℂ (V → Fin (q * q))}
    (hgap : ∀ v, toEuclideanLin Q v = v → Δ * (‖v‖ ^ 2 - ‖⟪ψ, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin K v⟫_ℂ).re - E * ‖v‖ ^ 2) (v : EuclideanSpace ℂ (V → Fin (q * q)))
    (hv : toEuclideanLin (exchangeOp A * Q * exchangeOp A) v = v) :
    Δ * (‖v‖ ^ 2 - ‖⟪toEuclideanLin (exchangeOp A) ψ, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin (exchangeOp A * K * exchangeOp A) v⟫_ℂ).re - E * ‖v‖ ^ 2 := by
  have h1 := hgap (toEuclideanLin (exchangeOp A) v) (by
    have h2 := congrArg (toEuclideanLin (exchangeOp A)) hv
    rwa [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, exchangeOp_apply_apply] at h2)
  rw [norm_exchangeOp, ← inner_exchangeOp, inner_exchangeOp A v] at h1
  rwa [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

theorem isStarProjection_pairOp {P : Matrix (V → Fin q) (V → Fin q) ℂ} (hP : IsStarProjection P) :
    IsStarProjection (pairOp P P) where
  isIdempotentElem := by
    change pairOp P P * pairOp P P = _
    rw [← pairOp_mul, hP.isIdempotentElem.eq]
  isSelfAdjoint := by
    change (pairOp P P)ᴴ = _
    rw [conjTranspose_pairOp, show Pᴴ = P from hP.isSelfAdjoint]

theorem commute_pairHamiltonian {H P : Matrix (V → Fin q) (V → Fin q) ℂ} (hc : Commute H P) :
    Commute (pairHamiltonian H) (pairOp P P) := by
  rw [pairHamiltonian_eq]
  refine Commute.add_left ?_ ?_ <;> change _ * _ = _ * _ <;>
    rw [← pairOp_mul, ← pairOp_mul, hc.eq, Matrix.one_mul, Matrix.mul_one]

/-- What the exchange does to a product. -/
theorem exchangeOp_conj_mul (A : Finset V) (B B' : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ) :
    exchangeOp A * (B * B') * exchangeOp A =
      exchangeOp A * B * exchangeOp A * (exchangeOp A * B' * exchangeOp A) := by
  calc _ = exchangeOp A * B * 1 * B' * exchangeOp A := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← exchangeOp_mul_self A]; simp only [Matrix.mul_assoc]

theorem isStarProjection_exchangeOp_conj (A : Finset V)
    {Q : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ} (hQ : IsStarProjection Q) :
    IsStarProjection (exchangeOp A * Q * exchangeOp A) where
  isIdempotentElem := by
    change _ * _ = _
    rw [← exchangeOp_conj_mul, hQ.isIdempotentElem.eq]
  isSelfAdjoint := by
    change (_)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_exchangeOp,
      show Qᴴ = Q from hQ.isSelfAdjoint, Matrix.mul_assoc]

/-- **The filter of the reset between `K` and `F_A K F_A`, with a gap on the range of `P`.** Let `Ω`
be a unit eigenvector of `H` in the range of a projection `P` that commutes with `H`, with the gap
`Δ` on this range. Let `W` be a contraction on two copies with `F Π F W = W Π`, `Π = P ⊗ P`. Then
the filter of `W` maps `Ω ⊗ Ω` to `z F (Ω ⊗ Ω)`, and its adjoint goes back, up to
`3 e^{-10b} L^{-r}`, with `z = ⟨F (Ω ⊗ Ω), W (Ω ⊗ Ω)⟩`. -/
theorem reset_filter_estimate {H P : Matrix (V → Fin q) (V → Fin q) ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) {E₀ Δ r b : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r)
    (hb : 0 ≤ b) {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1) (hPΩ : toEuclideanLin P Ω = Ω)
    (heig : toEuclideanLin H Ω = (E₀ : ℂ) • Ω)
    (hgap : ∀ v, toEuclideanLin P v = v → Δ * (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2) (A : Finset V)
    {W : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ} (hWn : ‖W‖ ≤ 1)
    (hW : exchangeOp A * pairOp P P * exchangeOp A * W = W * pairOp P P) {L : ℝ} (hL : 1 ≤ L) :
    let ψ := pairVector Ω
    let Φ := toEuclideanLin (exchangeOp A) ψ
    let z := ⟪Φ, toEuclideanLin W ψ⟫_ℂ
    let B := 1 + b + Real.log L
    let M := GaussianFilter.gaussianIntertwinerTruncated (Real.toNNReal (resetVariance Δ r * B))
      (resetCutoff Δ r * B) (exchangeOp A * pairHamiltonian H * exchangeOp A) (pairHamiltonian H) W
    ‖toEuclideanLin M ψ - z • Φ‖ ≤ 3 * Real.exp (-10 * b) * L ^ (-r) ∧
      ‖toEuclideanLin Mᴴ Φ - star z • ψ‖ ≤ 3 * Real.exp (-10 * b) * L ^ (-r) := by
  intro ψ Φ z B M
  have hψ : ‖ψ‖ = 1 := norm_pairVector hΩ
  have hK := isHermitian_pairHamiltonian (q := q) hH
  have hKψ : toEuclideanLin (pairHamiltonian H) ψ = ((2 * E₀ : ℝ) : ℂ) • ψ := by
    apply WithLp.ofLp_injective 2
    change (reindex (pairCoords V q) (pairCoords V q) (doubledHamiltonian H)) *ᵥ
      (doubledVector (WithLp.ofLp Ω) ∘ (pairCoords V q).symm) = _
    rw [Matrix.reindex_mulVec, doubledHamiltonian_mulVec
      (show H *ᵥ WithLp.ofLp Ω = (E₀ : ℂ) • WithLp.ofLp Ω from congrArg WithLp.ofLp heig)]
    rfl
  have hB : 0 ≤ B := by have := Real.log_nonneg hL; positivity
  have h1 := GaussianFilter.gaussianIntertwinerTruncated_two_sided_of_gap_on_range
    (Real.toNNReal (resetVariance Δ r * B)) (T := resetCutoff Δ r * B)
    (mul_nonneg (resetCutoff_pos hΔ hr).le hB)
    (H' := exchangeOp A * pairHamiltonian H * exchangeOp A)
    (H := pairHamiltonian H) (P' := exchangeOp A * pairOp P P * exchangeOp A) (P := pairOp P P)
    (Ψ := ψ) (Φ := Φ) (E₀ := 2 * E₀) (Δ := Δ) (W := W)
    (by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_exchangeOp, hK.eq,
      Matrix.mul_assoc]) hK (isStarProjection_exchangeOp_conj A (isStarProjection_pairOp hP))
    (isStarProjection_pairOp hP) (by
      change _ * _ = _ * _
      rw [← exchangeOp_conj_mul, ← exchangeOp_conj_mul, (commute_pairHamiltonian hc).eq])
    (commute_pairHamiltonian hc) hW hψ ((norm_exchangeOp A _).trans hψ) hKψ
    (by rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, exchangeOp_apply_apply, hKψ,
      map_smul]) (toEuclideanLin_pairOp P P Ω hPΩ hPΩ)
    (by rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, exchangeOp_apply_apply,
      toEuclideanLin_pairOp P P Ω hPΩ hPΩ]) hΔ
    (gap_pairHamiltonian hH hP hc hΔ.le hΩ hPΩ hgap)
    (gap_exchangeOp_conj A (gap_pairHamiltonian hH hP hc hΔ.le hΩ hPΩ hgap))
  have h2 := (mul_le_of_le_one_right (by positivity) hWn).trans (reset_error_le hΔ hr hb hL)
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

omit [DecidableEq V] in
theorem pairOp_one : pairOp (1 : Matrix (V → Fin q) (V → Fin q) ℂ) 1 = 1 := by
  rw [pairOp, one_kronecker_one, reindex_apply, submatrix_one_equiv]

private theorem norm_sub_le_of_norm_sub_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {x Φ : E} (hΦ : ‖Φ‖ = 1) {z ζ : ℂ} {a a' : ℝ} (h : ‖x - z • Φ‖ ≤ a)
    (h' : ‖x - ζ • Φ‖ ≤ a') : ‖ζ - z‖ ≤ a + a' := by
  calc ‖ζ - z‖ = ‖(x - z • Φ) - (x - ζ • Φ)‖ := by
        rw [sub_sub_sub_cancel_left, ← sub_smul, norm_smul, hΦ, mul_one]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h h')

/-- **An operator on the buffer with a large overlap.** Let the mutual information of `A` and `C` in
the unit vector `Ω` be at most `b`. There is a contraction `W` on the two copies of the buffer
`(A ∪ C)ᶜ` with `⟨F_A (Ω ⊗ Ω), W (Ω ⊗ Ω)⟩ = z ≥ e^{-2b}`. **No Hamiltonian is involved.**

This is read off from TNLean's filter for the auxiliary Hamiltonian `1 - |Ω⟩⟨Ω|`, which has a gap
for every `Ω`. -/
theorem exists_buffer_operator {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1) {A C : Finset V}
    (hAC : Disjoint A C) {b : ℝ} (hb : 0 ≤ b) (hI : regionMutualInformation Ω A C ≤ b) :
    ∃ (W : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ) (z : ℝ),
      W ∈ supportedOperators (fun _ ↦ Fin (q * q)) (A ∪ C)ᶜ ∧ ‖W‖ ≤ 1 ∧ Real.exp (-2 * b) ≤ z ∧
        ⟪toEuclideanLin (exchangeOp A) (pairVector Ω), toEuclideanLin W (pairVector Ω)⟫_ℂ = z := by
  set H : Matrix (V → Fin q) (V → Fin q) ℂ :=
    1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
  have hH : H.IsHermitian := isHermitian_one.sub (by
    rw [IsHermitian, conjTranspose_vecMulVec, star_star])
  have hHΩ : toEuclideanLin H Ω = ((0 : ℝ) : ℂ) • Ω := by
    rw [map_sub, LinearMap.sub_apply, toLpLin_one, LinearMap.id_apply,
      toEuclideanLin_vecMulVec_star_self_apply, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hPSD : (H - ((0 : ℝ) : ℂ) • 1 - ((1 : ℝ) : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef := by
    have h1 : H - ((0 : ℝ) : ℂ) • 1 - ((1 : ℝ) : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) = 0 := by
      simp [H]
    rw [h1]
    exact PosSemidef.zero
  obtain ⟨-, -, hgapped, hspan⟩ := (isGapped_and_groundSpace_eq_span_iff one_pos Ω).1
    ⟨hΩ, by
      have h1 (x : EuclideanSpace ℂ (V → Fin q)) :
          toEuclideanCLM (n := V → Fin q) (𝕜 := ℂ) H x = toEuclideanLin H x := by
        rw [← coe_toEuclideanCLM_eq_toEuclideanLin]
        rfl
      rw [h1]
      exact hHΩ, hPSD⟩
  obtain ⟨-, -, W, z, hW, hz, hfil⟩ := regional_physicalBuffer_filter_twoSheet one_pos zero_le_one q
    A C hAC (pairCoords V q) H 0 Ω b hH hΩ hgapped hspan hb hI
  set P := Fin (Fintype.card (A → Fin q)) × Fin (Fintype.card (C → Fin q))
  set g := ((splitTwoRegionsEquiv (fun _ : V ↦ Fin q) A C hAC).prodCongr
    (splitTwoRegionsEquiv (fun _ : V ↦ Fin q) A C hAC)).trans
      (Equiv.doubledRegroup P ({v // v ∉ A ∪ C} → Fin q))
  set W' := reindex (g.symm.trans (pairCoords V q)) (g.symm.trans (pairCoords V q))
    ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W)
  have hW'n : ‖W'‖ ≤ 1 := (Matrix.l2_opNorm_reindex_equiv _ _).trans_le
    ((Matrix.l2_opNorm_one_kronecker_le W).trans hW)
  refine ⟨W', z, ?_, hW'n, hz, ?_⟩
  · have h1 := reindex_physicalBuffer_eq_place q A C hAC W
    change W' = _ at h1
    rw [h1]
    exact place_mem_supportedOperators _
  -- the overlap is the limit of the filters
  set Φ := toEuclideanLin (exchangeOp A) (pairVector Ω)
  set ζ := ⟪Φ, toEuclideanLin W' (pairVector Ω)⟫_ℂ
  have hψ := norm_pairVector hΩ
  have hΦ : ‖Φ‖ = 1 := (norm_exchangeOp A _).trans hψ
  have hest : ∀ L : ℝ, 1 ≤ L → ‖ζ - z‖ ≤ 6 * L⁻¹ := fun L hL ↦ by
    have h1 : ‖toEuclideanLin (GaussianFilter.gaussianIntertwinerTruncated
        (Real.toNNReal (resetVariance 1 1 * (1 + b + Real.log L)))
        (resetCutoff 1 1 * (1 + b + Real.log L))
        (exchangeOp A * pairHamiltonian H * (exchangeOp A)ᴴ) (pairHamiltonian H) W')
          (pairVector Ω) - (z : ℂ) • Φ‖ ≤ 3 * Real.exp (-10 * b) * L ^ (-1 : ℝ) := (hfil L hL).2.1
    rw [conjTranspose_exchangeOp] at h1
    have h2 := (reset_filter_estimate hH (P := 1) (.one _) (Commute.one_right _) one_pos
      zero_le_one hb hΩ (by rw [toLpLin_one, LinearMap.id_apply]) hHΩ
      (fun v _ ↦ hPSD.gap_le v) A hW'n (by
        rw [pairOp_one, Matrix.mul_one, exchangeOp_mul_self, Matrix.one_mul, Matrix.mul_one]) hL).1
    have h3 := norm_sub_le_of_norm_sub_smul_le hΦ h1 h2
    rw [Real.rpow_neg_one] at h3
    have h4 : Real.exp (-10 * b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 : 0 < L⁻¹ := inv_pos.2 (by linarith)
    nlinarith
  have h1 : ‖ζ - z‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine (hest (max 1 (6 / ε)) (le_max_left _ _)).trans ?_
    have h2 : 6 / ε ≤ max 1 (6 / ε) := le_max_right _ _
    rw [zero_add, ← div_eq_mul_inv, div_le_iff₀ (lt_max_of_lt_left one_pos)]
    rw [div_le_iff₀ hε] at h2
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-! ### The operator that respects the symmetry -/

section Symmetry

variable {W : Type*} (L : LocalSymmetry (fun _ : V ↦ Fin q) W)

/-- The members of the symmetry whose sites meet the buffer `(A ∪ C)ᶜ` or cross `A`. -/
def nearMembers (A C : Finset V) : Set W :=
  {w | ¬Disjoint (L.region w) (A ∪ C)ᶜ ∨ ¬L.region w ⊆ A ∧ ¬Disjoint (L.region w) A}

variable {L}

/-- **The operator on the buffer can be chosen to respect the symmetry.** Let `P` be the projection
onto the invariant vectors, `Π = P ⊗ P` and `F` the exchange of two copies on `A`. An operator `W`
on the buffer `(A ∪ C)ᶜ` can be replaced by an operator `W'` with `F Π F W' = W' Π`, with the same
matrix element between `Ω ⊗ Ω` and `F (Ω ⊗ Ω)` for the invariant vector `Ω`. It acts on the buffer
and on the sites of the members that meet the buffer or cross `A`.

With `Π_n` the projection for these members, `W' = F Π_n F W Π_n`. The other members have their
sites in `A` or outside of `A`, so that `F` does not change their projection, and `W` commutes with
it. -/
theorem exists_intertwined_operator {Ω : EuclideanSpace ℂ (V → Fin q)}
    (hΩ : L.toOnsite.IsInvariantVector Ω) (A C S : Finset V) (hS : (A ∪ C)ᶜ ⊆ S)
    (hSn : ∀ w ∈ nearMembers L A C, L.region w ⊆ S)
    {U : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ}
    (hU : U ∈ supportedOperators (fun _ ↦ Fin (q * q)) (A ∪ C)ᶜ) (hUn : ‖U‖ ≤ 1) :
    ∃ U' ∈ supportedOperators (fun _ ↦ Fin (q * q)) S, ‖U'‖ ≤ 1 ∧
      exchangeOp A * pairOp (L.projOn Set.univ) (L.projOn Set.univ) * exchangeOp A * U' =
        U' * pairOp (L.projOn Set.univ) (L.projOn Set.univ) ∧
      ⟪toEuclideanLin (exchangeOp A) (pairVector Ω), toEuclideanLin U' (pairVector Ω)⟫_ℂ =
        ⟪toEuclideanLin (exchangeOp A) (pairVector Ω), toEuclideanLin U (pairVector Ω)⟫_ℂ := by
  set s := nearMembers L A C
  let i : Set W := {w | w ∉ s ∧ L.region w ⊆ A}
  let o : Set W := {w | w ∉ s ∧ ¬L.region w ⊆ A}
  have hio : Disjoint i o := Set.disjoint_left.2 fun w h h' ↦ h'.2 h.2
  have hsio : Disjoint s (i ∪ o) := Set.disjoint_left.2 fun w h h' ↦
    h'.elim (fun h' ↦ h'.1 h) fun h' ↦ h'.1 h
  have huniv : (Set.univ : Set W) = s ∪ (i ∪ o) := by
    ext w
    simp only [Set.mem_univ, true_iff, Set.mem_union, i, o, Set.mem_ofPred_eq]
    tauto
  have hbuf : ∀ w ∉ s, Disjoint (L.region w) (A ∪ C)ᶜ := fun w hw ↦ by
    by_contra h
    exact hw (Or.inl h)
  set Pn := L.projOn s
  set Pi := L.projOn i
  set Po := L.projOn o
  have hP : L.projOn Set.univ = Pn * (Pi * Po) := by
    rw [huniv, L.projOn_union hsio, L.projOn_union hio]
  set F : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ := exchangeOp A
  set N := pairOp Pn Pn
  set M := pairOp (Pi * Po) (Pi * Po)
  have hNM' : pairOp (L.projOn Set.univ) (L.projOn Set.univ) = N * M := by rw [hP, pairOp_mul]
  have hN : IsStarProjection N := isStarProjection_pairOp LocalSymmetry.isStarProjection_projOn
  -- the far members
  have hPi : Pi ∈ supportedOperators (fun _ ↦ Fin q) (A \ (A ∪ C)ᶜ) :=
    LocalSymmetry.projOn_mem fun w hw ↦ Finset.subset_sdiff.2 ⟨hw.2, hbuf w hw.1⟩
  have hPo : Po ∈ supportedOperators (fun _ ↦ Fin q) (Aᶜ \ (A ∪ C)ᶜ) :=
    LocalSymmetry.projOn_mem fun w hw ↦ Finset.subset_sdiff.2 ⟨by
      have h1 : Disjoint (L.region w) A := by
        by_contra h
        exact hw.1 (Or.inr ⟨hw.2, h⟩)
      exact Finset.subset_compl_iff_disjoint_right.2 h1, hbuf w hw.1⟩
  have hM : M = pairOp Pi Pi * pairOp Po Po := pairOp_mul _ _ _ _
  have hFM : F * M * F = M := by
    rw [hM, exchangeOp_conj_mul, exchangeOp_conj_pairOp_of_subset Finset.sdiff_subset hPi hPi,
      exchangeOp_conj_pairOp_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset
        disjoint_compl_left) hPo hPo]
  have hUM : Commute U M := by
    rw [hM]
    exact (commute_of_mem_supportedOperators_of_disjoint hU (pairOp_mem hPi hPi)
      Finset.disjoint_sdiff).mul_right (commute_of_mem_supportedOperators_of_disjoint hU
        (pairOp_mem hPo hPo) Finset.disjoint_sdiff)
  have hNM : Commute N M := by
    have h1 : Commute Pn (Pi * Po) := by
      rw [← L.projOn_union hio]
      exact LocalSymmetry.commute_projOn fun w hw u hu ↦ (LocalSymmetry.commute_projOn
        fun w' hw' u' hu' ↦ L.commute w w' (fun h ↦ Set.disjoint_left.1 hsio hw' (h ▸ hw)) u hu
          u' hu').symm
    change N * M = M * N
    rw [← pairOp_mul, ← pairOp_mul, h1.eq]
  set N' := F * N * F
  have hN' : IsStarProjection N' := isStarProjection_exchangeOp_conj A hN
  have hN'M : Commute N' M := by
    change N' * M = M * N'
    have h1 : N' * M = F * (N * M) * F := by rw [exchangeOp_conj_mul, hFM]
    have h2 : M * N' = F * (M * N) * F := by rw [exchangeOp_conj_mul, hFM]
    rw [h1, h2, hNM.eq]
  have hNS : N ∈ supportedOperators (fun _ ↦ Fin (q * q)) S :=
    pairOp_mem (LocalSymmetry.projOn_mem hSn) (LocalSymmetry.projOn_mem hSn)
  have hnorm {Q : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ} (hQ : IsStarProjection Q) :
      ‖Q‖ ≤ 1 := hQ.norm_le
  have hNψ : toEuclideanLin N (pairVector Ω) = pairVector Ω := by
    have h1 : toEuclideanLin Pn Ω = Ω := LocalSymmetry.projOn_apply_eq_self_iff.2
      fun w _ u hu ↦ hΩ u (Set.mem_iUnion.2 ⟨w, hu⟩)
    exact toEuclideanLin_pairOp _ _ _ h1 h1
  refine ⟨N' * U * N, mul_mem (mul_mem (exchangeOp_conj_mem A hNS)
    (supportedOperators_mono hS hU)) hNS, ?_, ?_, ?_⟩
  · calc ‖N' * U * N‖ ≤ ‖N'‖ * ‖U‖ * ‖N‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr <;> first | exact hnorm hN' | exact hnorm hN
      _ = 1 := by norm_num
  · have h1 : N' * N' = N' := hN'.isIdempotentElem.eq
    have h2 : N * N = N := hN.isIdempotentElem.eq
    rw [hNM', exchangeOp_conj_mul, hFM]
    calc N' * M * (N' * U * N) = N' * (M * N') * U * N := by simp only [Matrix.mul_assoc]
      _ = N' * N' * (M * U) * N := by rw [← hN'M.eq]; simp only [Matrix.mul_assoc]
      _ = N' * U * (M * N) := by rw [h1, ← hUM.eq]; simp only [Matrix.mul_assoc]
      _ = N' * U * (N * N * M) := by rw [← hNM.eq, h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hNψ]
    have h1 := isSymmetric_toEuclideanLin_iff.2
      (show N'.IsHermitian from hN'.isSelfAdjoint) (toEuclideanLin (exchangeOp A) (pairVector Ω))
      (toEuclideanLin U (pairVector Ω))
    rw [← h1]
    congr 1
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, exchangeOp_apply_apply, hNψ]

end Symmetry

/-! ### The unitary of the reset -/

section Plane

variable {Λ : Finset (ℤ × ℤ)} {R : ℕ} {J : ℝ}

/-- **The localized filter between `F_A K F_A` and `K`** of an operator on the sites `S`, with
constants that do not see the on-site terms. -/
theorem supported_gaussian_integral_pair (hq : 1 ≤ q) (hJ : 0 ≤ J) (h : PlaneInteraction Λ q R)
    (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J) (A S : Finset ↥Λ) (l : ℕ)
    (η : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) {U : Matrix (↥Λ → Fin (q * q)) (↥Λ → Fin (q * q)) ℂ}
    (hU : U ∈ supportedOperators (fun _ ↦ Fin (q * q)) S) :
    ∃ M ∈ supportedOperators (fun _ ↦ Fin (q * q))
        (graphNeighborhood (planeDomainGraph Λ) (S ∪ crossingSites Λ R A) l),
      ‖M - GaussianFilter.gaussianIntertwinerTruncated η T
          (exchangeOp A * pairHamiltonian h.hamiltonian * exchangeOp A)
          (pairHamiltonian h.hamiltonian) U‖ ≤
        ‖U‖ * (2 * onsitePrefactor R) * (Λ.card : ℝ) *
          (1 + swapBoundaryCoefficient R * J * (Λ.card : ℝ) * T) *
          Real.exp (onsiteVelocity R (2 * J) * T - 1 / 2 * l) := by
  classical
  let gH : PlaneInteraction Λ (q * q) R :=
    (h.doubled.conj (pairSwapOp (X := fun _ ↦ Fin q) A) fun X ↦
        pairSwapOp_mul_mul_conjTranspose_mem_supportedOperators A
          (h.doubled.mem X)).relabel (X' := fun _ ↦ Fin (q * q)) (Equiv.refl _)
      (fun _ ↦ finProdFinEquiv) (fun X : AdmissibleSupport Λ R ↦ X.val) fun _ _ ↦ Iff.rfl
  have hK' : gH.hamiltonian =
      exchangeOp A * pairHamiltonian h.hamiltonian * (exchangeOp A)ᴴ :=
    Interaction.hamiltonian_relabel_conj_pairSwapOp_doubled (X' := fun _ ↦ Fin (q * q))
      h A _ (Equiv.refl _) (fun _ ↦ finProdFinEquiv) _ fun _ _ ↦ Iff.rfl
  have hgHh : ∀ X, (gH.term X).IsHermitian := fun X ↦
    Interaction.isHermitian_relabel_term _ _ _ _
      (Interaction.isHermitian_conj_term _ _ (Interaction.isHermitian_doubled_term (hh X)))
  have hgHn : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖gH.term X‖ ≤ 2 * J := fun X hX ↦
    ((Interaction.norm_relabel_term _ _ _ _ _ X).trans
      (Interaction.norm_conj_term _ (pairSwapOp_mem_unitaryGroup A) _ X)).trans_le
        ((Interaction.norm_doubled_term_le h X).trans (by linarith [hhJ X hX]))
  obtain ⟨hDs, hDn⟩ := swapped_doubled_boundary_bound_onsite h hJ hhJ A
  change exchangeOp A * pairHamiltonian h.hamiltonian * (exchangeOp A)ᴴ -
    pairHamiltonian h.hamiltonian ∈ _ at hDs
  change ‖exchangeOp A * pairHamiltonian h.hamiltonian * (exchangeOp A)ᴴ -
    pairHamiltonian h.hamiltonian‖ ≤ _ at hDn
  obtain ⟨M, hMs, -, hMe⟩ := supported_gaussian_integral_onsite (Nat.mul_le_mul hq hq)
    (by linarith : (0 : ℝ) ≤ 2 * J) gH hgHh hgHn (H := pairHamiltonian h.hamiltonian) (W := U)
    (isHermitian_pairHamiltonian (Interaction.isHermitian_hamiltonian hh)) hU (hK'.symm ▸ hDs) l η
    hT
  rw [hK', conjTranspose_exchangeOp] at hMe
  rw [conjTranspose_exchangeOp] at hDn
  have hC := onsitePrefactor_nonneg R
  refine ⟨M, hMs, hMe.trans ?_⟩
  gcongr

/-- The error of the localization in the reset. -/
theorem reset_localization_error_le {n r Δ b L : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hL : 1 ≤ L) (hn0 : 0 ≤ n) (hn : n ≤ L ^ 2) {u : ℝ} (hu : u ≤ 1) :
    let B := 1 + b + Real.log L
    u * (2 * onsitePrefactor R) * n *
        (1 + swapBoundaryCoefficient R * J * n * (resetCutoff Δ r * B)) *
        Real.exp (onsiteVelocity R (2 * J) * (resetCutoff Δ r * B) -
          1 / 2 * ⌈onsiteResetRadius R J Δ r * B⌉₊) ≤
      2 * onsitePrefactor R * (1 + swapBoundaryCoefficient R * J) * (1 + resetCutoff Δ r) *
        Real.exp (-10 * b) * L ^ (-r) := by
  intro B
  have hT₀ := resetCutoff_pos hΔ hr
  have hCg : 0 ≤ 2 * onsitePrefactor R := mul_nonneg two_pos.le (onsitePrefactor_nonneg R)
  have hcJ : 0 ≤ swapBoundaryCoefficient R * J := mul_nonneg (swapBoundaryCoefficient_nonneg R) hJ
  have hlocb := GaussianFilter.localization_error_bound_of_parameter_constant (L := L)
    (v := onsiteVelocity R (2 * J)) (K := onsiteResetRadius R J Δ r)
    (C := 2 * onsitePrefactor R * (1 + swapBoundaryCoefficient R * J)) hT₀.le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hr
    (by rw [onsiteResetRadius]; apply le_of_eq; ring) hb hL (by positivity)
  refine le_trans ?_ hlocb
  have hB : 0 ≤ B := by have := Real.log_nonneg hL; positivity
  set T' := resetCutoff Δ r * B
  have hT' : 0 ≤ T' := by positivity
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
  have hL4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hpoly : n * (1 + swapBoundaryCoefficient R * J * n * T') ≤
      (1 + swapBoundaryCoefficient R * J) * L ^ 4 * (1 + T') := by
    have hsq : n * n ≤ L ^ 4 := by
      nlinarith [show L ^ 4 = (L ^ 2) ^ 2 by ring]
    have h₁ : n ≤ L ^ 4 * (1 + T') := by nlinarith
    have h₂ : swapBoundaryCoefficient R * J * (n * n) * T' ≤
        swapBoundaryCoefficient R * J * L ^ 4 * (1 + T') := by
      have := mul_le_mul_of_nonneg_left hsq hcJ
      have h4 : 0 ≤ swapBoundaryCoefficient R * J * L ^ 4 := by positivity
      nlinarith
    linarith
  rw [show onsiteVelocity R (2 * J) * T' = onsiteVelocity R (2 * J) * resetCutoff Δ r * B by
    simp only [T']; ring]
  have hpos : 0 ≤ n * (1 + swapBoundaryCoefficient R * J * n * T') := by positivity
  calc _ = u * (2 * onsitePrefactor R) * (n * (1 + swapBoundaryCoefficient R * J * n * T')) *
        Real.exp (onsiteVelocity R (2 * J) * resetCutoff Δ r * B -
          1 / 2 * ⌈onsiteResetRadius R J Δ r * B⌉₊) := by ring
    _ ≤ 1 * (2 * onsitePrefactor R) * ((1 + swapBoundaryCoefficient R * J) * L ^ 4 * (1 + T')) *
        Real.exp (onsiteVelocity R (2 * J) * resetCutoff Δ r * B -
          1 / 2 * ⌈onsiteResetRadius R J Δ r * B⌉₊) := by gcongr
    _ = _ := by ring

open Classical in
/-- The sites of the buffer `(A ∪ C)ᶜ` and of the members of the symmetry near it. -/
def nearSites {W : Type*} (L : LocalSymmetry (fun _ : V ↦ Fin q) W) (A C : Finset V) : Finset V :=
  Finset.univ.filter fun x ↦ x ∉ A ∪ C ∨ ∃ w ∈ nearMembers L A C, x ∈ L.region w

theorem mem_nearSites {W : Type*} {L : LocalSymmetry (fun _ : V ↦ Fin q) W} {A C : Finset V}
    {x : V} : x ∈ nearSites L A C ↔ x ∉ A ∪ C ∨ ∃ w ∈ nearMembers L A C, x ∈ L.region w := by
  simp [nearSites]

/-- **The unitary of the information reset, with a gap on the invariant vectors.** Let `Ω` be
invariant under a local symmetry that commutes with the Hamiltonian, an eigenvector with the gap `Δ`
**on the invariant vectors**, on at most `L²` sites, and let the mutual information of `A` and `C`
in `Ω` be at most `b`. Then a unitary on the neighbourhood of radius `⌈K (1 + b + log L)⌉` of
`nearSites` and of the sites of the terms crossing `A` maps `Ω ⊗ Ω` to `F_A (Ω ⊗ Ω)` up to
`C L^(-r)`, with the constants `K`, `C` of `LGT.ProductTerms.reset_unitary_onsite`. -/
theorem reset_unitary_invariant (hq : 1 ≤ q) (hJ : 0 ≤ J) {r Δ : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (hΛ : Λ.card ≤ L ^ 2) (h : PlaneInteraction Λ q R)
    (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J)
    {W : Type*} {G : LocalSymmetry (fun _ : ↥Λ ↦ Fin q) W}
    (hG : ∀ w, ∀ u ∈ G.carrier w, Commute h.hamiltonian u) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : IsInvariantGroundState G h.hamiltonian Ω E₀ Δ)
    {A C : Finset ↥Λ} (hAC : Disjoint A C) {b : ℝ} (hb : 0 ≤ b)
    (hI : regionMutualInformation Ω A C ≤ b) :
    ∃ U ∈ unitaryGroup (↥Λ → Fin (q * q)) ℂ,
      U ∈ supportedOperators (fun _ ↦ Fin (q * q)) (graphNeighborhood (planeDomainGraph Λ)
        (nearSites G A C ∪ crossingSites Λ R A)
          ⌈onsiteResetRadius R J Δ r * (1 + b + Real.log L)⌉₊) ∧
      ‖toEuclideanLin U (pairVector Ω) - toEuclideanLin (exchangeOp A) (pairVector Ω)‖ ≤
        2 * onsiteFilterPrefactor R J Δ r * (L : ℝ) ^ (-r) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hH : h.hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hh
  obtain ⟨U₀, z, hU₀, hU₀n, hz, hover⟩ := exists_buffer_operator hΩ.norm_eq_one hAC hb hI
  obtain ⟨U₁, hU₁, hU₁n, hint, hover'⟩ := exists_intertwined_operator hΩ.isInvariantVector A C
    (nearSites G A C)
    (fun x hx ↦ mem_nearSites.2 (Or.inl (Finset.mem_compl.1 hx)))
    (fun w hw x hx ↦ mem_nearSites.2 (Or.inr ⟨w, hw, hx⟩)) hU₀ hU₀n
  have hP : IsStarProjection (G.projOn Set.univ) := LocalSymmetry.isStarProjection_projOn
  have hfil := reset_filter_estimate (P := G.projOn Set.univ) hH hP
    (LocalSymmetry.commute_projOn fun w _ u hu ↦ hG w u hu) hΔ hr hb hΩ.norm_eq_one
    (LocalSymmetry.projOn_univ_apply_eq_self_iff.2 hΩ.isInvariantVector) hΩ.eigen
    (fun v hv ↦ hΩ.gap v (LocalSymmetry.projOn_univ_apply_eq_self_iff.1 hv)) A hU₁n hint hL1
  have hT : 0 ≤ resetCutoff Δ r * (1 + b + Real.log L) := by
    have := (resetCutoff_pos hΔ hr).le
    have := Real.log_nonneg hL1
    positivity
  obtain ⟨M, hMs, hMe⟩ := supported_gaussian_integral_pair hq hJ h hh hhJ A (nearSites G A C)
    ⌈onsiteResetRadius R J Δ r * (1 + b + Real.log L)⌉₊
    (Real.toNNReal (resetVariance Δ r * (1 + b + Real.log L))) hT hU₁
  have hMe' := hMe.trans (reset_localization_error_le hJ hΔ hr hb hL1 (Nat.cast_nonneg _)
    (by exact_mod_cast hΛ) hU₁n)
  have hψ := norm_pairVector hΩ.norm_eq_one
  dsimp only at hfil
  rw [hover', hover, Complex.star_def, Complex.conj_ofReal] at hfil
  obtain ⟨h₁, h₂⟩ := Matrix.norm_two_sided_le_of_norm_sub_le hψ ((norm_exchangeOp A _).trans hψ)
    hMe' hfil.1 hfil.2
  obtain ⟨U, hU, hUs, hUe⟩ := exists_supported_unitary_of_two_sided
    (C := onsiteFilterPrefactor R J Δ r) (ε := (L : ℝ) ^ (-r)) hMs hb hz
    (h₁.trans_eq (by rw [onsiteFilterPrefactor]; ring))
    (h₂.trans_eq (by rw [onsiteFilterPrefactor]; ring))
  exact ⟨U, hU, hUs, hUe⟩

/-- A site at the distance at most `l` of `nearSites` or of the terms that cross `A` is not deep
inside of `A` or of `C`, if the members of the symmetry have a diameter of at most `R`. -/
theorem notMem_nearSites_support {W : Type*} {G : LocalSymmetry (fun _ : ↥Λ ↦ Fin q) W}
    (hGR : ∀ w, ∀ x ∈ G.region w, ∀ y ∈ G.region w, supDist x.val y.val ≤ R)
    {A C A₀ C₀ : Finset ↥Λ} (hAC : Disjoint A C) {w : ℝ} {l : ℕ}
    (hl : (l : ℝ) + R ≤ w) (hAw : ∀ x ∈ A₀, ∀ y, y ∉ A → w < (supDist x.val y.val : ℝ))
    (hCw : ∀ x ∈ C₀, ∀ y, y ∉ C → w < (supDist x.val y.val : ℝ)) :
    ∀ v ∈ A₀ ∪ C₀, v ∉ graphNeighborhood (planeDomainGraph Λ)
      (nearSites G A C ∪ crossingSites Λ R A) l := by
  classical
  intro v hv hB
  obtain ⟨x, hx, p, hp⟩ := mem_graphNeighborhood_iff_exists_walk.mp hB
  have hd : (supDist v.val x.val : ℝ) ≤ l := by
    rw [supDist_comm]
    exact_mod_cast supDist_le_of_walk p hp
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hnear (y : ↥Λ) (hy : supDist x.val y.val ≤ R) : (supDist v.val y.val : ℝ) ≤ w := by
    have h₁ : (supDist v.val y.val : ℝ) ≤ supDist v.val x.val + supDist x.val y.val := by
      exact_mod_cast supDist_triangle v.val x.val y.val
    have h₂ : (supDist x.val y.val : ℝ) ≤ R := by exact_mod_cast hy
    linarith
  have hfar (y : ↥Λ) (hy : supDist x.val y.val ≤ R) (hA : v ∈ A₀ → y ∉ A)
      (hC : v ∈ C₀ → y ∉ C) : False := by
    have hle := hnear y hy
    rcases Finset.mem_union.mp hv with hv | hv
    · linarith [hAw v hv y (hA hv)]
    · linarith [hCw v hv y (hC hv)]
  -- sites near `x` on both sides of `A`
  have hboth (y z : ↥Λ) (hyA : y ∈ A) (hzA : z ∉ A) (hy : supDist x.val y.val ≤ R)
      (hz : supDist x.val z.val ≤ R) : False := by
    rcases Finset.mem_union.mp hv with hv | hv
    · linarith [hAw v hv z hzA, hnear z hz]
    · linarith [hCw v hv y (Finset.disjoint_left.1 hAC hyA), hnear y hy]
  rcases Finset.mem_union.1 hx with hx | hx
  · rcases mem_nearSites.1 hx with hx | ⟨m, hm, hx⟩
    · rw [Finset.mem_union, not_or] at hx
      exact hfar x (by simp [supDist]) (fun _ ↦ hx.1) fun _ ↦ hx.2
    · rcases hm with hm | ⟨hm, hm'⟩
      · obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 hm
        rw [Finset.mem_compl, Finset.mem_union, not_or] at hy'
        exact hfar y (hGR m x hx y hy) (fun _ ↦ hy'.1) fun _ ↦ hy'.2
      · obtain ⟨z, hz, hzA⟩ := Finset.not_subset.1 hm
        obtain ⟨y, hy, hyA⟩ := Finset.not_disjoint_iff.1 hm'
        exact hboth y z hyA hzA (hGR m x hx y hy) (hGR m x hx z hz)
  · obtain ⟨y, hyA, z, hzA, ⟨p₁, hp₁⟩, p₂, hp₂⟩ := exists_walks_of_mem_crossingSites hx
    exact hboth y z hyA hzA (supDist_le_of_walk p₁ hp₁) (supDist_le_of_walk p₂ hp₂)

/-- **The information reset, with a gap on the invariant vectors.** The statement is
`LGT.ProductTerms.information_reset_onsite` with the same width and the same threshold. The gap `Δ`
is assumed **on the vectors that are invariant under a local symmetry** of the Hamiltonian, whose
members have a diameter of at most `R`, and `Ω` is invariant. Nothing is assumed about the energy of
other vectors. -/
theorem information_reset_invariant (hq : 1 ≤ q) (hJ : 0 ≤ J) {p Δ : ℝ} (hΔ : 0 < Δ) (hp : 0 < p)
    {L : ℕ} (hL : onsiteResetThreshold q R J Δ p ≤ L) (hΛ : Λ.card ≤ L ^ 2)
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J)
    {W : Type*} {G : LocalSymmetry (fun _ : ↥Λ ↦ Fin q) W}
    (hG : ∀ w, ∀ u ∈ G.carrier w, Commute h.hamiltonian u)
    (hGR : ∀ w, ∀ x ∈ G.region w, ∀ y ∈ G.region w, supDist x.val y.val ≤ R) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : IsInvariantGroundState G h.hamiltonian Ω E₀ Δ)
    {A C A₀ C₀ : Finset ↥Λ} (hAC : Disjoint A C) (hA₀ : A₀ ⊆ A) (hC₀ : C₀ ⊆ C)
    {b : ℝ} (hb : 0 ≤ b) (hI : regionMutualInformation Ω A C ≤ b)
    (hAw : ∀ x ∈ A₀, ∀ y, y ∉ A →
      onsiteResetWidth R J Δ p * (1 + b + Real.log L) < (supDist x.val y.val : ℝ))
    (hCw : ∀ x ∈ C₀, ∀ y, y ∉ C →
      onsiteResetWidth R J Δ p * (1 + b + Real.log L) < (supDist x.val y.val : ℝ)) :
    regionMutualInformation Ω A₀ C₀ ≤ (L : ℝ) ^ (-p) := by
  have hK : 0 < onsiteResetRadius R J Δ (2 * p + 10) :=
    onsiteResetRadius_pos R J hΔ (by linarith)
  rw [onsiteResetThreshold] at hL
  have hL1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
  obtain ⟨U, hUu, hUs, hUe⟩ := reset_unitary_invariant hq hJ hΔ (r := 2 * p + 10) (by linarith)
    (by exact_mod_cast hL1) hΛ h hh hhJ hG hΩ hAC hb hI
  have hB1 : 1 ≤ 1 + b + Real.log L := by linarith [Real.log_nonneg hL1]
  have hl : ((⌈onsiteResetRadius R J Δ (2 * p + 10) * (1 + b + Real.log L)⌉₊ : ℕ) : ℝ) + R ≤
      onsiteResetWidth R J Δ p * (1 + b + Real.log L) := by
    have := Nat.ceil_lt_add_one
      (mul_nonneg hK.le (by linarith : (0 : ℝ) ≤ 1 + b + Real.log L))
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    rw [onsiteResetWidth]
    nlinarith
  refine (mutualInformation_cores_le_of_sites_reset_unitary hΩ.norm_eq_one hAC hA₀ hC₀ _
    (notMem_nearSites_support hGR hAC hl hAw hCw) hUu hUs hUe).trans ?_
  have hA₀card : (A₀.card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h₁ : A₀.card ≤ Λ.card := by simpa only [Fintype.card_coe] using Finset.card_le_univ A₀
    exact_mod_cast h₁.trans hΛ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.eight_mul_sqrt_mul_le_rpow_neg (l := Real.log q) hL1 ((le_max_right _ _).trans hL)
    le_rfl ?_
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right hA₀card (Real.log_nonneg hq1)]

end Plane

end ProductTerms

end LGT

end
