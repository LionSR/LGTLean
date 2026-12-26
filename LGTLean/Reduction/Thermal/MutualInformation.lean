/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Thermal.SectorEntropy
import QICLean.Analysis.Isometry.CoisometricCompression
import QICLean.Entropy.MutualInformation.ProductMarginals

/-!
# The mutual information of a Gibbs state with a constraint

The configurations `(a, b)` of a bipartite system are restricted by a condition of the form
`f a = g b`: Gauss' law at the vertices of a cut says that the flux out of one side is the flux into
the other. The Hilbert space of the configurations that satisfy it is `⨁_q 𝓐_q ⊗ 𝓑_q`, with the
common value `q` as label.

* `LGT.Thermal.mutualInformation`: `I(ρ) = D(ρ ‖ ρ_A ⊗ ρ_B)`, equal to `S(ρ_A) + S(ρ_B) - S(ρ)`
  (`LGT.Thermal.mutualInformation_eq`).
* `LGT.Thermal.labelEntropy`: the Shannon entropy of the label `q`.
* `LGT.Thermal.labelEntropy_le_mutualInformation`: the entropy of the label is a lower bound of the
  mutual information, since both sides know `q`.
* `LGT.Thermal.constrainedGibbs`: the Gibbs state of a Hamiltonian on the configurations that
  satisfy a condition. If the Hamiltonian preserves the condition, this is
  `P e^{-H} / Tr (P e^{-H})` with the projection `P` (`LGT.Thermal.constrainedGibbs_eq`).
* `LGT.Thermal.mutualInformation_constrainedGibbs_le`: for `H = A ⊗ 1 + 1 ⊗ B + W`, the mutual
  information is at most the entropy of the label plus `2 ‖W‖`.

Without a constraint the last bound is that of Wolf, Verstraete, Hastings and Cirac,
arXiv:0704.3906. The version with a constraint, where the upper and the lower bound differ by
`2 ‖W‖`, is the library's own. This file mentions no gauge theory and moves to QICLean with
`LGTLean.Reduction.Thermal.GibbsState`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace LGT

namespace Thermal

/-! ### Matrices on a part of the basis -/

section Extend

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {ι : m → n}

/-- The inclusion of the span of the basis vectors `ι k`. -/
def incl (ι : m → n) : Matrix n m ℂ := (1 : Matrix n n ℂ).submatrix id ι

omit [Fintype m] [Fintype n] [DecidableEq m] in
theorem incl_apply (i : n) (k : m) : incl ι i k = if i = ι k then 1 else 0 := Matrix.one_apply

omit [Fintype m] [DecidableEq m] in
theorem conjTranspose_incl_mul_mul_incl (M : Matrix n n ℂ) :
    (incl ι)ᴴ * M * incl ι = M.submatrix ι ι := by
  ext k l
  simp [Matrix.mul_apply, incl_apply]

omit [Fintype m] in
theorem conjTranspose_incl_mul_incl (hι : ι.Injective) : (incl ι)ᴴ * incl ι = 1 := by
  have h := conjTranspose_incl_mul_mul_incl (ι := ι) 1
  rw [Matrix.mul_one, submatrix_one ι hι] at h
  exact h

/-- **The matrix with the entries of `M` at the basis vectors `ι k`, and zero elsewhere.** -/
def extend (ι : m → n) (M : Matrix m m ℂ) : Matrix n n ℂ := incl ι * M * (incl ι)ᴴ

omit [Fintype n] [DecidableEq m] in
theorem extend_apply' (M : Matrix m m ℂ) (i j : n) :
    extend ι M i j = ∑ k, ∑ l, if i = ι k ∧ j = ι l then M k l else 0 := by
  rw [extend, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, conjTranspose_apply, incl_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [incl_apply]
  by_cases h1 : i = ι k <;> by_cases h2 : j = ι l <;> simp [h1, h2]

omit [Fintype n] [DecidableEq m] in
theorem extend_apply (hι : ι.Injective) (M : Matrix m m ℂ) (k l : m) :
    extend ι M (ι k) (ι l) = M k l := by
  rw [extend_apply', Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro l' _ h
    exact ite_eq_right fun h' ↦ h (hι h'.2).symm
  · simp
  · intro k' _ h
    exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right fun h' ↦ h (hι h'.1).symm
  · simp

omit [Fintype n] [DecidableEq m] in
theorem extend_apply_eq_zero (M : Matrix m m ℂ) {i j : n}
    (h : i ∉ Set.range ι ∨ j ∉ Set.range ι) : extend ι M i j = 0 := by
  rw [extend_apply']
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun h' ↦ ?_
  exact h.elim (fun h ↦ h ⟨k, h'.1.symm⟩) fun h ↦ h ⟨l, h'.2.symm⟩

omit [Fintype n] [DecidableEq m] in
theorem eq_extend (hι : ι.Injective) {A : Matrix n n ℂ} {M : Matrix m m ℂ}
    (h : ∀ k l, A (ι k) (ι l) = M k l)
    (h0 : ∀ i j, i ∉ Set.range ι ∨ j ∉ Set.range ι → A i j = 0) : A = extend ι M := by
  ext i j
  by_cases hij : i ∉ Set.range ι ∨ j ∉ Set.range ι
  · rw [h0 i j hij, extend_apply_eq_zero M hij]
  · push Not at hij
    obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hij
    rw [h, extend_apply hι]

theorem entropy_extend (hι : ι.Injective) {M : Matrix m m ℂ} (hM : M.IsHermitian)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : A = extend ι M) :
    vonNeumannEntropy A hA = vonNeumannEntropy M hM := by
  rw [vonNeumannEntropy_congr h hA (isHermitian_mul_mul_conjTranspose _ hM)]
  exact vonNeumannEntropy_singleKraus_isometry _ (conjTranspose_incl_mul_incl hι) M hM

theorem norm_submatrix_le_of_injective (hι : ι.Injective) (M : Matrix n n ℂ) :
    ‖M.submatrix ι ι‖ ≤ ‖M‖ := by
  have h1 : ‖incl ι‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (incl ι)
    rw [conjTranspose_incl_mul_incl hι] at h
    have h2 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
      cases isEmpty_or_nonempty m
      · rw [Subsingleton.elim (1 : Matrix m m ℂ) 0, norm_zero]
        exact zero_le_one
      · exact CStarRing.norm_one.le
    nlinarith [norm_nonneg (incl ι)]
  rw [← conjTranspose_incl_mul_mul_incl]
  calc ‖(incl ι)ᴴ * M * incl ι‖ ≤ ‖(incl ι)ᴴ‖ * ‖M‖ * ‖incl ι‖ :=
        (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)
    _ ≤ 1 * ‖M‖ * 1 := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = ‖M‖ := by ring

end Extend

/-! ### Mutual information and labels -/

section Labels

variable {a b Q : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq Q]
  {f : a → Q} {g : b → Q} {ρ : Matrix (a × b) (a × b) ℂ}

/-- **The mutual information** `I(A:B) = S(ρ ‖ ρ_A ⊗ ρ_B)` of the two subsystems in the state
`ρ`. -/
def mutualInformation (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  quantumRelativeEntropy ρ (partialTraceRight ρ ⊗ₖ partialTraceLeft ρ)

theorem mutualInformation_eq (hρ : ρ.PosSemidef) :
    mutualInformation ρ = vonNeumannEntropy (partialTraceRight ρ) hρ.partialTraceRight.isHermitian +
      vonNeumannEntropy (partialTraceLeft ρ) hρ.partialTraceLeft.isHermitian -
        vonNeumannEntropy ρ hρ.isHermitian :=
  quantumRelativeEntropy_product_marginals hρ

/-- **The probability that the first subsystem has the label `q`.** -/
def labelProb (f : a → Q) (ρ : Matrix (a × b) (a × b) ℂ) (q : Q) : ℝ :=
  ∑ x with f x = q, (partialTraceRight ρ x x).re

/-- The entropy of the label of the first subsystem. -/
def labelEntropy (f : a → Q) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  ∑ q ∈ Finset.univ.image f, Real.negMulLog (labelProb f ρ q)

/-- The pairs of basis vectors with equal labels, sorted by the label. -/
abbrev SectorBasis (f : a → Q) (g : b → Q) : Type _ :=
  Σ q : {q // q ∈ Finset.univ.image f}, {x // f x = q.1} × {y // g y = q.1}

/-- The pair of basis vectors itself. -/
def sectorIncl (f : a → Q) (g : b → Q) (s : SectorBasis f g) : a × b := (s.2.1.1, s.2.2.1)

omit [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem sectorIncl_injective : (sectorIncl f g).Injective := by
  rintro ⟨⟨q, hq⟩, ⟨x, hx⟩, y, hy⟩ ⟨⟨q', hq'⟩, ⟨x', hx'⟩, y', hy'⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only at hx hx'
  subst hx
  subst hx'
  rfl

omit [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem mem_range_sectorIncl {z : a × b} : z ∈ Set.range (sectorIncl f g) ↔ f z.1 = g z.2 := by
  constructor
  · rintro ⟨⟨q, x, y⟩, rfl⟩
    exact x.2.trans y.2.symm
  · exact fun h ↦ ⟨⟨⟨f z.1, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, ⟨z.1, rfl⟩,
      ⟨z.2, h.symm⟩⟩, rfl⟩

/-- The state in the sorted basis. -/
def sorted (f : a → Q) (g : b → Q) (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix (SectorBasis f g) (SectorBasis f g) ℂ :=
  ρ.submatrix (sectorIncl f g) (sectorIncl f g)

/-- **The state is supported on the pairs with equal labels.** -/
def HasEqualLabels (f : a → Q) (g : b → Q) (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∀ z z', f z.1 ≠ g z.2 ∨ f z'.1 ≠ g z'.2 → ρ z z' = 0

theorem HasEqualLabels.eq_extend (h : HasEqualLabels f g ρ) :
    ρ = extend (sectorIncl f g) (sorted f g ρ) :=
  Thermal.eq_extend sectorIncl_injective (fun _ _ ↦ rfl) fun z z' hz ↦
    h z z' (by rwa [mem_range_sectorIncl, mem_range_sectorIncl] at hz)

theorem sum_eq_sum_subtype {β M : Type*} [Fintype β] [AddCommMonoid M] {p : β → Prop}
    [DecidablePred p] {F : β → M} (h : ∀ i, ¬p i → F i = 0) :
    ∑ i, F i = ∑ i : {i // p i}, F i.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype p F,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬p i})) fun i _ ↦ h i.1 i.2, add_zero]

omit [DecidableEq a] [DecidableEq b] in
theorem weight_sorted (h : HasEqualLabels f g ρ) (q : {q // q ∈ Finset.univ.image f}) :
    weight (sorted f g ρ) q = labelProb f ρ q.1 := by
  have h1 (x : {x // f x = q.1}) :
      partialTraceRight ρ x.1 x.1 = ∑ y : {y // g y = q.1}, ρ (x.1, y.1) (x.1, y.1) :=
    sum_eq_sum_subtype fun y hy ↦ h _ _ (.inl fun h' ↦ hy (h'.symm.trans x.2))
  have h2 : (blockDiag' (sorted f g ρ) q).trace =
      ∑ x : {x // f x = q.1}, partialTraceRight ρ x.1 x.1 := by
    rw [trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ (h1 x).symm
  have h3 : ∑ x with f x = q.1, (partialTraceRight ρ x x).re =
      ∑ x : {x // f x = q.1}, (partialTraceRight ρ x.1 x.1).re :=
    Finset.sum_subtype _ (by simp) _
  rw [weight, h2, Complex.re_sum, labelProb, h3]

/-- The inclusion of the basis vectors of the first subsystem, sorted by the label. -/
def leftIncl (f : a → Q) (s : Σ q : {q // q ∈ Finset.univ.image f}, {x // f x = q.1}) : a := s.2.1

/-- The inclusion of the basis vectors of the second subsystem whose label is a label of the
first one, sorted by the label. -/
def rightIncl (f : a → Q) (g : b → Q)
    (s : Σ q : {q // q ∈ Finset.univ.image f}, {y // g y = q.1}) : b := s.2.1

omit [DecidableEq a] in
theorem leftIncl_injective : (leftIncl f).Injective := by
  rintro ⟨⟨q, hq⟩, x, hx⟩ ⟨⟨q', hq'⟩, x', hx'⟩ h
  obtain rfl : x = x' := h
  dsimp only at hx hx'
  subst hx
  subst hx'
  rfl

omit [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem rightIncl_injective : (rightIncl f g).Injective := by
  rintro ⟨⟨q, hq⟩, x, hx⟩ ⟨⟨q', hq'⟩, x', hx'⟩ h
  obtain rfl : x = x' := h
  dsimp only at hx hx'
  subst hx
  subst hx'
  rfl

omit [DecidableEq b] in
/-- **The first marginal is block diagonal with respect to the label.** -/
theorem partialTraceRight_eq_extend (h : HasEqualLabels f g ρ) :
    partialTraceRight ρ = extend (leftIncl f)
      (blockDiagonal' fun q ↦ partialTraceRight (blockDiag' (sorted f g ρ) q)) := by
  refine Thermal.eq_extend leftIncl_injective ?_ ?_
  · rintro ⟨q, x⟩ ⟨q', x'⟩
    by_cases hq : q = q'
    · subst hq
      rw [blockDiagonal'_apply_eq]
      exact sum_eq_sum_subtype fun y hy ↦ h _ _ (.inl fun h' ↦ hy (h'.symm.trans x.2))
    · rw [blockDiagonal'_apply_ne _ _ _ hq]
      refine Finset.sum_eq_zero fun y _ ↦ h _ _ ?_
      by_contra h'
      push Not at h'
      exact hq (Subtype.ext (x.2.symm.trans (h'.1.trans (h'.2.symm.trans x'.2))))
  · intro x x' hx
    have h1 (z : a) : z ∈ Set.range (leftIncl f) :=
      ⟨⟨⟨f z, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, z, rfl⟩, rfl⟩
    exact absurd hx (by simp [h1])

omit [DecidableEq a] in
/-- **The second marginal is block diagonal with respect to the label.** -/
theorem partialTraceLeft_eq_extend (h : HasEqualLabels f g ρ) :
    partialTraceLeft ρ = extend (rightIncl f g)
      (blockDiagonal' fun q ↦ partialTraceLeft (blockDiag' (sorted f g ρ) q)) := by
  refine Thermal.eq_extend rightIncl_injective ?_ ?_
  · rintro ⟨q, y⟩ ⟨q', y'⟩
    by_cases hq : q = q'
    · subst hq
      rw [blockDiagonal'_apply_eq]
      exact sum_eq_sum_subtype fun x hx ↦ h _ _ (.inl fun h' ↦ hx (h'.trans y.2))
    · rw [blockDiagonal'_apply_ne _ _ _ hq]
      refine Finset.sum_eq_zero fun x _ ↦ h _ _ ?_
      by_contra h'
      push Not at h'
      exact hq (Subtype.ext (y.2.symm.trans (h'.1.symm.trans (h'.2.trans y'.2))))
  · intro y y' hy
    refine Finset.sum_eq_zero fun x _ ↦ h _ _ ?_
    by_contra h'
    push Not at h'
    have h1 (z : b) (hz : f x = g z) : z ∈ Set.range (rightIncl f g) :=
      ⟨⟨⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, z, hz.symm⟩, rfl⟩
    exact hy.elim (fun h2 ↦ h2 (h1 y h'.1)) fun h2 ↦ h2 (h1 y' h'.2)

/-- The mutual information in the sorted basis. -/
theorem mutualInformation_eq_marginalEntropy (hρ : ρ.PosSemidef) (h : HasEqualLabels f g ρ)
    (hσ : (sorted f g ρ).PosSemidef) :
    mutualInformation ρ = marginalEntropy hσ - vonNeumannEntropy (sorted f g ρ) hσ.isHermitian := by
  have hA (q : {q // q ∈ Finset.univ.image f}) :=
    (posSemidef_blockDiag' hσ q).partialTraceRight.isHermitian
  have hB (q : {q // q ∈ Finset.univ.image f}) :=
    (posSemidef_blockDiag' hσ q).partialTraceLeft.isHermitian
  have hA' : (blockDiagonal' fun q ↦ partialTraceRight (blockDiag' (sorted f g ρ) q)).IsHermitian :=
    (posSemidef_blockDiagonal'_iff _).mpr
      (fun q ↦ (posSemidef_blockDiag' hσ q).partialTraceRight) |>.isHermitian
  have hB' : (blockDiagonal' fun q ↦ partialTraceLeft (blockDiag' (sorted f g ρ) q)).IsHermitian :=
    (posSemidef_blockDiagonal'_iff _).mpr
      (fun q ↦ (posSemidef_blockDiag' hσ q).partialTraceLeft) |>.isHermitian
  rw [mutualInformation_eq hρ,
    entropy_extend leftIncl_injective hA' _ (partialTraceRight_eq_extend h),
    entropy_extend rightIncl_injective hB' _ (partialTraceLeft_eq_extend h),
    entropy_extend sectorIncl_injective hσ.isHermitian _ h.eq_extend,
    vonNeumannEntropy_blockDiagonal' _ hA, vonNeumannEntropy_blockDiagonal' _ hB, marginalEntropy,
    Finset.sum_add_distrib]

omit [DecidableEq a] [DecidableEq b] in
theorem sum_negMulLog_weight_sorted (h : HasEqualLabels f g ρ) :
    ∑ q, Real.negMulLog (weight (sorted f g ρ) q) = labelEntropy f ρ := by
  rw [labelEntropy, ← Finset.sum_coe_sort (Finset.univ.image f)]
  exact Finset.sum_congr rfl fun q _ ↦ congrArg Real.negMulLog (weight_sorted h q)

/-- **The entropy of the label is a lower bound of the mutual information**: the two subsystems have
the same label, so they share at least the information about it. -/
theorem labelEntropy_le_mutualInformation (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (h : HasEqualLabels f g ρ) : labelEntropy f ρ ≤ mutualInformation ρ := by
  have hσ : (sorted f g ρ).PosSemidef := hρ.submatrix _
  have hσtr : (sorted f g ρ).trace = 1 := by
    rw [← htr]
    conv_rhs => rw [h.eq_extend, extend, trace_mul_comm, ← Matrix.mul_assoc,
      conjTranspose_incl_mul_incl sectorIncl_injective, Matrix.one_mul]
  have h1 := entropy_add_sum_negMulLog_le hσ hσtr
  rw [sum_negMulLog_weight_sorted h] at h1
  rw [mutualInformation_eq_marginalEntropy hρ h hσ]
  linarith

end Labels

/-! ### The Gibbs state with a constraint -/

section Constraint

variable {n : Type*} [Fintype n] [DecidableEq n] (C : n → Prop) [DecidablePred C]
  {H : Matrix n n ℂ}

/-- **The Gibbs state of `H` on the span of the basis vectors that satisfy the condition `C`**: the
state `e^{-H_C} / Tr e^{-H_C}` for the compression `H_C` of `H` to this subspace, extended by zero.
If `H` preserves the subspace, it is `P e^{-H} / Tr (P e^{-H})` with the projection `P` on it
(`LGT.Thermal.constrainedGibbs_eq`). -/
def constrainedGibbs (H : Matrix n n ℂ) : Matrix n n ℂ :=
  extend (Subtype.val : {x // C x} → n) (gibbs (H.submatrix Subtype.val Subtype.val))

variable {C}

theorem posSemidef_constrainedGibbs [Nonempty {x // C x}] (hH : H.IsHermitian) :
    (constrainedGibbs C H).PosSemidef :=
  (posDef_gibbs (hH.submatrix _)).posSemidef.mul_mul_conjTranspose_same _

theorem trace_constrainedGibbs [Nonempty {x // C x}] (hH : H.IsHermitian) :
    (constrainedGibbs C H).trace = 1 := by
  rw [constrainedGibbs, extend, trace_mul_comm, ← Matrix.mul_assoc,
    conjTranspose_incl_mul_incl Subtype.val_injective, Matrix.one_mul,
    trace_gibbs (hH.submatrix _)]

theorem constrainedGibbs_apply_eq_zero {x y : n} (h : ¬C x ∨ ¬C y) :
    constrainedGibbs C H x y = 0 :=
  extend_apply_eq_zero _ (by rwa [Subtype.range_coe_subtype, Set.mem_ofPred_eq, Set.mem_ofPred_eq])

/-- **If the Hamiltonian preserves the condition**, the constrained Gibbs state is the Gibbs state
projected on the subspace, `P e^{-H} / Tr (P e^{-H})`. -/
theorem constrainedGibbs_eq (h : ∀ x y, H x y ≠ 0 → (C x ↔ C y)) :
    constrainedGibbs C H =
      ((diagonal fun x ↦ if C x then 1 else 0) * NormedSpace.exp (-H)).trace⁻¹ •
        ((diagonal fun x ↦ if C x then 1 else 0) * NormedSpace.exp (-H)) := by
  set V := incl (Subtype.val : {x // C x} → n)
  set HC := H.submatrix (Subtype.val : {x // C x} → n) Subtype.val
  have hVV : V * Vᴴ = diagonal fun x ↦ if C x then 1 else 0 := by
    ext x y
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [conjTranspose_apply, V, incl_apply]
    by_cases hx : C x
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · by_cases hxy : x = y
        · subst hxy
          simp [hx]
        · simp [hxy, Ne.symm hxy]
      · intro z _ hz
        have : x ≠ z.1 := fun h' ↦ hz (Subtype.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hx]
      · intro z _
        have : x ≠ z.1 := fun h' ↦ hx (h' ▸ z.2)
        simp [this]
  have hinter : Vᴴ * (-H) = -HC * Vᴴ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, V, incl_apply, HC, submatrix_apply]
    rw [Finset.sum_eq_single x.1 (fun z _ hz ↦ by simp [hz]) (by simp)]
    by_cases hy : C y
    · rw [Finset.sum_eq_single ⟨y, hy⟩ (fun z _ hz ↦ ?_) (by simp)]
      · simp
      · have : y ≠ z.1 := fun h' ↦ hz (Subtype.ext h'.symm)
        simp [this]
    · rw [Finset.sum_eq_zero fun z _ ↦ ?_]
      · have : H x.1 y = 0 := by_contra fun h' ↦ hy ((h _ _ h').mp x.2)
        simp [this]
      · have : y ≠ z.1 := fun h' ↦ hy (h' ▸ z.2)
        simp [this]
  have hexp := mul_exp_eq_exp_mul_of_mul_eq Vᴴ (-H) (-HC) hinter
  have h1 : V * NormedSpace.exp (-HC) * Vᴴ =
      (diagonal fun x ↦ if C x then 1 else 0) * NormedSpace.exp (-H) := by
    rw [Matrix.mul_assoc, ← hexp, ← Matrix.mul_assoc, hVV]
  have h2 : (V * NormedSpace.exp (-HC) * Vᴴ).trace = (NormedSpace.exp (-HC)).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_incl_mul_incl Subtype.val_injective,
      Matrix.one_mul]
  rw [← h1, h2]
  change V * ((NormedSpace.exp (-HC)).trace⁻¹ • NormedSpace.exp (-HC)) * Vᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul]

end Constraint

/-- The Gibbs state in a relabelled basis. -/
theorem gibbs_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (H : Matrix n n ℂ) : gibbs (H.submatrix e e) = (gibbs H).submatrix e e := by
  have h1 : NormedSpace.exp (-(H.submatrix e e)) = (NormedSpace.exp (-H)).submatrix e e := by
    have h := mul_exp_eq_exp_mul_of_mul_eq (incl e) (-(H.submatrix e e)) (-H) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj]
      ext x y
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [incl_apply, submatrix_apply]
      rw [Finset.sum_eq_single (e.symm x) (fun z _ hz ↦ ?_) (by simp),
        Finset.sum_eq_single (e y) (fun z _ hz ↦ by simp [hz]) (by simp)]
      · simp
      · have : x ≠ e z := fun h' ↦ hz (by rw [h', Equiv.symm_apply_apply])
        simp [this])
    rw [← conjTranspose_incl_mul_mul_incl (NormedSpace.exp (-H)), Matrix.mul_assoc, ← h,
      ← Matrix.mul_assoc, conjTranspose_incl_mul_incl e.injective, Matrix.one_mul]
  rw [gibbs, gibbs, h1, trace_submatrix_equiv]
  rfl

section AreaLaw

variable {a b Q : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq Q]
  {f : a → Q} {g : b → Q}

/-- The sorted basis is the set of the pairs with equal labels. -/
def sectorEquiv (f : a → Q) (g : b → Q) : SectorBasis f g ≃ {z : a × b // f z.1 = g z.2} :=
  Equiv.ofBijective (fun s ↦ ⟨sectorIncl f g s, mem_range_sectorIncl.1 ⟨s, rfl⟩⟩)
    ⟨fun _ _ h ↦ sectorIncl_injective (congrArg Subtype.val h), fun z ↦ by
      obtain ⟨s, hs⟩ := mem_range_sectorIncl.2 z.2
      exact ⟨s, Subtype.ext hs⟩⟩

theorem hasEqualLabels_constrainedGibbs (H : Matrix (a × b) (a × b) ℂ) :
    HasEqualLabels f g (constrainedGibbs (fun z : a × b ↦ f z.1 = g z.2) H) :=
  fun _ _ h ↦ constrainedGibbs_apply_eq_zero h

theorem sorted_constrainedGibbs (H : Matrix (a × b) (a × b) ℂ) :
    sorted f g (constrainedGibbs (fun z : a × b ↦ f z.1 = g z.2) H) =
      gibbs (H.submatrix (sectorIncl f g) (sectorIncl f g)) := by
  have h := gibbs_submatrix (sectorEquiv f g)
    (H.submatrix (Subtype.val : {z : a × b // f z.1 = g z.2} → a × b) Subtype.val)
  rw [submatrix_submatrix] at h
  refine Eq.trans ?_ h.symm
  ext s s'
  exact extend_apply Subtype.val_injective _ (sectorEquiv f g s) (sectorEquiv f g s')

omit [Fintype b] in
/-- A Hamiltonian that is a sum of terms on the two subsystems, in the sorted basis: only terms
that preserve the label remain. -/
theorem submatrix_sectorIncl_kronecker (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    (A ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix a a ℂ) ⊗ₖ B).submatrix (sectorIncl f g)
        (sectorIncl f g) =
      sumHamiltonian (fun _ ↦ A.submatrix Subtype.val Subtype.val)
        (fun _ ↦ B.submatrix Subtype.val Subtype.val) := by
  ext ⟨q, x, y⟩ ⟨q', x', y'⟩
  rw [sumHamiltonian]
  by_cases hq : q = q'
  · subst hq
    rw [blockDiagonal'_apply_eq]
    simp [sectorIncl, Matrix.one_apply, Subtype.ext_iff]
  · rw [blockDiagonal'_apply_ne _ _ _ hq]
    have hx : x.1 ≠ x'.1 := fun h ↦ hq (Subtype.ext (x.2.symm.trans ((congrArg f h).trans x'.2)))
    have hy : y.1 ≠ y'.1 := fun h ↦ hq (Subtype.ext (y.2.symm.trans ((congrArg g h).trans y'.2)))
    simp [sectorIncl, hx, hy]

/-- **The area law for the mutual information of a Gibbs state with a constraint.** Let
`H = A ⊗ 1 + 1 ⊗ B + W` be a Hamiltonian of two subsystems, and let `ρ` be its Gibbs state on the
span of the pairs `(x, y)` of basis vectors with equal labels, `f x = g y`. Then
`I(A:B) ≤ H(p) + 2 ‖W‖` for the distribution `p` of the label. The terms `A` and `B` on one
subsystem do not enter the bound. Without labels this is the area law of Wolf, Verstraete, Hastings
and Cirac, arXiv:0704.3906. -/
theorem mutualInformation_constrainedGibbs_le {A : Matrix a a ℂ} {B : Matrix b b ℂ}
    {W H : Matrix (a × b) (a × b) ℂ} (hH : H.IsHermitian)
    (hHdef : H = A ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix a a ℂ) ⊗ₖ B + W) (hne : ∃ x y, f x = g y) :
    mutualInformation (constrainedGibbs (fun z : a × b ↦ f z.1 = g z.2) H) ≤
      labelEntropy f (constrainedGibbs (fun z : a × b ↦ f z.1 = g z.2) H) + 2 * ‖W‖ := by
  obtain ⟨x, y, hxy⟩ := hne
  have hN : Nonempty {z : a × b // f z.1 = g z.2} := ⟨⟨(x, y), hxy⟩⟩
  have hN' : Nonempty (SectorBasis f g) := (sectorEquiv f g).nonempty
  have hρ := posSemidef_constrainedGibbs (C := fun z : a × b ↦ f z.1 = g z.2) hH
  have hl := hasEqualLabels_constrainedGibbs (f := f) (g := g) H
  have hs := sorted_constrainedGibbs (f := f) (g := g) H
  have hsub : H.submatrix (sectorIncl f g) (sectorIncl f g) =
      sumHamiltonian (fun q : {q // q ∈ Finset.univ.image f} ↦
          A.submatrix (Subtype.val : {x // f x = q.1} → a) Subtype.val)
        (fun q ↦ B.submatrix (Subtype.val : {y // g y = q.1} → b) Subtype.val) +
        W.submatrix (sectorIncl f g) (sectorIncl f g) := by
    rw [hHdef, submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_sectorIncl_kronecker]
  have hH' := hH.submatrix (sectorIncl f g)
  rw [mutualInformation_eq_marginalEntropy hρ hl (hρ.submatrix _),
    ← sum_negMulLog_weight_sorted hl]
  rw [hsub] at hs hH'
  have h1 := marginalEntropy_gibbs_le hH'
  have h2 : ‖W.submatrix (sectorIncl f g) (sectorIncl f g)‖ ≤ ‖W‖ :=
    norm_submatrix_le_of_injective sectorIncl_injective W
  simp only [hs]
  linarith

/-- **The entropy of the label is a lower bound** of the mutual information of the Gibbs state with
the constraint, whatever the Hamiltonian is. -/
theorem labelEntropy_le_mutualInformation_constrainedGibbs {H : Matrix (a × b) (a × b) ℂ}
    (hH : H.IsHermitian) (hne : ∃ x y, f x = g y) :
    labelEntropy f (constrainedGibbs (fun z : a × b ↦ f z.1 = g z.2) H) ≤
      mutualInformation (constrainedGibbs (fun z : a × b ↦ f z.1 = g z.2) H) := by
  obtain ⟨x, y, hxy⟩ := hne
  have hN : Nonempty {z : a × b // f z.1 = g z.2} := ⟨⟨(x, y), hxy⟩⟩
  exact labelEntropy_le_mutualInformation (posSemidef_constrainedGibbs hH)
    (trace_constrainedGibbs hH) (hasEqualLabels_constrainedGibbs H)

end AreaLaw

/-- The Gibbs state with a constraint in a relabelled basis. -/
theorem constrainedGibbs_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e : m ≃ n) (C : n → Prop) [DecidablePred C] (H : Matrix n n ℂ) :
    (constrainedGibbs C H).submatrix e e =
      constrainedGibbs (fun x ↦ C (e x)) (H.submatrix e e) := by
  have h := gibbs_submatrix (e.subtypeEquiv fun x ↦ Iff.rfl : {x // C (e x)} ≃ {x // C x})
    (H.submatrix Subtype.val Subtype.val)
  refine Thermal.eq_extend Subtype.val_injective (fun x y ↦ ?_) fun x y hxy ↦
    constrainedGibbs_apply_eq_zero (by
      rwa [Subtype.range_coe_subtype, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hxy)
  exact (extend_apply Subtype.val_injective _ (⟨e x.1, x.2⟩ : {x // C x}) ⟨e y.1, y.2⟩).trans
    (congrFun (congrFun h x) y).symm

end Thermal

end LGT
